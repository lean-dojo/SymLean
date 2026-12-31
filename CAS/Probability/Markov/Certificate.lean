/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Markov.Hitting

/-!
# Certificates for finite Markov chains

What a finite chain does in the long run depends on the positions of the positive entries of its
matrix, and only the values depend on the entries themselves. This file checks both parts for chains
on `Fin n`. The positions of the positive entries in a row are the bits of a natural number, so the
kernel multiplies such patterns with a few operations on numbers, also when the entries of the
matrix contain parameters. The values satisfy linear equations between the entries.

## Main definitions

* `Pattern M P`: the entries of `P` are positive at the bits of `M` and zero elsewhere.
* `squareBits M k`: the pattern of `P ^ 2 ^ k`.

## Main results

* `Pattern.squareBits`: the pattern of a power.
* `isLongRun_of_stationary`, `IsLongRun.nonneg_and_iff`: a chain with one closed class.
* `isLongRun_of_forall`: the equations for several closed classes.
* `hittingProbability_eq`, `hittingTime_eq`: the values for all states.
-/

@[expose] public section

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CAS.Probability.Markov

/-- A property of all `i : Fin (n + 1)` from that of `0` and of the successors. -/
theorem forall_fin_succ {n : ℕ} {p : Fin (n + 1) → Prop} (h : p 0) (hs : ∀ i : Fin n, p i.succ) :
    ∀ i, p i :=
  Fin.cases h hs

/-! ## Patterns -/

/-- The bit `j` of the row `i` of a pattern. -/
def bit (M : List ℕ) (i j : ℕ) : Bool := (M.getD i 0).testBit j

/-- The entries of the row `v` are positive at the bits of `m` and zero elsewhere. -/
def RowPattern {n : ℕ} (m : ℕ) (v : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, if m.testBit j then 0 < v j else v j = 0

/-- The entries of `P` are positive at the bits of `M` and zero elsewhere. -/
def Pattern {k n : ℕ} (M : List ℕ) (P : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ i : Fin k, RowPattern (M.getD i 0) (P i)

/-- The empty row has the pattern `0`. -/
theorem RowPattern.nil (v : Fin 0 → ℝ) : RowPattern 0 v := fun j ↦ j.elim0

/-- A positive entry in front of a row gives the bit `0` of the pattern, and moves the others up. -/
theorem RowPattern.pos {n m : ℕ} {a : ℝ} {v : Fin n → ℝ} (ha : 0 < a) (hv : RowPattern m v) :
    RowPattern (2 * m + 1) (vecCons a v) := by
  refine Fin.cases ?_ fun j ↦ ?_
  · simpa using ha
  · simpa [Nat.testBit_succ, Nat.mul_add_div] using hv j

/-- A zero in front of a row moves the bits of the pattern up. -/
theorem RowPattern.zero {n m : ℕ} {a : ℝ} {v : Fin n → ℝ} (ha : a = 0) (hv : RowPattern m v) :
    RowPattern (2 * m) (vecCons a v) := by
  refine Fin.cases ?_ fun j ↦ ?_
  · simpa using ha
  · simpa [Nat.testBit_succ] using hv j

/-- A matrix without rows has the empty pattern. -/
theorem Pattern.nil {n : ℕ} (P : Matrix (Fin 0) (Fin n) ℝ) : Pattern [] P := fun i ↦ i.elim0

/-- The pattern of a matrix with one more row in front. -/
theorem Pattern.cons {k n m : ℕ} {M : List ℕ} {v : Fin n → ℝ} {P : Fin k → Fin n → ℝ}
    (hv : RowPattern m v) (hP : Pattern M (Matrix.of P)) :
    Pattern (m :: M) (Matrix.of (vecCons v P)) := by
  refine Fin.cases ?_ fun i ↦ ?_
  · exact hv
  · exact hP i

/-- A matrix with a pattern has no negative entry. -/
theorem Pattern.nonneg {k n : ℕ} {M : List ℕ} {P : Matrix (Fin k) (Fin n) ℝ} (h : Pattern M P)
    (i : Fin k) (j : Fin n) : 0 ≤ P i j := by
  have := h i j
  split_ifs at this
  exacts [this.le, this.ge]

/-- The positive entries are those at the bits. -/
theorem Pattern.pos_iff {k n : ℕ} {M : List ℕ} {P : Matrix (Fin k) (Fin n) ℝ} (h : Pattern M P)
    (i : Fin k) (j : Fin n) : 0 < P i j ↔ bit M i j := by
  have := h i j
  unfold bit
  split_ifs at this with hb
  · exact iff_of_true this hb
  · exact iff_of_false this.not_gt hb

private theorem getD_map {f : ℕ → ℕ} {M : List ℕ} {i : ℕ} (hi : i < M.length) :
    (M.map f).getD i 0 = f (M.getD i 0) := by
  simp [List.getD, hi]

private theorem getD_mapIdx {f : ℕ → ℕ → ℕ} {M : List ℕ} {i : ℕ} (hi : i < M.length) :
    (M.mapIdx f).getD i 0 = f i (M.getD i 0) := by
  simp [List.getD, hi]

/-- A row of bits in which the bit `j` is set when some row `k` of `B` with `r.testBit k` has it. -/
def unionBits : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, b :: B => (if r % 2 = 1 then b else 0) ||| unionBits (r / 2) B

/-- The bit `j` of `unionBits r B` is set exactly when a row `k` of `B` with `r.testBit k` has it.
-/
theorem testBit_unionBits (r : ℕ) (B : List ℕ) (j : ℕ) :
    (unionBits r B).testBit j ↔ ∃ k < B.length, r.testBit k ∧ bit B k j := by
  induction B generalizing r with
  | nil => simp [unionBits]
  | cons b B ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k, hk, hr, hb⟩)
      · refine ⟨0, by simp, ?_⟩
        split_ifs at h with hr
        · exact ⟨by simpa [Nat.testBit_zero] using hr, by simpa [bit] using h⟩
        · simp at h
      · exact ⟨k + 1, by simpa using hk, by rwa [Nat.testBit_succ], by simpa [bit] using hb⟩
    · rintro ⟨k, hk, hr, hb⟩
      cases k with
      | zero =>
        left
        rw [ite_eq_left (by simpa [Nat.testBit_zero] using hr)]
        simpa [bit] using hb
      | succ k =>
        exact .inr ⟨k, by simpa using hk, by rwa [Nat.testBit_succ] at hr, by simpa [bit] using hb⟩

/-- The pattern of `P ^ 2 ^ k` for the pattern `M` of `P`. -/
def squareBits (M : List ℕ) : ℕ → List ℕ
  | 0 => M
  | k + 1 => let N := squareBits M k; N.map (unionBits · N)

/-- The pattern of `P * P`: an entry is positive when the row of `P` reaches a row with a positive
entry in this column. -/
theorem Pattern.mul_self {n : ℕ} {M : List ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : Pattern M P)
    (hM : M.length = n) : Pattern (M.map (unionBits · M)) (P * P) := by
  intro i j
  have row : (M.map (unionBits · M)).getD i 0 = unionBits (M.getD i 0) M :=
    getD_map (hM ▸ i.isLt)
  rw [row, Matrix.mul_apply]
  have nonneg (k : Fin n) : 0 ≤ P i k * P k j := mul_nonneg (h.nonneg i k) (h.nonneg k j)
  split_ifs with hb
  · obtain ⟨k, hk, hr, hb⟩ := (testBit_unionBits _ _ _).mp hb
    let k' : Fin n := ⟨k, hM ▸ hk⟩
    refine sum_pos' (fun k _ ↦ nonneg k) ⟨k', mem_univ _, mul_pos ?_ ?_⟩
    · exact (h.pos_iff i k').mpr hr
    · exact (h.pos_iff k' j).mpr hb
  · refine sum_eq_zero fun k _ ↦ ?_
    by_contra hne
    have hpos := (nonneg k).lt_of_ne' hne
    have first := (h.nonneg i k).lt_of_ne' (left_ne_zero_of_mul hne)
    have second := (h.nonneg k j).lt_of_ne' (right_ne_zero_of_mul hne)
    exact hb ((testBit_unionBits _ _ _).mpr
      ⟨k, hM ▸ k.isLt, (h.pos_iff i k).mp first, (h.pos_iff k j).mp second⟩)

/-- The pattern of a power has as many rows as that of `P`. -/
theorem length_squareBits (M : List ℕ) (k : ℕ) : (squareBits M k).length = M.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [squareBits, ih]

/-- The pattern of a power. -/
theorem Pattern.squareBits {n : ℕ} {M : List ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : Pattern M P)
    (hM : M.length = n) (k : ℕ) : Pattern (Markov.squareBits M k) (P ^ 2 ^ k) := by
  induction k with
  | zero => simpa [Markov.squareBits] using h
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two]
    exact ih.mul_self (by rw [length_squareBits, hM])

/-- One more square of a pattern. -/
theorem squareBits_succ_eq {M N N' : List ℕ} {k : ℕ} (h : squareBits M k = N)
    (h' : N.map (unionBits · N) = N') : squareBits M (k + 1) = N' := by
  rw [squareBits, h, h']

/-- The pattern of the lazy chain: the diagonal is added. -/
def lazyBits (M : List ℕ) : List ℕ := M.mapIdx fun i r ↦ r ||| 1 <<< i

/-- `lazyBits M` is the pattern of the lazy chain of `P`. -/
theorem Pattern.lazy {n : ℕ} {M : List ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : Pattern M P)
    (hM : M.length = n) : Pattern (lazyBits M) (lazy P) := by
  intro i j
  have row : (lazyBits M).getD i 0 = M.getD i 0 ||| 1 <<< (i : ℕ) :=
    getD_mapIdx (hM ▸ i.isLt)
  have entry : Markov.lazy P i j = 1 / 2 * ((1 : Matrix _ _ ℝ) i j + P i j) := rfl
  have hij := h i j
  rw [row, entry, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases hd : i = j
  · have := h.nonneg i j
    simp [hd, Matrix.one_apply] at this ⊢
    linarith
  · have hd' : (i : ℕ) ≠ j := fun e ↦ hd (Fin.ext e)
    simpa [hd, hd', Matrix.one_apply] using hij

/-- The pattern of a chain that stops in the states at the bits of `a`. -/
def absorbingBits (a : ℕ) (M : List ℕ) : List ℕ :=
  M.mapIdx fun i r ↦ if a.testBit i then 1 <<< i else r

/-- `absorbingBits a M` is the pattern of the chain that stops in `A`, for the bits `a` of `A`. -/
theorem Pattern.absorbing {n a : ℕ} {M : List ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : Pattern M P)
    (hM : M.length = n) {A : Set (Fin n)} [DecidablePred (· ∈ A)] (hA : ∀ j, j ∈ A ↔ a.testBit j) :
    Pattern (absorbingBits a M) (absorbing A P) := by
  intro i j
  have row : (absorbingBits a M).getD i 0 =
      if a.testBit i then 1 <<< (i : ℕ) else M.getD i 0 :=
    getD_mapIdx (hM ▸ i.isLt)
  rw [row, Markov.absorbing]
  by_cases hi : i ∈ A
  · rw [ite_eq_left ((hA i).mp hi), ite_eq_left hi, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hd : i = j
    · simp [hd, Matrix.one_apply]
    · have hd' : (i : ℕ) ≠ j := fun e ↦ hd (Fin.ext e)
      simp [hd, hd']
  · have : a.testBit i = false := by simpa using (hA i).not.mp hi
    simpa [hi, this] using h i j

/-! ## The long run -/

variable {n : ℕ} {M : List ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- A matrix with a pattern is stochastic when its rows have sum `1`. -/
theorem Pattern.mem_rowStochastic (h : Pattern M P) (sum : ∀ i, (List.ofFn (P i)).sum = 1) :
    P ∈ rowStochastic ℝ (Fin n) :=
  mem_rowStochastic_iff_sum.mpr ⟨h.nonneg, fun i ↦ List.sum_ofFn.symm.trans (sum i)⟩

private theorem testBit_of_land_eq {a b j : ℕ} (h : a &&& b = a) (hj : a.testBit j) :
    b.testBit j := by
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hj
  exact hj.2

private theorem testBit_eq_false_of_land_eq {a z : ℕ} (h : a &&& z = 0) (j : ℕ)
    (hj : z.testBit j) : a.testBit j = false := by
  have := congrArg (Nat.testBit · j) h
  simpa [Nat.testBit_and, hj] using this

/-- A set that the chain can't leave. -/
private theorem Pattern.eq_zero_of_land_eq {z : ℕ} (hM : Pattern M P)
    (closed : ∀ i : Fin n, z.testBit i → M.getD i 0 &&& z = M.getD i 0) (i : Fin n)
    (hi : z.testBit i) (j : Fin n) (hj : ¬ z.testBit j) : P i j = 0 := by
  by_contra hne
  exact hj (testBit_of_land_eq (closed i hi) ((hM.pos_iff i j).mp ((hM.nonneg i j).lt_of_ne' hne)))

/-- The powers lead from every state to a whole class. The pattern `N` is that of the power, and the
patterns `B` contain the entries of `Q` that are not zero. -/
theorem Pattern.reaches {r k : ℕ} {N B : List ℕ} {Q : Matrix (Fin r) (Fin n) ℝ} (hM : Pattern M P)
    (hn : M.length = n) (power : Markov.squareBits M k = N)
    (zero : ∀ (c : Fin r) (j : Fin n), if bit B c j then True else Q c j = 0)
    (covers : ∀ i : Fin n, ∃ c : Fin r, B.getD c 0 &&& N.getD i 0 = B.getD c 0) :
    Reaches P Q (2 ^ k) := by
  intro i
  obtain ⟨c, hc⟩ := covers i
  refine ⟨c, fun j hj ↦ ((power ▸ hM.squareBits hn k).pos_iff i j).mpr (testBit_of_land_eq hc ?_)⟩
  by_contra hb
  have entry := zero c j
  rw [ite_eq_right (show ¬ bit B c j = true from hb)] at entry
  exact hj entry

/-- The same for the lazy chain. -/
theorem Pattern.reaches_lazy {r k : ℕ} {N B : List ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    (hM : Pattern M P) (hn : M.length = n) (power : Markov.squareBits (lazyBits M) k = N)
    (zero : ∀ (c : Fin r) (j : Fin n), if bit B c j then True else Q c j = 0)
    (covers : ∀ i : Fin n, ∃ c : Fin r, B.getD c 0 &&& N.getD i 0 = B.getD c 0) :
    Reaches (Markov.lazy P) Q (2 ^ k) :=
  (hM.lazy hn).reaches (by simp [lazyBits, hn]) power zero covers

/-- The equations for the long run of a chain, entry by entry. -/
theorem isLongRun_of_forall {r : ℕ} {H : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin r) (Fin n) ℝ}
    (left : ∀ i c, (List.ofFn fun j ↦ P i j * H j c).sum = H i c)
    (right : ∀ c j, (List.ofFn fun i ↦ Q c i * P i j).sum = Q c j)
    (orthogonal : ∀ c d, (List.ofFn fun i ↦ Q c i * H i d).sum = if c = d then 1 else 0)
    (sum : ∀ c, (List.ofFn (Q c)).sum = 1) : IsLongRun P H Q where
  mul_left := by
    ext i c
    rw [Matrix.mul_apply, ← left, List.sum_ofFn]
  mul_right := by
    ext c j
    rw [Matrix.mul_apply, ← right, List.sum_ofFn]
  orthogonal := by
    ext c d
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthogonal, List.sum_ofFn]
  sum_eq_one c := by rw [← sum c, List.sum_ofFn]

/-- The data of a chain with one closed class as those for several classes. -/
theorem isLongRun_of_stationary (hP : P ∈ rowStochastic ℝ (Fin n)) {π : Fin n → ℝ}
    (stationary : ∀ j, (List.ofFn fun i ↦ π i * P i j).sum = π j) (sum : (List.ofFn π).sum = 1) :
    IsLongRun P (Matrix.of fun _ _ ↦ 1 : Matrix (Fin n) (Fin 1) ℝ)
      (Matrix.of fun _ ↦ π) :=
  isLongRun_of_forall
    (fun i _ ↦ by simpa [List.sum_ofFn] using sum_row_of_mem_rowStochastic hP i)
    (fun _ j ↦ stationary j)
    (fun c d ↦ by simpa [Subsingleton.elim c d, List.sum_ofFn] using sum) (fun _ ↦ sum)

/-- The limit for one closed class: every row is the stationary distribution. -/
theorem ones_mul (π : Fin n → ℝ) : (Matrix.of fun _ _ ↦ 1 : Matrix (Fin n) (Fin 1) ℝ) *
    (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) = Matrix.of fun _ ↦ π := by
  ext i j
  simp [Matrix.mul_apply]

/-- The limit of the powers of a stochastic matrix has no negative entry. -/
theorem IsLongRun.nonneg {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    {P : Matrix S S ℝ} {H : Matrix S C ℝ} {Q : Matrix C S ℝ} (h : IsLongRun P H Q)
    (hP : P ∈ rowStochastic ℝ S) {m : ℕ} (hm : Reaches (lazy P) Q m) (i j : S) :
    0 ≤ (H * Q) i j :=
  ge_of_tendsto' (((continuous_id.matrix_elem i j).tendsto _).comp
    ((isLongRun_lazy h).tendsto_pow (lazy_mem_rowStochastic hP) hm))
    fun n ↦ (pow_mem (lazy_mem_rowStochastic hP) n).1 i j

/-- The entries of `H` are not negative. A least entry of a column is an average of entries that are
not smaller, so the column is constant on some class, where it is `0` or `1`. -/
theorem IsLongRun.left_nonneg {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]
    {P : Matrix S S ℝ} {H : Matrix S C ℝ} {Q : Matrix C S ℝ} (h : IsLongRun P H Q)
    (hP : P ∈ rowStochastic ℝ S) {m : ℕ} (hm : Reaches P Q m) (i : S) (c : C) : 0 ≤ H i c := by
  have : Nonempty S := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun i ↦ H i c
  refine le_trans ?_ (hk i)
  obtain ⟨d, hd⟩ := hm k
  have power := pow_mem hP m
  have average : ∑ j, (P ^ m) k j * (H j c - H k c) = 0 := by
    have hH := congrFun (congrFun (h.pow_mul_left m) k) c
    rw [Matrix.mul_apply] at hH
    simp only [mul_sub, sum_sub_distrib, hH, ← sum_mul, sum_row_of_mem_rowStochastic power k,
      one_mul, sub_self]
  have terms := (sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (power.1 k j) (sub_nonneg.mpr (hk j))).mp average
  have value : (Q * H) d c = H k c := by
    rw [Matrix.mul_apply, ← one_mul (H k c), ← h.sum_eq_one d, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    by_cases hQ : Q d j = 0
    · simp [hQ]
    · rw [sub_eq_zero.mp ((mul_eq_zero.mp (terms j hj)).resolve_left (hd j hQ).ne')]
  rw [← value, h.orthogonal, Matrix.one_apply]
  split_ifs <;> norm_num

/-- **Several classes.** The rows of `Q` are stationary distributions, when every class `c` has a
state `a c` that the chain never leaves for another class. The row vectors with `q ᵥ* P = q` are
their combinations, and the stationary distributions are their convex combinations. -/
theorem IsLongRun.nonneg_and_iff_exists {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C]
    [DecidableEq C] {P : Matrix S S ℝ} {H : Matrix S C ℝ} {Q : Matrix C S ℝ} (h : IsLongRun P H Q)
    (hP : P ∈ rowStochastic ℝ S) {m : ℕ} (hm : Reaches (lazy P) Q m) {a : C → S}
    (inside : ∀ c d, H (a c) d = if c = d then 1 else 0) :
    (∀ c, (∀ i, 0 ≤ Q c i) ∧ ∑ i, Q c i = 1) ∧ (∀ q : S → ℝ, q ᵥ* P = q ↔ ∃ b, q = b ᵥ* Q) ∧
      ∀ q : S → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ q ᵥ* P = q) ↔
        ∃ b, (∀ c, 0 ≤ b c) ∧ ∑ c, b c = 1 ∧ q = b ᵥ* Q := by
  have nonneg (c : C) (i : S) : 0 ≤ Q c i := by
    have := h.nonneg hP hm (a c) i
    simpa [Matrix.mul_apply, inside] using this
  have fixed (b : C → ℝ) : (b ᵥ* Q) ᵥ* P = b ᵥ* Q := by rw [vecMul_vecMul, h.mul_right]
  have sum (b : C → ℝ) : ∑ i, (b ᵥ* Q) i = ∑ c, b c := by
    simp only [vecMul, dotProduct]
    rw [sum_comm]
    simp only [← mul_sum, h.sum_eq_one, mul_one]
  refine ⟨fun c ↦ ⟨nonneg c, h.sum_eq_one c⟩,
    fun q ↦ ⟨fun hq ↦ ⟨_, (h.vecMul_eq_self_iff hP hm q).mp hq⟩, fun ⟨b, hb⟩ ↦ hb ▸ fixed b⟩,
    fun q ↦ ⟨fun ⟨hq, one, hqP⟩ ↦ ?_, ?_⟩⟩
  · have hb := (h.vecMul_eq_self_iff hP hm q).mp hqP
    refine ⟨q ᵥ* H, fun c ↦ sum_nonneg fun i _ ↦ mul_nonneg (hq i)
      ((isLongRun_lazy h).left_nonneg (lazy_mem_rowStochastic hP) hm i c), ?_, hb⟩
    rw [← sum, ← hb, one]
  · rintro ⟨b, hb, one, rfl⟩
    exact ⟨fun i ↦ sum_nonneg fun c _ ↦ mul_nonneg (hb c) (nonneg c i), by rw [sum, one], fixed b⟩

/-- When no class is periodic, the distribution of a chain that starts in `i` tends to the row `i`
of `H * Q`. -/
theorem IsLongRun.tendsto_real {r : ℕ} {H : Matrix (Fin n) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ (Fin n))
    {m : ℕ} (hm : Reaches P Q m) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ℕ → Ω → Fin n}, IsMarkovChain P X μ → ∀ i, (∀ᵐ ω ∂μ, X 0 ω = i) → ∀ j,
        Tendsto (fun n ↦ μ.real {ω | X n ω = j}) atTop (𝓝 ((H * Q) i j)) :=
  fun hX _ h0 j ↦ hX.tendsto_real hP h hm h0 j

section OneClass

variable {π : Fin n → ℝ} (h : IsLongRun P (Matrix.of fun _ _ ↦ 1 : Matrix (Fin n) (Fin 1) ℝ)
  (Matrix.of fun _ ↦ π)) (hP : P ∈ rowStochastic ℝ (Fin n)) {m : ℕ}

include h hP

/-- **One class.** The chain has exactly one stationary distribution. -/
theorem IsLongRun.nonneg_and_iff
    (hm : Reaches (lazy P) (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) m) :
    (∀ i, 0 ≤ π i) ∧ ∀ q : Fin n → ℝ, q ᵥ* P = q ∧ ∑ i, q i = 1 ↔ q = π := by
  refine ⟨fun i ↦ ?_, fun q ↦ ?_⟩
  · have := h.nonneg hP hm i i
    rwa [ones_mul] at this
  rw [h.vecMul_eq_self_iff hP hm]
  constructor
  · rintro ⟨hq, sum⟩
    rw [hq]
    funext j
    simp [vecMul, dotProduct, sum]
  · rintro rfl
    have sum : ∑ i, q i = 1 := h.sum_eq_one 0
    refine ⟨?_, sum⟩
    funext j
    simp [vecMul, dotProduct, sum]

/-- With one class that isn't periodic, every row of `P ^ n` tends to the stationary
distribution. -/
theorem IsLongRun.tendsto_pow_of_stationary
    (hm : Reaches P (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) m) :
    Tendsto (fun n ↦ P ^ n) atTop (𝓝 (Matrix.of fun _ ↦ π)) := by
  rw [← ones_mul]
  exact h.tendsto_pow hP hm

/-- With one class, every row of the average of the powers tends to the stationary
distribution. -/
theorem IsLongRun.tendsto_average_of_stationary
    (hm : Reaches (lazy P) (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) m) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, P ^ k) atTop (𝓝 (Matrix.of fun _ ↦ π)) := by
  rw [← ones_mul]
  exact h.tendsto_average hP hm

/-- With one class that isn't periodic, the distribution of the chain tends to the stationary
distribution, from every initial distribution. -/
theorem IsLongRun.tendsto_real_of_stationary
    (hm : Reaches P (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) m) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin n},
      IsMarkovChain P X μ → ∀ j, Tendsto (fun n ↦ μ.real {ω | X n ω = j}) atTop (𝓝 (π j)) := by
  intro Ω _ μ _ X hX j
  have limit := h.tendsto_pow_of_stationary hP hm
  have total : ∑ i, μ.real {ω | X 0 ω = i} = 1 := by
    have sum := sum_measureReal_preimage_singleton (μ := μ) (f := X 0) univ
      fun i _ ↦ hX.measurable 0 (measurableSet_singleton i)
    exact sum.trans (by simp)
  have value :
      (fun i ↦ μ.real {ω | X 0 ω = i}) ᵥ* (Matrix.of fun _ ↦ π : Matrix (Fin n) _ ℝ) = π := by
    funext j
    simp [vecMul, dotProduct, ← sum_mul, total]
  have := ((continuous_const.matrix_vecMul continuous_id
    (A := fun _ ↦ fun i ↦ μ.real {ω | X 0 ω = i})).tendsto _).comp limit
  simp only [id_eq, value] at this
  exact ((continuous_apply j).tendsto _).comp this |>.congr fun n ↦ (hX.real_eq n j).symm

end OneClass

/-- **A periodic class.** The states where the chain can be after `k` steps from `i` are at the bits
of the entry `k % d` of `U`. -/
theorem Pattern.not_tendsto_pow (hM : Pattern M P) (hP : P ∈ rowStochastic ℝ (Fin n)) (i : Fin n)
    {d : ℕ} {U : List ℕ} (start : bit U 0 i = true)
    (step : ∀ k < d, ∀ a : Fin n, bit U k a = true →
      M.getD a 0 &&& U.getD ((k + 1) % d) 0 = M.getD a 0)
    (away : ∀ j : Fin n, ∃ k < d, bit U k j = false) :
    ¬ ∃ L, Tendsto (fun n ↦ P ^ n) atTop (𝓝 L) := by
  refine Markov.not_tendsto_pow hP (i := i) (U := fun k ↦ {j | bit U (k % d) j = true})
    (by simpa using start) (fun k a ha b hb ↦ ?_)
    (fun j ↦ frequently_atTop.mpr fun k ↦ ?_)
  · have := step (k % d) (Nat.mod_lt _ (away a |>.elim fun _ h ↦ h.1.pos)) a ha
    rw [Nat.mod_add_mod] at this
    exact testBit_of_land_eq this ((hM.pos_iff a b).mp ((hM.nonneg a b).lt_of_ne' hb))
  · obtain ⟨l, hl, hj⟩ := away j
    refine ⟨d * k + l, by nlinarith, ?_⟩
    rw [Set.mem_ofPred_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hl, hj]
    simp

/-! ## Hitting -/

private theorem reaches_union (hM : Pattern M P) (hn : M.length = n) {A Z : Set (Fin n)} {a z k : ℕ}
    {N : List ℕ} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ Z)] (hA : ∀ j, j ∈ A ↔ a.testBit j)
    (hZ : ∀ j, j ∈ Z ↔ z.testBit j) (power : squareBits (absorbingBits (a ||| z) M) k = N)
    (reach : ∀ i : Fin n, ∃ j : Fin n, bit N i j ∧ (a ||| z).testBit j) (i : Fin n) :
    ∃ j ∈ A ∪ Z, 0 < (absorbing (A ∪ Z) P ^ 2 ^ k) i j := by
  have hAZ (j : Fin n) : j ∈ A ∪ Z ↔ (a ||| z).testBit j := by
    rw [Set.mem_union, hA, hZ, Nat.testBit_or, Bool.or_eq_true]
  have power := power ▸ (hM.absorbing hn hAZ).squareBits (by simp [absorbingBits, hn]) k
  obtain ⟨j, hj, hj'⟩ := reach i
  exact ⟨j, (hAZ j).mpr hj', (power.pos_iff i j).mpr hj⟩

/-- **Hitting probabilities**, by patterns: `a` are the bits of `A`, and `z` those of a set outside
`A` that the chain can't leave. -/
theorem hittingProbability_eq (hP : P ∈ rowStochastic ℝ (Fin n)) (hM : Pattern M P)
    (hn : M.length = n) {A : Set (Fin n)} {a z k : ℕ} {N : List ℕ}
    (hA : ∀ j : Fin n, j ∈ A ↔ a.testBit j) {h : Fin n → ℝ}
    (value : ∀ i : Fin n, if a.testBit i then h i = 1 else if z.testBit i then h i = 0 else
      (List.ofFn fun j ↦ P i j * h j).sum = h i)
    (closed : ∀ i : Fin n, z.testBit i → M.getD i 0 &&& z = M.getD i 0) (disjoint : a &&& z = 0)
    (power : squareBits (absorbingBits (a ||| z) M) k = N)
    (reach : ∀ i : Fin n, ∃ j : Fin n, bit N i j ∧ (a ||| z).testBit j) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin n},
      IsMarkovChain P X μ → ∀ i, (∀ᵐ ω ∂μ, X 0 ω = i) → μ.real {ω | ∃ n, X n ω ∈ A} = h i := by
  classical
  intro Ω _ μ _ X hX i h0
  refine hX.real_exists_mem hP (Z := {j | z.testBit j}) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (fun i hi hz ↦ ?_) (fun i hi j ↦ hM.eq_zero_of_land_eq closed i hi j)
    (reaches_union hM hn hA (fun _ ↦ Iff.rfl) power reach) h0
  · simpa [(hA i).mp hi] using value i
  · have hz : z.testBit i = true := hi
    simpa [testBit_eq_false_of_land_eq disjoint i hz, hz] using value i
  · have hz : ¬ z.testBit i = true := hz
    have := value i
    rw [ite_eq_right ((hA i).not.mp hi), ite_eq_right hz, List.sum_ofFn] at this
    exact this

/-- **Expected hitting times**, by patterns: `a` are the bits of `A`, `z` those of a set outside `A`
that the chain can't leave, and `u` those of the states from which it reaches this set before `A`
with positive probability. -/
theorem hittingTime_eq (hP : P ∈ rowStochastic ℝ (Fin n)) (hM : Pattern M P) (hn : M.length = n)
    {A : Set (Fin n)} {a z u k l : ℕ} {N L : List ℕ} (hA : ∀ j : Fin n, j ∈ A ↔ a.testBit j)
    {t : Fin n → ℝ} {v : Fin n → ℝ≥0∞} (value : ∀ i : Fin n, if a.testBit i then t i = 0 else
      if u.testBit i then True else 1 + (List.ofFn fun j ↦ P i j * t j).sum = t i)
    (extended : ∀ i : Fin n, v i = if u.testBit i then ⊤ else ENNReal.ofReal (t i))
    (closed : ∀ i : Fin n, z.testBit i → M.getD i 0 &&& z = M.getD i 0) (disjoint : a &&& z = 0)
    (outside : ∀ i : Fin n, (a ||| u).testBit i = false → M.getD i 0 &&& u = 0)
    (powerTop : squareBits (absorbingBits a M) l = L)
    (infinite : ∀ i : Fin n, u.testBit i → ∃ j : Fin n, bit L i j ∧ z.testBit j)
    (power : squareBits (absorbingBits (a ||| u) M) k = N)
    (reach : ∀ i : Fin n, ∃ j : Fin n, bit N i j ∧ (a ||| u).testBit j) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin n},
      IsMarkovChain P X μ → ∀ i, (∀ᵐ ω ∂μ, X 0 ω = i) →
        ∫⁻ ω, (hittingTime A (X · ω) : ℝ≥0∞) ∂μ = v i := by
  classical
  intro Ω _ μ _ X hX i h0
  rw [extended]
  split_ifs with hi
  · obtain ⟨j, hj, hj'⟩ := infinite i hi
    have power := powerTop ▸ (hM.absorbing hn hA).squareBits (by simp [absorbingBits, hn]) l
    refine hX.lintegral_hittingTime_eq_top hP (Z := {j | z.testBit j}) (fun i hi hiA ↦ ?_)
      (fun i hi j ↦ hM.eq_zero_of_land_eq closed i hi j)
      ⟨j, hj', (power.pos_iff i j).mpr hj⟩ h0
    have := testBit_eq_false_of_land_eq disjoint i hi
    simp [(hA i).mp hiA] at this
  · refine hX.lintegral_hittingTime hP (T := {j | u.testBit j}) (fun i hi ↦ ?_) (fun i hi hu ↦ ?_)
      (fun i hu hi j hj ↦ ?_) (reaches_union hM hn hA (fun _ ↦ Iff.rfl) power reach) h0 hi
    · simpa [(hA i).mp hi] using value i
    · have hu : ¬ u.testBit i = true := hu
      have := value i
      rw [ite_eq_right ((hA i).not.mp hi), ite_eq_right hu, List.sum_ofFn] at this
      exact this
    · by_contra hne
      have hi' : a.testBit i = false := by simpa using (hA i).not.mp hi
      have hu' : u.testBit i = false := by simpa using hu
      have zero := testBit_eq_false_of_land_eq (outside i (by simp [hi', hu'])) j hj
      have positive := (hM.pos_iff i j).mp ((hM.nonneg i j).lt_of_ne' hne)
      exact Bool.false_ne_true (zero.symm.trans positive)

end CAS.Probability.Markov
