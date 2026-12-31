/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The long run of a finite Markov chain

A finite chain with the transition matrix `P` can have several closed classes of states. In the long
run it is in one of them, and there it has the stationary distribution of the class. So the limit of
the powers of `P` is a product `H * Q`: the entry `H i c` is the probability to end in the class `c`
from the state `i`, and the row `Q c` is the stationary distribution of `c`.

The theorems take `H` and `Q` as given and check them. `IsLongRun P H Q` contains the linear
equations. The rest is a statement about which entries are positive: from every state, `m` steps
lead with positive probability to every state of one of the classes. This holds for parameters as
soon as their signs are known, and no eigenvalue is computed.

## Main results

* `exists_norm_pow_mulVec_le`: Doeblin's contraction, for any set of functions that `P` preserves.
* `IsLongRun.exists_abs_pow_sub_le`, `IsLongRun.tendsto_pow`: `P ^ n` tends to `H * Q`, with a
  geometric rate.
* `IsLongRun.vecMul_eq_self_iff`: the row vectors with `q ᵥ* P = q` are the combinations of the rows
  of `Q`. The condition is about the lazy chain `lazy P`, so classes can be periodic.
* `IsLongRun.tendsto_average`: the averages of `1, P, …, P ^ (n - 1)` tend to `H * Q`, also for
  periodic classes.
* `not_tendsto_pow`: the powers of a periodic chain have no limit.

## References

* James R. Norris, *Markov Chains*, Cambridge University Press (1997), Sections 1.7, 1.8 and 1.10,
  <https://doi.org/10.1017/CBO9780511810633>.
* Wolfgang Doeblin, *Exposé de la théorie des chaînes simples constantes de Markov à un nombre fini
  d'états*, Revue Mathématique de l'Union Interbalkanique 2 (1938), 77–105.
-/

@[expose] public section

open Matrix Finset Filter Topology

namespace CAS.Probability.Markov

variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]
  {P : Matrix S S ℝ} {H : Matrix S C ℝ} {Q : Matrix C S ℝ}

/-- The averages of a function over the rows of a stochastic matrix are not larger than its
norm. -/
theorem norm_mulVec_le (hP : P ∈ rowStochastic ℝ S) (f : S → ℝ) : ‖P *ᵥ f‖ ≤ ‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  calc ‖(P *ᵥ f) i‖ = |∑ j, P i j * f j| := rfl
    _ ≤ ∑ j, P i j * ‖f‖ := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hP.1 i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (hP.1 i j)
    _ = ‖f‖ := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

/-- A set of functions that `P` preserves is preserved by its powers. -/
theorem pow_mulVec_mem {V : Set (S → ℝ)} (hV : ∀ f ∈ V, P *ᵥ f ∈ V) (n : ℕ) :
    ∀ f ∈ V, (P ^ n) *ᵥ f ∈ V := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    rw [pow_succ, ← mulVec_mulVec]
    exact ih _ (hV f hf)

/-- One contraction: every row of `P` is at least a small multiple of weights `w i` with sum `1` for
which the functions of `V` have average `0`. -/
theorem exists_norm_mulVec_le (hP : P ∈ rowStochastic ℝ S) {V : Set (S → ℝ)} {w : S → S → ℝ}
    (hw : ∀ i, ∑ j, w i j = 1) (hzero : ∀ f ∈ V, ∀ i, w i ⬝ᵥ f = 0)
    (hpos : ∀ i j, w i j ≠ 0 → 0 < P i j) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ f ∈ V, ‖P *ᵥ f‖ ≤ r * ‖f‖ := by
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, δ * w i j ≤ P i j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : w i j = 0
    · simpa [h] using hP.1 i j
    · have : Tendsto (fun δ : ℝ ↦ δ * w i j) (𝓝[>] 0) (𝓝 (0 * w i j)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
      rw [zero_mul] at this
      exact (this.eventually_lt_const (hpos i j h)).mono fun _ ↦ le_of_lt
  obtain ⟨δ, hδ, hpositive, hone⟩ := (small.and <| eventually_mem_nhdsWithin.and <|
    nhdsWithin_le_nhds (eventually_lt_nhds one_pos)).exists
  rw [Set.mem_Ioi] at hpositive
  refine ⟨1 - δ, by linarith, by linarith, fun f hf ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by nlinarith [norm_nonneg f])).mpr fun i ↦ ?_
  have shifted : (P *ᵥ f) i = ∑ j, (P i j - δ * w i j) * f j := by
    have := hzero f hf i
    simp only [dotProduct] at this
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, this, mul_zero, sub_zero]
    rfl
  calc ‖(P *ᵥ f) i‖ = |∑ j, (P i j - δ * w i j) * f j| := by rw [shifted, Real.norm_eq_abs]
    _ ≤ ∑ j, (P i j - δ * w i j) * ‖f‖ :=
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hδ i j))]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (sub_nonneg.mpr (hδ i j))
    _ = (1 - δ) * ‖f‖ := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, hw, sum_row_of_mem_rowStochastic hP, mul_one]

/-- **Doeblin's contraction.** Let `P` preserve the set `V` of functions, and let every row `i` of
`P ^ m` be positive wherever the weights `w i` are not zero. When the weights have sum `1` and every
function of `V` has average `0` for them, `P ^ n` is at most a geometric sequence on `V`. -/
theorem exists_norm_pow_mulVec_le (hP : P ∈ rowStochastic ℝ S) {V : Set (S → ℝ)}
    (hV : ∀ f ∈ V, P *ᵥ f ∈ V) {m : ℕ} {w : S → S → ℝ} (hw : ∀ i, ∑ j, w i j = 1)
    (hzero : ∀ f ∈ V, ∀ i, w i ⬝ᵥ f = 0) (hpos : ∀ i j, w i j ≠ 0 → 0 < (P ^ m) i j) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ B, ∀ n, ∀ f ∈ V, ‖(P ^ n) *ᵥ f‖ ≤ B * r ^ n * ‖f‖ := by
  obtain ⟨s, hs, hs', contraction⟩ := exists_norm_mulVec_le (pow_mem hP m) hw hzero hpos
  -- A rate for one step.
  obtain ⟨r, hr, hr', hrs⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ s ≤ r ^ m := by
    have : Tendsto (fun r : ℝ ↦ r ^ m) (𝓝[<] 1) (𝓝 1) := by
      simpa using ((continuous_pow m).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h, hone, hzero⟩ := ((this.eventually_const_lt hs').and <|
      eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds (eventually_gt_nhds one_pos)).exists
    exact ⟨r, hzero, hone, h.le⟩
  refine ⟨r, hr, hr', (r ^ m)⁻¹, fun n f hf ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ‖f‖ ≤ s * ‖f‖ := by simpa using contraction f hf
    have : ‖f‖ = 0 := by nlinarith [norm_nonneg f]
    simp [norm_eq_zero.mp this]
  · have blocks (k : ℕ) : ‖(P ^ (m * k)) *ᵥ f‖ ≤ r ^ (m * k) * ‖f‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Nat.add_comm, pow_add, ← mulVec_mulVec, pow_add, mul_assoc]
        exact (contraction _ (pow_mulVec_mem hV _ f hf)).trans
          (mul_le_mul hrs ih (norm_nonneg _) (by positivity))
    have split : n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
    have exponent : n ≤ m + m * (n / m) := by
      have := Nat.mod_lt n hm
      omega
    calc ‖(P ^ n) *ᵥ f‖ = ‖(P ^ (n % m)) *ᵥ ((P ^ (m * (n / m))) *ᵥ f)‖ := by
          rw [mulVec_mulVec, ← pow_add, ← split]
      _ ≤ r ^ (m * (n / m)) * ‖f‖ := (norm_mulVec_le (pow_mem hP _) _).trans (blocks _)
      _ = (r ^ m)⁻¹ * r ^ (m + m * (n / m)) * ‖f‖ := by
        rw [pow_add, inv_mul_cancel_left₀ (by positivity)]
      _ ≤ (r ^ m)⁻¹ * r ^ n * ‖f‖ := by
        have := pow_le_pow_of_le_one hr.le hr'.le exponent
        gcongr

/-- The equations for the long run of a chain with the transition matrix `P`: the columns of `H` are
the probabilities to end in the classes, and the rows of `Q` their stationary distributions. -/
structure IsLongRun (P : Matrix S S ℝ) (H : Matrix S C ℝ) (Q : Matrix C S ℝ) : Prop where
  /-- The probability to end in a class is the average of the probabilities after one step. -/
  mul_left : P * H = H
  /-- The rows of `Q` are stationary. -/
  mul_right : Q * P = Q
  /-- From the stationary distribution of a class the chain ends in this class. -/
  orthogonal : Q * H = 1
  /-- The rows of `Q` have sum `1`. -/
  sum_eq_one (c : C) : ∑ j, Q c j = 1

/-- After `m` steps every state of some class has positive probability, from any state. -/
def Reaches (P : Matrix S S ℝ) (Q : Matrix C S ℝ) (m : ℕ) : Prop :=
  ∀ i, ∃ c, ∀ j, Q c j ≠ 0 → 0 < (P ^ m) i j

namespace IsLongRun

/-- The columns of `H` are fixed by every power of `P`. -/
theorem pow_mul_left (h : IsLongRun P H Q) (n : ℕ) : P ^ n * H = H := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.mul_assoc, h.mul_left, ih]

/-- The powers of `P` on the functions with average `0` for each row of `Q`. -/
theorem exists_norm_pow_mulVec_le (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches P Q m) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ B, ∀ n, ∀ f, Q *ᵥ f = 0 → ‖(P ^ n) *ᵥ f‖ ≤ B * r ^ n * ‖f‖ := by
  choose c hc using hm
  refine Markov.exists_norm_pow_mulVec_le hP (V := {f | Q *ᵥ f = 0}) (w := fun i ↦ Q (c i))
    (fun f hf ↦ ?_) (fun i ↦ h.sum_eq_one _) (fun f hf i ↦ congrFun hf (c i)) hc
  rw [Set.mem_ofPred_eq, mulVec_mulVec, h.mul_right]
  exact hf

variable [Fintype C]

/-- The difference of `P ^ n` and the limit is `P ^ n` on functions with average `0`. -/
theorem pow_sub_eq (h : IsLongRun P H Q) (n : ℕ) : P ^ n - H * Q = P ^ n * (1 - H * Q) := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.pow_mul_left]

/-- The columns of `1 - H * Q` have the average `0` for each row of `Q`. -/
theorem mul_one_sub (h : IsLongRun P H Q) : Q * (1 - H * Q) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.orthogonal, Matrix.one_mul, sub_self]

/-- **Convergence with a geometric rate.** When `m` steps lead from every state to every state of
some class with positive probability, `P ^ n` is close to `H * Q` up to a geometric sequence. -/
theorem exists_abs_pow_sub_le (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches P Q m) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ B, ∀ n i j, |(P ^ n) i j - (H * Q) i j| ≤ B * r ^ n := by
  obtain ⟨r, hr, hr', B, hB⟩ := h.exists_norm_pow_mulVec_le hP hm
  have hB0 (n : ℕ) (f) (hf : Q *ᵥ f = 0) : ‖(P ^ n) *ᵥ f‖ ≤ |B| * r ^ n * ‖f‖ :=
    (hB n f hf).trans (by gcongr; exact le_abs_self B)
  obtain ⟨D, hD⟩ : ∃ D, 1 - H * Q = D := ⟨_, rfl⟩
  refine ⟨r, hr, hr', |B| * ∑ j, ‖D.col j‖, fun n i j ↦ ?_⟩
  have column : Q *ᵥ D.col j = 0 := by
    funext c
    exact congrFun (congrFun (hD ▸ h.mul_one_sub) c) j
  have entry : (P ^ n) i j - (H * Q) i j = ((P ^ n) *ᵥ D.col j) i :=
    congrFun (congrFun (hD ▸ h.pow_sub_eq n) i) j
  have single : ‖D.col j‖ ≤ ∑ j, ‖D.col j‖ :=
    single_le_sum (f := fun j ↦ ‖D.col j‖) (fun _ _ ↦ norm_nonneg _) (mem_univ j)
  rw [entry]
  refine (norm_le_pi_norm ((P ^ n) *ᵥ D.col j) i).trans <| (hB0 n _ column).trans ?_
  rw [mul_right_comm |B|]
  gcongr

/-- `P ^ n` tends to `H * Q`. -/
theorem tendsto_pow (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches P Q m) : Tendsto (fun n ↦ P ^ n) atTop (𝓝 (H * Q)) := by
  obtain ⟨r, hr, hr', B, hB⟩ := h.exists_abs_pow_sub_le hP hm
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ hB n i j) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul B

end IsLongRun

/-! ## Periodic classes -/

/-- The lazy chain: it stays where it is with probability `1 / 2`, and makes a step of `P`
otherwise. It has the stationary distributions of `P`, and no periodic class. -/
noncomputable def lazy (P : Matrix S S ℝ) : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)

/-- The lazy chain of a transition matrix has a transition matrix. -/
theorem lazy_mem_rowStochastic (hP : P ∈ rowStochastic ℝ S) : lazy P ∈ rowStochastic ℝ S := by
  have := convex_rowStochastic (R := ℝ) (n := S) (one_mem _) hP (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rwa [← smul_add] at this

/-- A lazy step does at least half of a step. -/
theorem pow_le_lazy_pow (hP : P ∈ rowStochastic ℝ S) (m : ℕ) (i j : S) :
    (1 / 2) ^ m * (P ^ m) i j ≤ (lazy P ^ m) i j := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, pow_succ', Matrix.mul_apply, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    have half : 1 / 2 * P i k ≤ lazy P i k := by
      have : 0 ≤ (1 : Matrix S S ℝ) i k := by rw [Matrix.one_apply]; split_ifs <;> norm_num
      simp only [lazy, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      linarith
    calc 1 / 2 * (1 / 2) ^ m * (P i k * (P ^ m) k j)
        = (1 / 2 * P i k) * ((1 / 2) ^ m * (P ^ m) k j) := by ring
      _ ≤ lazy P i k * (lazy P ^ m) k j :=
        mul_le_mul half (ih k) (mul_nonneg (by positivity) ((pow_mem hP m).1 k j))
          ((lazy_mem_rowStochastic hP).1 i k)

omit [DecidableEq C] in
/-- What the chain reaches in `m` steps, the lazy chain reaches as well. -/
theorem Reaches.lazy (hP : P ∈ rowStochastic ℝ S) {m : ℕ} (hm : Reaches P Q m) :
    Reaches (lazy P) Q m := fun i ↦
  (hm i).imp fun _ hc j hj ↦
    (mul_pos (by positivity) (hc j hj)).trans_le (pow_le_lazy_pow hP m i j)

/-- The equations for the long run of `P` hold for the lazy chain, with the same `H` and `Q`. -/
theorem isLongRun_lazy (h : IsLongRun P H Q) : IsLongRun (lazy P) H Q where
  mul_left := by
    rw [lazy, Matrix.smul_mul, Matrix.add_mul, h.mul_left, Matrix.one_mul, ← two_smul ℝ, smul_smul]
    norm_num
  mul_right := by
    rw [lazy, Matrix.mul_smul, Matrix.mul_add, h.mul_right, Matrix.mul_one, ← two_smul ℝ, smul_smul]
    norm_num
  orthogonal := h.orthogonal
  sum_eq_one := h.sum_eq_one

/-- The powers of the lazy chain fix every row vector that `P` fixes. -/
theorem vecMul_lazy_pow {q : S → ℝ} (hq : q ᵥ* P = q) (n : ℕ) : q ᵥ* lazy P ^ n = q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, lazy, vecMul_smul, vecMul_add, hq, vecMul_one,
      ← two_smul ℝ, smul_smul]
    norm_num

/-- The powers of the lazy chain fix every function that `P` fixes. -/
theorem lazy_pow_mulVec {f : S → ℝ} (hf : P *ᵥ f = f) (n : ℕ) : lazy P ^ n *ᵥ f = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, lazy, smul_mulVec, add_mulVec, hf, one_mulVec,
      ← two_smul ℝ, smul_smul]
    norm_num

namespace IsLongRun

variable [Fintype C]

/-- **The stationary vectors.** The row vectors with `q ᵥ* P = q` are the linear combinations of the
rows of `Q`, and the coefficients are those of `q ᵥ* H`. -/
theorem vecMul_eq_self_iff (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches (lazy P) Q m) (q : S → ℝ) : q ᵥ* P = q ↔ q = (q ᵥ* H) ᵥ* Q := by
  constructor
  · intro hq
    have limit := (isLongRun_lazy h).tendsto_pow (lazy_mem_rowStochastic hP) hm
    have := ((continuous_const.matrix_vecMul continuous_id (A := fun _ ↦ q)).tendsto _).comp limit
    rw [vecMul_vecMul]
    exact tendsto_nhds_unique tendsto_const_nhds (this.congr fun n ↦ vecMul_lazy_pow hq n)
  · intro hq
    rw [hq, vecMul_vecMul, h.mul_right]

/-- **The harmonic functions.** The functions with `P *ᵥ f = f` are the linear combinations of the
columns of `H`, and the coefficients are the averages `Q *ᵥ f`. -/
theorem mulVec_eq_self_iff (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches (lazy P) Q m) (f : S → ℝ) : P *ᵥ f = f ↔ f = H *ᵥ (Q *ᵥ f) := by
  constructor
  · intro hf
    have limit := (isLongRun_lazy h).tendsto_pow (lazy_mem_rowStochastic hP) hm
    have := ((continuous_id.matrix_mulVec continuous_const (B := fun _ ↦ f)).tendsto _).comp limit
    rw [mulVec_mulVec]
    exact tendsto_nhds_unique tendsto_const_nhds (this.congr fun n ↦ lazy_pow_mulVec hf n)
  · intro hf
    rw [hf, mulVec_mulVec, h.mul_left]

/-- `1 - H * Q` is a multiple of `1 - P`. The factor is the inverse of `1 - P + H * Q`. -/
theorem exists_one_sub_mul_eq (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches (lazy P) Q m) : ∃ Z : Matrix S S ℝ, (1 - P) * Z = 1 - H * Q := by
  have left : Q * (1 - P + H * Q) = Q := by
    rw [Matrix.mul_add, Matrix.mul_sub, h.mul_right, Matrix.mul_one, sub_self, zero_add,
      ← Matrix.mul_assoc, h.orthogonal, Matrix.one_mul]
  have unit : IsUnit (1 - P + H * Q) := by
    refine Matrix.mulVec_injective_iff_isUnit.mp ?_
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (1 - P + H * Q))).mpr fun f hf ↦ ?_
    rw [Matrix.mulVecLin_apply] at hf
    have zero : Q *ᵥ f = 0 := by rw [← left, ← mulVec_mulVec, hf, mulVec_zero]
    have fixed : P *ᵥ f = f := by
      rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, zero, mulVec_zero, add_zero,
        sub_eq_zero] at hf
      exact hf.symm
    rw [(h.mulVec_eq_self_iff hP hm f).mp fixed, zero, mulVec_zero]
  have det := (Matrix.isUnit_iff_isUnit_det _).mp unit
  refine ⟨(1 - P + H * Q)⁻¹, ?_⟩
  have right : Q * (1 - P + H * Q)⁻¹ = Q := by
    calc Q * (1 - P + H * Q)⁻¹ = Q * (1 - P + H * Q) * (1 - P + H * Q)⁻¹ := by rw [left]
      _ = Q := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ det, Matrix.mul_one]
  calc (1 - P) * (1 - P + H * Q)⁻¹
      = (1 - P + H * Q) * (1 - P + H * Q)⁻¹ - H * (Q * (1 - P + H * Q)⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
    _ = 1 - H * Q := by rw [Matrix.mul_nonsing_inv _ det, right]

/-- **The average over time.** The averages of the first powers of `P` tend to `H * Q`: from `i`,
the expected share of the time that the chain is in `j` tends to `(H * Q) i j`. -/
theorem tendsto_average (h : IsLongRun P H Q) (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (hm : Reaches (lazy P) Q m) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, P ^ k) atTop (𝓝 (H * Q)) := by
  obtain ⟨Z, hZ⟩ := h.exists_one_sub_mul_eq hP hm
  have sums (n : ℕ) : ∑ k ∈ range n, P ^ k - (n : ℝ) • (H * Q) = (1 - P ^ n) * Z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : P ^ n - H * Q = (P ^ n - P ^ (n + 1)) * Z := by
        rw [h.pow_sub_eq, ← hZ, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, pow_succ]
      rw [sum_range_succ, Nat.cast_succ, add_smul, one_smul, add_sub_add_comm, ih, step,
        ← Matrix.add_mul]
      congr 1
      abel
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (g := fun n : ℕ ↦ (n : ℝ)⁻¹ * (‖Z.col j‖ + ‖Z.col j‖)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have difference : ((n : ℝ)⁻¹ • ∑ k ∈ range n, P ^ k) i j - (H * Q) i j =
        (n : ℝ)⁻¹ * (Z i j - (P ^ n *ᵥ Z.col j) i) := by
      have : ((n : ℝ)⁻¹ • ∑ k ∈ range n, P ^ k) - H * Q = (n : ℝ)⁻¹ • ((1 - P ^ n) * Z) := by
        rw [← sums, smul_sub, inv_smul_smul₀ hn']
      rw [Matrix.sub_mul, Matrix.one_mul] at this
      exact congrFun (congrFun this i) j
    rw [difference, norm_mul, norm_inv, Real.norm_natCast]
    gcongr
    exact (norm_sub_le _ _).trans <| add_le_add (norm_le_pi_norm (Z.col j) i) <|
      (norm_le_pi_norm _ i).trans (norm_mulVec_le (pow_mem hP n) _)
  · simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (‖Z.col j‖ + ‖Z.col j‖)

end IsLongRun

/-- **A periodic chain.** The sets `U 0, U 1, …` contain the states where the chain can be after
`0, 1, …` steps from `i`. When every state is outside infinitely many of them, the powers of `P`
have no limit. -/
theorem not_tendsto_pow (hP : P ∈ rowStochastic ℝ S) {i : S} {U : ℕ → Set S} (start : i ∈ U 0)
    (step : ∀ k, ∀ a ∈ U k, ∀ b, P a b ≠ 0 → b ∈ U (k + 1)) (away : ∀ j, ∃ᶠ k in atTop, j ∉ U k) :
    ¬ ∃ L, Tendsto (fun n ↦ P ^ n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have support (k : ℕ) : ∀ b, (P ^ k) i b ≠ 0 → b ∈ U k := by
    induction k with
    | zero =>
      intro b hb
      rw [pow_zero, Matrix.one_apply] at hb
      rwa [← (ite_ne_right_iff.mp hb).1]
    | succ k ih =>
      intro b hb
      rw [pow_succ, Matrix.mul_apply] at hb
      obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hb
      exact step k a (ih a (left_ne_zero_of_mul ha)) b (right_ne_zero_of_mul ha)
  have entry (j : S) : Tendsto (fun n ↦ (P ^ n) i j) atTop (𝓝 (L i j)) :=
    ((continuous_id.matrix_elem i j).tendsto L).comp hL
  have zero (j : S) : L i j = 0 := by
    by_contra hne
    obtain ⟨k, hk, hk'⟩ := ((away j).and_eventually ((entry j).eventually_ne hne)).exists
    exact hk (support k j hk')
  have total : Tendsto (fun n ↦ ∑ j, (P ^ n) i j) atTop (𝓝 (∑ j, L i j)) :=
    tendsto_finsetSum _ fun j _ ↦ entry j
  simp only [sum_row_of_mem_rowStochastic (pow_mem hP _), zero, sum_const_zero] at total
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds total)

end CAS.Probability.Markov
