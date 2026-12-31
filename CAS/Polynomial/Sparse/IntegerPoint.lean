/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Many identities between sparse polynomials, from one integer point

A certificate about an ideal consists of identities `∑ qₗ hₗ = 0` between the same few polynomials
`hₗ` with integer coefficients, with small cofactors `qₗ`. We check all of them at one point whose
coordinates are powers of two, with the integer arithmetic that the kernel has built in: each `hₗ`
is evaluated once, and an identity costs one multiplication for each cofactor.

The point is `xᵢ = 2 ^ kᵢ`, and it decides an identity when the exponents dominate each other: if
`dᵢ` bounds the exponents of `xᵢ` in the products and `2 ^ K` the sum of the absolute values of
their coefficients, then `kⱼ ≥ K + ∑ i > j, kᵢ dᵢ`. The number `∑ i, kᵢ eᵢ` of a monomial with
exponents `e` within these bounds then differs from the number of any other such monomial by at
least `K`, so that a combination of the powers of two is zero only when every coefficient is, and
the order of these numbers is the lexicographic order of the monomials.

`CAS.Polynomial.PointIdentity` also evaluates at powers of two. It takes one identity between
expressions that are not expanded, and evaluates again to bound the coefficients.

## Main definitions

* `Terms`: a polynomial as a list of integer coefficients with exponents.
* `Point`: the exponents `kᵢ` with the bounds that they dominate.
* `Point.fits`, `Point.vanishes`: the checks of the point and of one identity.

## Main results

* `Point.sum_eq_zero_of_vanishes`: an identity that passes holds in `ℤ[x₀, …, xₙ₋₁]`.
* `Point.lex_lt_of_dot_lt`: the numbers of the monomials are in lexicographic order.
-/

@[expose] public section

namespace CAS.Polynomial.IntegerPoint

/-! ## The checks -/

/-- A polynomial as a list of coefficients, each with the list of the exponents of the variables. -/
abbrev Terms := List (ℤ × List ℕ)

/-- `∑ i, kᵢ eᵢ`, the exponent of two in the value of the monomial with exponents `e`. -/
def dot : List ℕ → List ℕ → ℕ
  | k :: ks, e :: es => k * e + dot ks es
  | _, _ => 0

/-- The value of a polynomial at `xᵢ = 2 ^ kᵢ`. -/
def value (ks : List ℕ) : Terms → ℤ
  | [] => 0
  | t :: p => t.1 * 2 ^ dot ks t.2 + value ks p

/-- The sum of the absolute values of the coefficients. -/
def norm : Terms → ℕ
  | [] => 0
  | t :: p => t.1.natAbs + norm p

/-- Whether two lists have the same length and `eᵢ ≤ dᵢ` for all `i`. -/
def within : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: es, d :: ds => Nat.ble e d && within es ds
  | _, _ => false

/-- Whether two lists have the same length and `kⱼ ≥ K + ∑ i > j, kᵢ dᵢ` for all `j`. -/
def dominates (K : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | k :: ks, _ :: ds => Nat.ble (K + dot ks ds) k && dominates K ks ds
  | _, _ => false

/-- The exponents `kᵢ` of a point with the bounds of the products `q * h` that they dominate. -/
structure Point where
  /-- A bound `K`: the coefficients of an identity are smaller than `2 ^ K`. -/
  bits : ℕ
  /-- The exponents `kᵢ`. -/
  weights : List ℕ
  /-- Bounds on the exponents of the cofactors `q`. -/
  left : List ℕ
  /-- Bounds on the exponents of the polynomials `h`. -/
  right : List ℕ
  /-- A bound on the norms of the polynomials `h`. -/
  size : ℕ

/-- A summand `q * hₗ` of an identity: the cofactor `q` and the index `l`. -/
abbrev Row := Terms × ℕ

/-- Whether the point dominates its bounds and they hold for the polynomials `H`. -/
def Point.fits (P : Point) (H : List Terms) : Bool :=
  Nat.blt 0 P.bits && dominates P.bits P.weights (List.zipWith (· + ·) P.left P.right) &&
    H.all fun h ↦ h.all (fun t ↦ within t.2 P.right) && Nat.ble (norm h) P.size

/-- The value of `∑ q * hₗ` from the values of the `hₗ`. -/
def rowsValue (ks : List ℕ) (vals : List ℤ) : List Row → ℤ
  | [] => 0
  | r :: rows => value ks r.1 * vals.getD r.2 0 + rowsValue ks vals rows

/-- The sum of the norms of the cofactors. -/
def rowsNorm : List Row → ℕ
  | [] => 0
  | r :: rows => norm r.1 + rowsNorm rows

/-- Whether the cofactors are within the bounds of the point and `∑ q * hₗ` is `0` there. -/
def Point.vanishes (P : Point) (H : List Terms) (rows : List Row) : Bool :=
  (rows.all fun r ↦ r.1.all fun t ↦ within t.2 P.left) &&
    Nat.blt (rowsNorm rows * P.size) (2 ^ P.bits) &&
    rowsValue P.weights (H.map (value P.weights)) rows == 0

/-! ## The meaning of the lists -/

/-- The exponents of a list as a finitely supported function on the variables. -/
noncomputable def exponents (n : ℕ) (es : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ es.getD i 0

/-- The exponent of the `i`-th variable is the `i`-th entry of the list. -/
@[simp] theorem exponents_apply (n : ℕ) (es : List ℕ) (i : Fin n) :
    exponents n es i = es.getD i 0 := rfl

/-- Exponents `0`, for any number of them, are the monomial `1`. -/
theorem exponents_replicate_zero (n k : ℕ) : exponents n (List.replicate k 0) = 0 := by
  ext i
  rw [exponents_apply, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The polynomial of a list of terms. -/
noncomputable def toMvPolynomial (n : ℕ) (p : Terms) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t ↦ MvPolynomial.monomial (exponents n t.2) t.1).sum

/-- The empty list is the zero polynomial. -/
@[simp] theorem toMvPolynomial_nil (n : ℕ) : toMvPolynomial n [] = 0 := rfl

/-- The first term is added to the polynomial of the others. -/
@[simp] theorem toMvPolynomial_cons (n : ℕ) (t : ℤ × List ℕ) (p : Terms) :
    toMvPolynomial n (t :: p) =
      MvPolynomial.monomial (exponents n t.2) t.1 + toMvPolynomial n p := by
  simp [toMvPolynomial]

private theorem toMvPolynomial_append (n : ℕ) (p q : Terms) :
    toMvPolynomial n (p ++ q) = toMvPolynomial n p + toMvPolynomial n q := by
  simp [toMvPolynomial]

/-- Lists that pass `within` have the same length. -/
theorem length_eq_of_within : ∀ {es ds : List ℕ}, within es ds = true → es.length = ds.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [within, Bool.and_eq_true] at h
    simp [length_eq_of_within h.2]

/-- `within` gives `eᵢ ≤ dᵢ`, with the entry `0` behind the ends. -/
theorem getD_le_of_within : ∀ {es ds : List ℕ}, within es ds = true →
    ∀ i, es.getD i 0 ≤ ds.getD i 0
  | [], [], _, _ => le_rfl
  | _ :: _, _ :: _, h, 0 => by
    simp only [within, Bool.and_eq_true] at h
    simpa using Nat.le_of_ble_eq_true h.1
  | _ :: _, _ :: _, h, i + 1 => by
    simp only [within, Bool.and_eq_true] at h
    simpa using getD_le_of_within h.2 i

/-- The bounds of a sum are the sums of the bounds. -/
theorem within_zipWith_add : ∀ {a b c d : List ℕ}, within a c = true → within b d = true →
    c.length = d.length → within (List.zipWith (· + ·) a b) (List.zipWith (· + ·) c d) = true
  | [], [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, h, h', hl => by
    simp only [within, Bool.and_eq_true, List.zipWith_cons_cons] at h h' ⊢
    exact ⟨Nat.ble_eq_true_of_le (Nat.add_le_add (Nat.le_of_ble_eq_true h.1)
      (Nat.le_of_ble_eq_true h'.1)), within_zipWith_add h.2 h'.2 (by simpa using hl)⟩
  | [], [], [], _ :: _, _, h, _ => by simp [within] at h
  | [], [], _ :: _, _, h, _, _ => by simp [within] at h
  | [], _ :: _, [], [], _, h, _ => by simp [within] at h
  | [], _ :: _, [], _ :: _, _, _, h => by simp at h
  | [], _ :: _, _ :: _, _, h, _, _ => by simp [within] at h
  | _ :: _, _, [], _, h, _, _ => by simp [within] at h
  | _ :: _, [], _ :: _, [], _, _, h => by simp at h
  | _ :: _, [], _ :: _, _ :: _, _, h, _ => by simp [within] at h
  | _ :: _, _ :: _, _ :: _, [], _, h, _ => by simp [within] at h

/-- `dot` is additive in the exponents. -/
theorem dot_zipWith_add : ∀ (ks : List ℕ) {a b : List ℕ}, a.length = b.length →
    dot ks (List.zipWith (· + ·) a b) = dot ks a + dot ks b
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => by simp [dot]
  | k :: ks, x :: a, y :: b, h => by
    simp only [List.zipWith_cons_cons, dot]
    rw [dot_zipWith_add ks (by simpa using h)]
    ring

private theorem dot_mono : ∀ (ks : List ℕ) {es ds : List ℕ}, within es ds = true →
    dot ks es ≤ dot ks ds
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => le_rfl
  | k :: ks, _ :: _, _ :: _, h => by
    simp only [within, Bool.and_eq_true] at h
    exact Nat.add_le_add (Nat.mul_le_mul_left k (Nat.le_of_ble_eq_true h.1)) (dot_mono ks h.2)

/-- `a` is before `b` in the lexicographic order. -/
def LexLt (a b : List ℕ) : Prop :=
  ∃ j, (∀ i < j, a.getD i 0 = b.getD i 0) ∧ a.getD j 0 < b.getD j 0

private theorem LexLt.cons {a b : List ℕ} (x : ℕ) (h : LexLt a b) : LexLt (x :: a) (x :: b) := by
  obtain ⟨j, hj, hlt⟩ := h
  refine ⟨j + 1, fun i hi ↦ ?_, by simpa using hlt⟩
  cases i with
  | zero => rfl
  | succ i => simpa using hj i (by omega)

/-- Different monomials within the bounds have numbers that differ by at least `K`, in the
lexicographic order. -/
private theorem separated {K : ℕ} : ∀ {ks ds a b : List ℕ}, dominates K ks ds = true →
    within a ds = true → within b ds = true → a ≠ b →
    (dot ks a + K ≤ dot ks b ∧ LexLt a b) ∨ (dot ks b + K ≤ dot ks a ∧ LexLt b a)
  | [], [], [], [], _, _, _, h => absurd rfl h
  | k :: ks, d :: ds, x :: a, y :: b, h, ha, hb, hne => by
    simp only [dominates, within, Bool.and_eq_true] at h ha hb
    have hk := Nat.le_of_ble_eq_true h.1
    have before {x y : ℕ} {a b : List ℕ} (hxy : x < y) (ha : within a ds = true) :
        dot (k :: ks) (x :: a) + K ≤ dot (k :: ks) (y :: b) ∧ LexLt (x :: a) (y :: b) := by
      refine ⟨?_, 0, by simp, by simpa using hxy⟩
      simp only [dot]
      have := dot_mono ks ha
      have : k * (x + 1) ≤ k * y := Nat.mul_le_mul_left k hxy
      rw [mul_add, mul_one] at this
      omega
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact .inl (before hxy ha.2)
    · have : a ≠ b := fun h ↦ hne (by rw [h])
      simp only [dot]
      rcases separated h.2 ha.2 hb.2 this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨by omega, h₂.cons x⟩
      · exact .inr ⟨by omega, h₂.cons x⟩
    · exact .inr (before hxy hb.2)

/-! ## A combination of powers of two is zero only when its coefficients are -/

private def coefficient (r : Terms) (a : List ℕ) : ℤ :=
  (r.map fun t ↦ if t.2 = a then t.1 else 0).sum

private theorem abs_coefficient_le (r : Terms) (a : List ℕ) : |coefficient r a| ≤ norm r := by
  induction r with
  | nil => simp [coefficient, norm]
  | cons t r ih =>
    have : coefficient (t :: r) a = (if t.2 = a then t.1 else 0) + coefficient r a := by
      simp [coefficient]
    rw [this, norm, Nat.cast_add, Int.natCast_natAbs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp

private theorem sum_eq_sum_coefficient {M : Type*} [AddCommGroup M] (r : Terms)
    (F : List ℕ → ℤ →+ M) (S : Finset (List ℕ)) (hS : ∀ t ∈ r, t.2 ∈ S) :
    (r.map fun t ↦ F t.2 t.1).sum = ∑ a ∈ S, F a (coefficient r a) := by
  induction r with
  | nil => simp [coefficient]
  | cons t r ih =>
    have (a : List ℕ) :
        coefficient (t :: r) a = (if t.2 = a then t.1 else 0) + coefficient r a := by
      simp [coefficient]
    simp only [this, map_add, Finset.sum_add_distrib]
    rw [List.map_cons, List.sum_cons, ih fun t ht ↦ hS t (List.mem_cons_of_mem _ ht)]
    congr 1
    rw [Finset.sum_eq_single_of_mem t.2 (hS t List.mem_cons_self) fun b _ hb ↦ by simp [hb.symm]]
    simp

private theorem value_eq_sum (ks : List ℕ) (r : Terms) :
    value ks r = (r.map fun t ↦ AddMonoidHom.mulRight (2 ^ dot ks t.2 : ℤ) t.1).sum := by
  induction r with
  | nil => rfl
  | cons t r ih => simp [value, ih]

private theorem toMvPolynomial_eq_zero {K : ℕ} {ks ds : List ℕ} (hK : 0 < K)
    (hd : dominates K ks ds = true) {r : Terms} (hr : ∀ t ∈ r, within t.2 ds = true)
    (hn : norm r < 2 ^ K) (hv : value ks r = 0) (n : ℕ) : toMvPolynomial n r = 0 := by
  classical
  set S := (r.map Prod.snd).toFinset
  have mem (t) (ht : t ∈ r) : t.2 ∈ S := by simpa [S] using ⟨t.1, ht⟩
  have bound (a) (ha : a ∈ S) : within a ds = true := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hr t ht
  have key : ∀ a ∈ S, coefficient r a = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨b, hb, hb0⟩ := hne
    obtain ⟨a, ha, hmin⟩ := (S.filter (coefficient r · ≠ 0)).exists_min_image (dot ks)
      ⟨b, Finset.mem_filter.mpr ⟨hb, hb0⟩⟩
    obtain ⟨haS, ha0⟩ := Finset.mem_filter.mp ha
    rw [value_eq_sum, sum_eq_sum_coefficient r (fun a ↦ AddMonoidHom.mulRight (2 ^ dot ks a : ℤ))
      S mem, ← Finset.add_sum_erase _ _ haS] at hv
    simp only [AddMonoidHom.coe_mulRight] at hv
    have hdvd : (2 : ℤ) ^ (dot ks a + K) ∣
        ∑ b ∈ S.erase a, coefficient r b * 2 ^ dot ks b := by
      refine Finset.dvd_sum fun b hb ↦ ?_
      obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
      by_cases h0 : coefficient r b = 0
      · simp [h0]
      · have := hmin b (Finset.mem_filter.mpr ⟨hbS, h0⟩)
        rcases separated hd (bound a haS) (bound b hbS) hba.symm with h | h
        · exact (pow_dvd_pow 2 h.1).mul_left _
        · have := h.1
          omega
    rw [pow_add] at hdvd
    have hdvd' : (2 : ℤ) ^ dot ks a * 2 ^ K ∣ 2 ^ dot ks a * coefficient r a := by
      rw [mul_comm _ (coefficient r a), eq_neg_of_add_eq_zero_left hv]
      exact hdvd.neg_right
    have := Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_mul_dvd_mul_left (by positivity) hdvd')
      ((abs_coefficient_le r a).trans_lt (by exact_mod_cast hn))
    exact ha0 this
  have := sum_eq_sum_coefficient r
    (fun a ↦ (MvPolynomial.monomial (R := ℤ) (exponents n a)).toAddMonoidHom) S mem
  simp only [LinearMap.toAddMonoidHom_coe] at this
  rw [toMvPolynomial, this]
  exact Finset.sum_eq_zero fun a ha ↦ by rw [key a ha, map_zero]

/-! ## Products -/

/-- The product of two polynomials, not simplified. -/
def mulTerms (q h : Terms) : Terms :=
  q.flatMap fun t ↦ h.map fun s ↦ (t.1 * s.1, List.zipWith (· + ·) t.2 s.2)

private theorem exponents_zipWith_add (n : ℕ) {a b : List ℕ} (h : a.length = b.length) :
    exponents n (List.zipWith (· + ·) a b) = exponents n a + exponents n b := by
  ext i
  rw [add_apply]
  simp only [exponents_apply, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hi : (i : ℕ) < a.length
  · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [List.getElem?_eq_none (not_lt.mp hi), List.getElem?_eq_none (h ▸ not_lt.mp hi)]

private theorem norm_append (p q : Terms) : norm (p ++ q) = norm p + norm q := by
  induction p with
  | nil => simp [norm]
  | cons t p ih => simp [norm, ih, add_assoc]

private theorem value_append (ks : List ℕ) (p q : Terms) :
    value ks (p ++ q) = value ks p + value ks q := by
  induction p with
  | nil => simp [value]
  | cons t p ih => simp [value, ih, add_assoc]

/-- The norm, the value and the polynomial of a product of polynomials in the same number of
variables. -/
theorem mulTerms_spec (ks : List ℕ) (n l : ℕ) (q h : Terms)
    (hq : ∀ t ∈ q, t.2.length = l) (hh : ∀ t ∈ h, t.2.length = l) :
    norm (mulTerms q h) = norm q * norm h ∧
      value ks (mulTerms q h) = value ks q * value ks h ∧
      toMvPolynomial n (mulTerms q h) = toMvPolynomial n q * toMvPolynomial n h := by
  induction q with
  | nil => simp [mulTerms, norm, value]
  | cons t q ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun s hs ↦ hq s (List.mem_cons_of_mem _ hs)
    have hl := hq t List.mem_cons_self
    have hcons : mulTerms (t :: q) h =
        (h.map fun s ↦ (t.1 * s.1, List.zipWith (· + ·) t.2 s.2)) ++ mulTerms q h := rfl
    obtain ⟨g₁, g₂, g₃⟩ :
        norm (h.map fun s ↦ (t.1 * s.1, List.zipWith (· + ·) t.2 s.2)) = t.1.natAbs * norm h ∧
        value ks (h.map fun s ↦ (t.1 * s.1, List.zipWith (· + ·) t.2 s.2)) =
          t.1 * 2 ^ dot ks t.2 * value ks h ∧
        toMvPolynomial n (h.map fun s ↦ (t.1 * s.1, List.zipWith (· + ·) t.2 s.2)) =
          MvPolynomial.monomial (exponents n t.2) t.1 * toMvPolynomial n h := by
      clear h₁ h₂ h₃ hcons ih
      induction h with
      | nil => simp [norm, value]
      | cons s h ih =>
        obtain ⟨h₁, h₂, h₃⟩ := ih fun s hs ↦ hh s (List.mem_cons_of_mem _ hs)
        have hs : t.2.length = s.2.length := hl.trans (hh s List.mem_cons_self).symm
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, norm, h₁, norm, Int.natAbs_mul, mul_add]
        · rw [List.map_cons, value, h₂, value, dot_zipWith_add ks hs, pow_add]
          ring
        · rw [List.map_cons, toMvPolynomial_cons, h₃, toMvPolynomial_cons, mul_add,
            MvPolynomial.monomial_mul_monomial, exponents_zipWith_add n hs]
    rw [hcons, norm_append, value_append, toMvPolynomial_append, g₁, g₂, g₃, h₁, h₂, h₃, norm,
      value, toMvPolynomial_cons]
    exact ⟨by ring, by ring, by ring⟩

namespace Point

variable {P : Point} {H : List Terms}

/-- A point that fits has a positive number of bits for the coefficients. -/
theorem bits_pos_of_fits (h : P.fits H = true) : 0 < P.bits := by
  simp only [fits, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1

/-- The exponents of a point that fits dominate each other for the products with a cofactor. -/
theorem dominates_of_fits (h : P.fits H = true) :
    dominates P.bits P.weights (List.zipWith (· + ·) P.left P.right) = true := by
  simp only [fits, Bool.and_eq_true] at h
  exact h.1.2

/-- The exponents of the polynomials are within the bounds of a point that fits. -/
theorem within_of_fits (h : P.fits H = true) {l : ℕ} {t : ℤ × List ℕ} (ht : t ∈ H.getD l []) :
    within t.2 P.right = true := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hl : l < H.length
  · rw [List.getD_eq_getElem _ _ hl] at ht
    exact (h.2 _ (List.getElem_mem hl)).1 t ht
  · rw [List.getD_eq_default _ _ (not_lt.mp hl)] at ht
    exact absurd ht List.not_mem_nil

private theorem norm_le_of_fits (h : P.fits H = true) (l : ℕ) : norm (H.getD l []) ≤ P.size := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hl : l < H.length
  · rw [List.getD_eq_getElem _ _ hl]
    exact Nat.le_of_ble_eq_true (h.2 _ (List.getElem_mem hl)).2
  · rw [List.getD_eq_default _ _ (not_lt.mp hl)]
    exact Nat.zero_le _

/-- Within the bounds of the point, the order of the numbers `∑ i, kᵢ eᵢ` is the lexicographic order
of the monomials. -/
theorem lex_lt_of_dot_lt (h : P.fits H = true) {n : ℕ} (hn : P.left.length = n)
    (hr : P.right.length = n) {a b : List ℕ}
    (ha : within a (List.zipWith (· + ·) P.left P.right) = true)
    (hb : within b (List.zipWith (· + ·) P.left P.right) = true)
    (hlt : dot P.weights a < dot P.weights b) :
    MonomialOrder.lex.toSyn (exponents n a) < MonomialOrder.lex.toSyn (exponents n b) := by
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hlt
  rcases separated (dominates_of_fits h) ha hb hne with ⟨-, j, hj, hlt'⟩ | h'
  · have hjn : j < n := by
      by_contra hge
      have hl := length_eq_of_within hb
      rw [List.length_zipWith, hn, hr, min_self] at hl
      rw [List.getD_eq_default b _ (by omega)] at hlt'
      exact absurd hlt' (Nat.not_lt_zero _)
    rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
    exact ⟨⟨j, hjn⟩, fun i hi ↦ hj i hi, hlt'⟩
  · have := h'.1
    omega

/-- An identity that passes the check holds between the polynomials, in any number of variables. -/
theorem sum_eq_zero_of_vanishes (h : P.fits H = true) (hl : P.left.length = P.right.length)
    {rows : List Row} (hrows : P.vanishes H rows = true) (n : ℕ) :
    (rows.map fun r ↦ toMvPolynomial n r.1 * toMvPolynomial n (H.getD r.2 [])).sum = 0 := by
  simp only [vanishes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrows
  obtain ⟨⟨hq, hnorm⟩, hvalue⟩ := hrows
  replace hnorm := Nat.le_of_ble_eq_true hnorm
  have length (r : Row) (hr : r ∈ rows) (t) (ht : t ∈ r.1) : t.2.length = P.right.length :=
    (length_eq_of_within (hq r hr t ht)).trans hl
  have length' (l : ℕ) (t) (ht : t ∈ H.getD l []) : t.2.length = P.right.length :=
    length_eq_of_within (within_of_fits h ht)
  set all : Terms := rows.flatMap fun r ↦ mulTerms r.1 (H.getD r.2 []) with hall
  have hgetD (l : ℕ) : (H.map (value P.weights)).getD l 0 = value P.weights (H.getD l []) := by
    by_cases hl : l < H.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem _ _ hl]
      simp
    · rw [List.getD_eq_default _ _ (by simpa using hl),
        List.getD_eq_default _ _ (by simpa using hl)]
      rfl
  obtain ⟨s₁, s₂, s₃⟩ : norm all ≤ rowsNorm rows * P.size ∧
      value P.weights all = rowsValue P.weights (H.map (value P.weights)) rows ∧
      toMvPolynomial n all =
        (rows.map fun r ↦ toMvPolynomial n r.1 * toMvPolynomial n (H.getD r.2 [])).sum := by
    rw [hall]
    clear hall all hnorm hvalue
    induction rows with
    | nil => simp [norm, value, rowsValue]
    | cons r rows ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih (fun r hr ↦ hq r (List.mem_cons_of_mem _ hr))
        fun r hr ↦ length r (List.mem_cons_of_mem _ hr)
      obtain ⟨g₁, g₂, g₃⟩ := mulTerms_spec P.weights n _ r.1 (H.getD r.2 [])
        (length r List.mem_cons_self) (length' r.2)
      rw [List.flatMap_cons, norm_append, value_append, toMvPolynomial_append, g₁, g₂, g₃, h₂, h₃,
        rowsNorm, rowsValue, hgetD, add_mul]
      exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (norm_le_of_fits h _)) h₁, rfl, by simp⟩
  rw [← s₃]
  refine toMvPolynomial_eq_zero (bits_pos_of_fits h) (dominates_of_fits h) (fun t ht ↦ ?_)
    (s₁.trans_lt hnorm) (s₂.trans hvalue) n
  obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨q, hq', ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact within_zipWith_add (hq r hr q hq') (within_of_fits h hs) hl

end Point

end CAS.Polynomial.IntegerPoint
end
