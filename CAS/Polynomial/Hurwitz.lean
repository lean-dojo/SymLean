/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Stable polynomials: the Routh step and the Schur transform

A real polynomial is *Hurwitz stable* when all its complex roots have negative real part, and
*Schur stable* when they all have absolute value less than `1`. Polynomials are given by their
coefficient lists, the leading coefficient first.

## Main definitions

* `descEval l s`: the value at `s : ℂ` of the polynomial with real coefficients `l`, leading
  coefficient first.
* `HurwitzStable l`, `SchurStable l`: every complex root has negative real part, or absolute value
  less than `1`.
* `RouthRow a b c xs ys`: the entries `ys` are one row of Routh's table under the coefficients
  `a :: b :: xs`, multiplied by `b / c`, so that no entry is divided.
* `schurTransform l`: the coefficients of `(1 - s) ^ n * p ((1 + s) / (1 - s))`.

## Main results

* `HurwitzStable.routh_step`: one step of Routh's criterion, in every degree. For `0 < a`, the
  polynomial `a :: b :: xs` is Hurwitz stable exactly when `0 < b` and `b :: ys` is, for each
  row `ys` with `RouthRow a b c xs ys` and `0 < c`.
* `schurStable_iff`: a polynomial with positive leading coefficient is Schur stable exactly when
  the leading coefficient of `schurTransform` is positive and `schurTransform` is Hurwitz stable.

## Implementation notes

Write `p = E + O`, where `E` has the terms whose degree has the parity of `deg p` and `O` the
others, and let `a`, `b` be the first two coefficients. If `p` is Hurwitz stable, then
`Re s * a * |O s|² ≤ b * Re (E s * conj (O s))` for `Re s ≥ 0` (`routh_inequality`). It is Julia's
inequality for the Blaschke product `(-1) ^ n p (-s) / p s` at infinity, which we prove by induction
over the roots (`norm_prod_sub_le`, `julia_prod`). Both directions of the step follow from it and
the relation of the rows, with no continuity of roots and no contour integral.

The Möbius map `z = (1 + s) / (1 - s)` takes the open left half-plane onto the open unit disc
without the point `-1`, which is where the leading coefficient of the transform is evaluated.

## References

* Edward J. Routh, *A Treatise on the Stability of a Given State of Motion*, Macmillan (1877),
  <https://archive.org/details/treatiseonstabil00routuoft>.
* Adolf Hurwitz, "Ueber die Bedingungen, unter welchen eine Gleichung nur Wurzeln mit negativen
  reellen Theilen besitzt", *Mathematische Annalen* 46 (1895), pp. 273-284,
  <https://doi.org/10.1007/BF01446812>.
* Gjerrit Meinsma, "Elementary proof of the Routh-Hurwitz test", *Systems & Control Letters* 25
  (1995), pp. 237-242, <https://doi.org/10.1016/0167-6911(94)00089-E>, for a proof of the step
  without contour integrals. The two inequalities here replace its continuity argument.
-/

@[expose] public section

namespace CAS.Polynomial

open Complex ComplexConjugate

/-! ## Coefficient lists with the leading coefficient first -/

/-- The value at `s` of the polynomial with the real coefficients `l`, leading coefficient first:
`descEval [a, b, c] s = a * s ^ 2 + b * s + c`. -/
noncomputable def descEval : List ℝ → ℂ → ℂ
  | [], _ => 0
  | a :: l, s => a * s ^ l.length + descEval l s

/-- The polynomial with the coefficients `l`, leading coefficient first. -/
noncomputable def ofDescList {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: l => .C a * .X ^ l.length + ofDescList l

/-- Every complex root of the polynomial with coefficients `l`, leading coefficient first, has
negative real part. -/
def HurwitzStable (l : List ℝ) : Prop :=
  ∀ s : ℂ, descEval l s = 0 → s.re < 0

/-- Every complex root of the polynomial with coefficients `l`, leading coefficient first, has
absolute value less than `1`. -/
def SchurStable (l : List ℝ) : Prop :=
  ∀ z : ℂ, descEval l z = 0 → ‖z‖ < 1

/-- The value at a complex number of the polynomial with the real coefficient list `l` is
`descEval l s`. -/
theorem eval_map_ofDescList (l : List ℝ) (s : ℂ) :
    ((ofDescList l).map ofRealHom).eval s = descEval l s := by
  induction l with
  | nil => simp [ofDescList, descEval]
  | cons a l ih => simp [ofDescList, descEval, ih]

/-- The polynomial with the coefficient list `l` has degree less than the length of `l`. -/
theorem degree_ofDescList_lt {R : Type*} [Semiring R] : ∀ l : List R,
    (ofDescList l).degree < l.length
  | [] => by simp [ofDescList]
  | a :: l => by
      have h : (l.length : WithBot ℕ) < (a :: l).length := by exact_mod_cast l.length.lt_succ_self
      rw [ofDescList]
      exact (Polynomial.degree_add_le _ _).trans_lt <| max_lt
        ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt h) ((degree_ofDescList_lt l).trans h)

/-- The coefficient of degree `l.length` for the list `a :: l` is `a`. -/
theorem coeff_ofDescList_cons {R : Type*} [Semiring R] (a : R) (l : List R) :
    (ofDescList (a :: l)).coeff l.length = a := by
  simp [ofDescList, Polynomial.coeff_eq_zero_of_degree_lt (degree_ofDescList_lt l)]

/-- The polynomial with the coefficient list `a :: l` and `a ≠ 0` has degree `l.length`. -/
theorem natDegree_ofDescList_cons {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0)
    (l : List R) :
    (ofDescList (a :: l)).natDegree = l.length := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_ofDescList_cons]))
  have h := degree_ofDescList_lt (a :: l)
  have h0 : ofDescList (a :: l) ≠ 0 := fun h0 ↦ ha (by simpa [h0] using
    (coeff_ofDescList_cons a l).symm)
  rw [Polynomial.degree_eq_natDegree h0] at h
  have : (ofDescList (a :: l)).natDegree < l.length + 1 := by exact_mod_cast h
  lia

/-- The polynomial with the coefficient list `a :: l` and `a ≠ 0` has the leading coefficient `a`.
-/
theorem leadingCoeff_ofDescList_cons {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0)
    (l : List R) :
    (ofDescList (a :: l)).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, natDegree_ofDescList_cons ha, coeff_ofDescList_cons]

/-- The coefficient after the leading one is the first entry of `l`, or `0` when `l` is empty, for
the list `a :: l` with `a ≠ 0`. -/
theorem nextCoeff_ofDescList_cons {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    (ofDescList (a :: l)).nextCoeff = l.headD 0 := by
  cases l with
  | nil => simp [Polynomial.nextCoeff, natDegree_ofDescList_cons ha]
  | cons b l =>
      rw [Polynomial.nextCoeff_of_natDegree_pos (by simp [natDegree_ofDescList_cons ha]),
        natDegree_ofDescList_cons ha, ofDescList]
      simpa [Polynomial.coeff_X_pow] using coeff_ofDescList_cons b l

/-! ## The terms of the two parities -/

/-- The sums of the terms of `descEval l s` at the even and at the odd positions of `l`. The
first has the terms whose degree has the parity of the degree of the polynomial. -/
noncomputable def descParts : List ℝ → ℂ → ℂ × ℂ
  | [], _ => (0, 0)
  | a :: l, s => (a * s ^ l.length + (descParts l s).2, (descParts l s).1)

/-- The two parts add up to the value of the polynomial. -/
theorem descParts_add (l : List ℝ) (s : ℂ) :
    (descParts l s).1 + (descParts l s).2 = descEval l s := by
  induction l with
  | nil => simp [descParts, descEval]
  | cons a l ih => rw [descParts, descEval, ← ih]; ring

/-- At `-s` the two parts are those at `s` up to the signs `-(-1) ^ n` and `(-1) ^ n`, where `n` is
the length of the list. -/
theorem descParts_neg (l : List ℝ) (s : ℂ) :
    descParts l (-s) =
      (-(-1) ^ l.length * (descParts l s).1, (-1) ^ l.length * (descParts l s).2) := by
  induction l with
  | nil => simp [descParts]
  | cons a l ih =>
      rw [descParts, ih, descParts, neg_pow]
      ext <;> simp [pow_succ]; ring

/-! ## Julia's inequality -/

/-- A sum of complex numbers with real parts at most `0` has real part at most `0`. -/
theorem sum_re_nonpos {S : Multiset ℂ} (hS : ∀ z ∈ S, z.re ≤ 0) : S.sum.re ≤ 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
      simp only [Multiset.sum_cons, add_re]
      exact add_nonpos (hS z (Multiset.mem_cons_self z S))
        (ih fun w hw ↦ hS w (Multiset.mem_cons_of_mem hw))

/-- The product `∏ (w - z)` at `w = -conj s` through `∏ (s + conj z)`. -/
theorem prod_neg_conj_sub (S : Multiset ℂ) (s : ℂ) :
    (S.map fun z ↦ -conj s - z).prod = (-1) ^ S.card * conj (S.map fun z ↦ s + conj z).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => simp [ih, pow_succ]; ring

/-- For `Re s ≥ 0` and roots `z` with `Re z ≤ 0`, `|∏ (s + conj z)| ≤ |∏ (s - z)|`. -/
theorem norm_prod_sub_le {S : Multiset ℂ} (hS : ∀ z ∈ S, z.re ≤ 0) {s : ℂ} (hs : 0 ≤ s.re) :
    normSq (S.map fun z ↦ s + conj z).prod ≤ normSq (S.map fun z ↦ s - z).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
      refine mul_le_mul ?_ (ih fun w hw ↦ hS w (Multiset.mem_cons_of_mem hw)) (normSq_nonneg _)
        (normSq_nonneg _)
      have := hS z (Multiset.mem_cons_self z S)
      simp only [normSq_apply, add_re, sub_re, add_im, sub_im, conj_re, conj_im]
      nlinarith [mul_nonneg hs (neg_nonneg.mpr this)]

/-- Julia's inequality for the finite Blaschke product `∏ (s + conj z) / (s - z)` at infinity,
with the denominators cleared: for `Re s ≥ 0` and roots with `Re z ≤ 0`,
`Re s |∏ (s - z) - ∏ (s + conj z)|² ≤ (∑ -Re z) (|∏ (s - z)|² - |∏ (s + conj z)|²)`. -/
theorem julia_prod {S : Multiset ℂ} (hS : ∀ z ∈ S, z.re ≤ 0) {s : ℂ} (hs : 0 ≤ s.re) :
    s.re * normSq ((S.map fun z ↦ s - z).prod - (S.map fun z ↦ s + conj z).prod) ≤
      -S.sum.re * (normSq (S.map fun z ↦ s - z).prod - normSq (S.map fun z ↦ s + conj z).prod) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
      have hz := hS z (Multiset.mem_cons_self z S)
      have hS' : ∀ w ∈ S, w.re ≤ 0 := fun w hw ↦ hS w (Multiset.mem_cons_of_mem hw)
      have hle := norm_prod_sub_le hS' hs
      have hsum := sum_re_nonpos hS'
      have ih := ih hS'
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, add_re]
      set F := (S.map fun z ↦ s - z).prod
      set G := (S.map fun z ↦ s + conj z).prod
      -- One factor: equality holds in the inequality.
      have hone : normSq (s - z) - normSq (s + conj z) = 4 * -z.re * s.re := by
        simp only [normSq_apply, add_re, sub_re, add_im, sub_im, conj_re, conj_im]
        ring
      have hdiff : (s - z) * F - (s + conj z) * G =
          (s - z) * (F - G) + ((2 * -z.re : ℝ) : ℂ) * G := by
        apply Complex.ext <;> simp <;> ring
      set x := ‖s - z‖ * ‖F - G‖
      set y := 2 * -z.re * ‖G‖
      have hx : x ^ 2 = normSq (s - z) * normSq (F - G) := by
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq]; ring
      have hy : y ^ 2 = 4 * z.re ^ 2 * normSq G := by rw [normSq_eq_norm_sq]; ring
      have hnorm : normSq ((s - z) * F - (s + conj z) * G) ≤ (x + y) ^ 2 := by
        rw [normSq_eq_norm_sq, hdiff]
        gcongr
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      -- `A` and `B` are the two parts of the difference on the right.
      set A := normSq (s - z) * (normSq F - normSq G) with hA
      set B := (normSq (s - z) - normSq (s + conj z)) * normSq G with hB
      have hA0 : 0 ≤ A := mul_nonneg (normSq_nonneg _) (sub_nonneg.mpr hle)
      have hB0 : 0 ≤ B := by
        rw [hB, hone]
        have := normSq_nonneg G
        have : 0 ≤ -z.re := by linarith
        positivity
      have hAx : s.re * x ^ 2 ≤ -S.sum.re * A := by
        rw [hx, hA]
        nlinarith [mul_le_mul_of_nonneg_left ih (normSq_nonneg (s - z))]
      have hBy : s.re * y ^ 2 = -z.re * B := by rw [hy, hB, hone]; ring
      have hxy : 2 * (s.re * (x * y)) ≤ -z.re * A + -S.sum.re * B := by
        have h1 : 0 ≤ -z.re * A := mul_nonneg (by linarith) hA0
        have h2 : 0 ≤ -S.sum.re * B := mul_nonneg (by linarith) hB0
        have h3 : (s.re * (x * y)) ^ 2 ≤ (-z.re * A) * (-S.sum.re * B) := by
          calc (s.re * (x * y)) ^ 2 = (s.re * x ^ 2) * (s.re * y ^ 2) := by ring
            _ ≤ (-S.sum.re * A) * (s.re * y ^ 2) :=
                mul_le_mul_of_nonneg_right hAx (mul_nonneg hs (sq_nonneg _))
            _ = _ := by rw [hBy]; ring
        exact (le_abs_self _).trans <| abs_le_of_sq_le_sq
          (by nlinarith [sq_nonneg (-z.re * A - -S.sum.re * B)]) (add_nonneg h1 h2)
      calc s.re * normSq ((s - z) * F - (s + conj z) * G) ≤ s.re * (x + y) ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm hs
        _ = s.re * x ^ 2 + 2 * (s.re * (x * y)) + s.re * y ^ 2 := by ring
        _ ≤ -S.sum.re * A + (-z.re * A + -S.sum.re * B) + -z.re * B := by
            linarith [hAx, hxy, hBy]
        _ = -(z.re + S.sum.re) * (normSq ((s - z) * F) - normSq ((s + conj z) * G)) := by
            rw [map_mul, map_mul, hA, hB]; ring

/-! ## The Routh step -/

/-- The facts about a Hurwitz stable polynomial `p = a :: l` with `0 < a` that the Routh step
uses. With `E`, `O` the terms of the parity of the degree and the others, and `b` the coefficient
after `a`, `0 ≤ Re (E conj O)` and `Re s * a * |O|² ≤ b * Re (E conj O)` for `Re s ≥ 0`, and
`0 < b` unless the polynomial is constant. -/
theorem HurwitzStable.routh_inequality {a : ℝ} (ha : 0 < a) {l : List ℝ}
    (h : HurwitzStable (a :: l)) :
    (l ≠ [] → 0 < l.headD 0) ∧ ∀ s : ℂ, 0 ≤ s.re →
      0 ≤ ((descParts (a :: l) s).1 * conj (descParts (a :: l) s).2).re ∧
      s.re * a * normSq (descParts (a :: l) s).2 ≤
        l.headD 0 * ((descParts (a :: l) s).1 * conj (descParts (a :: l) s).2).re := by
  set P := (ofDescList (a :: l)).map ofRealHom
  have hP : ∀ s, P.eval s = descEval (a :: l) s := eval_map_ofDescList _
  have hlead : P.leadingCoeff = a := by
    simp [P, leadingCoeff_ofDescList_cons ha.ne']
  have hP0 : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hlead
    exact ha.ne (by exact_mod_cast hlead)
  have hdeg : P.roots.card = l.length := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    simp [P, natDegree_ofDescList_cons ha.ne']
  have hroots : ∀ z ∈ P.roots, z.re < 0 := fun z hz ↦
    h z (by rw [← hP]; exact (Polynomial.mem_roots hP0).mp hz)
  have hnext : l.headD 0 = a * -P.roots.sum.re := by
    have h1 : P.nextCoeff = a * -P.roots.sum := by
      conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots, hlead]
      rw [Polynomial.nextCoeff_C_mul, Polynomial.multiset_prod_X_sub_C_nextCoeff]
    rw [Polynomial.nextCoeff_map_eq, nextCoeff_ofDescList_cons ha.ne'] at h1
    simpa using congrArg re h1
  constructor
  · intro hl
    rw [hnext]
    refine mul_pos ha ?_
    have hne : P.roots ≠ 0 := fun h0 ↦ hl (by simpa [h0] using hdeg.symm)
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨S, hS⟩ := Multiset.exists_cons_of_mem hz
    rw [hS] at hroots ⊢
    have hle := sum_re_nonpos fun w hw ↦ (hroots w (Multiset.mem_cons_of_mem hw)).le
    simp only [Multiset.sum_cons, add_re]
    linarith [hroots z (Multiset.mem_cons_self z S)]
  · intro s hs
    set E := (descParts (a :: l) s).1
    set O := (descParts (a :: l) s).2
    set F := (P.roots.map fun z ↦ s - z).prod
    set G := (P.roots.map fun z ↦ s + conj z).prod
    have hF : (a : ℂ) * F = E + O := by
      rw [descParts_add, ← hP, (IsAlgClosed.splits P).eval_eq_prod_roots, hlead]
    -- The value at `-s`, through the roots of the real polynomial at `-conj s`.
    have hG : (a : ℂ) * G = E - O := by
      have h1 : descEval (a :: l) (-conj s) = a * ((-1) ^ l.length * conj G) := by
        rw [← hP, (IsAlgClosed.splits P).eval_eq_prod_roots, hlead, ← hdeg, prod_neg_conj_sub]
      have h2 : descEval (a :: l) (-s) = conj (descEval (a :: l) (-conj s)) := by
        have : ∀ (m : List ℝ) (w : ℂ), conj (descEval m w) = descEval m (conj w) := by
          intro m w
          induction m with
          | nil => simp [descEval]
          | cons c m ih => simp [descEval, ih]
        rw [this]; simp
      rw [h1, ← descParts_add, descParts_neg] at h2
      simp only [map_mul, conj_conj, conj_ofReal, map_pow, map_neg, map_one,
        List.length_cons] at h2
      have h3 : ((-1 : ℂ) ^ l.length) * (-1) ^ l.length = 1 := by
        rw [← mul_pow]; simp
      calc (a : ℂ) * G = (-1) ^ l.length * (a * ((-1) ^ l.length * G)) := by
            linear_combination -(a : ℂ) * G * h3
        _ = E - O := by rw [← h2, pow_succ]; linear_combination (E - O) * h3
    have hroots' : ∀ z ∈ P.roots, z.re ≤ 0 := fun z hz ↦ (hroots z hz).le
    have hle := norm_prod_sub_le hroots' hs
    have hjulia := julia_prod hroots' hs
    have hEO : a ^ 2 * (normSq F - normSq G) = 4 * (E * conj O).re := by
      have h1 : a ^ 2 * normSq F = normSq (E + O) := by rw [← hF, map_mul, normSq_ofReal]; ring
      have h2 : a ^ 2 * normSq G = normSq (E - O) := by rw [← hG, map_mul, normSq_ofReal]; ring
      rw [mul_sub, h1, h2, normSq_add, normSq_sub]; ring
    have hO : a ^ 2 * normSq (F - G) = 4 * normSq O := by
      have : (a : ℂ) * (F - G) = 2 * O := by rw [mul_sub, hF, hG]; ring
      have := congrArg normSq this
      simp only [map_mul, normSq_ofReal, normSq_ofNat] at this
      linarith
    constructor
    · nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hle)]
    · rw [hnext]
      have := mul_le_mul_of_nonneg_left hjulia (sq_nonneg a)
      have : s.re * (4 * normSq O) ≤ -P.roots.sum.re * (4 * (E * conj O).re) := by
        rw [← hO, ← hEO]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this ha.le]

/-- `ys` are the coefficients after `b` in the polynomial of the next two rows of Routh's table
under `a :: b :: xs`, with the new row multiplied by `b / c`: at the even positions
`c * ys[i] = b * xs[i] - a * xs[i + 1]`, a missing entry counting as `0`, and at the odd positions
`ys[i] = xs[i]`. The two lists have the same length. -/
def RouthRow (a b c : ℝ) : List ℝ → List ℝ → Prop
  | [], [] => True
  | [x], [y] => c * y = b * x
  | x :: x' :: xs, y :: y' :: ys => c * y = b * x - a * x' ∧ y' = x' ∧ RouthRow a b c xs ys
  | _, _ => False

/-- Two rows that satisfy `RouthRow` have the same length. -/
theorem RouthRow.length_eq {a b c : ℝ} : ∀ {xs ys : List ℝ}, RouthRow a b c xs ys →
    ys.length = xs.length
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: xs, _ :: _ :: ys, h => by simp [RouthRow.length_eq h.2.2]
  | [], _ :: _, h => by simp [RouthRow] at h
  | _ :: _, [], h => by simp [RouthRow] at h
  | [_], _ :: _ :: _, h => by simp [RouthRow] at h
  | _ :: _ :: _, [_], h => by simp [RouthRow] at h

/-- The parts of the polynomials with the coefficients `xs` and `ys` of two rows with
`RouthRow a b c xs ys`: the first part of `ys` times `c` is a combination of the two parts of `xs`,
and the second parts are equal. -/
theorem RouthRow.descParts {a b c : ℝ} (s : ℂ) : ∀ {xs ys : List ℝ}, RouthRow a b c xs ys →
    c * (descParts ys s).1 = b * (descParts xs s).1 - a * s * (descParts xs s).2 ∧
      (descParts ys s).2 = (descParts xs s).2
  | [], [], _ => by simp [CAS.Polynomial.descParts]
  | [x], [y], h => by
      have h : (c : ℂ) * y = b * x := by exact_mod_cast h
      simp [CAS.Polynomial.descParts, h]
  | x :: x' :: xs, y :: y' :: ys, h => by
      obtain ⟨h1, h2, h3⟩ := h
      have h1 : (c : ℂ) * y = b * x - a * x' := by exact_mod_cast h1
      obtain ⟨i1, i2⟩ := RouthRow.descParts s h3
      simp only [CAS.Polynomial.descParts, h2, i2, List.length_cons, h3.length_eq]
      exact ⟨by linear_combination s ^ (xs.length + 1) * h1 + i1, trivial⟩
  | [], _ :: _, h => by simp [RouthRow] at h
  | _ :: _, [], h => by simp [RouthRow] at h
  | [_], _ :: _ :: _, h => by simp [RouthRow] at h
  | _ :: _ :: _, [_], h => by simp [RouthRow] at h

/-- One step of Routh's criterion, in every degree and without division: for `0 < a`, every root
of `a :: b :: xs` has negative real part exactly when `0 < b` and every root of `b :: ys` has,
where `ys` is a row with `RouthRow a b c xs ys` for some `c`, positive when `b` is. -/
theorem HurwitzStable.routh_step {a b c : ℝ} (ha : 0 < a) (hc : 0 < b → 0 < c) {xs ys : List ℝ}
    (hrow : RouthRow a b c xs ys) :
    HurwitzStable (a :: b :: xs) ↔ 0 < b ∧ HurwitzStable (b :: ys) := by
  -- The two parts of the reduced polynomial in terms of those of the polynomial.
  have hparts : ∀ s : ℂ, (CAS.Polynomial.descParts (b :: ys) s).1 =
        (CAS.Polynomial.descParts (a :: b :: xs) s).2 ∧
      c * (CAS.Polynomial.descParts (b :: ys) s).2 =
        b * (CAS.Polynomial.descParts (a :: b :: xs) s).1 -
          a * s * (CAS.Polynomial.descParts (a :: b :: xs) s).2 := by
    intro s
    obtain ⟨h1, h2⟩ := hrow.descParts s
    simp only [CAS.Polynomial.descParts, h2, List.length_cons, hrow.length_eq]
    exact ⟨trivial, by rw [h1]; ring⟩
  constructor
  · intro h
    obtain ⟨hb, hineq⟩ := h.routh_inequality ha
    have hb : 0 < b := hb (by simp)
    refine ⟨hb, fun s hs0 ↦ ?_⟩
    by_contra! hs
    obtain ⟨h1, h2⟩ := hparts s
    obtain ⟨-, h3⟩ := hineq s hs
    rw [← descParts_add, h1] at hs0
    have hq := eq_neg_of_add_eq_zero_right hs0
    set E := (CAS.Polynomial.descParts (a :: b :: xs) s).1
    set O := (CAS.Polynomial.descParts (a :: b :: xs) s).2
    rw [hq] at h2
    have h4 : (b : ℂ) * E = (a * s - c) * O := by linear_combination -h2
    have h5 : b * (E * conj O).re = (a * s.re - c) * normSq O := by
      have h6 : (b : ℂ) * (E * conj O) = (a * s - c) * (normSq O : ℂ) := by
        rw [← mul_conj]; linear_combination conj O * h4
      have := congrArg re h6
      rw [re_ofReal_mul, re_mul_ofReal] at this
      simpa using this
    have hO : O = 0 := by
      rw [← normSq_eq_zero]
      have := normSq_nonneg O
      simp only [List.headD_cons] at h3
      nlinarith [hc hb]
    have hE : E = 0 := by simpa [hO, hb.ne'] using h4
    have hroot : descEval (a :: b :: xs) s = 0 := by
      rw [← descParts_add]
      change E + O = 0
      rw [hE, hO, add_zero]
    exact absurd (h s hroot) (not_lt.mpr hs)
  · rintro ⟨hb, h⟩ s hs0
    by_contra! hs
    obtain ⟨h1, h2⟩ := hparts s
    obtain ⟨h3, -⟩ := (h.routh_inequality hb).2 s hs
    rw [h1] at h3
    rw [← descParts_add] at hs0
    have hq := eq_neg_of_add_eq_zero_left hs0
    set E := (CAS.Polynomial.descParts (a :: b :: xs) s).1
    set O := (CAS.Polynomial.descParts (a :: b :: xs) s).2
    set R := (CAS.Polynomial.descParts (b :: ys) s).2
    rw [hq] at h2
    have h4 : c * (O * conj R).re = -(b + a * s.re) * normSq O := by
      have h6 : (c : ℂ) * (O * conj R) = -(b + a * conj s) * (normSq O : ℂ) := by
        have := congrArg conj h2
        simp only [map_mul, map_sub, map_neg, conj_ofReal] at this
        rw [← mul_conj]; linear_combination O * this
      have := congrArg re h6
      rw [re_ofReal_mul, re_mul_ofReal] at this
      simpa using this
    have hO : O = 0 := by
      rw [← normSq_eq_zero]
      have := normSq_nonneg O
      have := mul_nonneg (hc hb).le h3
      nlinarith [mul_nonneg ha.le hs]
    have hR : R = 0 := by simpa [hO, (hc hb).ne'] using h2
    have hroot : descEval (b :: ys) s = 0 := by
      rw [← descParts_add, h1]
      change O + R = 0
      rw [hR, hO, add_zero]
    exact absurd (h s hroot) (not_lt.mpr hs)

/-- A nonzero constant polynomial has no root. -/
theorem hurwitzStable_singleton {a : ℝ} (ha : a ≠ 0) : HurwitzStable [a] :=
  fun s hs ↦ by simp [descEval, ha] at hs

/-! ## The Schur transform -/

section Transform

variable {α β : Type*} (add sub : α → α → α) (zero : α)

/-- The coefficients of `a * (1 + s) ^ k`, for an addition and a zero on the coefficients. -/
def binomialRow (a : α) : ℕ → List α
  | 0 => [a]
  | k + 1 => List.zipWith add (binomialRow a k ++ [zero]) (zero :: binomialRow a k)

/-- The coefficients of `(1 - s) ^ n * p ((1 + s) / (1 - s))` from those of `p`, of degree `n`,
leading coefficients first, for an addition, a subtraction and a zero on the coefficients. -/
def schurTransformWith : List α → List α
  | [] => []
  | a :: l => List.zipWith add (binomialRow add zero a l.length)
      (List.zipWith sub (zero :: schurTransformWith l) (schurTransformWith l ++ [zero]))

/-- The row for `(1 + s) ^ k` has `k + 1` entries. -/
@[simp]
theorem length_binomialRow (a : α) (k : ℕ) : (binomialRow add zero a k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [binomialRow, ih]

/-- The Schur transform keeps the number of coefficients. -/
@[simp]
theorem length_schurTransformWith (l : List α) :
    (schurTransformWith add sub zero l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [schurTransformWith, ih]

variable {add sub zero} {add' sub' : β → β → β} {zero' : β} {f : α → β}

/-- A map that respects two operations can be applied before or after combining two lists entry by
entry. -/
theorem map_zipWith {op : α → α → α} {op' : β → β → β} (h : ∀ x y, f (op x y) = op' (f x) (f y))
    (l m : List α) : (List.zipWith op l m).map f = List.zipWith op' (l.map f) (m.map f) := by
  simp [List.map_zipWith, List.zipWith_map, h]

/-- A map that respects addition and zero can be applied before or after forming the row. -/
theorem map_binomialRow (hadd : ∀ x y, f (add x y) = add' (f x) (f y)) (hzero : f zero = zero')
    (a : α) (k : ℕ) : (binomialRow add zero a k).map f = binomialRow add' zero' (f a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [binomialRow, map_zipWith hadd, ih, hzero]

/-- A map that respects the operations respects the transform. -/
theorem map_schurTransformWith (hadd : ∀ x y, f (add x y) = add' (f x) (f y))
    (hsub : ∀ x y, f (sub x y) = sub' (f x) (f y)) (hzero : f zero = zero') (l : List α) :
    (schurTransformWith add sub zero l).map f =
      schurTransformWith add' sub' zero' (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [schurTransformWith, map_zipWith hadd, map_zipWith hsub, map_binomialRow hadd hzero,
        ih, hzero]

end Transform

/-- The coefficients of `(1 - s) ^ n * p ((1 + s) / (1 - s))` from those of `p`, of degree `n`,
leading coefficients first. -/
def schurTransform : List ℝ → List ℝ := schurTransformWith (· + ·) (· - ·) 0

/-- A zero after the last coefficient multiplies the value of the polynomial by `s`. -/
theorem descEval_append_zero (l : List ℝ) (s : ℂ) : descEval (l ++ [0]) s = s * descEval l s := by
  induction l with
  | nil => simp [descEval]
  | cons a l ih => simp only [List.cons_append, descEval, ih, List.length_append,
      List.length_singleton]; ring

/-- The entrywise sum of two coefficient lists of the same length has the sum of the values. -/
theorem descEval_zipWith_add : ∀ {l m : List ℝ} (s : ℂ), l.length = m.length →
    descEval (List.zipWith (· + ·) l m) s = descEval l s + descEval m s
  | [], [], s, _ => by simp [descEval]
  | a :: l, b :: m, s, h => by
      have h : l.length = m.length := by simpa using h
      simp only [List.zipWith_cons_cons, descEval, descEval_zipWith_add s h,
        List.length_zipWith, h, min_self]
      push_cast; ring

/-- The entrywise difference of two coefficient lists of the same length has the difference of the
values. -/
theorem descEval_zipWith_sub : ∀ {l m : List ℝ} (s : ℂ), l.length = m.length →
    descEval (List.zipWith (· - ·) l m) s = descEval l s - descEval m s
  | [], [], s, _ => by simp [descEval]
  | a :: l, b :: m, s, h => by
      have h : l.length = m.length := by simpa using h
      simp only [List.zipWith_cons_cons, descEval, descEval_zipWith_sub s h,
        List.length_zipWith, h, min_self]
      push_cast; ring

/-- The value of the row is `a * (1 + s) ^ k`. -/
theorem descEval_binomialRow (a : ℝ) (k : ℕ) (s : ℂ) :
    descEval (binomialRow (· + ·) 0 a k) s = a * (1 + s) ^ k := by
  induction k with
  | zero => simp [binomialRow, descEval]
  | succ k ih =>
      rw [binomialRow, descEval_zipWith_add s (by simp), descEval_append_zero, descEval, ih]
      push_cast; ring

/-- The recursion for the value of the Schur transform of the list `a :: l`. -/
theorem descEval_schurTransform_cons (a : ℝ) (l : List ℝ) (s : ℂ) :
    descEval (schurTransform (a :: l)) s =
      a * (1 + s) ^ l.length + (1 - s) * descEval (schurTransform l) s := by
  rw [schurTransform, schurTransformWith, descEval_zipWith_add s (by simp),
    descEval_zipWith_sub s (by simp), descEval_binomialRow, descEval_append_zero, descEval]
  push_cast; ring

/-- The transform at `s` from the polynomial at `z = (1 + s) / (1 - s)`. -/
theorem descEval_schurTransform {s z : ℂ} (h : (1 - s) * z = 1 + s) (l : List ℝ) :
    (1 - s) * descEval (schurTransform l) s = (1 - s) ^ l.length * descEval l z := by
  induction l with
  | nil => simp [schurTransform, schurTransformWith, descEval]
  | cons a l ih =>
      rw [descEval_schurTransform_cons, mul_add, ih, descEval, ← h, List.length_cons, mul_pow]
      ring

/-- The leading coefficient of the transform is `(-1) ^ n * p (-1)`. -/
theorem headD_schurTransform (l : List ℝ) :
    (((schurTransform l).headD 0 : ℝ) : ℂ) = -(-1) ^ l.length * descEval l (-1) := by
  induction l with
  | nil => simp [schurTransform, schurTransformWith, descEval]
  | cons a l ih =>
      have hrow : ∀ k, ∃ r, binomialRow (· + ·) (0 : ℝ) a k = a :: r := by
        intro k
        induction k with
        | zero => exact ⟨[], rfl⟩
        | succ k ih => obtain ⟨r, hr⟩ := ih; exact ⟨_, by simp [binomialRow, hr]; rfl⟩
      obtain ⟨r, hr⟩ := hrow l.length
      have hhead : (schurTransform (a :: l)).headD 0 = a - (schurTransform l).headD 0 := by
        rw [schurTransform, schurTransformWith, hr]
        cases schurTransformWith (· + ·) (· - ·) (0 : ℝ) l <;> simp [sub_eq_add_neg]
      have h1 : ((-1 : ℂ) ^ l.length) * (-1) ^ l.length = 1 := by rw [← mul_pow]; simp
      rw [hhead, ofReal_sub, ih, descEval, List.length_cons, pow_succ]
      linear_combination -(a : ℂ) * h1

/-- Schur stability through the Routh table: a polynomial with leading coefficient `a > 0` has all
its roots in the open unit disc exactly when the leading coefficient `d = (-1) ^ n * p (-1)` of
its transform is positive and the transform is Hurwitz stable. -/
theorem schurStable_iff {a : ℝ} (ha : 0 < a) {l : List ℝ} {d : ℝ} {m : List ℝ}
    (hm : schurTransform (a :: l) = d :: m) :
    SchurStable (a :: l) ↔ 0 < d ∧ HurwitzStable (d :: m) := by
  have hd := headD_schurTransform (a :: l)
  rw [hm, List.headD_cons] at hd
  constructor
  · intro h
    constructor
    · have hpos := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (P := ofDescList (a :: l)) (x := -1) (fun y hy ↦ ?_)
        (by rw [leadingCoeff_ofDescList_cons ha.ne']; exact ha.le)
      · have h1 : ((Polynomial.eval (-1) (ofDescList (a :: l)) : ℝ) : ℂ) =
            descEval (a :: l) (-1) := by
          rw [← eval_map_ofDescList, show (-1 : ℂ) = ofRealHom (-1) by simp,
            Polynomial.eval_map_apply]
          rfl
        have h2 : d = (-1) ^ l.length * Polynomial.eval (-1) (ofDescList (a :: l)) := by
          have : (d : ℂ) = (((-1) ^ l.length * Polynomial.eval (-1) (ofDescList (a :: l)) : ℝ) :
              ℂ) := by
            rw [hd, ← h1, List.length_cons, pow_succ]; push_cast; ring
          exact_mod_cast this
        rw [natDegree_ofDescList_cons ha.ne'] at hpos
        rw [h2]
        simpa [Int.cast_negOnePow_natCast] using hpos
      · have : descEval (a :: l) (y : ℂ) = 0 := by
          rw [← eval_map_ofDescList, show (y : ℂ) = ofRealHom y from rfl,
            Polynomial.eval_map_apply, hy, map_zero]
        have := h y this
        rw [norm_real, Real.norm_eq_abs] at this
        exact (abs_lt.mp this).1
    · intro s hs
      by_cases h1 : s = 1
      · rw [← hm, h1, descEval_schurTransform_cons] at hs
        exact absurd hs (by norm_num [ha.ne'])
      have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have h2 := descEval_schurTransform (s := s) (z := (1 + s) / (1 - s)) (by field_simp) (a :: l)
      rw [hm, hs, mul_zero, eq_comm, mul_eq_zero] at h2
      have h3 := h _ (h2.resolve_left (pow_ne_zero _ h1'))
      rw [norm_div, div_lt_one (norm_pos_iff.mpr h1')] at h3
      have h4 : normSq (1 + s) < normSq (1 - s) := by
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq]; gcongr
      simp only [normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im] at h4
      linarith
  · rintro ⟨hd0, h⟩ z hz
    have hz1 : z ≠ -1 := by
      rintro rfl
      rw [hz, mul_zero] at hd
      exact hd0.ne' (by exact_mod_cast hd)
    have hz1' : z + 1 ≠ 0 := fun h0 ↦ hz1 (eq_neg_of_add_eq_zero_left h0)
    have h1 : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp; ring
    have h2 := descEval_schurTransform (s := (z - 1) / (z + 1)) (z := z)
      (by field_simp; ring) (a :: l)
    rw [hz, mul_zero, mul_eq_zero, h1, hm] at h2
    have h3 := h _ (h2.resolve_left (div_ne_zero two_ne_zero hz1'))
    have h4 : 0 < normSq (z + 1) := normSq_pos.mpr hz1'
    rw [div_re, ← add_div, div_lt_iff₀ h4, zero_mul] at h3
    simp only [sub_re, add_re, sub_im, add_im, one_re, one_im] at h3
    rw [← sq_lt_one_iff₀ (norm_nonneg z), ← normSq_eq_norm_sq, normSq_apply]
    linarith

end CAS.Polynomial
