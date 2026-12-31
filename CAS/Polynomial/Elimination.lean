/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Elimination of variables

A Gröbner basis for an order in which the eliminated variables are the largest ones contains a basis
of the ideal of the polynomials without these variables. We prove this elimination theorem for every
monomial order and every embedding of the kept variables, with the condition on the leading
monomials that it needs. For the graph of rational functions of real parameters, that ideal consists
of all polynomial relations with rational coefficients between the functions.

## Main results

* `CAS.Polynomial.Elimination.comap_rename_eq_span`: the elimination theorem.
* `CAS.Polynomial.Elimination.forall_aeval_div_eq_zero_iff`: a polynomial vanishes at the values of
  rational functions for all real parameters exactly when it lies in the ideal of their graph.

## Implementation notes

The second theorem describes the ideal of the graph by what the proof needs: it contains
`u E - 1` and the `D j x j - N j`, and it vanishes on the graph. The variable `u` stands for the
inverse of `E`, the product of the polynomials that may not vanish. The proof multiplies the
relation by a power of `E`. This gives a polynomial in the parameters that is zero wherever `E` is
not, so its product with `E` vanishes at every real point, and the polynomial is zero.

## References

* David A. Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th edition,
  Springer, 2015, <https://doi.org/10.1007/978-3-319-16721-3>. Chapter 3 has the elimination theorem
  and the implicit equations of rational parametrizations.
-/

@[expose] public section

namespace CAS.Polynomial.Elimination

open MvPolynomial
open scoped MonomialOrder

variable {σ τ K : Type*} [Field K]

/-- The elimination theorem. Let `f` embed the variables that are kept, and let `G` consist of
elements of an ideal `I` in kept variables. If, for every nonzero element of `I` whose leading
monomial is in kept variables, that monomial is divisible by the leading monomial of a nonzero
element of `G`, then `G` generates the ideal of the elements of `I` in kept variables. -/
theorem comap_rename_eq_span (m : MonomialOrder σ) {f : τ → σ} (hf : Function.Injective f)
    {I : Ideal (MvPolynomial σ K)} {G : Set (MvPolynomial τ K)} (hG : ∀ g ∈ G, rename f g ∈ I)
    (hI : ∀ p ∈ I, p ≠ 0 → ((m.degree p).support : Set σ) ⊆ Set.range f →
      ∃ g ∈ G, g ≠ 0 ∧ m.degree (rename f g) ≤ m.degree p) :
    I.comap (rename f : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) = Ideal.span G := by
  classical
  have inj := MvPolynomial.rename_injective (R := K) f hf
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr hG)
  rw [Ideal.mem_comap] at hp
  induction hd : m.toSyn (m.degree (rename f p)) using WellFoundedLT.induction generalizing p with
  | ind d ih =>
  by_cases hp0 : p = 0
  · rw [hp0]
    exact zero_mem _
  have hr0 : rename f p ≠ 0 := fun h ↦ hp0 (inj (h.trans (map_zero _).symm))
  have hdeg : ((m.degree (rename f p)).support : Set σ) ⊆ Set.range f := by
    have := m.degree_mem_support hr0
    rw [MvPolynomial.support_rename_of_injective hf] at this
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp this
    intro i hi
    rw [← hs] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
    exact Set.mem_range_self j
  obtain ⟨g, hgG, hg0, hle⟩ := hI _ hp hr0 hdeg
  have hrg0 : rename f g ≠ 0 := fun h ↦ hg0 (inj (h.trans (map_zero _).symm))
  -- The quotient of the leading monomials is in the variables that are kept.
  obtain ⟨u, hu⟩ : ∃ u : τ →₀ ℕ,
      u.mapDomain f = m.degree (rename f p) - m.degree (rename f g) := by
    refine ⟨Finsupp.comapDomain f _ hf.injOn, Finsupp.mapDomain_comapDomain f hf _ ?_⟩
    exact (Finset.coe_subset.mpr Finsupp.support_tsub).trans hdeg
  set c := m.leadingCoeff (rename f p) / m.leadingCoeff (rename f g)
  have hlg := m.leadingCoeff_ne_zero_iff.mpr hrg0
  have hc : c ≠ 0 := div_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hr0) hlg
  set r := p - monomial u c * g with hr
  have hrename : rename f r = rename f p - monomial (u.mapDomain f) c * rename f g := by
    rw [hr, map_sub, map_mul, MvPolynomial.rename_monomial]
  have hmem : monomial u c * g ∈ Ideal.span G := Ideal.mul_mem_left _ _ (Ideal.subset_span hgG)
  have hrI : rename f r ∈ I := by
    rw [hrename]
    exact I.sub_mem hp (I.mul_mem_left _ (hG g hgG))
  suffices r ∈ Ideal.span G by simpa [hr] using add_mem this hmem
  by_cases hr1 : r = 0
  · rw [hr1]
    exact zero_mem _
  have hrr0 : rename f r ≠ 0 := fun h ↦ hr1 (inj (h.trans (map_zero _).symm))
  refine ih _ ?_ r hrI rfl
  have hmdeg : m.degree (monomial (u.mapDomain f) c * rename f g) = m.degree (rename f p) := by
    rw [m.degree_mul (by simpa using hc) hrg0, m.degree_monomial, ite_eq_right hc, hu]
    exact tsub_add_cancel_of_le hle
  have hle' : m.toSyn (m.degree (rename f r)) ≤ m.toSyn (m.degree (rename f p)) := by
    rw [hrename]
    refine m.degree_sub_le.trans ?_
    rw [hmdeg, sup_idem]
  rw [← hd]
  refine lt_of_le_of_ne hle' fun h ↦ m.leadingCoeff_ne_zero_iff.mpr hrr0 ?_
  have hlead : m.leadingCoeff (monomial (u.mapDomain f) c * rename f g) =
      m.leadingCoeff (rename f p) := by
    rw [m.leadingCoeff_mul, m.leadingCoeff_monomial]
    exact div_mul_cancel₀ _ hlg
  rw [MonomialOrder.leadingCoeff, m.toSyn.injective h, hrename]
  rw [MonomialOrder.leadingCoeff, hmdeg] at hlead
  rw [show ∀ a b : MvPolynomial σ K, ∀ v, (a - b).coeff v = a.coeff v - b.coeff v from
    fun a b v ↦ by simp, hlead]
  exact sub_self _

/-! ## Relations between rational functions -/

section Relations

variable {σ τ A : Type} [CommRing A] [Algebra ℚ A]

/-- A polynomial `P` in the quotients `N j / D j`, where each `D j` divides `E`, times a power of
`E` is a polynomial `Q`, in every ring at once. -/
private theorem exists_cleared (N D : τ → MvPolynomial σ ℚ) {E : MvPolynomial σ ℚ}
    (hE : ∀ j, D j ∣ E) (P : MvPolynomial τ ℚ) :
    ∃ (e : ℕ) (Q : MvPolynomial σ ℚ), ∀ (B : Type) [CommRing B] [Algebra ℚ B] (t : σ → B)
      (x : τ → B), (∀ j, aeval t (D j) * x j = aeval t (N j)) →
        aeval t E ^ e * aeval x P = aeval t Q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun B _ _ t x _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨e, Q, hQ⟩ := hp
    obtain ⟨e', Q', hQ'⟩ := hq
    refine ⟨e + e', E ^ e' * Q + E ^ e * Q', fun B _ _ t x h ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, ← hQ B t x h, ← hQ' B t x h, pow_add]
    ring
  | mul_X p j hp =>
    obtain ⟨e, Q, hQ⟩ := hp
    obtain ⟨F, hF⟩ := hE j
    refine ⟨e + 1, Q * (F * N j), fun B _ _ t x h ↦ ?_⟩
    simp only [map_mul, aeval_X, ← hQ B t x h, ← h j]
    rw [pow_succ]
    nth_rw 2 [hF]
    rw [map_mul]
    ring

/-- The relations between rational functions `N j / D j` of real parameters, on the set where `E`
is not zero, for a common multiple `E` of the `D j`. Let `I` be an ideal that contains `u E - 1` and
the `D j x j - N j` and that vanishes at the points of the graph. A polynomial vanishes at the
values of the functions for all parameters with `E ≠ 0` exactly when its value at the `x j` lies in
`I`. -/
theorem forall_aeval_div_eq_zero_iff {N D : τ → MvPolynomial σ ℚ} {E : MvPolynomial σ ℚ}
    (hD : ∀ j, D j ∣ E) {I : Ideal A} {u : A} {T : σ → A} {x : τ → A}
    (hu : u * aeval T E - 1 ∈ I) (hx : ∀ j, aeval T (D j) * x j - aeval T (N j) ∈ I)
    (hI : ∀ t : σ → ℝ, aeval t E ≠ 0 → ∃ φ : A →ₐ[ℚ] ℝ, (∀ a ∈ I, φ a = 0) ∧
      ∀ j, φ (x j) = aeval t (N j) / aeval t (D j)) (P : MvPolynomial τ ℚ) :
    (∀ t : σ → ℝ, aeval t E ≠ 0 → aeval (fun j ↦ aeval t (N j) / aeval t (D j)) P = 0) ↔
      aeval x P ∈ I := by
  constructor
  · intro h
    rcases eq_or_ne E 0 with rfl | hE
    · rw [map_zero, mul_zero, zero_sub] at hu
      rw [(Ideal.eq_top_iff_one I).mpr (by simpa using I.neg_mem hu)]
      trivial
    obtain ⟨e, Q, hQ⟩ := exists_cleared N D hD P
    have hQE : Q * E = 0 := by
      refine MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective
        (MvPolynomial.funext fun t ↦ ?_)
      rw [map_zero, map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_mul]
      by_cases h0 : aeval t E = 0
      · rw [h0, mul_zero]
      · have hj (j) : aeval t (D j) * (aeval t (N j) / aeval t (D j)) = aeval t (N j) := by
          refine mul_div_cancel₀ _ fun hD0 ↦ h0 ?_
          obtain ⟨F, hF⟩ := hD j
          rw [hF, map_mul, hD0, zero_mul]
        rw [← hQ ℝ t _ hj, h t h0, mul_zero, zero_mul]
    have hQ0 : Q = 0 := (mul_eq_zero.mp hQE).resolve_right hE
    -- The same identity in the quotient by `I`, where `E` is invertible.
    let π := Ideal.Quotient.mkₐ ℚ I
    have hπ (a : A) (ha : a ∈ I) : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have comp {ι : Type} (y : ι → A) (p : MvPolynomial ι ℚ) :
        aeval (fun i ↦ π (y i)) p = π (aeval y p) := (MvPolynomial.comp_aeval_apply y π p).symm
    have := hQ (A ⧸ I) (fun s ↦ π (T s)) (fun j ↦ π (x j)) fun j ↦ by
      have := hπ _ (hx j)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [comp, comp, this]
    rw [hQ0, map_zero, comp, comp] at this
    have hunit : π u * π (aeval T E) = 1 := by
      have := hπ _ hu
      rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    change π (aeval x P) = 0
    calc π (aeval x P) = (π u * π (aeval T E)) ^ e * π (aeval x P) := by rw [hunit]; simp
      _ = π u ^ e * (π (aeval T E) ^ e * π (aeval x P)) := by ring
      _ = 0 := by rw [this, mul_zero]
  · intro h t ht
    obtain ⟨φ, hφ, hφx⟩ := hI t ht
    have := hφ _ h
    rw [MvPolynomial.comp_aeval_apply] at this
    rw [← this]
    congr 2
    exact funext fun j ↦ (hφx j).symm

end Relations

end CAS.Polynomial.Elimination
end
