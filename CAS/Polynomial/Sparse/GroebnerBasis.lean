/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Sparse.WrittenTerms

/-!
# Gröbner bases from ideal certificates

Three consequences of an ideal certificate (`CAS.Polynomial.IntegerPoint.Certificate`) for
polynomials that are given as terms of `MvPolynomial (Fin n) ℚ`, up to nonzero rational factors.

## Main definitions

* `Scaled xs L gs`: the polynomials of `L`, written in the variables `xs`, are nonzero integer
  multiples of those of `gs`.
* `Certificate.isGivenGroebner`: the check that the inputs of the certificate are a Gröbner basis.

## Main results

* `Certificate.span_literalSet_eq`: the inputs and the basis generate the same ideal.
* `Certificate.exists_leadingTerm_dvd`: the inputs are a Gröbner basis for the lexicographic order.
* `Certificate.written_notMem_span`: a nonzero remainder is not in the ideal of the inputs.
-/

@[expose] public section

namespace CAS.Polynomial.IntegerPoint

open MvPolynomial

variable {n : ℕ} {xs : List (MvPolynomial (Fin n) ℚ)}

/-- Each polynomial of the first list, written in the variables `xs`, is a nonzero integer multiple
of the one of the second list in the same place. -/
def Scaled (xs : List (MvPolynomial (Fin n) ℚ)) :
    List Terms → List (MvPolynomial (Fin n) ℚ) → Prop :=
  List.Forall₂ fun p g ↦ ∃ a : ℤ, a ≠ 0 ∧ written xs p = (a : MvPolynomial (Fin n) ℚ) * g

/-- `Scaled` for no polynomials. -/
theorem scaled_nil (xs : List (MvPolynomial (Fin n) ℚ)) : Scaled xs [] [] := .nil

/-- `Scaled` for one more polynomial. -/
theorem scaled_cons {p : Terms} {g : MvPolynomial (Fin n) ℚ} {a : ℤ} {L : List Terms}
    {gs : List (MvPolynomial (Fin n) ℚ)} (ha : a ≠ 0)
    (h : written xs p = (a : MvPolynomial (Fin n) ℚ) * g) (hs : Scaled xs L gs) :
    Scaled xs (p :: L) (g :: gs) := .cons ⟨a, ha, h⟩ hs

private theorem intCast_eq_C (a : ℤ) :
    (a : MvPolynomial (Fin n) ℚ) = C (a : ℚ) :=
  (map_intCast (C : ℚ →+* MvPolynomial (Fin n) ℚ) a).symm

private theorem span_eq_of_scaled (hx : xs = List.ofFn X) {L : List Terms}
    {gs : List (MvPolynomial (Fin n) ℚ)} (h : Scaled xs L gs)
    (hL : ∀ p ∈ L, ∀ t ∈ p, t.2.length = n) :
    Ideal.span {f | f ∈ L.map (toRat n)} = Ideal.span (literalSet gs) := by
  rw [span_writtenSet hx hL, writtenSet, span_literalSet, span_literalSet]
  clear hL
  induction h with
  | nil => simp
  | @cons p g L gs hp _ ih =>
    obtain ⟨a, ha, hp⟩ := hp
    have hset (x : MvPolynomial (Fin n) ℚ) (l : List (MvPolynomial (Fin n) ℚ)) :
        {f | f ∈ x :: l} = insert x {f | f ∈ l} := by
      ext
      simp
    have hunit : IsUnit (a : MvPolynomial (Fin n) ℚ) := by
      rw [intCast_eq_C]
      exact (IsUnit.mk0 _ (Int.cast_ne_zero.mpr ha)).map C
    rw [List.map_cons, hset, hset, Ideal.span_insert, Ideal.span_insert, ih, hp,
      Ideal.span_singleton_mul_left_unit hunit]

namespace Certificate

variable {c : Certificate}

/-- The inputs of a certificate and its basis generate the same ideal. -/
theorem span_literalSet_eq (h : c.isValid n = true) (hs : c.spans = true)
    (hx : xs = List.ofFn X) {fs gs : List (MvPolynomial (Fin n) ℚ)} (hf : Scaled xs c.given fs)
    (hg : Scaled xs (c.basis.map c.poly) gs) :
    Ideal.span (literalSet fs) = Ideal.span (literalSet gs) := by
  rw [← span_eq_of_scaled hx hf fun p hp ↦ length_of_mem_given h hp, ← ideal_eq_span_given c n hs,
    ← span_eq_of_scaled hx hg, ideal_eq_span h hs, List.map_map]
  · rfl
  · intro p hp t ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
    exact length_eq_of_mem h ht

/-- A nonzero remainder of a division by the basis is not in the ideal of the inputs. -/
theorem written_notMem_span (h : c.isValid n = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) (hx : xs = List.ofFn X) {fs : List (MvPolynomial (Fin n) ℚ)}
    (hf : Scaled xs c.given fs) {p : Terms} (hp : c.isRemainder n p = true) :
    written xs p ∉ Ideal.span (literalSet fs) := by
  rw [← span_eq_of_scaled hx hf fun p hp ↦ length_of_mem_given h hp, ← ideal_eq_span_given c n hs,
    written_X hx]
  · exact toRat_notMem_ideal h hs hg hp
  · cases p with
    | nil => simp
    | cons t p =>
      simp only [isRemainder, Bool.and_eq_true, List.all_eq_true] at hp
      exact fun s hs ↦ Nat.eq_of_beq_eq_true (hp.2 s hs).1

/-- Whether each leading monomial of the basis is divisible by the leading monomial of an input. -/
def isGivenGroebner (c : Certificate) : Bool :=
  c.basis.all fun l ↦ (List.range c.inputs).any fun i ↦
    c.leads (c.poly i) && !decide ((headTerm (c.poly i)).1 = 0) && within (c.lead i) (c.lead l)

/-- The inputs of a certificate are a Gröbner basis: the leading term of every nonzero element of
their ideal is divisible by the leading term of one of them. -/
theorem exists_leadingTerm_dvd (h : c.isValid n = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) (hc : c.isGivenGroebner = true) (hx : xs = List.ofFn X)
    {gs : List (MvPolynomial (Fin n) ℚ)} (hgs : Scaled xs c.given gs) :
    ∀ p ∈ Ideal.span (literalSet gs), p ≠ 0 → ∃ g ∈ literalSet gs,
      MonomialOrder.lex.leadingTerm g ∣ MonomialOrder.lex.leadingTerm p := by
  intro p hp hp0
  rw [← span_eq_of_scaled hx hgs fun p hp ↦ length_of_mem_given h hp,
    ← ideal_eq_span_given c n hs, ideal_eq_span h hs] at hp
  obtain ⟨l, hl, hl0, hle⟩ := exists_degree_le h hg hp hp0
  have hleads : c.leads (c.poly l) = true := by
    simp only [isGroebner, Bool.and_eq_true, List.all_eq_true] at hg
    exact hg.1.1 l hl
  obtain ⟨i, hi, hci⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc l hl)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hci
  obtain ⟨⟨hi₁, hi₂⟩, hi₃⟩ := hci
  have hdeg := degree_polynomial (n := n) h hi₁
  -- The input with index `i` and its place in the list.
  have hlen : c.inputs ≤ c.polys.length := by
    simp only [spans, Bool.and_eq_true] at hs
    have := Nat.eq_of_beq_eq_true hs.1.1.1.1
    omega
  have hi' : i < c.given.length := by
    rw [given, List.length_take]
    exact lt_min (List.mem_range.mp hi) ((List.mem_range.mp hi).trans_le hlen)
  obtain ⟨hlength, hall⟩ := List.forall₂_iff_get.mp hgs
  obtain ⟨a, ha, hag⟩ := hall i hi' (hlength ▸ hi')
  have hpoly : c.given.get ⟨i, hi'⟩ = c.poly i := by
    simp [given, poly, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ((List.mem_range.mp hi).trans_le hlen)]
  rw [hpoly, written_X hx fun t ht ↦ length_eq_of_mem h ht, intCast_eq_C] at hag
  have hne : gs ≠ [] := by
    rintro rfl
    simp [hlength] at hi'
  refine ⟨gs.get ⟨i, hlength ▸ hi'⟩, ?_, ?_⟩
  · rw [literalSet_eq hne]
    exact List.get_mem _ _
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hi0 : c.polynomial n i ≠ 0 := by
    rw [← MonomialOrder.lex.leadingCoeff_ne_zero_iff, hdeg.2]
    exact Int.cast_ne_zero.mpr hi₂
  have hg0 : gs.get ⟨i, hlength ▸ hi'⟩ ≠ 0 := by
    intro h0
    exact hi0 (by rw [polynomial, hag, h0, mul_zero])
  have hdegg : MonomialOrder.lex.degree (gs.get ⟨i, hlength ▸ hi'⟩) = exponents n (c.lead i) := by
    rw [← hdeg.1, polynomial, hag, MonomialOrder.lex.degree_mul (by simpa using ha) hg0,
      MonomialOrder.degree_C, zero_add]
  rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, MvPolynomial.monomial_dvd_monomial]
  refine ⟨.inr ?_, (MonomialOrder.lex.isUnit_leadingCoeff.mpr hg0).dvd⟩
  rw [(degree_polynomial h hleads).1] at hle
  rw [hdegg]
  exact le_trans (fun j ↦ getD_le_of_within hi₃ j) hle

end Certificate

end CAS.Polynomial.IntegerPoint
end
