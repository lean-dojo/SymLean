/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Buchberger
public import CAS.Polynomial.Elimination
public import CAS.Polynomial.Sparse.IntegerPoint

/-!
# Certificates for ideals

A `Certificate` contains polynomials with integer coefficients: some inputs, polynomials derived
from them, and among all of these a basis. Three Boolean checks, which the kernel evaluates, give
the facts about the ideal of the inputs in `MvPolynomial (Fin n) ℚ`:

* `Certificate.isValid`: the polynomials are in `n` variables and the integer point fits them;
* `Certificate.spans`: each derived polynomial is a combination of earlier ones, and each input is a
  combination of basis elements, so that the basis generates the ideal;
* `Certificate.isGroebner`: the basis is a Gröbner basis for the lexicographic order with the first
  variable as the largest one.

Every identity is checked at the integer point of `CAS.Polynomial.Sparse.IntegerPoint`, at which
each polynomial is evaluated once.

## Main results

* `Certificate.ideal_eq_span`: the basis generates the ideal of the inputs.
* `Certificate.exists_degree_le`: the leading monomial of every nonzero element of the ideal is
  divisible by that of a basis element.
* `Certificate.comap_ideal`: the basis elements in the last `m` variables generate the ideal of the
  elements in these variables (the elimination ideal).
* `Certificate.notMem_ideal`: a nonzero polynomial whose leading monomial no leading monomial of the
  basis divides is not in the ideal.
* `Certificate.toRat_notMem_ideal`: a nonzero remainder of a division by the basis is not in the
  ideal.

## Implementation notes

`isGroebner` does not divide the S-polynomial of every pair. An `Edge` proves that one S-polynomial
reduces to zero, and for each pair of the basis `paths` has a chain of edges and of pairs with
coprime leading monomials (`CAS.Polynomial.Buchberger`, the product and the chain criterion). A
kernel check compares leading monomials by their numbers at the point, which are in lexicographic
order.

## References

* Bruno Buchberger, "A criterion for detecting unnecessary reductions in the construction of
  Gröbner-bases", *Symbolic and Algebraic Computation* (EUROSAM 1979), Lecture Notes in Computer
  Science 72, Springer, 1979, pp. 3-21, <https://doi.org/10.1007/3-540-09519-5_52>. The product
  and the chain criterion.
* David A. Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th edition,
  Springer, 2015, <https://doi.org/10.1007/978-3-319-16721-3>. Chapters 2 and 3.
-/

@[expose] public section

open scoped MonomialOrder

namespace CAS.Polynomial.IntegerPoint

/-! ## The certificate and its checks -/

/-- The certificate that the S-polynomial of two basis elements reduces to zero: the multiples
`a * x ^ u * h₁` and `b * x ^ v * h₂` with the least common multiple of the two leading monomials as
leading monomial, and `rows` add up to zero. -/
structure Edge where
  /-- The index of `h₁`. -/
  first : ℕ
  /-- The index of `h₂`. -/
  second : ℕ
  /-- The coefficient of the multiple of `h₁`. -/
  a : ℤ
  /-- The coefficient of the multiple of `h₂`. -/
  b : ℤ
  /-- The rest of the combination, in basis elements. -/
  rows : List Row

/-- A Gröbner basis of the ideal of some input polynomials with integer coefficients. -/
structure Certificate where
  /-- The point at which the identities are checked. -/
  point : Point
  /-- The polynomials: the inputs, followed by those derived from them. -/
  polys : List Terms
  /-- The number of inputs. -/
  inputs : ℕ
  /-- For each derived polynomial `h`, a number `d ≠ 0` and earlier polynomials with
  `d * h + ∑ q * hₗ = 0`. -/
  derivations : List (ℤ × List Row)
  /-- The indices of the elements of the basis. -/
  basis : List ℕ
  /-- For each input `f`, a number `d ≠ 0` and basis elements with `d * f + ∑ q * hₗ = 0`. -/
  reductions : List (ℤ × List Row)
  /-- Pairs of basis elements whose S-polynomials reduce to zero. -/
  edges : List Edge
  /-- For the pairs `i < j` of the basis, in lexicographic order, the inner points of a chain from
  `i` to `j` of edges and of pairs with coprime leading monomials. -/
  paths : List (List ℕ)

/-- The first term, `(0, [])` for the zero polynomial. -/
def headTerm (p : Terms) : ℤ × List ℕ := p.headD (0, [])

/-- Whether two monomials have no variable in common. -/
def coprime : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => (Nat.beq a 0 || Nat.beq b 0) && coprime as bs
  | _, _ => true

namespace Certificate

variable (c : Certificate)

/-- The polynomial with index `l`. -/
def poly (l : ℕ) : Terms := c.polys.getD l []

/-- The exponents of the first term of the polynomial with index `l`. -/
def lead (l : ℕ) : List ℕ := (headTerm (c.poly l)).2

/-- A constant as a cofactor. -/
def constant (a : ℤ) : Terms := [(a, c.point.left.map fun _ ↦ 0)]

/-- Whether the polynomials are in `n` variables and the point fits them. -/
def isValid (n : ℕ) : Bool :=
  Nat.beq c.point.left.length n && Nat.beq c.point.right.length n && c.point.fits c.polys

/-- The checks of the derived polynomials with indices `k`, `k + 1`, …. -/
def derives : ℕ → List (ℤ × List Row) → Bool
  | _, [] => true
  | k, d :: ds => d.1 != 0 && d.2.all (fun r ↦ Nat.blt r.2 k) &&
      c.point.vanishes c.polys ((c.constant d.1, k) :: d.2) && derives (k + 1) ds

/-- The checks of the inputs with indices `k`, `k + 1`, …. -/
def reduces : ℕ → List (ℤ × List Row) → Bool
  | _, [] => true
  | k, d :: ds => d.1 != 0 && d.2.all (fun r ↦ c.basis.contains r.2) &&
      c.point.vanishes c.polys ((c.constant d.1, k) :: d.2) && reduces (k + 1) ds

/-- The check that the basis generates the ideal of the inputs. -/
def spans : Bool :=
  Nat.beq (c.inputs + c.derivations.length) c.polys.length &&
    c.basis.all (fun l ↦ Nat.blt l c.polys.length) && c.derives c.inputs c.derivations &&
    Nat.beq c.reductions.length c.inputs && c.reduces 0 c.reductions

/-- Whether the first term leads: its coefficient is not zero, and the numbers of the other
monomials are smaller than its number. -/
def leads : Terms → Bool
  | [] => true
  | t :: rest => t.1 != 0 && rest.all fun s ↦
      Nat.blt (dot c.point.weights s.2) (dot c.point.weights t.2)

/-- The check of an edge. -/
def edgeHolds (e : Edge) : Bool :=
  let ei := c.lead e.first
  let ej := c.lead e.second
  let L := List.zipWith max ei ej
  e.a != 0 && (headTerm (c.poly e.first)).1 != 0 && (headTerm (c.poly e.second)).1 != 0 &&
    e.a * (headTerm (c.poly e.first)).1 + e.b * (headTerm (c.poly e.second)).1 == 0 &&
    c.point.vanishes c.polys (([(e.a, List.zipWith (· - ·) L ei)], e.first) ::
      ([(e.b, List.zipWith (· - ·) L ej)], e.second) :: e.rows) &&
    e.rows.all fun r ↦ c.basis.contains r.2 && r.1.all fun t ↦
      Nat.blt (dot c.point.weights t.2 + dot c.point.weights (c.lead r.2))
        (dot c.point.weights L)

/-- Whether a pair is coprime or an edge. -/
def step (i j : ℕ) : Bool :=
  coprime (c.lead i) (c.lead j) || c.edges.any fun e ↦
    (Nat.beq e.first i && Nat.beq e.second j) || (Nat.beq e.first j && Nat.beq e.second i)

/-- Whether the points of a list join `i` to `j`, each with a leading monomial that divides the one
with exponents `L`. -/
def joins (L : List ℕ) (j : ℕ) : ℕ → List ℕ → Bool
  | i, [] => c.step i j
  | i, k :: ks => c.basis.contains k && (headTerm (c.poly k)).1 != 0 && within (c.lead k) L &&
      c.step i k && joins L j k ks

/-- The check of a pair with the inner points of its chain. -/
def pairHolds (i j : ℕ) : List ℕ → Bool
  | [] => c.step i j
  | k :: ks => (headTerm (c.poly i)).1 != 0 && (headTerm (c.poly j)).1 != 0 &&
      c.joins (List.zipWith max (c.lead i) (c.lead j)) j i (k :: ks)

/-- The checks of the pairs of `i` with the indices of a list; the paths that are left. -/
def pairsWith (i : ℕ) : List ℕ → List (List ℕ) → Option (List (List ℕ))
  | [], ps => some ps
  | _ :: _, [] => none
  | j :: js, p :: ps =>
      if c.pairHolds i j p then pairsWith i js ps else none

/-- The checks of all pairs of a list. -/
def pairs : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | i :: is, ps => match c.pairsWith i is ps with
    | some ps => pairs is ps
    | none => false

/-- The check that the basis is a Gröbner basis for the lexicographic order. -/
def isGroebner : Bool :=
  c.basis.all (fun l ↦ c.leads (c.poly l)) && c.edges.all c.edgeHolds && c.pairs c.basis c.paths

end Certificate

/-! ## Correctness -/

/-- The polynomial of a list of terms, with rational coefficients. -/
noncomputable def toRat (n : ℕ) (p : Terms) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (toMvPolynomial n p)

/-- The empty list is the zero polynomial. -/
@[simp] theorem toRat_nil (n : ℕ) : toRat n [] = 0 := by simp [toRat]

/-- The first term is added to the polynomial of the others. -/
@[simp] theorem toRat_cons (n : ℕ) (t : ℤ × List ℕ) (p : Terms) :
    toRat n (t :: p) = MvPolynomial.monomial (exponents n t.2) (t.1 : ℚ) + toRat n p := by
  simp [toRat]

private theorem exists_of_mem_support_toRat {n : ℕ} {p : Terms} {s : Fin n →₀ ℕ}
    (hs : s ∈ (toRat n p).support) : ∃ t ∈ p, exponents n t.2 = s := by
  classical
  induction p with
  | nil => simp at hs
  | cons t p ih =>
    rw [toRat_cons] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact ⟨t, List.mem_cons_self,
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)).symm⟩
    · obtain ⟨u, hu, rfl⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩

private theorem exponents_zipWith {n : ℕ} (f : ℕ → ℕ → ℕ) (hf : f 0 0 = 0) {a b : List ℕ}
    (h : a.length = b.length) (i : Fin n) :
    (List.zipWith f a b).getD i 0 = f (a.getD i 0) (b.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hi : (i : ℕ) < a.length
  · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [List.getElem?_eq_none (not_lt.mp hi), List.getElem?_eq_none (h ▸ not_lt.mp hi), hf]

namespace Certificate

variable {c : Certificate} {n : ℕ}

/-- The polynomial with index `l`, with rational coefficients. -/
noncomputable def polynomial (c : Certificate) (n l : ℕ) : MvPolynomial (Fin n) ℚ :=
  toRat n (c.poly l)

/-- The ideal of the inputs. -/
noncomputable def ideal (c : Certificate) (n : ℕ) : Ideal (MvPolynomial (Fin n) ℚ) :=
  Ideal.span {f | f ∈ (List.range c.inputs).map (c.polynomial n)}

private theorem lengths (h : c.isValid n = true) :
    c.point.left.length = n ∧ c.point.right.length = n ∧ c.point.fits c.polys = true := by
  simp only [isValid, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, h.2⟩

private theorem sum_eq_zero (h : c.isValid n = true) {rows : List Row}
    (hr : c.point.vanishes c.polys rows = true) :
    (rows.map fun r ↦ toRat n r.1 * c.polynomial n r.2).sum = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := lengths h
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ))
    (Point.sum_eq_zero_of_vanishes h₃ (h₁.trans h₂.symm) hr n)
  rw [map_list_sum, map_zero, List.map_map] at this
  simpa [Function.comp_def, polynomial, toRat, poly] using this

private theorem toRat_constant (c : Certificate) (n : ℕ) (a : ℤ) :
    toRat n (c.constant a) = MvPolynomial.C (a : ℚ) := by
  rw [constant, toRat_cons, toRat_nil, add_zero, List.map_const', exponents_replicate_zero,
    MvPolynomial.C_apply]

/-- From an identity `d * h + ∑ q * hₗ = 0` with `d ≠ 0`: an ideal that contains the `hₗ` contains
`h`. -/
private theorem mem_of_vanishes (h : c.isValid n = true) {I : Ideal (MvPolynomial (Fin n) ℚ)}
    {d : ℤ} (hd : d ≠ 0) {k : ℕ} {rows : List Row}
    (hr : c.point.vanishes c.polys ((c.constant d, k) :: rows) = true)
    (hI : ∀ r ∈ rows, c.polynomial n r.2 ∈ I) : c.polynomial n k ∈ I := by
  have hsum := sum_eq_zero h hr
  rw [List.map_cons, List.sum_cons, toRat_constant] at hsum
  have hmem : MvPolynomial.C (d : ℚ) * c.polynomial n k ∈ I := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    refine I.neg_mem (list_sum_mem fun p hp ↦ ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact I.mul_mem_left _ (hI r hr)
  have := I.mul_mem_left (MvPolynomial.C (d : ℚ)⁻¹) hmem
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hd), map_one, one_mul] at this

private theorem mem_of_derives (h : c.isValid n = true) {I : Ideal (MvPolynomial (Fin n) ℚ)} :
    ∀ (ds : List (ℤ × List Row)) (k : ℕ), c.derives k ds = true →
      (∀ l < k, c.polynomial n l ∈ I) → ∀ l < k + ds.length, c.polynomial n l ∈ I
  | [], _, _, hk, l, hl => hk l hl
  | d :: ds, k, hd, hk, l, hl => by
    simp only [derives, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hd0, hrows⟩, hv⟩, hds⟩ := hd
    refine mem_of_derives h ds (k + 1) hds (fun l hl ↦ ?_) l (by simp at hl; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact hk l hl
    · exact mem_of_vanishes h hd0 hv fun r hr ↦ hk _ (Nat.le_of_ble_eq_true (hrows r hr))

private theorem mem_of_reduces (h : c.isValid n = true) {I : Ideal (MvPolynomial (Fin n) ℚ)}
    (hI : ∀ l ∈ c.basis, c.polynomial n l ∈ I) :
    ∀ (ds : List (ℤ × List Row)) (k : ℕ), c.reduces k ds = true →
      ∀ l, k ≤ l → l < k + ds.length → c.polynomial n l ∈ I
  | [], _, _, l, h₁, h₂ => absurd h₂ (by simpa using h₁)
  | d :: ds, k, hd, l, h₁, h₂ => by
    simp only [reduces, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hd0, hrows⟩, hv⟩, hds⟩ := hd
    rcases h₁.eq_or_lt with rfl | h₁
    · exact mem_of_vanishes h hd0 hv fun r hr ↦ hI _ (List.contains_iff_mem.mp (hrows r hr))
    · exact mem_of_reduces h hI ds (k + 1) hds l h₁ (by simp at h₂; omega)

/-- The basis generates the ideal of the inputs. -/
theorem ideal_eq_span (h : c.isValid n = true) (hs : c.spans = true) :
    c.ideal n = Ideal.span {f | f ∈ c.basis.map (c.polynomial n)} := by
  simp only [spans, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hlen, hbasis⟩, hd⟩, hrl⟩, hr⟩ := hs
  replace hlen := Nat.eq_of_beq_eq_true hlen
  replace hrl := Nat.eq_of_beq_eq_true hrl
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact mem_of_reduces h (fun l hl ↦ Ideal.subset_span (List.mem_map_of_mem hl)) _ 0 hr i
      (Nat.zero_le _) (by rw [hrl, zero_add]; exact List.mem_range.mp hi)
  · rintro _ hf
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
    exact mem_of_derives h _ _ hd (fun i hi ↦ Ideal.subset_span
      (List.mem_map_of_mem (List.mem_range.mpr hi))) l
      (hlen ▸ Nat.le_of_ble_eq_true (hbasis l hl))

/-! ### The Gröbner property -/

private theorem within_right (h : c.isValid n = true) {l : ℕ} {t : ℤ × List ℕ}
    (ht : t ∈ c.poly l) : within t.2 c.point.right = true :=
  Point.within_of_fits (lengths h).2.2 ht

/-- The monomials of the polynomials are in `n` variables. -/
theorem length_eq_of_mem (h : c.isValid n = true) {l : ℕ} {t : ℤ × List ℕ}
    (ht : t ∈ c.poly l) : t.2.length = n :=
  (length_eq_of_within (within_right h ht)).trans (lengths h).2.1

/-- The polynomials of the certificate that are inputs. -/
def given (c : Certificate) : List Terms := c.polys.take c.inputs

/-- The ideal of the certificate is generated by the inputs. -/
theorem ideal_eq_span_given (c : Certificate) (n : ℕ) (hs : c.spans = true) :
    c.ideal n = Ideal.span {f | f ∈ c.given.map (toRat n)} := by
  simp only [spans, Bool.and_eq_true] at hs
  have hlen := Nat.eq_of_beq_eq_true hs.1.1.1.1
  have : c.given.map (toRat n) = (List.range c.inputs).map (c.polynomial n) := by
    refine List.ext_getElem (by simp [given]; omega) fun i h₁ h₂ ↦ ?_
    simp only [List.length_map, List.length_range] at h₂
    simp [given, polynomial, poly, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < c.polys.length by omega)]
  rw [ideal, this]

/-- The monomials of the inputs are in `n` variables. -/
theorem length_of_mem_given {n : ℕ} (h : c.isValid n = true) {p : Terms}
    (hp : p ∈ c.given) : ∀ t ∈ p, t.2.length = n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  simp only [given, List.length_take, lt_min_iff] at hi
  intro t ht
  refine length_eq_of_mem h (l := i) ?_
  rw [poly, List.getD_eq_getElem _ _ hi.2]
  simpa [given] using ht

private theorem within_sum : ∀ {a l r : List ℕ}, l.length = r.length → within a r = true →
    within a (List.zipWith (· + ·) l r) = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, hl, h => by
    simp only [within, Bool.and_eq_true, List.zipWith_cons_cons] at h ⊢
    exact ⟨Nat.ble_eq_true_of_le ((Nat.le_of_ble_eq_true h.1).trans (Nat.le_add_left _ _)),
      within_sum (by simpa using hl) h.2⟩
  | [], _, _ :: _, _, h => by simp [within] at h
  | _ :: _, _, [], _, h => by simp [within] at h
  | [], _ :: _, [], hl, _ => by simp at hl
  | _ :: _, [], _ :: _, hl, _ => by simp at hl

private theorem lt_of_dot_lt (h : c.isValid n = true) {a b : List ℕ}
    (ha : within a (List.zipWith (· + ·) c.point.left c.point.right) = true)
    (hb : within b (List.zipWith (· + ·) c.point.left c.point.right) = true)
    (hlt : dot c.point.weights a < dot c.point.weights b) :
    MonomialOrder.lex.toSyn (exponents n a) < MonomialOrder.lex.toSyn (exponents n b) := by
  obtain ⟨h₁, h₂, h₃⟩ := lengths h
  exact Point.lex_lt_of_dot_lt h₃ h₁ h₂ ha hb hlt

/-- The first term of a polynomial that passes `leads` has its degree and its leading
coefficient. -/
theorem degree_polynomial (h : c.isValid n = true) {l : ℕ}
    (hl : c.leads (c.poly l) = true) :
    MonomialOrder.lex.degree (c.polynomial n l) = exponents n (c.lead l) ∧
      MonomialOrder.lex.leadingCoeff (c.polynomial n l) = ((headTerm (c.poly l)).1 : ℚ) := by
  obtain ⟨h₁, h₂, h₃⟩ := lengths h
  have hw := fun t ↦ within_right (n := n) h (l := l) (t := t)
  unfold polynomial lead
  revert hl hw
  cases c.poly l with
  | nil =>
    intro _ _
    refine ⟨?_, by simp [headTerm]⟩
    ext i
    simp [headTerm]
  | cons t rest =>
    intro hl hw
    simp only [leads, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hl
    obtain ⟨ht, hall⟩ := hl
    have ht' : (t.1 : ℚ) ≠ 0 := by exact_mod_cast ht
    classical
    have hM : MonomialOrder.lex.degree (MvPolynomial.monomial (exponents n t.2) (t.1 : ℚ)) =
        exponents n t.2 := by
      rw [MonomialOrder.degree_monomial, ite_eq_right ht']
    rw [toRat_cons]
    by_cases h0 : toRat n rest = 0
    · rw [h0, add_zero, hM, MonomialOrder.leadingCoeff_monomial]
      exact ⟨rfl, rfl⟩
    · have hlt : MonomialOrder.lex.degree (toRat n rest) ≺[MonomialOrder.lex]
          MonomialOrder.lex.degree (MvPolynomial.monomial (exponents n t.2) (t.1 : ℚ)) := by
        obtain ⟨s, hs, hseq⟩ :=
          exists_of_mem_support_toRat (MonomialOrder.lex.degree_mem_support h0)
        rw [hM, ← hseq]
        exact lt_of_dot_lt h
          (within_sum (h₁.trans h₂.symm) (hw s (List.mem_cons_of_mem _ hs)))
          (within_sum (h₁.trans h₂.symm) (hw t List.mem_cons_self))
          (Nat.le_of_ble_eq_true (hall s hs))
      rw [MonomialOrder.degree_add_of_lt hlt, MonomialOrder.leadingCoeff_add_of_lt hlt, hM,
        MonomialOrder.leadingCoeff_monomial]
      exact ⟨rfl, rfl⟩

/-- The elements of the basis as a family. -/
private noncomputable abbrev family (c : Certificate) (n : ℕ) (l : {l // l ∈ c.basis}) :
    MvPolynomial (Fin n) ℚ :=
  c.polynomial n l

private theorem length_lead (h : c.isValid n = true) {l : ℕ}
    (hl : (headTerm (c.poly l)).1 ≠ 0) : (c.lead l).length = n ∧
      within (c.lead l) c.point.right = true := by
  have hw := fun t ↦ within_right (n := n) h (l := l) (t := t)
  unfold lead
  revert hl hw
  cases c.poly l with
  | nil => exact fun hl ↦ absurd rfl hl
  | cons t rest =>
    intro _ hw
    have := hw t List.mem_cons_self
    exact ⟨(length_eq_of_within this).trans (lengths h).2.1, this⟩

private theorem exponents_max {a b : List ℕ} (h : a.length = b.length) :
    exponents n (List.zipWith max a b) = exponents n a ⊔ exponents n b := by
  ext i
  rw [Finsupp.sup_apply]
  exact exponents_zipWith max rfl h i

private theorem exponents_sub {a b : List ℕ} (h : a.length = b.length) :
    exponents n (List.zipWith (· - ·) a b) = exponents n a - exponents n b := by
  ext i
  rw [Finsupp.tsub_apply]
  exact exponents_zipWith (· - ·) rfl h i

private theorem within_max : ∀ {a b r : List ℕ}, within a r = true → within b r = true →
    within (List.zipWith max a b) r = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, h' => by
    simp only [within, Bool.and_eq_true, List.zipWith_cons_cons] at h h' ⊢
    exact ⟨Nat.ble_eq_true_of_le (max_le (Nat.le_of_ble_eq_true h.1)
      (Nat.le_of_ble_eq_true h'.1)), within_max h.2 h'.2⟩
  | [], _ :: _, [], _, h => by simp [within] at h
  | [], _, _ :: _, h, _ => by simp [within] at h
  | _ :: _, _, [], h, _ => by simp [within] at h
  | _ :: _, [], _ :: _, _, h => by simp [within] at h

private theorem disjoint_of_coprime : ∀ {a b : List ℕ}, coprime a b = true →
    ∀ i, a.getD i 0 = 0 ∨ b.getD i 0 = 0
  | [], _, _, _ => .inl (by simp)
  | _ :: _, [], _, _ => .inr (by simp)
  | x :: a, y :: b, h, i => by
    simp only [coprime, Bool.and_eq_true, Bool.or_eq_true] at h
    cases i with
    | zero => simpa using h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    | succ i => simpa using disjoint_of_coprime h.2 i

open Buchberger in
private theorem pairReduces_of_edge (h : c.isValid n = true)
    (hl : ∀ l ∈ c.basis, c.leads (c.poly l) = true) {e : Edge} (he : c.edgeHolds e = true)
    (h₁ : e.first ∈ c.basis) (h₂ : e.second ∈ c.basis) :
    PairReduces MonomialOrder.lex (c.family n) ⟨e.first, h₁⟩ ⟨e.second, h₂⟩ := by
  simp only [edgeHolds, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨⟨ha, hi⟩, hj⟩, hab⟩, hv⟩, hrows⟩ := he
  obtain ⟨li, wi⟩ := length_lead h hi
  obtain ⟨lj, wj⟩ := length_lead h hj
  obtain ⟨di, ci⟩ := degree_polynomial h (hl _ h₁)
  obtain ⟨dj, cj⟩ := degree_polynomial h (hl _ h₂)
  have hL : (List.zipWith max (c.lead e.first) (c.lead e.second)).length = n := by
    rw [List.length_zipWith, li, lj, min_self]
  have hδ := exponents_max (n := n) (li.trans lj.symm)
  have hsum := sum_eq_zero h hv
  simp only [List.map_cons, List.sum_cons, toRat_cons, toRat_nil, add_zero] at hsum
  rw [exponents_sub (hL.trans li.symm), exponents_sub (hL.trans lj.symm), hδ, ← di, ← dj,
    ← add_assoc] at hsum
  refine PairReduces.of_identity (a := (e.a : ℚ)) (b := (e.b : ℚ)) (by exact_mod_cast ha) ?_ hsum ?_
  · rw [ci, cj]
    exact_mod_cast hab
  · rw [di, dj, ← hδ]
    have hq : ∀ r ∈ e.rows, ∀ t ∈ r.1, within t.2 c.point.left = true := by
      simp only [Point.vanishes, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hv
      exact fun r hr t ht ↦ hv.1.1.2.2 r hr t ht
    clear hsum hv
    generalize e.rows = rows at hrows hq
    induction rows with
    | nil => exact CombinationBelow.zero _ _ _
    | cons r rows ih =>
      rw [List.map_cons, List.sum_cons]
      refine CombinationBelow.add ?_ (ih (fun r hr ↦ hrows r (List.mem_cons_of_mem _ hr))
        fun r hr ↦ hq r (List.mem_cons_of_mem _ hr))
      obtain ⟨hr, ht⟩ := hrows r List.mem_cons_self
      have hr := List.contains_iff_mem.mp hr
      by_cases h0 : (headTerm (c.poly r.2)).1 = 0
      · -- Only the zero polynomial has no first term.
        have hnil : c.poly r.2 = [] := by
          have := hl _ hr
          revert this h0
          cases c.poly r.2 with
          | nil => exact fun _ _ ↦ rfl
          | cons t p =>
            intro h0 hl
            simp only [leads, Bool.and_eq_true, bne_iff_ne] at hl
            exact absurd h0 hl.1
        rw [polynomial, hnil, toRat_nil, mul_zero]
        exact CombinationBelow.zero _ _ _
      refine CombinationBelow.mul (l := (⟨r.2, hr⟩ : {l // l ∈ c.basis})) fun s hs ↦ ?_
      obtain ⟨t, htr, rfl⟩ := exists_of_mem_support_toRat hs
      have hwt := hq r List.mem_cons_self t htr
      have hlt := Nat.le_of_ble_eq_true (ht t htr)
      obtain ⟨n₁, n₂, -⟩ := lengths h
      rw [show MonomialOrder.lex.degree (c.family n ⟨r.2, hr⟩) = _ from
        (degree_polynomial h (hl _ hr)).1]
      obtain ⟨lr, wr⟩ := length_lead h h0
      have hlen : t.2.length = (c.lead r.2).length :=
        (length_eq_of_within hwt).trans (n₁.trans lr.symm)
      have hadd : exponents n (List.zipWith (· + ·) t.2 (c.lead r.2)) =
          exponents n t.2 + exponents n (c.lead r.2) := by
        ext i
        rw [add_apply]
        exact exponents_zipWith (· + ·) rfl hlen i
      rw [← hadd]
      refine lt_of_dot_lt h (within_zipWith_add hwt wr (n₁.trans n₂.symm))
        (within_sum (n₁.trans n₂.symm) (within_max wi wj)) ?_
      rw [dot_zipWith_add _ hlen]
      exact hlt

open Buchberger in
private theorem pairReduces_of_step (h : c.isValid n = true)
    (hl : ∀ l ∈ c.basis, c.leads (c.poly l) = true) (he : ∀ e ∈ c.edges, c.edgeHolds e = true)
    {i j : ℕ} (hi : i ∈ c.basis) (hj : j ∈ c.basis) (hs : c.step i j = true) :
    PairReduces MonomialOrder.lex (c.family n) ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hs
  rcases hs with hs | ⟨e, hmem, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · refine PairReduces.of_disjoint ?_
    rw [(degree_polynomial h (hl _ hi)).1, (degree_polynomial h (hl _ hj)).1, disjoint_iff]
    change _ = (0 : Fin n →₀ ℕ)
    ext a
    rw [Finsupp.inf_apply, exponents_apply, exponents_apply, zero_apply]
    rcases disjoint_of_coprime hs a with h0 | h0 <;> rw [h0] <;> simp
  · obtain rfl := Nat.eq_of_beq_eq_true h₁
    obtain rfl := Nat.eq_of_beq_eq_true h₂
    exact pairReduces_of_edge h hl (he e hmem) hi hj
  · obtain rfl := Nat.eq_of_beq_eq_true h₁
    obtain rfl := Nat.eq_of_beq_eq_true h₂
    exact (pairReduces_of_edge h hl (he e hmem) hj hi).symm

private theorem exponents_le_of_within {a b : List ℕ} (h : within a b = true) :
    exponents n a ≤ exponents n b := fun i ↦ getD_le_of_within h i

open Buchberger in
private theorem pairReducesAt_of_joins (h : c.isValid n = true)
    (hl : ∀ l ∈ c.basis, c.leads (c.poly l) = true) (he : ∀ e ∈ c.edges, c.edgeHolds e = true)
    {L : List ℕ} {j : ℕ} (hj : j ∈ c.basis)
    (hjL : MonomialOrder.lex.degree (c.polynomial n j) ≤ exponents n L) :
    ∀ (ks : List ℕ) (i : ℕ) (hi : i ∈ c.basis),
      MonomialOrder.lex.degree (c.polynomial n i) ≤ exponents n L → c.joins L j i ks = true →
        PairReducesAt MonomialOrder.lex (c.family n) (exponents n L) ⟨i, hi⟩ ⟨j, hj⟩
  | [], i, hi, hiL, hs => (pairReduces_of_step h hl he hi hj hs).at hiL hjL
  | k :: ks, i, hi, hiL, hs => by
    simp only [joins, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨⟨⟨⟨hk, hk0⟩, hkL⟩, hik⟩, hs⟩ := hs
    have hk := List.contains_iff_mem.mp hk
    have hdeg := degree_polynomial h (hl _ hk)
    have hkL : MonomialOrder.lex.degree (c.polynomial n k) ≤ exponents n L :=
      hdeg.1.trans_le (exponents_le_of_within hkL)
    refine PairReducesAt.trans (k := ⟨k, hk⟩)
      ((pairReduces_of_step h hl he hi hk hik).at hiL hkL)
      (pairReducesAt_of_joins h hl he hj hjL ks k hk hkL hs) fun h0 ↦ hk0 ?_
    have : MonomialOrder.lex.leadingCoeff (c.polynomial n k) = 0 := by
      rw [show c.polynomial n k = 0 from h0, MonomialOrder.leadingCoeff_zero]
    rw [hdeg.2] at this
    exact_mod_cast this

open Buchberger in
private theorem pairReduces_of_pairHolds (h : c.isValid n = true)
    (hl : ∀ l ∈ c.basis, c.leads (c.poly l) = true) (he : ∀ e ∈ c.edges, c.edgeHolds e = true)
    {i j : ℕ} (hi : i ∈ c.basis) (hj : j ∈ c.basis) {p : List ℕ} (hp : c.pairHolds i j p = true) :
    PairReduces MonomialOrder.lex (c.family n) ⟨i, hi⟩ ⟨j, hj⟩ := by
  cases p with
  | nil => exact pairReduces_of_step h hl he hi hj hp
  | cons k ks =>
    simp only [pairHolds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    obtain ⟨⟨hi0, hj0⟩, hp⟩ := hp
    have hδ := exponents_max (n := n) ((length_lead h hi0).1.trans (length_lead h hj0).1.symm)
    rw [← (degree_polynomial h (hl _ hi)).1, ← (degree_polynomial h (hl _ hj)).1] at hδ
    refine pairReducesAt_sup_iff.mp ?_
    have := pairReducesAt_of_joins h hl he hj (hδ ▸ le_sup_right) (k :: ks) i hi
      (hδ ▸ le_sup_left) hp
    rwa [hδ] at this

private theorem pairs_spec {R : ℕ → ℕ → Prop} (hR : ∀ i j p, i ∈ c.basis → j ∈ c.basis →
    c.pairHolds i j p = true → R i j) : ∀ (l : List ℕ) (ps : List (List ℕ)), l ⊆ c.basis →
      c.pairs l ps = true → l.Pairwise R
  | [], _, _, _ => List.Pairwise.nil
  | i :: is, ps, hsub, h => by
    have hwith : ∀ (js : List ℕ) (ps ps' : List (List ℕ)), js ⊆ c.basis →
        c.pairsWith i js ps = some ps' → ∀ j ∈ js, R i j := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        intro ps ps' hjs h
        cases ps with
        | nil => simp [pairsWith] at h
        | cons p ps =>
          rw [pairsWith] at h
          split at h
          · next hp =>
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hR i a p (hsub List.mem_cons_self) (hjs List.mem_cons_self) hp
            · exact ih ps ps' (fun a ha ↦ hjs (List.mem_cons_of_mem _ ha)) h a ha
          · exact absurd h (by simp)
    rw [pairs] at h
    split at h
    · next ps' hps =>
      have hsub' : is ⊆ c.basis := fun a ha ↦ hsub (List.mem_cons_of_mem _ ha)
      exact List.Pairwise.cons (hwith is ps ps' hsub' hps) (pairs_spec hR is ps' hsub' h)
    · exact absurd h (by simp)

open Buchberger in
/-- The Gröbner property: the leading monomial of every nonzero element of the ideal of the basis is
divisible by the leading monomial of a nonzero element of the basis. -/
theorem exists_degree_le (h : c.isValid n = true) (hg : c.isGroebner = true)
    {p : MvPolynomial (Fin n) ℚ}
    (hp : p ∈ Ideal.span {f | f ∈ c.basis.map (c.polynomial n)}) (hp0 : p ≠ 0) :
    ∃ l ∈ c.basis, c.polynomial n l ≠ 0 ∧
      MonomialOrder.lex.degree (c.polynomial n l) ≤ MonomialOrder.lex.degree p := by
  simp only [isGroebner, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨⟨hl, he⟩, hpairs⟩ := hg
  let _ : Fintype {l // l ∈ c.basis} := List.Subtype.fintype _
  have hR := pairs_spec (c := c) (R := fun i j ↦ ∀ (hi : i ∈ c.basis) (hj : j ∈ c.basis),
    PairReduces MonomialOrder.lex (c.family n) ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i j p _ _ hp hi hj ↦ pairReduces_of_pairHolds h hl he hi hj hp) c.basis c.paths
    (List.Subset.refl _) hpairs
  have : Std.Symm fun i j ↦ ∀ (hi : i ∈ c.basis) (hj : j ∈ c.basis),
      PairReduces MonomialOrder.lex (c.family n) ⟨i, hi⟩ ⟨j, hj⟩ :=
    ⟨fun i j h hj hi ↦ (h hi hj).symm⟩
  have hall := List.Pairwise.forall_of_forall (fun i _ _ _ ↦ PairReduces.refl _ _ _) hR
  have hrange : Set.range (c.family n) = {f | f ∈ c.basis.map (c.polynomial n)} := by
    ext f
    simp [family]
  rw [← hrange] at hp
  obtain ⟨⟨l, hl⟩, h0, hle⟩ := exists_degree_le_of_pairReduces
    (fun i j ↦ hall i.property j.property i.property j.property) hp hp0
  exact ⟨l, hl, h0, hle⟩

/-! ### Polynomials outside the ideal -/

/-- Whether no leading monomial of the basis divides the monomial with exponents `es`. -/
def isStandard (c : Certificate) (es : List ℕ) : Bool :=
  c.basis.all fun l ↦ !within (c.lead l) es

private theorem within_of_le : ∀ {a b : List ℕ}, a.length = b.length →
    (∀ i, a.getD i 0 ≤ b.getD i 0) → within a b = true
  | [], [], _, _ => rfl
  | e :: a, d :: b, hl, h => by
    rw [within, Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (by simpa using h 0),
      within_of_le (by simpa using hl) fun i ↦ by simpa using h (i + 1)⟩

/-- A nonzero polynomial whose leading monomial no leading monomial of the basis divides is not in
the ideal. -/
theorem notMem_ideal (h : c.isValid n = true) (hs : c.spans = true) (hg : c.isGroebner = true)
    {p : MvPolynomial (Fin n) ℚ} (hp0 : p ≠ 0) {es : List ℕ} (hes : es.length = n)
    (hp : MonomialOrder.lex.degree p = exponents n es) (hc : c.isStandard es = true) :
    p ∉ c.ideal n := by
  intro hmem
  rw [ideal_eq_span h hs] at hmem
  obtain ⟨l, hl, hl0, hle⟩ := exists_degree_le h hg hmem hp0
  have hleads : c.leads (c.poly l) = true := by
    simp only [isGroebner, Bool.and_eq_true, List.all_eq_true] at hg
    exact hg.1.1 l hl
  have hdeg := degree_polynomial h hleads
  have h0 : (headTerm (c.poly l)).1 ≠ 0 := by
    intro h0
    refine MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hl0 ?_
    rw [hdeg.2, h0, Int.cast_zero]
  have hlen := (length_lead h h0).1
  rw [hdeg.1, hp] at hle
  have hw : within (c.lead l) es = true := by
    refine within_of_le (hlen.trans hes.symm) fun i ↦ ?_
    by_cases hi : i < n
    · exact hle ⟨i, hi⟩
    · rw [List.getD_eq_default _ _ (hlen.trans_le (not_lt.mp hi))]
      exact Nat.zero_le _
  simpa [hw] using List.all_eq_true.mp hc l hl

/-- Whether a polynomial in `n` variables is a nonzero remainder of a division by the basis: its
first coefficient is not zero, no other term has the exponents of the first one, and no leading
monomial of the basis divides a term. -/
def isRemainder (c : Certificate) (n : ℕ) : Terms → Bool
  | [] => false
  | t :: p => t.1 != 0 && p.all (fun s ↦ !decide (s.2 = t.2)) &&
      (t :: p).all fun s ↦ Nat.beq s.2.length n && c.isStandard s.2

private theorem eq_of_exponents_eq {a b : List ℕ} (ha : a.length = n) (hb : b.length = n)
    (h : exponents n a = exponents n b) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun i h₁ h₂ ↦ ?_
  have := DFunLike.congr_fun h ⟨i, ha ▸ h₁⟩
  rw [exponents_apply, exponents_apply] at this
  rwa [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂]

/-- A nonzero remainder of a division by the basis is not in the ideal. -/
theorem toRat_notMem_ideal (h : c.isValid n = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) {p : Terms} (hp : c.isRemainder n p = true) :
    toRat n p ∉ c.ideal n := by
  cases p with
  | nil => simp [isRemainder] at hp
  | cons t p =>
    simp only [isRemainder, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    obtain ⟨⟨ht, hne⟩, hall⟩ := hp
    have hlen (s) (hs : s ∈ t :: p) : s.2.length = n := Nat.eq_of_beq_eq_true (hall s hs).1
    have h0 : toRat n (t :: p) ≠ 0 := by
      refine MvPolynomial.ne_zero_iff.mpr ⟨exponents n t.2, ?_⟩
      have : (toRat n p).coeff (exponents n t.2) = 0 := by
        by_contra hc
        obtain ⟨s, hs, he⟩ := exists_of_mem_support_toRat (MvPolynomial.mem_support_iff.mpr hc)
        exact hne s hs (eq_of_exponents_eq (hlen s (List.mem_cons_of_mem _ hs))
          (hlen t List.mem_cons_self) he)
      rw [toRat_cons, show ∀ a b : MvPolynomial (Fin n) ℚ, ∀ v, (a + b).coeff v =
        a.coeff v + b.coeff v from fun a b v ↦ by simp, this, add_zero, MvPolynomial.coeff_monomial,
        ite_eq_left rfl]
      exact Int.cast_ne_zero.mpr ht
    obtain ⟨s, hs', he⟩ := exists_of_mem_support_toRat (MonomialOrder.lex.degree_mem_support h0)
    exact notMem_ideal h hs hg h0 (hlen s hs') he.symm (hall s hs').2

/-! ### Elimination -/

/-- Whether the first `k` variables do not occur in a polynomial. -/
def keeps (k : ℕ) (p : Terms) : Bool := p.all fun t ↦ (t.2.take k).all (Nat.beq · 0)

/-- The elements of the basis without the first `k` variables, as polynomials in the others. -/
def kept (c : Certificate) (k : ℕ) : List Terms :=
  (c.basis.filter fun l ↦ keeps k (c.poly l)).map fun l ↦
    (c.poly l).map fun t ↦ (t.1, t.2.drop k)

private theorem getD_eq_zero_of_all {k : ℕ} {es : List ℕ}
    (h : (es.take k).all (Nat.beq · 0) = true) {i : ℕ} (hi : i < k) : es.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hl : i < es.length
  · rw [List.getElem?_eq_getElem hl]
    have := List.all_eq_true.mp h es[i]
      (List.mem_iff_getElem.mpr ⟨i, by simp [hi, hl], by simp⟩)
    exact Nat.eq_of_beq_eq_true this
  · rw [List.getElem?_eq_none (not_lt.mp hl)]
    rfl

private theorem rename_toRat_drop {k m : ℕ} {p : Terms} (h : keeps k p = true) :
    MvPolynomial.rename (Fin.natAdd k) (toRat m (p.map fun t ↦ (t.1, t.2.drop k))) =
      toRat (k + m) p := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [keeps, List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, toRat_cons, toRat_cons, map_add, ih h.2, MvPolynomial.rename_monomial]
    refine congrArg (MvPolynomial.monomial · (t.1 : ℚ) + _) ?_
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega), exponents_apply]
      exact (getD_eq_zero_of_all h.1 i.isLt).symm
    · rw [Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective _ _)]
      simp [List.getD_eq_getElem?_getD]

/-- The elimination ideal: the polynomials in the last `m` variables that lie in the ideal of the
inputs, with the first `k` variables eliminated, are the ideal generated by the elements of the
basis without these variables. -/
theorem comap_ideal {k m : ℕ} (h : c.isValid (k + m) = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) :
    (c.ideal (k + m)).comap (MvPolynomial.rename (Fin.natAdd k) :
        MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + m)) ℚ) =
      Ideal.span {f | f ∈ (c.kept k).map (toRat m)} := by
  have hl : ∀ l ∈ c.basis, c.leads (c.poly l) = true := by
    simp only [isGroebner, Bool.and_eq_true, List.all_eq_true] at hg
    exact hg.1.1
  refine Elimination.comap_rename_eq_span MonomialOrder.lex (Fin.natAdd_injective _ _) ?_ ?_
  · intro f hf
    simp only [kept, Set.mem_ofPred_eq, List.mem_map, List.mem_filter] at hf
    obtain ⟨_, ⟨l, ⟨hl, hk⟩, rfl⟩, rfl⟩ := hf
    rw [rename_toRat_drop hk, ideal_eq_span h hs]
    exact Ideal.subset_span (List.mem_map_of_mem (f := c.polynomial (k + m)) hl)
  · intro p hp hp0 hsupp
    rw [ideal_eq_span h hs] at hp
    obtain ⟨l, hlb, hl0, hle⟩ := exists_degree_le h hg hp hp0
    -- The leading monomial is in the last variables, and so are all smaller ones.
    have hzero (i : Fin k) : (c.lead l).getD i 0 = 0 := by
      have h₁ := hle (Fin.castAdd m i)
      rw [(degree_polynomial h (hl l hlb)).1, exponents_apply] at h₁
      have h₂ : MonomialOrder.lex.degree p (Fin.castAdd m i) = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := hsupp (Finsupp.mem_support_iff.mpr hne)
        have := congrArg Fin.val hj
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      simpa [h₂] using h₁
    have hkeeps : keeps k (c.poly l) = true := by
      refine List.all_eq_true.mpr fun t ht ↦ List.all_eq_true.mpr fun e he ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      simp only [List.length_take, lt_min_iff] at hi
      suffices t.2.getD i 0 = 0 by
        rw [List.getD_eq_getElem _ _ hi.2] at this
        simp [this]
      have hlt : dot c.point.weights t.2 < dot c.point.weights (c.lead l) ∨ t.2 = c.lead l := by
        have hl := hl l hlb
        unfold lead
        revert ht hl
        cases c.poly l with
        | nil => simp
        | cons s p =>
          intro ht hl
          simp only [leads, Bool.and_eq_true, List.all_eq_true] at hl
          rcases List.mem_cons.mp ht with rfl | ht
          · exact .inr rfl
          · exact .inl (Nat.le_of_ble_eq_true (hl.2 t ht))
      rcases hlt with hlt | heq
      · obtain ⟨n₁, n₂, -⟩ := lengths h
        have h0 : (headTerm (c.poly l)).1 ≠ 0 := by
          intro h0
          refine MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hl0 ?_
          rw [(degree_polynomial h (hl l hlb)).2, h0, Int.cast_zero]
        have := lt_of_dot_lt h (within_sum (n₁.trans n₂.symm) (within_right h ht))
          (within_sum (n₁.trans n₂.symm) (length_lead h h0).2) hlt
        rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff] at this
        obtain ⟨j, hj, hjlt⟩ := this
        have hij : (⟨i, by omega⟩ : Fin (k + m)) < j := by
          by_contra hge
          have hjk : (j : ℕ) < k := lt_of_le_of_lt (not_lt.mp hge) hi.1
          have h0 : (c.lead l).getD j 0 = 0 := hzero ⟨j, hjk⟩
          have hlt' : t.2.getD j 0 < (c.lead l).getD j 0 := hjlt
          omega
        exact (hj _ hij).trans (hzero ⟨i, hi.1⟩)
      · rw [heq]
        exact hzero ⟨i, hi.1⟩
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨hlb, hkeeps⟩)),
      fun h0 ↦ hl0 ?_, ?_⟩
    · rw [polynomial, ← rename_toRat_drop hkeeps, h0, map_zero]
    · rw [rename_toRat_drop hkeeps]
      exact hle

end Certificate

end CAS.Polynomial.IntegerPoint
end
