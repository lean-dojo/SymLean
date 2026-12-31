/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Sparse.IdealCertificate

/-!
# Lists of terms as they are written

A theorem that is stated for a list of terms (`CAS.Polynomial.IntegerPoint.Terms`) should read like
`x ^ 2 - 2 * x * y + 1 = 0`. `written xs p` is the value of the polynomial `p` at the elements `xs`
of a commutative ring, built the way it is written: without a coefficient `1`, an exponent `1` or a
factor `x ^ 0`, and with a subtraction for a negative coefficient. For a concrete `p` it unfolds to
that term by definition, so the kernel needs no proof that the two are equal.

## Main definitions

* `written xs p`: the value of `p` at `xs`.
* `literalSet l`: the set `{a, b, …}` of the elements of a list, `{0}` for the empty list.
* `writtenSet xs L`: the set of the values of several polynomials.

## Main results

* `written_eq_aeval`: in a `ℚ`-algebra `written xs p` is the evaluation of the polynomial at `xs`.
* `written_X`: at the variables it is the polynomial.
* `span_writtenSet`: the ideal of the written set is the ideal of the polynomials.
-/

@[expose] public section

namespace CAS.Polynomial.IntegerPoint

section Written

variable {R : Type*} [CommRing R]

/-- A natural number in a ring, `0` and `1` as the constants of the ring. -/
def literal : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ((n + 2 : ℕ) : R)

/-- `acc * x`, without a missing first factor. -/
def timesFactor (acc : Option R) (x : R) : Option R :=
  match acc with
  | none => some x
  | some a => some (a * x)

/-- `acc * ∏ xᵢ ^ eᵢ`, without the factors with exponent `0` and without the exponent `1`. -/
def writtenMonomial : List R → List ℕ → Option R → Option R
  | x :: xs, e :: es, acc => writtenMonomial xs es (match e with
      | 0 => acc
      | 1 => timesFactor acc x
      | e + 2 => timesFactor acc (x ^ (e + 2)))
  | _, _, acc => acc

/-- `a * ∏ xᵢ ^ eᵢ`, without a coefficient `1`. -/
def writtenTerm (xs : List R) (es : List ℕ) : ℕ → R
  | 1 => (writtenMonomial xs es none).getD 1
  | a => (writtenMonomial xs es (some (literal a))).getD 1

/-- The value of a polynomial at `xs` in the form in which it is written: the terms in their order,
with a subtraction for a negative coefficient. -/
def written (xs : List R) : Terms → R
  | [] => 0
  | t :: p => p.foldl (fun r t ↦ match t.1 with
      | .ofNat a => r + writtenTerm xs t.2 a
      | .negSucc a => r - writtenTerm xs t.2 (a + 1)) (match t.1 with
      | .ofNat a => writtenTerm xs t.2 a
      | .negSucc a => -writtenTerm xs t.2 (a + 1))

/-- The set literal `{a, b, …}` of the elements of a list, `{0}` for none. -/
def literalSet : List R → Set R
  | [] => {0}
  | [a] => {a}
  | a :: b :: l => insert a (literalSet (b :: l))

/-- The set of the values of some polynomials at `xs`, `{0}` for none. -/
def writtenSet (xs : List R) (L : List Terms) : Set R := literalSet (L.map (written xs))

/-- A set literal of a list that is not empty contains the elements of the list. -/
theorem literalSet_eq : ∀ {l : List R}, l ≠ [] → literalSet l = {a | a ∈ l}
  | [], h => absurd rfl h
  | [a], _ => by ext; simp [literalSet]
  | a :: b :: l, _ => by
    rw [literalSet, literalSet_eq (by simp)]
    ext
    simp

/-- A set literal and its list span the same ideal. -/
theorem span_literalSet : ∀ l : List R, Ideal.span (literalSet l) = Ideal.span {a | a ∈ l}
  | [] => by simp [literalSet]
  | _ :: _ => by rw [literalSet_eq (by simp)]

private theorem literal_eq (n : ℕ) : (literal n : R) = n := by
  match n with
  | 0 => simp [literal]
  | 1 => simp [literal]
  | n + 2 => rfl

private def product : List R → List ℕ → R
  | x :: xs, e :: es => x ^ e * product xs es
  | _, _ => 1

private theorem timesFactor_getD (acc : Option R) (x : R) :
    (timesFactor acc x).getD 1 = acc.getD 1 * x := by
  cases acc <;> simp [timesFactor]

private theorem writtenMonomial_eq : ∀ (xs : List R) (es : List ℕ) (acc : Option R),
    (writtenMonomial xs es acc).getD 1 = acc.getD 1 * product xs es
  | [], _, _ => by simp [writtenMonomial, product]
  | _ :: _, [], _ => by simp [writtenMonomial, product]
  | x :: xs, e :: es, acc => by
    change (writtenMonomial xs es _).getD 1 = _
    rw [writtenMonomial_eq xs es, product]
    match e with
    | 0 => simp
    | 1 => rw [timesFactor_getD, pow_one, mul_assoc]
    | e + 2 => rw [timesFactor_getD, mul_assoc]

private theorem writtenTerm_eq (xs : List R) (es : List ℕ) (a : ℕ) :
    writtenTerm xs es a = a * product xs es := by
  unfold writtenTerm
  split
  · simp [writtenMonomial_eq]
  · simp [writtenMonomial_eq, literal_eq]

private theorem written_eq_sum (xs : List R) (p : Terms) :
    written xs p = (p.map fun t ↦ (t.1 : R) * product xs t.2).sum := by
  have step (p : Terms) (r : R) : p.foldl (fun r t ↦ match t.1 with
      | .ofNat a => r + writtenTerm xs t.2 a
      | .negSucc a => r - writtenTerm xs t.2 (a + 1)) r =
        r + (p.map fun t ↦ (t.1 : R) * product xs t.2).sum := by
    induction p generalizing r with
    | nil => simp
    | cons t p ih =>
      obtain ⟨a, es⟩ := t
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      cases a with
      | ofNat a =>
        simp only [writtenTerm_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
        ring
      | negSucc a =>
        simp only [writtenTerm_eq, Int.cast_negSucc]
        ring
  cases p with
  | nil => rfl
  | cons t p =>
    obtain ⟨a, es⟩ := t
    rw [written, step, List.map_cons, List.sum_cons]
    cases a with
    | ofNat a => simp only [writtenTerm_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
    | negSucc a =>
      simp only [writtenTerm_eq, Int.cast_negSucc]
      ring

private theorem product_eq : ∀ (n : ℕ) (xs : List R) (es : List ℕ), xs.length = n →
    es.length = n → product xs es = ∏ i : Fin n, xs.getD i 0 ^ es.getD i 0
  | 0, [], [], _, _ => by simp [product]
  | n + 1, x :: xs, e :: es, h, h' => by
    rw [product, product_eq n xs es (by simpa using h) (by simpa using h'), Fin.prod_univ_succ]
    simp

/-- The written form is the value of the polynomial. -/
theorem written_eq_aeval [Algebra ℚ R] {n : ℕ} {xs : List R} (hx : xs.length = n) {p : Terms}
    (hp : ∀ t ∈ p, t.2.length = n) :
    written xs p = MvPolynomial.aeval (fun i : Fin n ↦ xs.getD i 0) (toRat n p) := by
  rw [written_eq_sum]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons, List.sum_cons, ih fun t ht ↦ hp t (List.mem_cons_of_mem _ ht), toRat_cons,
      map_add, MvPolynomial.aeval_monomial, product_eq n xs t.2 hx (hp t List.mem_cons_self),
      Finsupp.prod_fintype _ _ fun i ↦ pow_zero _]
    simp

end Written

/-- The written form in the variables is the polynomial itself. -/
theorem written_X {n : ℕ} {xs : List (MvPolynomial (Fin n) ℚ)} (hx : xs = List.ofFn MvPolynomial.X)
    {p : Terms} (hp : ∀ t ∈ p, t.2.length = n) : written xs p = toRat n p := by
  have hl : xs.length = n := by simp [hx]
  rw [written_eq_aeval hl hp]
  have : (fun i : Fin n ↦ xs.getD i 0) = MvPolynomial.X := by
    funext i
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hx]
  rw [this, MvPolynomial.aeval_X_left_apply]

/-- The written set generates the ideal of the polynomials. -/
theorem span_writtenSet {n : ℕ} {xs : List (MvPolynomial (Fin n) ℚ)}
    (hx : xs = List.ofFn MvPolynomial.X) {L : List Terms}
    (hL : ∀ p ∈ L, ∀ t ∈ p, t.2.length = n) :
    Ideal.span {f | f ∈ L.map (toRat n)} = Ideal.span (writtenSet xs L) := by
  rw [writtenSet, span_literalSet, List.map_congr_left fun p hp ↦ written_X hx (hL p hp)]

end CAS.Polynomial.IntegerPoint
end
