/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Sparse.MultivariateGcd

/-!
# The value of a sparse polynomial from its coefficients in one coordinate

`Multivariate.coefficientIn i d p` reads the sparse polynomial `p` as a polynomial in the
coordinate `x_i`, with coefficients in the other coordinates, and takes the coefficient of
`x_i ^ d`. This module proves that these coefficients determine the value of `p` at every point:
`p` is the sum over `d` of its coefficient of `x_i ^ d` times `x_i ^ d`. A procedure that reads a
polynomial equation as an equation in one unknown, such as `ClosedForm.Isolate.isolate`, relies on
it to replace the equation by one in the powers of that unknown.

## Main results

* `Multivariate.mvPolyVal_eq_sum_coefficientIn_of_lt`: for every bound `N` above the degree in
  `x_i` of each term, `p` is the sum over `d < N` of its coefficients times the powers of `x_i`.
* `Multivariate.le_degreeIn`, `Multivariate.coefficientIn_eq_nil_of_degreeIn_lt`: every term of
  `p` has degree at most `degreeIn i p` in `x_i`, so every coefficient above it is `[]`.
* `Multivariate.mvMonomialVal_eq_mul_pow`: a monomial is its part free of `x_i` times its power
  of `x_i`.

No normalization is needed: the identities hold for every list of terms, with zero coefficients or
repeated monomials, since `coefficientIn` and `mvPolyVal` treat the terms one at a time.
-/

@[expose] public section

namespace CAS.Polynomial.Sparse.Multivariate

open CAS.Verified.Expr.Alg

/-- A monomial is its part free of `x_i` times the power of `x_i` it contains. -/
theorem mvMonomialVal_eq_mul_pow {n : Nat} (x : ℝ^n) (i : Fin n) (mono : MvMonomial n) :
    mvMonomialVal x mono =
      mvMonomialVal x (fun j ↦ if j = i then 0 else mono j) * x.ofLp i ^ mono i := by
  unfold mvMonomialVal
  rw [← Fin.prod_univ_def, ← Fin.prod_univ_def]
  have hsplit : ∀ j, x.ofLp j ^ mono j =
      x.ofLp j ^ (if j = i then 0 else mono j) * (if j = i then x.ofLp i ^ mono i else 1) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [Finset.prod_congr rfl fun j _ ↦ hsplit j, Finset.prod_mul_distrib]
  simp

/-- The coefficient of `x_i ^ d` in a polynomial with one more term: the term's part free of `x_i`
when its degree in `x_i` is `d`, added to the coefficient in the rest. -/
theorem mvPolyVal_coefficientIn_cons {n : Nat} (x : ℝ^n) (i : Fin n) (d : Nat)
    (term : Rat × MvMonomial n) (rest : MvPoly n) :
    mvPolyVal x (coefficientIn i d (term :: rest)) =
      (if term.2 i = d then mvTermVal x (term.1, fun j ↦ if j = i then 0 else term.2 j) else 0) +
        mvPolyVal x (coefficientIn i d rest) := by
  by_cases hd : term.2 i = d
  · simp [coefficientIn, hd, mvPolyVal]
  · simp [coefficientIn, hd]

/-- A sparse polynomial is the sum over `d < N` of its coefficients of `x_i ^ d` times `x_i ^ d`,
for every bound `N` above the degree in `x_i` of each of its terms. -/
theorem mvPolyVal_eq_sum_coefficientIn_of_lt {n : Nat} (x : ℝ^n) (i : Fin n) (N : Nat) :
    ∀ p : MvPoly n, (∀ term ∈ p, term.2 i < N) →
      mvPolyVal x p =
        ∑ d ∈ Finset.range N, mvPolyVal x (coefficientIn i d p) * x.ofLp i ^ d := by
  intro p
  induction p with
  | nil => simp [coefficientIn, mvPolyVal]
  | cons term rest ih =>
      intro hlt
      have hterm : term.2 i ∈ Finset.range N := Finset.mem_range.mpr (hlt term (by simp))
      simp only [mvPolyVal_coefficientIn_cons, add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq, hterm, ↓reduceIte]
      rw [mvPolyVal, ih fun t ht ↦ hlt t (List.mem_cons_of_mem term ht), mvTermVal, mvTermVal,
        mvMonomialVal_eq_mul_pow x i term.2, mul_assoc]

/-- The degree in `x_i` bounds the degree in `x_i` of each term. -/
theorem le_degreeIn {n : Nat} (i : Fin n) (p : MvPoly n) :
    ∀ term ∈ p, term.2 i ≤ degreeIn i p := by
  unfold degreeIn
  suffices h : ∀ start : Nat, ∀ term ∈ p,
      term.2 i ≤ p.foldl (fun degree term ↦ max degree (term.2 i)) start by
    exact h 0
  induction p with
  | nil => simp
  | cons head rest ih =>
      intro start term hterm
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hterm with rfl | hrest
      · have hmono : ∀ (l : MvPoly n) (s : Nat),
            s ≤ l.foldl (fun degree term ↦ max degree (term.2 i)) s := by
          intro l
          induction l with
          | nil => simp
          | cons _ _ ihl => exact fun s ↦ (le_max_left _ _).trans (ihl _)
        exact (le_max_right _ _).trans (hmono rest _)
      · exact ih _ term hrest

/-- Above the degree in `x_i`, every coefficient is the zero polynomial `[]`. -/
theorem coefficientIn_eq_nil_of_degreeIn_lt {n : Nat} {i : Fin n} {d : Nat} {p : MvPoly n}
    (h : degreeIn i p < d) : coefficientIn i d p = [] := by
  unfold coefficientIn
  rw [List.filterMap_eq_nil_iff]
  intro term hterm
  have hle := le_degreeIn i p term hterm
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
  omega

end CAS.Polynomial.Sparse.Multivariate
