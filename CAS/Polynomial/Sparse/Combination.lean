/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Sparse
public import Mathlib.Data.List.GetD

/-!
# Combinations of sparse polynomials

A combination `h = ∑ qₗ gₗ` of sparse polynomials is an identity that the kernel checks by
evaluation. It shows that `h` vanishes wherever all the `gₗ` do.

## Main definitions

* `CAS.Polynomial.Sparse.ofTerms`: a sparse polynomial from a list of terms.
* `CAS.Polynomial.Sparse.combinationHolds`: the check of an identity `h = ∑ qₗ gₗ`.

## Main results

* `CAS.Polynomial.Sparse.mvPolyVal_eq_zero_of_combinationHolds`: a checked combination vanishes
  wherever the polynomials `gₗ` do.
-/

@[expose] public section

open CAS.Verified.Expr.Alg

namespace CAS.Polynomial.Sparse

variable {n : ℕ}

/-- The monomial with the exponents of a list, `0` past its end. -/
def mvMonomialOfList (es : List ℕ) : MvMonomial n := fun i ↦ es.getD i.val 0

/-- The sparse polynomial of a list of coefficients with exponent lists. -/
def ofTerms (raw : List (ℚ × List ℕ)) : MvPoly n :=
  raw.map fun t ↦ (t.1, mvMonomialOfList t.2)

/-- The combination `∑ qₗ gₗ` of two lists, as far as both go. -/
def mvCombination : List (MvPoly n) → List (MvPoly n) → MvPoly n
  | [], _ => []
  | _ :: _, [] => []
  | q :: qs, g :: gs => mvAdd (mvMulPoly q g) (mvCombination qs gs)

/-- Whether `h = ∑ qₗ gₗ` holds as an identity of sparse polynomials. -/
def combinationHolds (h : MvPoly n) (qs gs : List (MvPoly n)) : Bool :=
  isZero (mvSub h (mvCombination qs gs))

private theorem mvPolyVal_mvCombination (x : EuclideanSpace ℝ (Fin n)) :
    ∀ (qs gs : List (MvPoly n)), (∀ g ∈ gs, mvPolyVal x g = 0) →
      mvPolyVal x (mvCombination qs gs) = 0
  | [], _, _ => by simp [mvCombination, mvPolyVal]
  | _ :: _, [], _ => by simp [mvCombination, mvPolyVal]
  | q :: qs, g :: gs, h => by
    rw [mvCombination, mvPolyVal_add, mvPolyVal_mulPoly, h g List.mem_cons_self, mul_zero, zero_add,
      mvPolyVal_mvCombination x qs gs fun g hg ↦ h g (List.mem_cons_of_mem _ hg)]

/-- A checked combination `h = ∑ qₗ gₗ` vanishes at every point where all the `gₗ` vanish. -/
theorem mvPolyVal_eq_zero_of_combinationHolds {h : MvPoly n} {qs gs : List (MvPoly n)}
    (hc : combinationHolds h qs gs = true) (x : EuclideanSpace ℝ (Fin n))
    (hg : ∀ g ∈ gs, mvPolyVal x g = 0) : mvPolyVal x h = 0 := by
  have h0 : mvPolyVal x (mvNormalize (mvSub h (mvCombination qs gs))) = 0 := by
    rw [List.isEmpty_iff.mp hc]
    simp [mvPolyVal]
  rwa [mvPolyVal_normalize, mvPolyVal_sub, mvPolyVal_mvCombination x qs gs hg, sub_zero] at h0

end CAS.Polynomial.Sparse

end
