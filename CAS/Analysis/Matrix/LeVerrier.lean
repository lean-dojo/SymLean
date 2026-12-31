/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.RouthTable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The characteristic polynomial from the Faddeev-LeVerrier recursion

The coefficients of the characteristic polynomial of an `n × n` matrix `A` come from `n` products
with `A`: from `B₀ = 1`, each step takes `Bₖ = A Bₖ₋₁ + cₖ`, where `cₖ` is the number for which the
trace of `Bₖ` is `(n - k) cₖ`, and `Bₙ = 0`. The recursion divides by integers only, so that it
also runs on entries that are polynomials in parameters. The kernel checks its steps as identities
between polynomials, by their values at one integer point, and no determinant is expanded.

## Main definitions

* `LeVerrier A B cs`: the steps from the matrix `B` with the numbers `cs`.
* `charpolyCertified`: the check of the recursion on entries that are `Verified.Expr` terms.
* `leVerrierSteps`: the untrusted computation of the steps.

## Main results

* `LeVerrier.charpoly_eq`: the characteristic polynomial of a square matrix over a field of
  characteristic `0` has the coefficients of its recursion from `1`.
* `mem_spectrum_iff_of_charpolyCertified`: the complex eigenvalues of a matrix whose entries are
  real polynomials in parameters are the roots of the checked polynomial.

## Implementation notes

`LeVerrier.exists_resolvent` sums the steps to a matrix `G` with `(r - A) G = p(r)` and
`tr G = p'(r)`, for the polynomial `p` of the coefficients. At a number `r` that is not an
eigenvalue, the derivative of the characteristic polynomial `q` is `q(r) tr (r - A)⁻¹`, so that
`p' q = p q'`, and two monic polynomials of one degree with this property are equal
(`eq_of_derivative_mul_eq`).

## References

* Felix R. Gantmacher, *The Theory of Matrices*, vol. 1, Chelsea (1959), Chapter IV, Section 5.
  The method of Faddeev.
* Shui-Hung Hou, *A Simple Proof of the Leverrier-Faddeev Characteristic Polynomial Algorithm*,
  SIAM Review 40 (1998), 706-709, <https://doi.org/10.1137/S003614459732076X>.
-/

@[expose] public section

namespace CAS.LinearAlgebra

open _root_.Polynomial Matrix CAS.Polynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of the characteristic polynomial at a point `r` that is not an eigenvalue is
its value times the trace of the resolvent `(r - A)⁻¹`. -/
theorem eval_derivative_charpoly (A : Matrix ι ι K) {r : K} (hr : A.charpoly.eval r ≠ 0) :
    (derivative A.charpoly).eval r = A.charpoly.eval r * (scalar ι r - A)⁻¹.trace := by
  set U := scalar ι r - A with hU
  have hdet : U.det = A.charpoly.eval r := (eval_charpoly A r).symm
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (hdet ▸ hr)
  have hcomp : A.charpoly.comp (X + C r) =
      C U.det * (1 + (X : K[X]) • U⁻¹.map C).det := by
    have h1 : A.charpoly.comp (X + C r) = (charmatrix A |>.map (compRingHom (X + C r))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have h2 : (charmatrix A).map (compRingHom (X + C r)) =
        U.map C * (1 + (X : K[X]) • U⁻¹.map C) := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.map_mul, mul_nonsing_inv U hunit]
      ext i j : 1
      by_cases hij : i = j
      · subst hij
        simp [hU]
        ring
      · simp [hU, hij]
    rw [h1, h2, det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
  have h3 := congrArg (fun p ↦ (derivative p).eval 0) hcomp
  simp only [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
    eval_comp, eval_add, eval_X, eval_C, zero_add, derivative_mul, zero_mul, eval_mul,
    derivative_det_one_add_X_smul, one_mul] at h3
  rw [h3, hdet]

/-- The recursion of Faddeev and LeVerrier for the coefficients `cs` after the leading one, from
the matrix `B`: each step passes to `B' = A B + c`, whose trace is `c` times the number of the
remaining coefficients, and the last matrix is `0`. -/
def LeVerrier (A : Matrix ι ι K) : Matrix ι ι K → List K → Prop
  | B, [] => B = 0
  | B, c :: cs => (A * B + scalar ι c).trace = cs.length * c ∧ LeVerrier A (A * B + scalar ι c) cs

/-- The recursion gives a matrix `G` with `(r - A) G = B r ^ m + ∑ cᵢ rᵐ⁻ⁱ`, whose trace is the
value at `r` of the derivative of the polynomial `t :: cs`, when `B` has trace `m t`. -/
theorem LeVerrier.exists_resolvent {A : Matrix ι ι K} (r : K) : ∀ {cs : List K}
    {B : Matrix ι ι K} {t : K}, LeVerrier A B cs → B.trace = cs.length * t →
    ∃ G : Matrix ι ι K,
      (scalar ι r - A) * G = r ^ cs.length • B + scalar ι ((ofDescList cs).eval r) ∧
      G.trace = (derivative (ofDescList (t :: cs))).eval r
  | [], B, t, h, _ => ⟨0, by rw [show B = 0 from h]; simp [ofDescList], by simp [ofDescList]⟩
  | c :: cs, B, t, h, ht => by
      obtain ⟨G, hG, htr⟩ := LeVerrier.exists_resolvent r h.2 h.1
      refine ⟨r ^ cs.length • B + G, ?_, ?_⟩
      · rw [mul_add, hG, Matrix.mul_smul, sub_mul, ofDescList]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [pow_succ]
          ring
        · simp [pow_succ, hij]
          ring
      · rw [trace_add, trace_smul, ht, htr, show ofDescList (t :: c :: cs) =
          C t * X ^ (cs.length + 1) + ofDescList (c :: cs) from rfl]
        simp only [derivative_add, derivative_C_mul, derivative_X_pow, eval_add, eval_mul, eval_C,
          eval_pow, eval_X, List.length_cons, smul_eq_mul, Nat.add_sub_cancel, map_natCast,
          eval_natCast]
        ring

/-- Two monic polynomials `p`, `q` of the same degree over a field of characteristic `0` with
`p' q = p q'` are equal. -/
theorem eq_of_derivative_mul_eq [CharZero K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hdeg : p.degree = q.degree) (h : derivative p * q = p * derivative q) : p = q := by
  by_contra hne
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hlt := natDegree_lt_natDegree hd (degree_sub_lt_left hdeg hp.ne_zero (hp.trans hq.symm))
  have hlc := congrArg leadingCoeff (show derivative (p - q) * q = (p - q) * derivative q by
    rw [derivative_sub, sub_mul, sub_mul, h, mul_comm (derivative q) q])
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative, leadingCoeff_derivative,
    hq.leadingCoeff, mul_one, one_mul] at hlc
  have := Nat.cast_injective (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hd) hlc)
  rw [natDegree_eq_of_degree_eq hdeg] at hlt
  exact hlt.ne this

/-- The coefficients of the recursion from the identity matrix are those of the characteristic
polynomial, for a matrix of any size over a field of characteristic `0`. -/
theorem LeVerrier.charpoly_eq [CharZero K] {A : Matrix ι ι K} {cs : List K}
    (h : LeVerrier A 1 cs) (hlen : cs.length = Fintype.card ι) :
    A.charpoly = ofDescList (1 :: cs) := by
  have hq := A.charpoly_monic
  have hp : (ofDescList (1 :: cs)).Monic := leadingCoeff_ofDescList_cons one_ne_zero cs
  symm
  refine eq_of_derivative_mul_eq hp hq ?_ ?_
  · rw [degree_eq_natDegree hp.ne_zero, natDegree_ofDescList_cons one_ne_zero, hlen,
      charpoly_degree_eq_dim]
  -- The two sides agree at every point that is not an eigenvalue.
  refine mul_right_cancel₀ hq.ne_zero (funext fun r ↦ ?_)
  by_cases hr : A.charpoly.eval r = 0
  · simp [hr]
  obtain ⟨G, hG, htr⟩ := h.exists_resolvent r (t := 1) (by simp [hlen])
  have hunit : IsUnit (scalar ι r - A).det := by
    rw [← eval_charpoly]; exact isUnit_iff_ne_zero.mpr hr
  have hG' : G = (scalar ι r - A)⁻¹ * ((ofDescList (1 :: cs)).eval r • 1) := by
    rw [← nonsing_inv_mul_cancel_left _ G hunit, hG, ofDescList, scalar_apply, scalar_apply,
      ← smul_one_eq_diagonal, ← smul_one_eq_diagonal, ← add_smul]
    simp
  simp only [eval_mul]
  rw [← htr, hG', Matrix.mul_smul, Matrix.mul_one, trace_smul,
    eval_derivative_charpoly A hr, smul_eq_mul]
  ring

/-! ## The certificate -/

open CAS.Verified CAS.Verified.Expr.Alg
open CAS.Polynomial.Sparse (storeExponents)

variable {N n : ℕ}

/-- A step of the recursion on polynomials: the coefficient `c` and the matrix `A B + c`. -/
structure LeVerrierStep (N n : ℕ) where
  /-- The coefficient. -/
  coefficient : Expr (Fin n)
  /-- The next matrix. -/
  next : Fin N → Fin N → Expr (Fin n)

/-- Whether `holds` is true at every pair of indices. -/
def allEntries (holds : Fin N → Fin N → Bool) : Bool :=
  (List.finRange N).all fun i ↦ (List.finRange N).all (holds i)

/-- The check of `LeVerrier` on matrices of polynomials in the parameters, where `zero` is a
test for polynomials that are zero. -/
def leVerrierHolds (zero : Expr (Fin n) → Bool) (A : Fin N → Fin N → Expr (Fin n)) :
    (Fin N → Fin N → Expr (Fin n)) → List (LeVerrierStep N n) → Bool
  | B, [] => allEntries fun i j ↦ zero (B i j)
  | B, step :: steps =>
      zero (.sub (.addList (.ofFn fun i ↦ step.next i i))
          (.mul (.nat steps.length) step.coefficient)) &&
        (allEntries fun i j ↦ zero (.sub (step.next i j)
          (.add (.addList (.ofFn fun k ↦ .mul (A i k) (B k j)))
            (if i = j then step.coefficient else .nat 0)))) &&
        leVerrierHolds zero A step.next steps

/-- A checked characteristic polynomial: the coefficients of the steps, after a leading `1`, are the
numbers of the recursion for the matrix with the entries `A`. -/
def charpolyCertified (zero : Expr (Fin n) → Bool) (A : Fin N → Fin N → Expr (Fin n))
    (steps : List (LeVerrierStep N n)) : Bool :=
  decide (steps.length = N) &&
    leVerrierHolds zero A (fun i j ↦ if i = j then .nat 1 else .nat 0) steps

/-- The check `allEntries` passes exactly when `holds` is true at every pair of indices. -/
theorem allEntries_iff {holds : Fin N → Fin N → Bool} :
    allEntries holds = true ↔ ∀ i j, holds i j = true := by
  simp [allEntries]

/-- Steps that pass `leVerrierHolds` give the recursion `LeVerrier` for the matrices and
coefficients at the parameter values `ρ`, when `zero` accepts only polynomials that are `0` at `ρ`.
-/
theorem leVerrier_of_leVerrierHolds {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0) {A : Fin N → Fin N → Expr (Fin n)} :
    ∀ {steps : List (LeVerrierStep N n)}
    {B : Fin N → Fin N → Expr (Fin n)}, leVerrierHolds zero A B steps = true →
    LeVerrier (Matrix.of fun i j ↦ (A i j).eval ρ) (Matrix.of fun i j ↦ (B i j).eval ρ)
      (steps.map (·.coefficient.eval ρ))
  | [], B, h => by
      rw [leVerrierHolds, allEntries_iff] at h
      ext i j
      exact hzero _ (h i j)
  | step :: steps, B, h => by
      simp only [leVerrierHolds, Bool.and_eq_true, allEntries_iff] at h
      obtain ⟨⟨htrace, hnext⟩, hsteps⟩ := h
      have hmatrix : (Matrix.of fun i j ↦ (A i j).eval ρ) * (Matrix.of fun i j ↦ (B i j).eval ρ) +
          scalar (Fin N) (step.coefficient.eval ρ) =
            Matrix.of fun i j ↦ (step.next i j).eval ρ := by
        ext i j
        rw [Matrix.of_apply, sub_eq_zero.mp (hzero _ (hnext i j))]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Expr.eval,
          Expr.eval_addList_ofFn, scalar_apply, diagonal_apply]
        split <;> simp
      rw [List.map_cons, LeVerrier, hmatrix]
      refine ⟨?_, leVerrier_of_leVerrierHolds hzero hsteps⟩
      have h1 := sub_eq_zero.mp (hzero _ htrace)
      rw [Expr.eval_addList_ofFn] at h1
      simpa [trace] using h1

/-- The characteristic polynomial of a matrix of polynomials in real parameters, from a checked
recursion. -/
theorem charpoly_eq_of_charpolyCertified {A : Fin N → Fin N → Expr (Fin n)}
    {steps : List (LeVerrierStep N n)} {es : List ℕ}
    (h : charpolyCertified (vanishesAt · es) A steps = true) (ρ : Fin n → ℝ) :
    (Matrix.of fun i j ↦ (A i j).eval ρ).charpoly =
      ofDescList ((.nat 1 :: steps.map (·.coefficient)).map (·.eval ρ)) := by
  simp only [charpolyCertified, Bool.and_eq_true, decide_eq_true_eq] at h
  have hone : (Matrix.of fun i j : Fin N ↦
      (if i = j then .nat 1 else .nat 0 : Expr (Fin n)).eval ρ) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    split <;> simp
  have hrec := leVerrier_of_leVerrierHolds
    (fun _ h ↦ eval_eq_zero_of_vanishesAt h ρ) h.2
  rw [hone] at hrec
  rw [hrec.charpoly_eq (by simpa using h.1)]
  simp [Function.comp_def]

/-- The complex eigenvalues of a matrix of polynomials in real parameters are the roots of the
checked characteristic polynomial. -/
theorem mem_spectrum_iff_of_charpolyCertified {A : Fin N → Fin N → Expr (Fin n)}
    {steps : List (LeVerrierStep N n)} {es : List ℕ}
    (h : charpolyCertified (vanishesAt · es) A steps = true) (ρ : Fin n → ℝ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : ∀ i j, M i j = ((A i j).eval ρ : ℝ))
    (μ : ℂ) :
    descEval ((.nat 1 :: steps.map (·.coefficient)).map (·.eval ρ)) μ = 0 ↔ μ ∈ spectrum ℂ M := by
  have hM' : M = (Matrix.of fun i j ↦ (A i j).eval ρ).map Complex.ofRealHom := Matrix.ext hM
  rw [mem_spectrum_iff_isRoot_charpoly, hM', charpoly_map, charpoly_eq_of_charpolyCertified h,
    IsRoot, eval_map_ofDescList]

/-! ## The computation -/

/-- The steps of the recursion for the matrix `A` of polynomials from the matrix `B`, where `k` is
the number of the next step. The matrices are stored as arrays. The action `check` runs before
each step, so that a caller can stop the computation. -/
def leVerrierSteps {m : Type → Type} [Monad m] (check : m Unit) (A : Array (Array (MvPoly n))) :
    ℕ → Array (Array (MvPoly n)) → ℕ → m (List (MvPoly n × Array (Array (MvPoly n))))
  | 0, _, _ => return []
  | remaining + 1, B, k => do
      check
      let size := A.size
      let product := A.map fun row ↦ (Array.range size).map fun j ↦
        (Array.range size).foldl (fun p l ↦
          mvAdd p (mvMulPoly (row.getD l []) ((B.getD l #[]).getD j []))) []
      let trace := (Array.range size).foldl
        (fun p i ↦ mvAdd p ((product.getD i #[]).getD i [])) []
      let c := storeExponents (mvMulPoly [(-1 / (k : ℚ), mvOne n)] trace)
      let next := product.mapIdx fun i row ↦ row.mapIdx fun j p ↦
        storeExponents (if i = j then mvAdd p c else p)
      return (c, next) :: (← leVerrierSteps check A remaining next (k + 1))

end CAS.LinearAlgebra
