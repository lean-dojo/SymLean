/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.Matrix.EigenResidual
public import CAS.Analysis.Stability
public import CAS.Certificate.Residual
public import CAS.Examples.Numerics.Krawczyk
public import CAS.Examples.Numerics.MatrixVerification

/-!
# Error bounds from residuals

Each example starts from an approximate answer and the size of its residual, and ends with a bound
on the distance to the exact answer.

* `rational_error`: a family of equations `(4 + cos t) u = 1`, one for each real `t`, with the
  constant approximation `1 / 4`. The residual certificate becomes an error certificate for
  every `t`.
* `solution_error`, `solution_error_max`: an approximate solution of a linear system, in the
  Euclidean and in the maximum norm, with an approximate inverse that is not exact.
* `inverse_error`, `inverse_error_max`, `inverse_norm`: the inverse of that matrix, from the
  approximate inverse alone.
* `zero_error`: the zero of the affine system of `CAS.Examples.Numerics.Krawczyk`, from the value of
  the system at a nearby point.
* `eigenvalue_near`, `operator_eigenvalue_near`, `eigenvector_error`: an approximate eigenpair of a
  symmetric matrix and of an operator with an orthonormal basis of eigenvectors.
-/

@[expose] public section

namespace CAS.Examples.Numerics.ErrorBounds

open CAS.Analysis
open CAS.Certificate
open CAS.Continuum.MatrixVerification

noncomputable section

/-! ## A family of equations -/

/-- The residual of `1 / 4` in `(4 + cos t) u = 1` is `cos t / 4`, at most `1 / 4`. -/
def rationalResidual : ResidualCert ℝ ℝ Set.univ :=
  .ofResidualBound (fun t ↦ (4 + Real.cos t) * (1 / 4) - 1) (1 / 4) fun t _ ↦ by
    have := Real.abs_cos_le_one t
    change ‖(4 + Real.cos t) * (1 / 4) - 1 - 0‖ ≤ 1 / 4
    rw [sub_zero, show (4 + Real.cos t) * (1 / 4) - 1 = Real.cos t / 4 by ring, Real.norm_eq_abs,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- For every `t`, the solution `1 / (4 + cos t)` of `(4 + cos t) u = 1` is within `1 / 12` of
`1 / 4`. The factor `1 / 3` is `|R| / (1 - q)` for the approximate inverse `R = 1 / 4` and
`q = 1 / 4`. -/
theorem rational_error (t : ℝ) : |1 / 4 - 1 / (4 + Real.cos t)| ≤ 1 / 12 := by
  have hbound := (rationalResidual.toErrorCert (fun _ ↦ (1 / 4 : ℝ)) (fun t ↦ 1 / (4 + Real.cos t))
    (K := 1 / 3) (by norm_num) fun t _ ↦ by
      have hcos := Real.abs_cos_le_one t
      have hpos : 4 + Real.cos t ≠ 0 := by linarith [neg_abs_le (Real.cos t)]
      have h := Stability.norm_sub_le_of_linear (q := 1 / 4) (R := AddMonoidHom.mulLeft (1 / 4 : ℝ))
        (A := AddMonoidHom.mulLeft (4 + Real.cos t)) (by norm_num) (fun x ↦ by
          simp only [AddMonoidHom.coe_mulLeft]
          rw [show x - 1 / 4 * ((4 + Real.cos t) * x) = -(Real.cos t / 4) * x by ring, norm_mul,
            norm_neg, Real.norm_eq_abs, abs_div]
          have : |Real.cos t| / |(4 : ℝ)| ≤ ((1 / 4 : NNReal) : ℝ) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            push_cast
            linarith
          gcongr) (1 / 4) (y := 1 / (4 + Real.cos t)) (b := 1)
        (by simp only [AddMonoidHom.coe_mulLeft]; field_simp)
      refine h.trans_eq ?_
      simp only [AddMonoidHom.coe_mulLeft, rationalResidual, ResidualCert.ofResidualBound, norm_mul]
      norm_num
      ring).sound t (Set.mem_univ t)
  refine (le_of_eq ?_).trans (hbound.trans_eq ?_)
  · rfl
  · norm_num [ResidualCert.toErrorCert, rationalResidual, ResidualCert.ofResidualBound]

/-! ## A linear system and an approximate inverse -/

/-- The solution of `diag(2, 3) y = (1, 1)` is within `1 / 12` of `(1/2, 1/4)` in the Euclidean
norm: the bound of `ApproximateInverseCandidate.norm_sub_le` for the approximate inverse
`diag(1/2, 1/4)`. The solution is `(1/2, 1/3)`, so the bound is attained. -/
theorem solution_error {y : EuclideanSpace ℝ (Fin 2)}
    (hy : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) MatrixVerification.candidate.matrix y =
      !₂[(1 : ℝ), 1]) :
    ‖!₂[(1 / 2 : ℝ), 1 / 4] - y‖ ≤ 1 / 12 := by
  refine (MatrixVerification.candidate.norm_sub_le MatrixVerification.candidate_isCertified _
    hy).trans (le_of_eq ?_)
  have hvalue : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      MatrixVerification.candidate.proposedInverse
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) MatrixVerification.candidate.matrix
        !₂[(1 / 2 : ℝ), 1 / 4] - !₂[(1 : ℝ), 1]) = !₂[(0 : ℝ), -1 / 16] := by
    ext i
    fin_cases i <;>
      norm_num [MatrixVerification.candidate, MatrixVerification.target,
        MatrixVerification.approximateInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hroot : √(256 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hvalue, EuclideanSpace.norm_eq]
  norm_num [MatrixVerification.candidate, Fin.sum_univ_succ, hroot]

/-- The same system in the maximum norm, so for each coordinate:
`ResidualEntryBounds.norm_sub_le`. -/
theorem solution_error_max {y : Fin 2 → ℝ}
    (hy : MatrixVerification.candidate.matrix.mulVec y = ![1, 1]) (i : Fin 2) :
    |![1 / 2, 1 / 4] i - y i| ≤ 1 / 12 := by
  refine (norm_le_pi_norm (![1 / 2, 1 / 4] - y) i).trans <|
    (MatrixVerification.entryBounds.norm_sub_le _ MatrixVerification.entryBounds_isCertified _
      hy).trans (le_of_eq ?_)
  have hvalue : MatrixVerification.candidate.proposedInverse.mulVec
      (MatrixVerification.candidate.matrix.mulVec ![1 / 2, 1 / 4] - ![1, 1]) =
        ![0, -1 / 16] := by
    ext i
    fin_cases i <;>
      norm_num [MatrixVerification.candidate, MatrixVerification.target,
        MatrixVerification.approximateInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [hvalue, Pi.norm_def]
  norm_num [MatrixVerification.candidate, Fin.univ_succ]

section Inverse

open scoped Matrix.Norms.L2Operator

/-- The inverse of `A = diag(2, 3)` differs from `B = diag(1/2, 1/4)` by at most `‖B‖ / 3`. -/
theorem inverse_error :
    ‖Ring.inverse MatrixVerification.candidate.matrix -
        MatrixVerification.candidate.proposedInverse‖ ≤
      ‖MatrixVerification.candidate.proposedInverse‖ / 3 := by
  refine (MatrixVerification.candidate.norm_inverse_sub_le
    MatrixVerification.candidate_isCertified).trans_eq ?_
  norm_num [MatrixVerification.candidate]
  ring

/-- The norm of the inverse of `A = diag(2, 3)` is at most `4 ‖B‖ / 3` for `B = diag(1/2, 1/4)`. -/
theorem inverse_norm :
    ‖Ring.inverse MatrixVerification.candidate.matrix‖ ≤
      4 * ‖MatrixVerification.candidate.proposedInverse‖ / 3 := by
  refine (MatrixVerification.candidate.norm_inverse_le
    MatrixVerification.candidate_isCertified).trans_eq ?_
  norm_num [MatrixVerification.candidate]
  ring

end Inverse

section InverseMax

open scoped Matrix.Norms.Operator

/-- `inverse_error` in the norm of the maximum absolute row sum. -/
theorem inverse_error_max :
    ‖Ring.inverse MatrixVerification.candidate.matrix -
        MatrixVerification.candidate.proposedInverse‖ ≤
      ‖MatrixVerification.candidate.proposedInverse‖ / 3 := by
  refine (MatrixVerification.entryBounds.norm_inverse_sub_le _
    MatrixVerification.entryBounds_isCertified).trans_eq ?_
  norm_num [MatrixVerification.candidate]
  ring

end InverseMax

/-! ## A zero of a system -/

/-- The zero of `Krawczyk.system` in the unit ball around the center is within
`4 ‖B F(x)‖ / 3` of every point `x` of the ball, for the approximate inverse `B` and the system
`F`. -/
theorem zero_error {x z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Krawczyk.certificate.domain)
    (hz : z ∈ Krawczyk.certificate.domain) (hzero : Krawczyk.system z = 0) :
    ‖x - z‖ ≤ 4 * ‖CAS.Continuum.Krawczyk.matrixOperator Krawczyk.approximateInverse
      (Krawczyk.system x)‖ / 3 := by
  refine (Krawczyk.certificate.norm_sub_zero_le
    Krawczyk.certificate_isCertified hx hz hzero).trans_eq ?_
  norm_num [Krawczyk.certificate]
  ring

/-! ## Eigenvalues and eigenvectors -/

/-- The symmetric matrix `!![2, 1; 1, 3]` has an eigenvalue within `1 / 1000` of `3.618`. The proof
only multiplies the matrix by the approximate eigenvector `(1, 1.618)`. -/
theorem eigenvalue_near : ∃ lam ∈ spectrum ℝ !![(2 : ℝ), 1; 1, 3], |lam - 3.618| ≤ 1 / 1000 := by
  refine EigenResidual.IsHermitian.exists_mem_spectrum_near (𝕜 := ℝ) (v := ![1, 1.618]) ?_ _ ?_
    (by norm_num) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    simpa using congrFun h 0
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The operator form for a symmetric operator on any finite-dimensional real or complex inner
product space: a unit vector with residual at most `ε` gives an eigenvalue within `ε`. -/
theorem operator_eigenvalue_near {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {μ : 𝕜}
    {v : E} (hv : ‖v‖ = 1) {ε : ℝ} (h : ‖T v - μ • v‖ ≤ ε) :
    ∃ lam : ℝ, Module.End.HasEigenvalue T (lam : 𝕜) ∧ ‖(lam : 𝕜) - μ‖ ≤ ε := by
  obtain ⟨lam, hlam, hle⟩ := EigenResidual.IsSymmetric.exists_hasEigenvalue_near hT μ
    (v := v) (by rintro rfl; simp at hv)
  exact ⟨lam, hlam, by simpa [hv] using hle.trans h⟩

/-- An approximate eigenvector near an isolated eigenvalue: if every eigenvalue except `d j` is at
least `δ > 0` away from `μ`, then `v` is within `‖T v - μ v‖ / δ` of its projection on the
eigenvector `b j`. -/
theorem eigenvector_error {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {T : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {d : ι → 𝕜}
    (hT : ∀ i, T (b i) = d i • b i) (j : ι) {μ : 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hj : ∀ i ≠ j, δ ≤ ‖d i - μ‖) (v : E) :
    ‖v - inner 𝕜 (b j) v • b j‖ ≤ ‖T v - μ • v‖ / δ := by
  rw [le_div_iff₀' hδ]
  simpa using EigenResidual.gap_mul_norm_sub_sum_le hT {j} hδ.le (by simpa using hj) v

end

end CAS.Examples.Numerics.ErrorBounds
