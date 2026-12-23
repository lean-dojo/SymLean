/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Eigenvalue and eigenvector errors from residuals

Let `T` be a linear operator with an orthonormal basis of eigenvectors `b i` for the eigenvalues
`d i`. For a proposed eigenpair `(μ, v)`, the residual `T v - μ v` bounds two errors: how far `v` is
from the span of the eigenvectors whose eigenvalues are near `μ`, and how far `μ` is from the
spectrum.

## Main results

* `gap_mul_norm_sub_sum_le`: if every eigenvalue outside a set `S` of indices is at least `δ` away
  from `μ`, then `δ ‖v - ∑ i ∈ S, ⟪b i, v⟫ b i‖ ≤ ‖T v - μ v‖`.
* `exists_eigenvalue_near`: some eigenvalue `d i` has `‖d i - μ‖ ‖v‖ ≤ ‖T v - μ v‖`.
* `IsSymmetric.exists_hasEigenvalue_near`: the second bound for a symmetric operator on a
  finite-dimensional real or complex inner product space, with a real eigenvalue.
* `IsHermitian.exists_mem_spectrum_near`: for a Hermitian matrix `A` and `v ≠ 0`, if the squared
  Euclidean norm of `A v - μ v` is at most `ε²` times that of `v`, then the real spectrum of `A` has
  a point within `ε` of `μ`.

## Implementation notes

In the basis `b`, the coordinates of the residual are `(d i - μ) ⟪b i, v⟫`. Parseval's identity then
gives the first bound, and the second is its case `S = ∅`. No invertibility and no approximate
inverse enters, in contrast to `CAS/Analysis/Stability.lean`.

## References

* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>. Section 13.4
  for verified eigenvalues.
* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., The Johns Hopkins
  University Press, Baltimore, 2013, <https://doi.org/10.56021/9781421407944>. Section 8.1 for the
  perturbation theory of symmetric matrices.
-/

@[expose] public section

namespace CAS.Analysis.EigenResidual

open Module (finrank)
open Module.End (HasEigenvalue)
open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
variable {T : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {d : ι → 𝕜}

/-- **A residual bounds the error of an eigenvector.** Let `T b i = d i b i` for an orthonormal
basis `b`. If every eigenvalue `d i` with `i ∉ S` has distance at least `δ` from `μ`, then the part
of `v` outside the span of the `b i` with `i ∈ S` has norm at most `‖T v - μ v‖ / δ`. -/
theorem gap_mul_norm_sub_sum_le (hT : ∀ i, T (b i) = d i • b i) (S : Finset ι) {μ : 𝕜} {δ : ℝ}
    (hδ : 0 ≤ δ) (hS : ∀ i ∉ S, δ ≤ ‖d i - μ‖) (v : E) :
    δ * ‖v - ∑ i ∈ S, ⟪b i, v⟫_𝕜 • b i‖ ≤ ‖T v - μ • v‖ := by
  classical
  have hres (i : ι) : ⟪b i, T v - μ • v⟫_𝕜 = (d i - μ) * ⟪b i, v⟫_𝕜 := by
    have hTv : T v = ∑ j, ⟪b j, v⟫_𝕜 • d j • b j := by
      conv_lhs => rw [← b.sum_repr v]
      simp [hT, b.repr_apply_apply]
    rw [inner_sub_right, inner_smul_right, hTv, inner_sum, Finset.sum_eq_single i, sub_mul]
    · simp [inner_smul_right, mul_comm]
    · intro j _ hj
      simp [inner_smul_right, b.inner_eq_zero hj.symm]
    · simp
  have hpart (i : ι) : ⟪b i, v - ∑ j ∈ S, ⟪b j, v⟫_𝕜 • b j⟫_𝕜 =
      if i ∈ S then 0 else ⟪b i, v⟫_𝕜 := by
    rw [inner_sub_right, inner_sum]
    simp only [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs <;> simp
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hres, hpart, norm_mul, mul_pow]
  split_ifs with hi
  · simpa using by positivity
  · gcongr
    exact hS i hi

/-- **A residual bounds the error of an eigenvalue.** If `T` has an orthonormal basis of
eigenvectors `b i` with eigenvalues `d i`, then every `v ≠ 0` and `μ` have an `i` with
`‖d i - μ‖ ‖v‖ ≤ ‖T v - μ v‖`. -/
theorem exists_eigenvalue_near (hT : ∀ i, T (b i) = d i • b i) (μ : 𝕜) {v : E} (hv : v ≠ 0) :
    ∃ i, ‖d i - μ‖ * ‖v‖ ≤ ‖T v - μ • v‖ := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (by simpa using (b.sum_repr v).symm)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ ‖d i - μ‖) hne
  exact ⟨i, by simpa using
    gap_mul_norm_sub_sum_le hT ∅ (norm_nonneg (d i - μ)) (fun j _ ↦ hi j (Finset.mem_univ j)) v⟩

/-- For a symmetric operator `T` on a finite-dimensional inner product space, every `v ≠ 0` and `μ`
have a real eigenvalue `lam` of `T` with `‖lam - μ‖ ‖v‖ ≤ ‖T v - μ v‖`. -/
theorem IsSymmetric.exists_hasEigenvalue_near [FiniteDimensional 𝕜 E] (hT : T.IsSymmetric) (μ : 𝕜)
    {v : E} (hv : v ≠ 0) :
    ∃ lam : ℝ, HasEigenvalue T (lam : 𝕜) ∧ ‖(lam : 𝕜) - μ‖ * ‖v‖ ≤ ‖T v - μ • v‖ := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_near (b := hT.eigenvectorBasis rfl)
    (d := fun i ↦ (hT.eigenvalues rfl i : 𝕜)) (hT.apply_eigenvectorBasis rfl) μ hv
  exact ⟨_, hT.hasEigenvalue_eigenvalues rfl i, hi⟩

/-- For a Hermitian matrix `A`, a vector `v ≠ 0` and a real `μ`, a residual with
`∑ i, ‖(A v - μ v) i‖² ≤ ε² ∑ i, ‖v i‖²` puts a point of the real spectrum of `A` within `ε` of
`μ`. -/
theorem IsHermitian.exists_mem_spectrum_near [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (μ : ℝ) {v : ι → 𝕜} (hv : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, ‖(A.mulVec v - (μ : 𝕜) • v) i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    ∃ lam ∈ spectrum ℝ A, |lam - μ| ≤ ε := by
  have hv' : WithLp.toLp 2 v ≠ 0 := by simpa using hv
  obtain ⟨i, hi⟩ := exists_eigenvalue_near (T := Matrix.toEuclideanLin A)
    (b := hA.eigenvectorBasis) (d := fun i ↦ (hA.eigenvalues i : 𝕜))
    (fun i ↦ by
      ext k
      simpa [RCLike.real_smul_eq_coe_mul] using congrFun (hA.mulVec_eigenvectorBasis i) k)
    (μ : 𝕜) hv'
  refine ⟨_, hA.eigenvalues_mem_spectrum_real i, ?_⟩
  have hres : ‖Matrix.toEuclideanLin A (WithLp.toLp 2 v) - (μ : 𝕜) • WithLp.toLp 2 v‖ ≤
      ε * ‖WithLp.toLp 2 v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact h
  have hnorm : ‖(hA.eigenvalues i : 𝕜) - μ‖ = |hA.eigenvalues i - μ| := by
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
  rw [hnorm] at hi
  exact le_of_mul_le_mul_right (hi.trans hres) (norm_pos_iff.mpr hv')

end CAS.Analysis.EigenResidual
