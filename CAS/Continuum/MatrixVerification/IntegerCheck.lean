/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.MatrixVerification.RowSum

/-!
# Integer checks of approximate inverses and residuals

A `ScaledInverse` holds integers: the entries of an approximate inverse `R` at a scale
`2 ^ inverseBits`, midpoints and radii at a scale `2 ^ bits` for the entries of a real matrix `J`,
and a bound `q`. Two tests on them use only integer sums and products:

* `matrixTest`: every absolute row sum of `1 - R J` is at most `q < 1`, for every `J` within the
  radii of the midpoints;
* `stepTest`: every entry of `R v` is at most `(1 - q) r`, for every vector `v` within given radii
  of given midpoints.

## Main results

* `isCertified`: the first test certifies the approximate inverse in the sense of
  `ResidualEntryBounds.IsCertified`, so `J` is invertible.
* `norm_mulVec_le`: the second test bounds `R v` in the maximum norm.
* `abs_sub_le_of_mulVec_eq`: both tests together, with `v = J x - b`, put every entry of the
  solution `y` of `J y = b` within `r` of `x`.

## Implementation notes

Since the radii are part of the data, one check covers a matrix known only by enclosures, such as a
matrix with irrational entries or the values of a Jacobian on a box. The kernel evaluates integer
sums with its built-in arithmetic and never normalizes a rational number in the `n ^ 3` products.
Who computes the data does not matter: only the two tests enter the theorems.

## References

* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>.
  Section 10 for approximate inverses, and Section 9 for matrices given by midpoints and radii.
-/

@[expose] public section

namespace CAS.Continuum.MatrixVerification

/-- Integer data for an approximate inverse of a matrix known within radii. -/
structure ScaledInverse (n : ℕ) where
  /-- The entries of the approximate inverse are `inverse i j / 2 ^ inverseBits`. -/
  inverseBits : ℕ
  /-- The numerators of the approximate inverse. -/
  inverse : Fin n → Fin n → ℤ
  /-- The midpoints and radii below have the denominator `2 ^ bits`. -/
  bits : ℕ
  /-- The numerators of the midpoints of the matrix. -/
  mid : Fin n → Fin n → ℤ
  /-- The numerators of the radii of the matrix. -/
  rad : Fin n → Fin n → ℕ
  /-- The bound for the absolute row sums of the residual is `bound / 2 ^ (inverseBits + bits)`. -/
  bound : ℕ

namespace ScaledInverse

variable {n : ℕ} (data : ScaledInverse n)

/-- The bound for the entry `(i, j)` of the residual `1 - R J`, at the scale
`2 ^ (inverseBits + bits)`. -/
def entryBound (i j : Fin n) : ℕ :=
  ((if i = j then 2 ^ (data.inverseBits + data.bits) else 0) -
      ∑ k, data.inverse i k * data.mid k j : ℤ).natAbs +
    ∑ k, (data.inverse i k).natAbs * data.rad k j

/-- Every row sum of `entryBound` is at most `bound`, and `bound` stands for a number below `1`. -/
def matrixTest : Bool :=
  decide (data.bound < 2 ^ (data.inverseBits + data.bits)) &&
    decide (∀ i, ∑ j, data.entryBound i j ≤ data.bound)

/-- Every entry of `R v` is at most `(1 - q) radius` when `v` is within `rad / 2 ^ bits` of
`mid / 2 ^ bits`. -/
def stepTest (mid : Fin n → ℤ) (rad : Fin n → ℕ) (radius : ℚ) : Bool :=
  decide (∀ i, (((∑ k, data.inverse i k * mid k).natAbs +
      ∑ k, (data.inverse i k).natAbs * rad k : ℕ) : ℚ) ≤
    ((2 ^ (data.inverseBits + data.bits) - data.bound : ℤ) : ℚ) * radius)

/-- The approximate inverse as a real matrix. -/
noncomputable def realInverse : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ data.inverse i j / 2 ^ data.inverseBits

/-- The matrix `J` has its entries within the radii of the midpoints. -/
def Encloses (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, |2 ^ data.bits * J i j - data.mid i j| ≤ data.rad i j

/-- The approximate-inverse candidate of a real matrix `J`. -/
noncomputable def candidate (J : Matrix (Fin n) (Fin n) ℝ) :
    ApproximateInverseCandidate (Fin n) ℝ where
  matrix := J
  proposedInverse := data.realInverse
  residualBound := data.bound / 2 ^ (data.inverseBits + data.bits)

/-- The entry bounds of the residual as rational numbers. -/
def entryBounds : ResidualEntryBounds (Fin n) :=
  fun i j ↦ data.entryBound i j / 2 ^ (data.inverseBits + data.bits)

variable {data} {J : Matrix (Fin n) (Fin n) ℝ}

/-- A combination of numbers within radii of midpoints, with integer coefficients. -/
private theorem abs_sum_sub_le {c mid : Fin n → ℤ} {rad : Fin n → ℕ} {v : Fin n → ℝ} {s : ℝ}
    (h : ∀ k, |s * v k - mid k| ≤ rad k) :
    |s * ∑ k, (c k : ℝ) * v k - ((∑ k, c k * mid k : ℤ) : ℝ)| ≤
      ((∑ k, (c k).natAbs * rad k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [show s * ((c k : ℝ) * v k) - c k * mid k = c k * (s * v k - mid k) by ring, abs_mul,
    Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

/-- **Soundness of `matrixTest`.** If the test passes, then the proposed inverse is a certified
approximate inverse of every real matrix within the radii of the midpoints. -/
theorem isCertified (h : data.matrixTest = true) (hJ : data.Encloses J) :
    data.entryBounds.IsCertified (data.candidate J) := by
  simp only [matrixTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hscale : (0 : ℝ) < 2 ^ (data.inverseBits + data.bits) := by positivity
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hsum := abs_sum_sub_le (c := data.inverse i) (fun k ↦ hJ k j)
    have hentry : (2 : ℝ) ^ (data.inverseBits + data.bits) * (data.candidate J).leftResidual i j =
        (if i = j then 2 ^ (data.inverseBits + data.bits) else 0) -
          2 ^ data.bits * ∑ k, (data.inverse i k : ℝ) * J k j := by
      simp only [ApproximateInverseCandidate.leftResidual, candidate, realInverse,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      field_simp
    rw [Real.norm_eq_abs, entryBounds, Rat.cast_div, le_div_iff₀ (by positivity)]
    push_cast
    rw [← abs_of_pos hscale, ← abs_mul, mul_comm]
    refine (congrArg abs hentry).trans_le ?_
    have hsplit : ((data.entryBound i j : ℕ) : ℝ) =
        |((if i = j then 2 ^ (data.inverseBits + data.bits) else 0) -
          ((∑ k, data.inverse i k * data.mid k j : ℤ) : ℝ))| +
        ((∑ k, (data.inverse i k).natAbs * data.rad k j : ℕ) : ℝ) := by
      rw [entryBound]
      push_cast
      split_ifs <;> simp
    rw [hsplit]
    refine le_trans ?_ (add_le_add_right hsum _)
    exact (abs_sub_le _ ((∑ k, data.inverse i k * data.mid k j : ℤ) : ℝ) _).trans_eq
      (by rw [abs_sub_comm (2 ^ data.bits * _)])
  · have hrow : ((∑ j, data.entryBound i j : ℕ) : ℝ) ≤ data.bound := by exact_mod_cast h.2 i
    simp only [entryBounds, candidate, ← Finset.sum_div]
    push_cast at hrow ⊢
    gcongr
  · simp only [candidate]
    push_cast
    rw [div_lt_one hscale]
    exact_mod_cast h.1

/-- **Soundness of `stepTest`.** If both tests pass, then `‖R v‖ ≤ (1 - q) radius` in the maximum
norm for every `v` within the radii of the midpoints. -/
theorem norm_mulVec_le {mid : Fin n → ℤ} {rad : Fin n → ℕ} {radius : ℚ}
    (hmatrix : data.matrixTest = true) (h : data.stepTest mid rad radius = true)
    (hradius : 0 ≤ radius) {v : Fin n → ℝ} (hv : ∀ k, |2 ^ data.bits * v k - mid k| ≤ rad k) :
    ‖data.realInverse.mulVec v‖ ≤ (1 - (data.candidate J).residualBound) * radius := by
  simp only [matrixTest, Bool.and_eq_true, decide_eq_true_eq] at hmatrix
  simp only [stepTest, decide_eq_true_eq] at h
  have hscale : (0 : ℝ) < 2 ^ (data.inverseBits + data.bits) := by positivity
  have hq : (0 : ℝ) ≤ 1 - (data.candidate J).residualBound := by
    simp only [candidate]
    push_cast
    rw [sub_nonneg, div_le_one hscale]
    exact_mod_cast hmatrix.1.le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (by exact_mod_cast hradius))).mpr fun i ↦ ?_
  have hsum := abs_sum_sub_le (c := data.inverse i) hv
  have hentry : (2 : ℝ) ^ (data.inverseBits + data.bits) * data.realInverse.mulVec v i =
      2 ^ data.bits * ∑ k, (data.inverse i k : ℝ) * v k := by
    simp only [Matrix.mulVec, dotProduct, realInverse, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    field_simp
  have hi : (((∑ k, data.inverse i k * mid k).natAbs +
      ∑ k, (data.inverse i k).natAbs * rad k : ℕ) : ℝ) ≤
        (2 ^ (data.inverseBits + data.bits) - data.bound) * radius := by exact_mod_cast h i
  rw [← mul_le_mul_iff_right₀ hscale, Real.norm_eq_abs]
  calc 2 ^ (data.inverseBits + data.bits) * |data.realInverse.mulVec v i|
      = |2 ^ data.bits * ∑ k, (data.inverse i k : ℝ) * v k| := by
        rw [← hentry, abs_mul, abs_of_pos hscale]
    _ ≤ |((∑ k, data.inverse i k * mid k : ℤ) : ℝ)| +
        ((∑ k, (data.inverse i k).natAbs * rad k : ℕ) : ℝ) := by
        linarith [abs_sub_abs_le_abs_sub (2 ^ data.bits * ∑ k, (data.inverse i k : ℝ) * v k)
          ((∑ k, data.inverse i k * mid k : ℤ) : ℝ)]
    _ ≤ _ := le_trans (le_of_eq (by push_cast; rw [Nat.cast_natAbs]; push_cast; rfl)) hi
    _ = _ := by
        simp only [candidate]
        push_cast
        field_simp

/-- **Certified solutions of a linear system.** If both tests pass for the matrix `J` and the
residual `J x - b`, then `J` is invertible, and every entry of the solution `y` of `J y = b` lies
within `radius` of the entry of `x`. -/
theorem abs_sub_le_of_mulVec_eq {mid : Fin n → ℤ} {rad : Fin n → ℕ} {radius : ℚ}
    (hmatrix : data.matrixTest = true) (hstep : data.stepTest mid rad radius = true)
    (hradius : 0 ≤ radius) (hJ : data.Encloses J) {x y b : Fin n → ℝ}
    (hres : ∀ k, |2 ^ data.bits * (J.mulVec x - b) k - mid k| ≤ rad k) (hy : J.mulVec y = b)
    (i : Fin n) : |y i - x i| ≤ radius := by
  have hcert := isCertified hmatrix hJ
  have hq : (0 : ℝ) < 1 - (data.candidate J).residualBound := sub_pos.mpr hcert.2.2
  have hbound := data.entryBounds.norm_sub_le (data.candidate J) hcert x hy
  have hdiv := hbound.trans <| (div_le_iff₀' hq).mpr
    (norm_mulVec_le (J := J) hmatrix hstep hradius hres)
  rw [abs_sub_comm]
  exact (norm_le_pi_norm (x - y) i).trans hdiv

end ScaledInverse

end CAS.Continuum.MatrixVerification
