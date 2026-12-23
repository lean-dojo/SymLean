/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.MapNormChecks
public import CAS.Numerics.SandwichCheck
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Abs

/-!
# Matrix inequalities by an integer `LDLᵀ` check

Three inequalities between quadratic forms on `ℝ²`, one for each reduction to `ldltCheck`. In
each case the kernel accepts the check, and rejects it for a constant that is too small.

* `sandwich_nonneg`: `(7/8) B - B A B ⪰ 0` for `A = !![2, 1; 1, 2]` and `B = (3/4) A⁻¹`. The
  least possible factor is `3/4`; the check rejects `5/8`.
* `mass_le`: `3 c₀² + 2 c₀ c₁ + 3 c₁² ≤ 5 (y₀² + y₁²)` for `c = (y₀ + y₁ / 2, y₁ / 2)`. The least
  possible constant is `(5 + √17) / 2`, about `4.56`; the check rejects `9/2`.
* `capture_le`: `(√2/4) a₀² + (1/6) a₀ a₁ + (√2/9) a₁² ≤ (a₀ + a₁ / 2)² + a₁²`. The entry `√2` is
  known to the check only through the center `23/16` and the error `1/16`.
-/

@[expose] public section

namespace CAS.Examples.Numerics.MatrixInequalities

open CAS.Numerics

/-! ### A sandwich `g B - B A B` -/

/-- The entries of `A`. -/
def middle : Fin 2 → Fin 2 → ℤ := ![![2, 1], ![1, 2]]

/-- The numerators of `B = (3/4) A⁻¹` over `4`. -/
def outer : Fin 2 → Fin 2 → ℤ := ![![2, -1], ![-1, 2]]

/-- The matrix `A` over the reals. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := .of fun i j ↦ middle i j

/-- The matrix `B = (3/4) A⁻¹` over the reals. -/
noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := .of fun i j ↦ outer i j / 4

/-- The product `4 B A`. -/
def outerMiddle : Fin 2 → Fin 2 → ℤ := ![![3, 0], ![0, 3]]

/-- A rounded factor of `(7/8) B - B A B - (3/128) I`, seven fractional bits. -/
def sandwichFactor : Fin 2 → Fin 2 → ℤ := ![![128, 0], ![-102, 128]]

/-- The check accepts `g = 7/8` with the shift `1/64`. -/
theorem sandwichCheck_accepts :
    sandwichCheck middle outer outerMiddle sandwichFactor ![5, 1] 7 0 2 3 (1 / 64) = true := by
  decide +kernel

/-- The check rejects `g = 5/8`, for which the form takes negative values. -/
theorem sandwichCheck_rejects :
    sandwichCheck middle outer outerMiddle sandwichFactor ![5, 1] 5 0 2 3 0 = false := by
  decide +kernel

/-- The form of `(7/8) B - B A B` is nonnegative. -/
theorem sandwich_nonneg (v : Fin 2 → ℝ) :
    0 ≤ ∑ i, ∑ j, (7 / 8 * B i j - (B * A * B) i j) * v i * v j := by
  have h := quadForm_sandwich_nonneg_of_sandwichCheck sandwichCheck_accepts v
  have hA : (Matrix.of fun i j ↦ (middle i j : ℝ) / 2 ^ 0) = A := by
    ext i j; simp [A]
  have hB : (Matrix.of fun i j ↦ (outer i j : ℝ) / 2 ^ 2) = B := by
    ext i j; norm_num [B]
  rw [hA, hB] at h
  convert h using 8
  norm_num

/-! ### The mass bound of a coordinate map -/

/-- The numerators of the map `y ↦ (y₀ + y₁ / 2, y₁ / 2)` over `2`. -/
def massMap : Fin 2 → Fin 2 → ℤ := ![![2, 1], ![0, 1]]

/-- The mass check accepts the bound `10 / 2 = 5`. -/
theorem massMapMatrix_accepts :
    ldltCheck (massMapMatrix massMap middle 1 2 1 1 10) ![![8, 0], ![-8, 8]] ![16, 8]
      (1 + 2 * 1) 0 = true := by decide +kernel

/-- The mass check rejects the bound `9 / 2`. -/
theorem massMapMatrix_rejects :
    ldltCheck (massMapMatrix massMap middle 1 2 1 1 9) ![![8, 0], ![-8, 8]] ![16, 8]
      (1 + 2 * 1) 0 = false := by decide +kernel

/-- The inequality of the mass check, written out. -/
theorem mass_le (y₀ y₁ : ℝ) :
    3 * (y₀ + y₁ / 2) ^ 2 + 2 * (y₀ + y₁ / 2) * (y₁ / 2) + 3 * (y₁ / 2) ^ 2 ≤
      5 * (y₀ ^ 2 + y₁ ^ 2) := by
  have h := form_le_of_ldltCheck_massMapMatrix massMapMatrix_accepts ![y₀, y₁]
  simp only [Fin.sum_univ_two, massMap, middle, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  push_cast at h
  linarith

/-! ### The capture bound of a coordinate map -/

/-- The symmetric form of the capture bound, with an irrational diagonal. -/
noncomputable def form : Fin 2 → Fin 2 → ℝ := ![![√2, 1 / 2], ![1 / 2, √2]]

/-- The numerators of the center of `form` over `16`. -/
def center : Fin 2 → Fin 2 → ℤ := ![![23, 8], ![8, 23]]

/-- The numerators of the matrix `Z = !![1, 0; 1/2, 1]` over `2`. -/
def captureMap : Fin 2 → Fin 2 → ℤ := ![![2, 0], ![1, 2]]

/-- The numerators of the scales `2` and `3` over `2`. -/
def scales : Fin 2 → ℤ := ![4, 6]

/-- The capture check accepts `captureMap` with these scales. -/
theorem captureMapMatrix_accepts :
    ldltCheck (captureMapMatrix captureMap scales center 1 1 4 4) ![![16, 0], ![17, 16]]
      ![37, 100] (2 * 1 + 2 * 1) 0 = true := by decide +kernel

/-- The capture check rejects the scales `1` and `3/2`, half of the ones above. -/
theorem captureMapMatrix_rejects :
    ldltCheck (captureMapMatrix captureMap ![2, 3] center 1 1 4 4) ![![16, 0], ![17, 16]]
      ![37, 100] (2 * 1 + 2 * 1) 0 = false := by decide +kernel

/-- Every entry of `form` is within `1/16` of its center. -/
theorem abs_form_sub_center_le (i j : Fin 2) :
    |form i j - (center i j : ℝ) / 2 ^ 4| ≤ 1 / 2 ^ 4 := by
  have h₁ : (11 / 8 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : √2 ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.2 (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [form, center, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    rw [abs_le] <;> constructor <;> push_cast <;> linarith

/-- The inequality of the capture check, written out. -/
theorem capture_le (a₀ a₁ : ℝ) :
    √2 / 4 * a₀ ^ 2 + 1 / 6 * a₀ * a₁ + √2 / 9 * a₁ ^ 2 ≤ (a₀ + a₁ / 2) ^ 2 + a₁ ^ 2 := by
  have h := form_le_of_ldltCheck_captureMapMatrix (by decide) (by decide)
    captureMapMatrix_accepts abs_form_sub_center_le (by decide) ![a₀, a₁]
  simp only [Fin.sum_univ_two, form, captureMap, scales, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  push_cast at h
  linarith

end CAS.Examples.Numerics.MatrixInequalities
