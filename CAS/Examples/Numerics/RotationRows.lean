/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.RotationIteration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Eight powers of a rotation in packed rows

The angle `φ = arccos (3/5)` has cosine `3/5` and sine `4/5`. With ten fractional bits the base
is `(614, 819)`, stored with the bias `4096`, and one pass of `rotationRowsStrict` packs the first
eight iterates into two rows of 13-bit slots. The kernel evaluates the pass, and `abs_slot_sub_le`
bounds the error of slot `j` by `4 j` units of `1/1024`.
-/

@[expose] public section

namespace CAS.Examples.Numerics.RotationRows

open CAS.Numerics

/-- The angle with cosine `3/5` and sine `4/5`. -/
noncomputable def angle : ℝ := Real.arccos (3 / 5)

/-- The cosine of `angle` is `3/5`. -/
theorem cos_angle : Real.cos angle = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

/-- The sine of `angle` is `4/5`. -/
theorem sin_angle : Real.sin angle = 4 / 5 := by
  rw [angle, Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The packed rows of the cosines and sines of `0, φ, …, 7 φ`. -/
def rows : ℕ × ℕ := rotationRowsStrict 10 4096 (4096 + 614) (4096 + 819) 13 8

/-- The slots of the two rows, with the bias removed. -/
theorem slots_rows :
    (List.range 8).map (fun j ↦ ((slot 13 j rows.1 : ℤ) - 4096, (slot 13 j rows.2 : ℤ) - 4096)) =
      [(1024, 0), (614, 819), (-287, 982), (-958, 359), (-862, -551), (-77, -1020), (769, -674),
        (1000, 210)] := by decide +kernel

/-- Slot `j` of the rows is within `4 j` of `1024 cos (j φ)` and `1024 sin (j φ)`. -/
theorem abs_slot_sub_le {j : ℕ} (hj : j < 8) :
    |(slot 13 j rows.1 : ℝ) - 4096 - 2 ^ 10 * Real.cos (j * angle)| ≤ 4 * (j : ℝ) ∧
      |(slot 13 j rows.2 : ℝ) - 4096 - 2 ^ 10 * Real.sin (j * angle)| ≤ 4 * (j : ℝ) := by
  have h (k : ℕ) (hk : k < 8) := rotationIterate_approx (p := 10) (b := 4096) (U := 4096 + 614)
    (V := 4096 + 819) (φ := angle) (k := k) (by decide)
    (by rw [cos_angle, abs_le]; constructor <;> norm_num)
    (by rw [sin_angle, abs_le]; constructor <;> norm_num) (by omega)
  have hfit (k : ℕ) (hk : k < 8) := (h k hk).2.2
  rw [rows, rotationRowsStrict_eq, slot_rotationRows_fst hfit hj, slot_rotationRows_snd hfit hj]
  exact ⟨mod_cast (h j hj).1, mod_cast (h j hj).2.1⟩

end CAS.Examples.Numerics.RotationRows
