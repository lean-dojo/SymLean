/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.LaurentGram
import Mathlib.Tactic.IntervalCases

/-!
# A Gram value of two packed rows

The rows `ξ = (1, -2)` and `η = (3, -1)` are stored in 16-bit slots with the offset `4`. The
operator with the coefficients `10` on the diagonal and `-1, -2, -3` in the window takes `η` to
`u = (25, -17)`; `laurentApply` computes it on the packed row in one product, with the offset
`40`. The Gram value `ξ₀ u₁ + ξ₁ u₀` is then `-67`: the kernel reads it from the packed rows
(`gram_eq`), and `gram_eq_sum` obtains it from `laurentGramValue_eq`, whose premises hold here.
-/

@[expose] public section

namespace CAS.Examples.Numerics.LaurentGram

open CAS.Numerics Finset

/-- The entries of the first row. -/
def ξ (t : ℕ) : ℤ := [1, -2].getD t 0

/-- The entries of the image of the second row `(3, -1)`. -/
def u (v : ℕ) : ℤ := [25, -17].getD v 0

/-- The packed row of `ξ` with the offset `4`. -/
def first : ℕ := packSlots 16 2 fun t ↦ [5, 2].getD t 0

/-- The packed row of the image of `(3, -1)` with the offset `40`, computed from the packed row
`(7, 3)`, the packed window `(1, 2, 3)` and the constants `(12, 20)`. -/
def applied : ℕ :=
  laurentApply 16 2 10 (packSlots 16 3 fun s ↦ [1, 2, 3].getD s 0)
    (packSlots 16 2 fun v ↦ [12, 20].getD v 0) (packSlots 16 2 fun y ↦ [7, 3].getD y 0)

/-- The applied row holds `25 + 40` and `-17 + 40`. -/
theorem applied_eq : applied = packSlots 16 2 fun v ↦ [65, 23].getD v 0 := by decide +kernel

/-- `laurentApply_eq` gives the slots of the applied row: its premises hold for these rows. -/
theorem applied_eq_sums :
    applied = packSlots 16 2 fun v ↦ 10 * [7, 3].getD v 0 + [12, 20].getD v 0 -
      ∑ y ∈ range 2, [1, 2, 3].getD (v + (2 - 1) - y) 0 * [7, 3].getD y 0 :=
  laurentApply_eq (a := 3) (b := 7) (by decide) (by decide) (by decide) (by decide)

/-- The Gram value of the packed rows, by evaluation. -/
theorem gram_eq : laurentGramValue 16 2 4 40 first applied = -67 := by decide +kernel

/-- The Gram value of the packed rows, by the theorem. -/
theorem gram_eq_sum :
    laurentGramValue 16 2 4 40 first applied = ∑ t ∈ range 2, ξ t * u (2 - 1 - t) := by
  rw [applied_eq]
  exact laurentGramValue_eq (A := 5) (B := 65) ξ u (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end CAS.Examples.Numerics.LaurentGram
