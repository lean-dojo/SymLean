/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.Sums
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# A sum of roots bounded by one pass over a coefficient tree

The leaves of a tree of depth two hold upper bounds of `1000 √(i + 1)` for `i < 3` and a padding
leaf `0`. One pass of `CoefficientTree.sumMap` adds `(i + 1) * leaf i`, and
`CoefficientTree.sum_le_sumMap` gives `√1 + 2 √2 + 3 √3 ≤ 9.029`; the sum is `9.0245…`.
-/

@[expose] public section

namespace CAS.Examples.Numerics.TreeSums

open CAS.Numerics

/-- Upper bounds of `1000 √1`, `1000 √2` and `1000 √3`, and a padding leaf. -/
def roots : CoefficientTree 2 :=
  .branch (.branch (.leaf 1000) (.leaf 1415)) (.branch (.leaf 1733) (.leaf 0))

/-- The pass over the tree, by evaluation: `1000 + 2 * 1415 + 3 * 1733 + 4 * 0`. -/
theorem sumMap_roots : roots.sumMap (fun i c ↦ (i + 1) * c) 0 = 9029 := by decide +kernel

/-- The square of each of the first three leaves is at least `1000² (i + 1)`. -/
theorem le_lookup_sq : ∀ i < 3, 1000 ^ 2 * (i + 1) ≤ roots.lookup i ^ 2 := by decide +kernel

/-- The sum `√1 + 2 √2 + 3 √3` is at most `9.029`. -/
theorem sum_le : ∑ i : Fin 3, ((i : ℕ) + 1 : ℝ) * √((i : ℕ) + 1) ≤ 9029 / 1000 := by
  have h := roots.sum_le_sumMap (n := 3) (by decide)
    (fun i ↦ ((i : ℕ) + 1 : ℝ) * √((i : ℕ) + 1)) (fun i c ↦ (i + 1) * c) 1000 (by norm_num)
    fun i ↦ ?_
  · rwa [sumMap_roots] at h
  have hi : (1000 ^ 2 * ((i : ℕ) + 1) : ℝ) ≤ (roots.lookup i : ℝ) ^ 2 := by
    exact_mod_cast le_lookup_sq i i.isLt
  push_cast
  rw [mul_div_assoc]
  gcongr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

end CAS.Examples.Numerics.TreeSums
