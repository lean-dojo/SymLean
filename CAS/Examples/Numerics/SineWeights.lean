/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.SinWeightBounds
public import CAS.Numerics.SinWeightLowerBounds
import Mathlib.Tactic.IntervalCases

/-!
# The sine weights with two subintervals

For `N = 2` the nodes are `0`, `π/4` and `π/2`, and the weights of the rule for
`∫_0^{π/2} f (θ) sin θ dθ` are `1/15`, `8/15` and `2/5`. The weights read only the cosines
`cos (j π / 2)`, whose values `1, 0, -1, 0` are exact words of the table, so the bounds
`sinWeightUpper` and `sinWeightLower` with `q = 64` differ from the weights by rounding and by the
allowance for the table alone. The kernel evaluates both, and `quarterSinWeight_mem` places each
weight within `2 ^ (-60)` of its value.
-/

@[expose] public section

namespace CAS.Examples.Numerics.SineWeights

open CAS.Numerics CAS.Analysis Finset

/-- The word `2 ^ 63 + 2 ^ 62 cos (j π / 2)` at the even index `m = 2 j`. -/
def word (m : ℕ) : ℕ := [3 * 2 ^ 62, 2 ^ 63, 2 ^ 62, 2 ^ 63].getD (m / 2 % 4) 0

/-- The word at `2 j` holds the exact cosine of `j π / 2`. -/
theorem word_two_mul (j : ℕ) :
    ((word (2 * j) : ℝ) - 2 ^ 63) / 2 ^ 62 = Real.cos (j * (Real.pi / 2)) := by
  have hj : (j : ℝ) * (Real.pi / 2) =
      ((j % 4 : ℕ) : ℝ) * (Real.pi / 2) + (j / 4 : ℕ) * (2 * Real.pi) := by
    have h : (j : ℝ) = 4 * (j / 4 : ℕ) + (j % 4 : ℕ) := by exact_mod_cast (Nat.div_add_mod j 4).symm
    rw [h]
    ring
  rw [hj, Real.cos_add_nat_mul_two_pi, word, Nat.mul_div_cancel_left _ two_pos]
  have hr : j % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases j % 4
  · norm_num
  · norm_num
  · norm_num [mul_div_cancel₀]
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi]
    norm_num

/-- The weights computed from the table are the sine weights. -/
theorem quarterSinWeightApprox_word (n : ℕ) :
    quarterSinWeightApprox 2 n (fun m ↦ ((word m : ℝ) - 2 ^ 63) / 2 ^ 62) =
      quarterSinWeight 2 n := by
  unfold quarterSinWeightApprox quarterSinWeight
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  beta_reduce
  rw [mul_assoc 2 k n, word_two_mul]
  congr 3
  push_cast
  ring

/-- The upper bounds at the three nodes are at most `2 ^ (-60)` above `1/15, 8/15, 2/5`. -/
theorem sinWeightUpper_le : ∀ n < 3,
    (sinWeightUpper 2 64 word n : ℚ) / (2 * 2 ^ 64) ≤
      [1 / 15, 8 / 15, 2 / 5].getD n 0 + 1 / 2 ^ 60 := by decide +kernel

/-- The lower bounds at the three nodes are positive and at most `2 ^ (-60)` below
`1/15, 8/15, 2/5`. -/
theorem le_sinWeightLower : ∀ n < 3, 0 < sinWeightLower 2 64 word n ∧
    [1 / 15, 8 / 15, 2 / 5].getD n 0 - 1 / 2 ^ 60 ≤
      (sinWeightLower 2 64 word n : ℚ) / (2 * 2 ^ 64) := by decide +kernel

/-- Each sine weight lies within `2 ^ (-60)` of `1/15, 8/15, 2/5`. -/
theorem quarterSinWeight_mem {n : ℕ} (hn : n < 3) :
    |quarterSinWeight 2 n - (([1 / 15, 8 / 15, 2 / 5].getD n 0 : ℚ) : ℝ)| ≤ 1 / 2 ^ 60 := by
  have h : |quarterSinWeight 2 n -
      quarterSinWeightApprox 2 n (fun m ↦ ((word m : ℝ) - 2 ^ 63) / 2 ^ 62)| ≤
        2 / ((2 : ℕ) * 2 ^ 62) := by
    rw [quarterSinWeightApprox_word, sub_self, abs_zero]
    positivity
  have hu := quarterSinWeight_le_sinWeightUpper 2 64 (by decide) (by decide) word n h
  have hl := le_quarterSinWeight_of_sinWeightLower 2 64 (by decide) (by decide) word n h
    (le_sinWeightLower n hn).1
  have hu' := (Rat.cast_le (K := ℝ)).2 (sinWeightUpper_le n hn)
  have hl' := (Rat.cast_le (K := ℝ)).2 (le_sinWeightLower n hn).2
  push_cast at hu hl hu' hl'
  rw [abs_le]
  constructor <;> linarith

end CAS.Examples.Numerics.SineWeights
