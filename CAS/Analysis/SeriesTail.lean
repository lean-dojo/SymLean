/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series that nearly telescope

If `f k` differs from `T k - T (k + 1)` by at most `U k - U (k + 1)`, where `T` tends to `0` and
`U ≥ 0`, then the partial sums of `f` converge, and the sum differs from `T 0` by at most `U 0`. So
a guess `T` for the tails of a series, together with a bound `U` of the same kind, proves an
enclosure of its sum. The two conditions compare neighbouring terms. For hypergeometric `f`, `T`
and `U` they are inequalities between rational functions.

The partial sums converge in their order. This is `HasSum` for the filter
`SummationFilter.conditional ℕ`, and it also covers alternating series that do not converge
absolutely. The same statement for `|f|` gives `Summable f`.

## Main results

* `hasSum_conditional_iff`: conditional summation over `ℕ` is the limit of the partial sums.
* `exists_hasSum_of_nearly_telescoping`: the convergence and the error bound.
* `tendsto_mul_zero_of_pow_mul_antitone`: a sequence `h W` tends to `0` when `|h| ^ c Z` does not
  increase and `W ^ c / Z` tends to `0`.
-/

public section

open Filter Topology Finset

namespace CAS.SeriesTail

/-- A series over `ℕ` has the conditional sum `S` when its partial sums tend to `S`. -/
theorem hasSum_conditional_iff {f : ℕ → ℝ} {S : ℝ} :
    HasSum f S (.conditional ℕ) ↔ Tendsto (fun n ↦ ∑ k ∈ range n, f k) atTop (𝓝 S) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

/-- The sum of an absolutely convergent series is the limit of its partial sums. -/
theorem hasSum_conditional {f : ℕ → ℝ} {S : ℝ} (h : HasSum f S) :
    HasSum f S (.conditional ℕ) :=
  Tendsto.mono_left h SummationFilter.LeAtTop.le_atTop

/-- The first `n` terms may be summed separately. -/
theorem hasSum_conditional_of_shift {f : ℕ → ℝ} {S : ℝ} (n : ℕ)
    (h : HasSum (fun k ↦ f (n + k)) S (.conditional ℕ)) :
    HasSum f (∑ k ∈ range n, f k + S) (.conditional ℕ) := by
  rw [hasSum_conditional_iff] at h ⊢
  rw [← tendsto_add_atTop_iff_nat n]
  refine (h.const_add (∑ k ∈ range n, f k)).congr fun m ↦ ?_
  rw [add_comm m n, sum_range_add]

section Shift

variable {f : ℕ → ℝ} {n : ℕ} {v S lo hi : ℝ}

/-- The limit of the partial sums from the first terms and the rest of the series. -/
theorem conditional_hasSum_of_first (first : ∑ k ∈ range n, f k = v)
    (h : HasSum (fun k ↦ f (k + n)) S (.conditional ℕ)) : HasSum f (v + S) (.conditional ℕ) := by
  rw [← first]
  exact hasSum_conditional_of_shift n (by simpa only [add_comm n] using h)

/-- The sum of a series from the first terms and the rest. -/
theorem hasSum_of_first (first : ∑ k ∈ range n, f k = v) (h : HasSum (fun k ↦ f (k + n)) S) :
    HasSum f (v + S) := by
  rw [← first, add_comm]
  exact (hasSum_nat_add_iff n).mp h

/-- Bounds of the limit of the partial sums from the first terms and bounds of the rest. -/
theorem conditional_bounds_of_first (first : ∑ k ∈ range n, f k = v)
    (h : Summable (fun k ↦ f (k + n)) (.conditional ℕ) ∧
      lo < tsum (fun k ↦ f (k + n)) (.conditional ℕ) ∧
        tsum (fun k ↦ f (k + n)) (.conditional ℕ) < hi) :
    Summable f (.conditional ℕ) ∧ v + lo < tsum f (.conditional ℕ) ∧
      tsum f (.conditional ℕ) < v + hi := by
  have sum := conditional_hasSum_of_first first h.1.hasSum
  rw [sum.tsum_eq]
  exact ⟨sum.summable, by linarith [h.2.1], by linarith [h.2.2]⟩

/-- Bounds of the sum of a series from the first terms and bounds of the rest. -/
theorem bounds_of_first (first : ∑ k ∈ range n, f k = v)
    (h : Summable (fun k ↦ f (k + n)) ∧ lo < ∑' k, f (k + n) ∧ ∑' k, f (k + n) < hi) :
    Summable f ∧ v + lo < ∑' k, f k ∧ ∑' k, f k < v + hi := by
  have sum := hasSum_of_first first h.1.hasSum
  rw [sum.tsum_eq]
  exact ⟨sum.summable, by linarith [h.2.1], by linarith [h.2.2]⟩

end Shift

variable {f T U : ℕ → ℝ}

/-- **Nearly telescoping series.** If `f k` is `T k - T (k + 1)` up to an error of at most
`U k - U (k + 1)`, `U ≥ 0` and `T` tends to `0`, then the partial sums of `f` converge and the limit
is `T 0` up to an error of at most `U 0`. -/
theorem exists_hasSum_of_nearly_telescoping
    (h : ∀ k, |f k - (T k - T (k + 1))| ≤ U k - U (k + 1)) (hU : ∀ k, 0 ≤ U k)
    (hT : Tendsto T atTop (𝓝 0)) :
    ∃ S, HasSum f S (.conditional ℕ) ∧ |S - T 0| ≤ U 0 := by
  set g : ℕ → ℝ := fun k ↦ f k - (T k - T (k + 1)) with hg
  have bound (n : ℕ) : ∑ k ∈ range n, |g k| ≤ U 0 := by
    refine (sum_le_sum fun k _ ↦ h k).trans ?_
    rw [sum_range_sub']
    linarith [hU n]
  have summable : Summable g :=
    .of_abs (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) bound)
  refine ⟨T 0 + ∑' k, g k, ?_, ?_⟩
  · rw [hasSum_conditional_iff]
    have := (summable.hasSum.tendsto_sum_nat.const_add (T 0)).sub hT
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [hg, sum_sub_distrib, sum_range_sub' T]
    ring
  · rw [add_sub_cancel_left]
    exact le_of_tendsto summable.hasSum.tendsto_sum_nat.abs
      (.of_forall fun n ↦ (abs_sum_le_sum_abs _ _).trans (bound n))

/-- A product `h W` tends to `0` when `|h| ^ c Z` does not increase, for a positive sequence `Z` and
`W ^ c / Z` tends to `0`. For `h k` of the size `k ^ (-μ)` with a rational `μ`,
powers of `k` serve as `Z`. -/
theorem tendsto_mul_zero_of_pow_mul_antitone {h W Z : ℕ → ℝ} {c K : ℕ}
    (hZ : ∀ k ≥ K, 0 < Z k)
    (step : ∀ k ≥ K, |h (k + 1)| ^ c * Z (k + 1) ≤ |h k| ^ c * Z k)
    (hW : Tendsto (fun k ↦ W k ^ c / Z k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ h k * W k) atTop (𝓝 0) := by
  set C := |h K| ^ c * Z K
  have bound : ∀ k ≥ K, |h k| ^ c * Z k ≤ C := fun k hk ↦
    Nat.le_induction le_rfl (fun k hk ih ↦ (step k hk).trans ih) k hk
  have power : Tendsto (fun k ↦ |h k * W k| ^ c) atTop (𝓝 0) := by
    have lim := hW.abs.const_mul C
    rw [abs_zero, mul_zero] at lim
    refine squeeze_zero' (.of_forall fun k ↦ by positivity) ?_ lim
    filter_upwards [eventually_ge_atTop K] with k hk
    have hz := hZ k hk
    calc |h k * W k| ^ c = |h k| ^ c * Z k * |W k ^ c / Z k| := by
          rw [abs_mul, mul_pow, abs_div, abs_of_pos hz, abs_pow]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound k hk) (abs_nonneg _)
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp power (ε ^ c) (pow_pos hε c)
  refine ⟨n, fun k hk ↦ ?_⟩
  have := hn k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs]
  exact lt_of_pow_lt_pow_left₀ c hε.le this

end CAS.SeriesTail
