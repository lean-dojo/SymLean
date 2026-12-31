/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Markov.Chain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Hitting probabilities and expected hitting times

For a finite Markov chain and a set `A` of states, the probabilities `h i` to reach `A` from `i` and
the expected times `t i` until then are solutions of linear equations, by a look at the first step:

`h i = ∑ j, P i j * h j` and `t i = 1 + ∑ j, P i j * t j` for `i ∉ A`.

These equations can have several solutions. The right one is singled out here by a set `Z` of states
from which `A` can't be reached, and by the fact that from every other state the chain reaches `A`
or `Z`. Both are statements about the entries of `P` that are zero and those that are positive.

## Main results

* `IsMarkovChain.real_exists_mem`: the probability that the chain is ever in `A`.
* `IsMarkovChain.lintegral_hittingTime`: the expectation of `hittingTime`.
* `IsMarkovChain.lintegral_hittingTime_eq_top`: this expectation is infinite when `Z` can be
  reached.

## References

* James R. Norris, *Markov Chains*, Cambridge University Press (1997), Section 1.3,
  <https://doi.org/10.1017/CBO9780511810633>.
-/

@[expose] public section

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CAS.Probability.Markov

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {A : Set S}
  [DecidablePred (· ∈ A)]

/-- On a function that is zero in `A`, one step of `absorbing A P` is zero in `A` and a step of `P`
elsewhere. -/
theorem absorbing_mulVec (f : S → ℝ) (i : S) :
    (absorbing A P *ᵥ f) i = if i ∈ A then f i else (P *ᵥ f) i := by
  split_ifs with hi
  · simp [absorbing, mulVec, dotProduct, hi, Matrix.one_apply]
  · simp [absorbing, mulVec, dotProduct, hi]

/-- Functions that are zero where the chain has stopped tend to zero under its powers, when the
chain stops from every state with positive probability. The rate is geometric. -/
theorem exists_abs_absorbing_pow_mulVec_le (hP : P ∈ rowStochastic ℝ S) {m : ℕ}
    (reach : ∀ i, ∃ j ∈ A, 0 < (absorbing A P ^ m) i j) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∃ B, ∀ n, ∀ f : S → ℝ, (∀ i ∈ A, f i = 0) →
      ∀ i, |(absorbing A P ^ n *ᵥ f) i| ≤ B * r ^ n * ‖f‖ := by
  choose a ha hpos using reach
  obtain ⟨r, hr, hr', B, hB⟩ := exists_norm_pow_mulVec_le (absorbing_mem_rowStochastic A hP)
    (V := {f | ∀ i ∈ A, f i = 0}) (w := fun i ↦ Pi.single (a i) 1) (m := m)
    (fun f hf i hi ↦ by rw [absorbing_mulVec, ite_eq_left hi, hf i hi]) (fun i ↦ by simp)
    (fun f hf i ↦ by simp [hf _ (ha i)])
    (fun i j hij ↦ by
      have : j = a i := by
        by_contra h
        exact hij (Pi.single_eq_of_ne h 1)
      exact this ▸ hpos i)
  exact ⟨r, hr, hr', B, fun n f hf i ↦
    (norm_le_pi_norm (absorbing A P ^ n *ᵥ f) i).trans (hB n f hf)⟩

/-- From a state outside `T`, where no step leads into `T`, it doesn't matter whether the chain also
stops in `T`. -/
theorem absorbing_union_pow_mulVec {T : Set S} [DecidablePred (· ∈ A ∪ T)]
    (closed : ∀ i ∉ T, i ∉ A → ∀ j ∈ T, P i j = 0) {f g : S → ℝ} (hfg : ∀ i ∉ T, f i = g i)
    (n : ℕ) : ∀ i ∉ T, (absorbing (A ∪ T) P ^ n *ᵥ f) i = (absorbing A P ^ n *ᵥ g) i := by
  induction n with
  | zero => simpa using hfg
  | succ n ih =>
    intro i hi
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, absorbing_mulVec, absorbing_mulVec]
    by_cases hA : i ∈ A
    · rw [ite_eq_left (Set.mem_union_left _ hA), ite_eq_left hA, ih i hi]
    · rw [ite_eq_right (by simp [hA, hi]), ite_eq_right hA]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ T
      · simp only [closed i hi hA j hj, zero_mul]
      · rw [ih j hj]

/-- The chain stays outside `A` forever in a set `Z` that it can't leave. -/
theorem absorbing_pow_mulVec_eq_one (hP : P ∈ rowStochastic ℝ S) {Z : Set S}
    (disjoint : ∀ i ∈ Z, i ∉ A) (closed : ∀ i ∈ Z, ∀ j ∉ Z, P i j = 0) (n : ℕ) :
    ∀ i ∈ Z, (absorbing A P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1) i = 1 := by
  induction n with
  | zero => simpa using disjoint
  | succ n ih =>
    intro i hi
    rw [pow_succ', ← mulVec_mulVec, absorbing_mulVec, ite_eq_right (disjoint i hi)]
    refine (sum_congr rfl fun j _ ↦ ?_).trans (sum_row_of_mem_rowStochastic hP i)
    by_cases hj : j ∈ Z
    · simp only [ih j hj, mul_one]
    · simp only [closed i hi j hj, zero_mul]

/-- For staying outside `A` it doesn't matter whether the chain also stops in a set `Z` that it
can't leave. -/
theorem absorbing_union_pow_mulVec_of_closed (hP : P ∈ rowStochastic ℝ S) {Z : Set S}
    [DecidablePred (· ∈ A ∪ Z)] (disjoint : ∀ i ∈ Z, i ∉ A)
    (closed : ∀ i ∈ Z, ∀ j ∉ Z, P i j = 0) (n : ℕ) :
    (absorbing (A ∪ Z) P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1) =
      absorbing A P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext i
    have value := absorbing_pow_mulVec_eq_one hP disjoint closed
    rw [pow_succ', ← mulVec_mulVec, ih, absorbing_mulVec]
    by_cases hA : i ∈ A
    · rw [ite_eq_left (Set.mem_union_left _ hA), pow_succ', ← mulVec_mulVec, absorbing_mulVec,
        ite_eq_left hA]
    by_cases hZ : i ∈ Z
    · rw [ite_eq_left (Set.mem_union_right _ hZ), value n i hZ, value (n + 1) i hZ]
    · rw [ite_eq_right (by simp [hA, hZ]), pow_succ', ← mulVec_mulVec, absorbing_mulVec,
        ite_eq_right hA]

/-- The first time when the path `x` is in `A`, and `⊤` when it never is: Mathlib's `hittingAfter`
from the time `0`, as an extended natural number, so that it can be integrated. -/
noncomputable def hittingTime {S : Type*} (A : Set S) (x : ℕ → S) : ℕ∞ :=
  Function.hittingAfter x A 0

/-- The hitting time is more than `n` when the path is outside `A` up to the time `n`. -/
theorem lt_hittingTime_iff {S : Type*} {A : Set S} {x : ℕ → S} {n : ℕ} :
    n < hittingTime A x ↔ ∀ k ≤ n, x k ∉ A := by
  rw [← not_le]
  exact (not_congr (Function.hittingAfter_le_iff (f := x) (A := A) (t₀ := 0) (t := n))).trans
    (by simp)

namespace IsMarkovChain

/-- The expected hitting time is the sum of the probabilities that the chain is still outside. -/
theorem lintegral_hittingTime_eq_tsum {S Ω : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} [MeasurableSpace Ω] {X : ℕ → Ω → S}
    {μ : Measure Ω} (hX : IsMarkovChain P X μ) (A : Set S) :
    ∫⁻ ω, (hittingTime A (X · ω) : ℝ≥0∞) ∂μ =
      ∑' n, μ {ω | ∀ k ≤ n, X k ω ∉ A} := by
  have count (τ : ℕ∞) : (τ : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < τ then 1 else 0 := by
    induction τ with
    | top => simp
    | coe t =>
      rw [tsum_eq_sum (s := range t) fun n hn ↦ by simpa using hn, sum_congr rfl fun n hn ↦
        ite_eq_left (by simpa using hn)]
      simp
  classical
  have measurable (n : ℕ) := hX.measurableSet_forall_notMem A n
  have sum (ω : Ω) : (hittingTime A (X · ω) : ℝ≥0∞) =
      ∑' n, {ω | ∀ k ≤ n, X k ω ∉ A}.indicator 1 ω := by
    refine (count _).trans (tsum_congr fun n ↦ ?_)
    rw [Set.indicator_apply]
    exact if_congr lt_hittingTime_iff rfl rfl
  simp only [sum]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (measurable n)).aemeasurable]
  exact tsum_congr fun n ↦ lintegral_indicator_one (measurable n)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  {X : ℕ → Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Hitting probabilities.** Let `h` be `1` in `A` and `0` in `Z`, and equal to its average after
one step elsewhere. When no step leaves `Z`, and from every state `A` or `Z` is reached with
positive probability, `h i` is the probability that the chain from `i` is ever in `A`. -/
theorem real_exists_mem (hX : IsMarkovChain P X μ) (hP : P ∈ rowStochastic ℝ S) {Z : Set S}
    [DecidablePred (· ∈ Z)] {h : S → ℝ} (one : ∀ i ∈ A, h i = 1) (zero : ∀ i ∈ Z, h i = 0)
    (step : ∀ i, i ∉ A → i ∉ Z → (P *ᵥ h) i = h i) (closed : ∀ i ∈ Z, ∀ j ∉ Z, P i j = 0) {m : ℕ}
    (reach : ∀ i, ∃ j ∈ A ∪ Z, 0 < (absorbing (A ∪ Z) P ^ m) i j)
    {i : S} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) : μ.real {ω | ∃ n, X n ω ∈ A} = h i := by
  classical
  have fixed : absorbing (A ∪ Z) P *ᵥ h = h := by
    funext i
    rw [absorbing_mulVec]
    split_ifs with hi
    · rfl
    · exact step i (fun hA ↦ hi (Or.inl hA)) fun hZ ↦ hi (Or.inr hZ)
  have disjoint : ∀ i ∈ Z, i ∉ A := fun i hZ hA ↦ by simpa [one i hA] using zero i hZ
  obtain ⟨r, hr, hr', B, hB⟩ := exists_abs_absorbing_pow_mulVec_le hP reach
  have survival (n : ℕ) : μ.real {ω | ∀ k ≤ n, X k ω ∉ A} = 1 - h i +
      (absorbing (A ∪ Z) P ^ n *ᵥ fun j ↦ h j - if j ∈ A then 1 else 0) i := by
    have split : (fun j ↦ if j ∈ A then (0 : ℝ) else 1) =
        (1 - h) + fun j ↦ h j - if j ∈ A then 1 else 0 := by
      funext j
      by_cases hj : j ∈ A <;> simp [hj]
    have power : absorbing (A ∪ Z) P ^ n *ᵥ (1 - h) = 1 - h := by
      have one : absorbing (A ∪ Z) P ^ n *ᵥ 1 = 1 :=
        one_vecMul_of_mem_rowStochastic (pow_mem (absorbing_mem_rowStochastic _ hP) n)
      rw [mulVec_sub, one]
      congr 1
      clear hB
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, fixed, ih (one_vecMul_of_mem_rowStochastic
          (pow_mem (absorbing_mem_rowStochastic _ hP) n))]
    rw [hX.real_forall_notMem A h0, ← absorbing_union_pow_mulVec_of_closed hP disjoint closed,
      split, mulVec_add, power]
    rfl
  have limit : Tendsto (fun n ↦ μ.real {ω | ∀ k ≤ n, X k ω ∉ A}) atTop (𝓝 (1 - h i)) := by
    simp only [survival]
    have small : Tendsto (fun n ↦ (absorbing (A ∪ Z) P ^ n *ᵥ fun j ↦
        h j - if j ∈ A then 1 else 0) i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hB n _ (fun j hj ↦ ?_) i) ?_
      · rcases hj with hj | hj
        · simp [hj, one j hj]
        · simp [disjoint j hj, zero j hj]
      · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul B).mul_const _
    simpa using small.const_add (1 - h i)
  have event : {ω | ∃ n, X n ω ∈ A} = (⋂ n, {ω | ∀ k ≤ n, X k ω ∉ A})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall, not_not]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, n, le_rfl, hn⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have measurable (n : ℕ) := hX.measurableSet_forall_notMem A n
  have continuity := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp <|
    tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (measurable n).nullMeasurableSet)
      (fun a b hab ω hω k hk ↦ hω k (hk.trans hab)) ⟨0, measure_ne_top μ _⟩
  rw [event, probReal_compl_eq_one_sub (.iInter measurable)]
  have : μ.real (⋂ n, {ω | ∀ k ≤ n, X k ω ∉ A}) = 1 - h i := tendsto_nhds_unique continuity limit
  rw [this, sub_sub_cancel]

/-- **Expected hitting times.** Let `t` be `0` in `A`, and `1` more than its average after one step
in the other states outside `T`. When no step leads into `T` from there, and the chain reaches `A`
with positive probability from every state outside `T`, `t i` is the expected time until the chain
from `i ∉ T` is in `A`. -/
theorem lintegral_hittingTime (hX : IsMarkovChain P X μ) (hP : P ∈ rowStochastic ℝ S) {T : Set S}
    [DecidablePred (· ∈ T)] {t : S → ℝ} (zero : ∀ i ∈ A, t i = 0)
    (step : ∀ i, i ∉ A → i ∉ T → 1 + (P *ᵥ t) i = t i)
    (closed : ∀ i ∉ T, i ∉ A → ∀ j ∈ T, P i j = 0) {m : ℕ}
    (reach : ∀ i, ∃ j ∈ A ∪ T, 0 < (absorbing (A ∪ T) P ^ m) i j)
    {i : S} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (hi : i ∉ T) :
    ∫⁻ ω, (hittingTime A (X · ω) : ℝ≥0∞) ∂μ = ENNReal.ofReal (t i) := by
  obtain ⟨r, hr, hr', B, hB⟩ := exists_abs_absorbing_pow_mulVec_le hP reach
  -- The times with the value `0` in `T`, and the number of steps outside both sets.
  let u (j : S) : ℝ := if j ∈ T then 0 else t j
  let c (j : S) : ℝ := if j ∈ A ∪ T then 0 else 1
  have hu : absorbing (A ∪ T) P *ᵥ u = u - c := by
    funext j
    rw [absorbing_mulVec, Pi.sub_apply]
    by_cases hj : j ∈ A ∪ T
    · have hu : u j = 0 := by
        by_cases hT : j ∈ T
        · simp only [u, hT, ite_true]
        · simp only [u, hT, ite_false, zero j (hj.resolve_right hT)]
      simp only [hj, ite_true, c, hu, sub_zero]
    · have hA : j ∉ A := fun h ↦ hj (Or.inl h)
      have hT : j ∉ T := fun h ↦ hj (Or.inr h)
      have average : (P *ᵥ u) j = (P *ᵥ t) j := by
        refine sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ∈ T
        · simp only [closed j hT hA k hk, zero_mul]
        · simp only [u, hk, ite_false]
      simp only [hj, ite_false, average, u, hT, c, ← step j hA hT]
      ring
  have sums (n : ℕ) : ∑ k ∈ range n, (absorbing (A ∪ T) P ^ k *ᵥ c) i =
      u i - (absorbing (A ∪ T) P ^ n *ᵥ u) i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, ← mulVec_mulVec, hu, mulVec_sub, Pi.sub_apply]
      ring
  have survival (n : ℕ) :
      μ.real {ω | ∀ k ≤ n, X k ω ∉ A} = (absorbing (A ∪ T) P ^ n *ᵥ c) i := by
    rw [hX.real_forall_notMem A h0]
    exact (absorbing_union_pow_mulVec closed (fun j hj ↦ by simp [c, hj]) n i hi).symm
  have total : HasSum (fun n ↦ μ.real {ω | ∀ k ≤ n, X k ω ∉ A}) (t i) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg) _).mpr ?_
    simp only [survival, sums]
    have small : Tendsto (fun n ↦ (absorbing (A ∪ T) P ^ n *ᵥ u) i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hB n u (fun j hj ↦ ?_) i) ?_
      · by_cases hT : j ∈ T
        · simp [u, hT]
        · simp [u, hT, zero j (hj.resolve_right hT)]
      · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul B).mul_const _
    simpa [u, hi] using small.const_sub (u i)
  rw [hX.lintegral_hittingTime_eq_tsum A, ← total.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) total.summable]
  exact tsum_congr fun n ↦ (ofReal_measureReal (measure_ne_top μ _)).symm

/-- **Infinite hitting times.** When the chain from `i` reaches with positive probability, before it
is in `A`, a set `Z` that it can't leave and that is disjoint from `A`, the expected time until it
is in `A` is infinite. -/
theorem lintegral_hittingTime_eq_top (hX : IsMarkovChain P X μ) (hP : P ∈ rowStochastic ℝ S)
    {Z : Set S} (disjoint : ∀ i ∈ Z, i ∉ A) (closed : ∀ i ∈ Z, ∀ j ∉ Z, P i j = 0) {m : ℕ} {i : S}
    (reach : ∃ j ∈ Z, 0 < (absorbing A P ^ m) i j) (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) :
    ∫⁻ ω, (hittingTime A (X · ω) : ℝ≥0∞) ∂μ = ⊤ := by
  obtain ⟨j, hj, hpos⟩ := reach
  have bound (n : ℕ) : (absorbing A P ^ m) i j ≤ μ.real {ω | ∀ k ≤ n, X k ω ∉ A} := by
    have later : μ.real {ω | ∀ k ≤ m + n, X k ω ∉ A} ≤ μ.real {ω | ∀ k ≤ n, X k ω ∉ A} :=
      measureReal_mono fun ω hω k hk ↦ hω k (by omega)
    refine le_trans ?_ later
    have stochastic := pow_mem (absorbing_mem_rowStochastic A hP)
    rw [hX.real_forall_notMem A h0, pow_add, ← mulVec_mulVec]
    calc (absorbing A P ^ m) i j = (absorbing A P ^ m) i j *
          (absorbing A P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1) j := by
          rw [absorbing_pow_mulVec_eq_one hP disjoint closed n j hj, mul_one]
      _ ≤ _ := single_le_sum (f := fun j ↦ (absorbing A P ^ m) i j *
          (absorbing A P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1) j) (fun a _ ↦ by
        refine mul_nonneg ((stochastic m).1 i a) ?_
        exact nonneg_mulVec_of_mem_rowStochastic (stochastic n) (fun b ↦ by split_ifs <;> simp) a)
        (mem_univ j)
  rw [hX.lintegral_hittingTime_eq_tsum A, eq_top_iff]
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal ((absorbing A P ^ m) i j) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using hpos)).symm
    _ ≤ _ := tsum_le_tsum fun n ↦
      (ENNReal.ofReal_le_ofReal (bound n)).trans (ofReal_measureReal (measure_ne_top μ _)).le

end IsMarkovChain

end CAS.Probability.Markov
