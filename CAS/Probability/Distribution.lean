/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Probability.HasLaw

/-!
# Probabilities of events from the tails of a law

## Main definitions

* `HasTail μ x b c`: a variable with the law `μ` is below `x` with the probability `b`, and it is at
  least `x` with the probability `c`.
* `HasMass μ s v`: the measurable set `s` has the probability `v`.

## Main results

* `HasTail.iio`, `HasTail.ici`, `HasTail.ico`, `HasMass.union`: the probability of a union of
  disjoint half-open intervals from the tails at their ends.
* `HasMass.of_agree`: a law without atoms gives an event the probability of a union of intervals
  that agrees with it off a finite set. `HasMass.of_iff` is the statement for any law.

The tails of the laws of Mathlib are in `CAS.Probability.Tail`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace CAS.Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `P(X < x) = b` and `P(X ≥ x) = c` for a variable `X` with the law `μ`. -/
structure HasTail [LinearOrder α] (μ : Measure α) (x : α) (b c : ℝ) : Prop where
  /-- The law has the total mass `1`. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The probability of the values below `x`. -/
  below : μ.real (Iio x) = b
  /-- The probability of the other values. -/
  above : μ.real (Ici x) = c

/-- The law `μ` gives the set `s` the probability `v`. -/
structure HasMass (μ : Measure α) (s : Set α) (v : ℝ) : Prop where
  /-- The set is measurable. -/
  measurableSet : MeasurableSet s
  /-- The probability. -/
  real_eq : μ.real s = v

section Order

variable [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [OpensMeasurableSpace α]
  {x y : α} {b c b' c' : ℝ}

/-- The tails from the lower one. -/
theorem HasTail.of_below [IsProbabilityMeasure μ] (h : μ.real (Iio x) = b) (hc : c = 1 - b) :
    HasTail μ x b c :=
  ⟨inferInstance, h, by rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, h, hc]⟩

/-- The tails from the upper one. -/
theorem HasTail.of_above [IsProbabilityMeasure μ] (h : μ.real (Ici x) = c) (hb : b = 1 - c) :
    HasTail μ x b c :=
  ⟨inferInstance, by rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici, h, hb], h⟩

omit [TopologicalSpace α] [OrderClosedTopology α] [OpensMeasurableSpace α] in
/-- Replace the probabilities by equal ones. -/
theorem HasTail.congr (h : HasTail μ x b c) (hb : b = b') (hc : c = c') :
    HasTail μ x b' c' :=
  hb ▸ hc ▸ h

/-- Below a number that a variable is at least, there is nothing. -/
theorem HasTail.zero_of_le (h : HasTail μ x 0 1) (hy : y ≤ x) : HasTail μ y 0 1 := by
  have := h.isProbabilityMeasure
  exact .of_below (le_antisymm ((measureReal_mono (Iio_subset_Iio hy)).trans h.below.le)
    measureReal_nonneg) (by simp)

/-- Above a number that a variable is always below, there is nothing. -/
theorem HasTail.one_of_le (h : HasTail μ x 1 0) (hy : x ≤ y) : HasTail μ y 1 0 := by
  have := h.isProbabilityMeasure
  exact .of_above (le_antisymm ((measureReal_mono (Ici_subset_Ici.mpr hy)).trans h.above.le)
    measureReal_nonneg) (by simp)

/-- The probability of `X < x`. -/
theorem HasTail.iio (h : HasTail μ x b c) : HasMass μ (Iio x) b :=
  ⟨measurableSet_Iio, h.below⟩

/-- The probability of `X ≥ x`. -/
theorem HasTail.ici (h : HasTail μ x b c) : HasMass μ (Ici x) c := ⟨measurableSet_Ici, h.above⟩

/-- The probability of `x ≤ X < y`. -/
theorem HasTail.ico (h : HasTail μ x b c) (h' : HasTail μ y b' c') (hxy : x ≤ y) :
    HasMass μ (Ico x y) (b' - b) := by
  have := h.isProbabilityMeasure
  refine ⟨measurableSet_Ico, ?_⟩
  rw [← h.below, ← h'.below, ← measureReal_sdiff (Iio_subset_Iio hxy) measurableSet_Iio]
  congr 1
  ext
  simp

end Order

/-- The probability of a disjoint union. -/
theorem HasMass.union [IsFiniteMeasure μ] {s t : Set α} {v w : ℝ} (hs : HasMass μ s v)
    (ht : HasMass μ t w) (h : ∀ x ∈ s, x ∉ t) : HasMass μ (s ∪ t) (v + w) :=
  ⟨hs.measurableSet.union ht.measurableSet, by
    rw [measureReal_union (disjoint_left.mpr h) ht.measurableSet, hs.real_eq, ht.real_eq]⟩

/-- An event that agrees with `s` off the finite set `E` has the probability of `s`, for a law
without atoms. -/
theorem HasMass.of_agree [NullSingletonClass μ] {s : Set α} {v : ℝ} (hs : HasMass μ s v)
    {p : α → Prop} (E : Set α) (hE : E.Finite) (h : ∀ x ∉ E, p x ↔ x ∈ s) :
    μ.real {x | p x} = v := by
  rw [← hs.real_eq]
  refine measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hE.measure_zero μ)] with x hx
  exact h x hx

/-- An event that agrees with a measurable set off a finite set is measurable. -/
theorem measurableSet_of_agree [MeasurableSingletonClass α] {s : Set α} (hs : MeasurableSet s)
    {p : α → Prop} (E : Set α) (hE : E.Finite) (h : ∀ x ∉ E, p x ↔ x ∈ s) :
    MeasurableSet {x | p x} := by
  rw [show {x | p x} = s \ E ∪ {x ∈ E | p x} by
    ext x
    by_cases hx : x ∈ E <;> simp [hx, h]]
  exact (hs.diff hE.measurableSet).union (hE.subset (sep_subset E _)).measurableSet

/-- The probability of an event that is equal to `s`. -/
theorem HasMass.of_iff {s : Set α} {v : ℝ} (hs : HasMass μ s v) {p : α → Prop}
    (h : ∀ x, p x ↔ x ∈ s) : μ.real {x | p x} = v := by
  rw [← hs.real_eq, show {x | p x} = s from Set.ext h]

/-- The probability of the complement. -/
theorem HasMass.compl [IsProbabilityMeasure μ] {s : Set α} {v : ℝ} (hs : HasMass μ s v) :
    HasMass μ sᶜ (1 - v) :=
  ⟨hs.measurableSet.compl, by rw [probReal_compl_eq_one_sub hs.measurableSet, hs.real_eq]⟩

/-- The empty set has the probability `0`. -/
theorem HasMass.empty (μ : Measure α) : HasMass μ ∅ 0 := ⟨by simp, by simp⟩

/-- The whole space has the probability `1`. -/
theorem HasMass.univ (μ : Measure α) [IsProbabilityMeasure μ] : HasMass μ univ 1 :=
  ⟨by simp, by simp⟩

/-- The same set in another form. -/
theorem HasMass.congr_set {s t : Set α} {v : ℝ} (hs : HasMass μ s v) (h : ∀ x, x ∈ s ↔ x ∈ t) :
    HasMass μ t v :=
  Set.ext h ▸ hs

/-- Add the next value to an interval of natural numbers. -/
theorem HasMass.succ {μ : Measure ℕ} [IsFiniteMeasure μ] {i j : ℕ} {v w : ℝ}
    (h : HasMass μ (Ico i j) v) (h' : HasMass μ {j} w) (hij : i ≤ j) :
    HasMass μ (Ico i (j + 1)) (v + w) := by
  rw [show Ico i (j + 1) = Ico i j ∪ {j} by ext; simp; lia]
  exact h.union h' (by simp; lia)

/-- The numbers from `j` on have the remaining probability. -/
theorem HasMass.ici {μ : Measure ℕ} [IsProbabilityMeasure μ] {j : ℕ} {v : ℝ}
    (h : HasMass μ (Ico 0 j) v) : HasMass μ (Ici j) (1 - v) := by
  rw [show Ici j = (Ico 0 j)ᶜ by ext; simp]
  exact h.compl

end CAS.Probability

end
