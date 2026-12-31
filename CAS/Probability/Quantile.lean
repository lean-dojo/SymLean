/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Tail
public import FloatLib.Numerics.SpecialFunctions.Ndtri

/-!
# Quantiles

The quantile of a law `μ` at the level `p` is the least number `x` with `p ≤ P(X ≤ x)`. This file
gives it in closed form for the laws whose distribution function has an elementary inverse, and for
the normal law by the function `ndtri` of `FloatLib`. For any law two values of the distribution
function enclose it.

## Main definitions

* `HasQuantile μ p x`: the number `x` is the quantile, `p ≤ P(X ≤ y) ↔ x ≤ y` for all `y`.
* `IncreasesTo μ x`: the values `P(X ≤ y)` for `y < x` are below `P(X ≤ x)`.

## Main results

* `HasQuantile.isLeast`: the quantile as a least element.
* `sInf_mem_of_lt_of_le`: the enclosure from two probabilities.
* `IncreasesTo.hasQuantile`: a number `x` to which the distribution function increases is the
  quantile at the level `P(X ≤ x)`.
* `isLeast_of_lt_of_le`: the quantile of a law on the integers from two probabilities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open FloatLib.Numerics
open scoped NNReal ENNReal

namespace CAS.Probability

/-- The number `x` is the quantile of the law `μ` at the level `p`. -/
def HasQuantile (μ : Measure ℝ) (p x : ℝ) : Prop := ∀ y, p ≤ μ.real (Iic y) ↔ x ≤ y

variable {p x : ℝ}

/-- The quantile is the least number `y` with `p ≤ P(X ≤ y)`. -/
theorem HasQuantile.isLeast {μ : Measure ℝ} (h : HasQuantile μ p x) :
    IsLeast {y | p ≤ μ.real (Iic y)} x :=
  ⟨(h x).mpr le_rfl, fun y hy ↦ (h y).mp hy⟩

/-- When the distribution function takes a value below the level and one that reaches it, the
infimum of the numbers that reach the level is the quantile. -/
theorem hasQuantile_sInf {μ : Measure ℝ} [IsProbabilityMeasure μ] {lo hi : ℝ}
    (hlo : μ.real (Iic lo) < p) (hhi : p ≤ μ.real (Iic hi)) :
    HasQuantile μ p (sInf {y | p ≤ μ.real (Iic y)}) := by
  have mono : Monotone fun y ↦ μ.real (Iic y) := fun a b h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
  have below : BddBelow {y | p ≤ μ.real (Iic y)} :=
    ⟨lo, fun y hy ↦ le_of_not_gt fun h ↦ (hlo.trans_le hy).not_ge (mono h.le)⟩
  refine fun y ↦ ⟨fun hy ↦ csInf_le below hy, fun hy ↦ le_trans ?_ (mono hy)⟩
  -- The distribution function is continuous from the right, so the infimum reaches the level.
  by_contra h
  have right := (cdf μ).right_continuous (sInf {y | p ≤ μ.real (Iic y)})
  obtain ⟨z, hz, hlt⟩ := (((right.mono Ioi_subset_Ici_self).eventually_lt_const
    (by rw [cdf_eq_real]; exact not_le.mp h)).and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt ⟨hi, hhi⟩ hlt
  rw [cdf_eq_real] at hz
  exact (hz.trans_le hw).not_ge (mono hwz.le)

/-- Two values of the distribution function enclose the quantile. The lower bound is strict. -/
theorem sInf_mem_of_lt_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {lo hi : ℝ}
    (hlo : μ.real (Iic lo) < p) (hhi : p ≤ μ.real (Iic hi)) :
    lo < sInf {y | p ≤ μ.real (Iic y)} ∧ sInf {y | p ≤ μ.real (Iic y)} ≤ hi :=
  have h := hasQuantile_sInf hlo hhi
  ⟨not_le.mp fun hy ↦ hlo.not_ge ((h lo).mpr hy), (h hi).mp hhi⟩

/-- The distribution function of `μ` is smaller at every `y < x` than at `x`. -/
def IncreasesTo (μ : Measure ℝ) (x : ℝ) : Prop := ∀ y < x, μ.real (Iic y) < μ.real (Iic x)

/-- A number `x` to which the distribution function increases is the quantile at its value. -/
theorem IncreasesTo.hasQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : IncreasesTo μ x)
    (hx : μ.real (Iic x) = p) : HasQuantile μ p x := fun y ↦ by
  subst hx
  exact ⟨fun hy ↦ le_of_not_gt fun hlt ↦ (h y hlt).not_ge hy,
    fun hy ↦ measureReal_mono (Iic_subset_Iic.mpr hy)⟩

/-- The quantile of a law on a linear order such as `ℕ`, from two probabilities. -/
theorem isLeast_of_lt_of_le {α : Type*} [LinearOrder α] [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {k : α} (hlo : μ.real (Iio k) < p) (hhi : p ≤ μ.real (Iic k)) :
    IsLeast {j | p ≤ μ.real (Iic j)} k :=
  ⟨hhi, fun j hj ↦ by
    by_contra h
    exact absurd (hlo.trans_le hj)
      (not_lt.mpr (measureReal_mono (Iic_subset_Iio.mpr (not_le.mp h))))⟩

/-- The quantiles of a random variable are those of its law. -/
theorem levels_of_hasLaw {α Ω : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) (p : ℝ) :
    {y | p ≤ P.real {ω | X ω ≤ y}} = {y | p ≤ μ.real (Iic y)} := by
  ext y
  rw [mem_ofPred_eq, mem_ofPred_eq,
    hX.measureReal_eq (p := (· ≤ y)) measurableSet_Iic]
  rfl

/-- The distribution function of a law without atoms, from its tails. -/
theorem HasTail.real_Iic {μ : Measure ℝ} [NullSingletonClass μ] {b c : ℝ} (h : HasTail μ x b c) :
    μ.real (Iic x) = b := by
  rw [← h.below, measureReal_congr Iio_ae_eq_Iic]

/-! ## Laws with an increasing distribution function -/

/-- The distribution function of a law increases to `x` when its density is positive between some
`a < x` and `x`. -/
theorem increasesTo_withDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    [IsFiniteMeasure (volume.withDensity f)] {a : ℝ} (ha : a < x) (h : ∀ t ∈ Ioo a x, f t ≠ 0) :
    IncreasesTo (volume.withDensity f) x := fun y hy ↦ by
  have hpos : 0 < (volume.withDensity f).real (Ioc y x) := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [withDensity_apply _ measurableSet_Ioc, setLIntegral_pos_iff hf]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (max a y) x) fun t ht ↦
      ⟨h t ⟨(le_max_left a y).trans_lt ht.1, ht.2⟩, (le_max_right a y).trans_lt ht.1, ht.2.le⟩)
    simp [ha, hy]
  rw [← Iic_union_Ioc_eq_Iic hy.le, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  linarith

/-- The normal law with the mean `m` and the positive variance `v`, at every number. -/
@[cas_law]
theorem increasesTo_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    IncreasesTo (gaussianReal m v) x := by
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  have h := gaussianReal_of_var_ne_zero m hv'
  have : IsFiniteMeasure (volume.withDensity (gaussianPDF m v)) := h ▸ inferInstance
  rw [h]
  exact increasesTo_withDensity (measurable_gaussianPDF m v) (sub_one_lt x) fun t _ ↦
    (gaussianPDF_pos m hv' t).ne'

/-- The gamma law with the shape `a` and the rate `r`, at a positive number. -/
@[cas_law]
theorem increasesTo_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    IncreasesTo (gammaMeasure a r) x :=
  have : IsProbabilityMeasure (volume.withDensity (gammaPDF a r)) :=
    isProbabilityMeasure_gammaMeasure ha hr
  increasesTo_withDensity (measurable_gammaPDFReal a r).ennreal_ofReal hx fun _ ht ↦
    (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hr ht.1)).ne'

/-- The beta law, at a number `x` with `0 < x ≤ 1`. -/
@[cas_law]
theorem increasesTo_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hx1 : x ≤ 1) :
    IncreasesTo (betaMeasure a b) x :=
  have : IsProbabilityMeasure (volume.withDensity (betaPDF a b)) :=
    isProbabilityMeasureBeta ha hb
  increasesTo_withDensity (measurable_betaPDFReal a b).ennreal_ofReal hx fun _ ht ↦
    (ENNReal.ofReal_pos.mpr (betaPDFReal_pos ht.1 (ht.2.trans_le hx1) ha hb)).ne'

/-! ## Laws with a closed form -/

/-- The normal law with the mean `m` and the variance `v`. -/
@[cas_law]
theorem hasQuantile_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) (h0 : 0 < p) (h1 : p < 1) :
    HasQuantile (gaussianReal m v) p (m + √v * ndtri p) := fun y ↦ by
  have := nullSingletonClass_gaussian (m := m) hv
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv
  rw [(hasTail_gaussian hv).real_Iic, ← ndtri_le_iff h0 h1, le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The exponential law with the rate `r`. -/
@[cas_law]
theorem hasQuantile_exp {r : ℝ} (hr : 0 < r) (h0 : 0 < p) (h1 : p < 1) :
    HasQuantile (expMeasure r) p (-log (1 - p) / r) := fun y ↦ by
  have : NullSingletonClass (expMeasure r) := nullSingletonClass_gamma 1 r
  have hlog : log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases le_total 0 y with hy | hy
  · have h : HasTail (expMeasure r) y _ _ := hasTail_gamma one_pos hr hy
    rw [h.real_Iic, CAS.Analysis.SpecialFunctions.igamma_one, le_sub_comm,
      ← Real.le_log_iff_exp_le (by linarith), div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  · have h : HasTail (expMeasure r) y 0 1 := hasTail_gamma_of_nonpos one_pos hr hy
    rw [h.real_Iic]
    exact iff_of_false (not_le.mpr h0) (not_le.mpr (hy.trans_lt (div_pos (by linarith) hr)))

/-- The uniform law on `[a, b]`. -/
@[cas_law]
theorem hasQuantile_uniform {a b : ℝ} (h : a < b) (h0 : 0 < p) (h1 : p < 1) :
    HasQuantile (volume[|Set.Icc a b]) p (a + p * (b - a)) := fun y ↦ by
  have := nullSingletonClass_uniform a b
  have hab := sub_pos.mpr h
  rcases le_total y a with hy | hy
  · rw [(hasTail_uniform_of_le h hy).real_Iic]
    exact iff_of_false (not_le.mpr h0) (not_le.mpr (by nlinarith))
  rcases le_total b y with hy' | hy'
  · rw [(hasTail_uniform_of_ge h hy').real_Iic]
    exact iff_of_true h1.le (by nlinarith)
  · rw [(hasTail_uniform h hy hy').real_Iic, le_div_iff₀ hab]
    constructor <;> intro h <;> linarith

/-- The Pareto law on `[b, ∞)` with the exponent `r`. -/
@[cas_law]
theorem hasQuantile_pareto {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h0 : 0 < p) (h1 : p < 1) :
    HasQuantile (paretoMeasure b r) p (b / (1 - p) ^ (1 / r)) := fun y ↦ by
  have := nullSingletonClass_pareto b r
  have hp : 0 < 1 - p := by linarith
  have hroot : 0 < (1 - p) ^ (1 / r) := rpow_pos_of_pos hp _
  have hone : (1 - p) ^ (1 / r) < 1 := rpow_lt_one hp.le (by linarith) (by positivity)
  rcases le_total y b with hy | hy
  · rw [(hasTail_pareto_of_le hb hr hy).real_Iic]
    exact iff_of_false (not_le.mpr h0) (not_le.mpr (hy.trans_lt ((lt_div_iff₀ hroot).mpr
      (by nlinarith))))
  · have hy0 := hb.trans_le hy
    rw [(hasTail_pareto hb hr hy).real_Iic, le_sub_comm, div_le_iff₀ hroot, mul_comm,
      ← div_le_iff₀ hy0, one_div, Real.le_rpow_inv_iff_of_pos (div_pos hb hy0).le hp.le hr]

end CAS.Probability

end
