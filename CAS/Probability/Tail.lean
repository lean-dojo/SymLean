/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import CAS.Tactic.LawRegistry
public import CAS.Analysis.SpecialFunctions.Incomplete
public import CAS.Probability.Distribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn

/-!
# The tails of the laws of Mathlib

Each theorem `hasTail_…` gives the distribution function of a law of Mathlib and its complement, in
the form `HasTail`. The values are elementary functions where they exist, and else values of the
functions `ndtr`, `igamma`, `igammac` and `betainc` of `FloatLib`, which have certified enclosures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open FloatLib.Numerics CAS.Analysis.SpecialFunctions
open scoped NNReal unitInterval Nat ENNReal

namespace CAS.Probability

/-! ## Laws with a density -/

/-- The lower tail of a law with the density `p`. -/
theorem real_Iio_withDensity {p : ℝ → ℝ} (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (x : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).real (Iio x) = ∫ t in Iio x, p t := by
  rw [measureReal_def, withDensity_apply _ measurableSet_Iio,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hp.aestronglyMeasurable]

/-- The integral of a density that is `0` below `a`, over the numbers below `x ≥ a`. -/
theorem setIntegral_Iio_eq {p : ℝ → ℝ} {a x : ℝ} (hx : a ≤ x) (h : ∀ t < a, p t = 0) :
    ∫ t in Iio x, p t = ∫ t in a..x, p t := by
  rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iio
    (fun t ht ↦ ht.2) fun t ht ↦ h t ?_)
  simp only [mem_sdiff, mem_Iio, mem_Ico, not_and, not_lt] at ht
  by_contra h'
  exact absurd (ht.2 (not_lt.mp h')) (not_le.mpr ht.1)

/-- The normal law with the mean `m` and the variance `v`. -/
@[cas_law]
theorem hasTail_gaussian {m x : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    HasTail (gaussianReal m v) x (ndtr ((x - m) / √v)) (ndtr ((m - x) / √v)) := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  have := nullSingletonClass_gaussianReal (μ := m) hv'
  refine .of_below ?_ ?_
  · have h : (gaussianReal 0 1).map (fun z ↦ √v * z + m) = gaussianReal m v := by
      rw [show (fun z ↦ √v * z + m) = (· + m) ∘ (√(v : ℝ) * ·) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_add_const]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt hv.le]
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have hpre : (fun z ↦ √(v : ℝ) * z + m) ⁻¹' Iio x = Iio ((x - m) / √v) := by
      ext z
      simp [lt_div_iff₀ hs, lt_sub_iff_add_lt, mul_comm]
    rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Iio, ndtr, cdf_eq_real, hpre,
      measureReal_congr Iio_ae_eq_Iic]
  · rw [show (m - x) / √v = -((x - m) / √v) by ring, ndtr_neg]

/-- The gamma law with the shape `a` and the rate `r`. -/
@[cas_law]
theorem hasTail_gamma {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    HasTail (gammaMeasure a r) x (igamma a (r * x)) (igammac a (r * x)) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  refine .of_below ?_ rfl
  rw [gammaMeasure]
  refine (real_Iio_withDensity (measurable_gammaPDFReal a r) (gammaPDFReal_nonneg ha hr) x).trans ?_
  rw [setIntegral_Iio_eq hx fun t ht ↦ by simp [gammaPDFReal, ht.not_ge], igamma]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
    (fun t : ℝ ↦ t ^ (a - 1) * exp (-t)) hr.ne'
  rw [mul_zero] at h
  rw [eq_inv_smul_iff₀ hr.ne', smul_eq_mul] at h
  rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  simp only [gammaPDFReal, ht.1, ↓reduceIte]
  rw [mul_rpow hr.le ht.1, rpow_sub_one hr.ne']
  field_simp

/-- The gamma law gives the negative numbers the probability `0`. -/
@[cas_law]
theorem hasTail_gamma_of_nonpos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : x ≤ 0) :
    HasTail (gammaMeasure a r) x 0 1 :=
  ((hasTail_gamma ha hr le_rfl).congr (by simp) (by simp [igammac])).zero_of_le hx

/-- The beta law. -/
@[cas_law]
theorem hasTail_beta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasTail (betaMeasure a b) x (betainc a b x) (betainc b a (1 - x)) := by
  have := isProbabilityMeasureBeta ha hb
  refine .of_below ?_ (by linarith [betainc_add_betainc ha hb hx hx1])
  have h0 (t : ℝ) : 0 ≤ betaPDFReal a b t := by
    by_cases ht : 0 < t ∧ t < 1
    · exact (betaPDFReal_pos ht.1 ht.2 ha hb).le
    · rw [betaPDFReal, ite_eq_right ht]
  rw [betaMeasure]
  refine (real_Iio_withDensity (measurable_betaPDFReal a b) h0 x).trans ?_
  rw [setIntegral_Iio_eq hx fun t ht ↦ by simp [betaPDFReal, ht.not_gt], betainc,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (1 : ℝ))]
    with t ht1 ht
  rw [uIoc_of_le hx] at ht
  have ht1 : t < 1 := lt_of_le_of_ne (ht.2.trans hx1) ht1
  simp only [betaPDFReal, ht.1, ht1, and_self, ↓reduceIte]
  ring

/-- The beta law gives the negative numbers the probability `0`. -/
@[cas_law]
theorem hasTail_beta_of_nonpos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 0) :
    HasTail (betaMeasure a b) x 0 1 :=
  ((hasTail_beta ha hb le_rfl zero_le_one).congr (by simp)
    (by simp [betainc_one hb ha])).zero_of_le hx

/-- The beta law gives the numbers below `x ≥ 1` the probability `1`. -/
@[cas_law]
theorem hasTail_beta_of_one_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 1 ≤ x) :
    HasTail (betaMeasure a b) x 1 0 :=
  ((hasTail_beta ha hb zero_le_one le_rfl).congr (by simp [betainc_one ha hb])
    (by simp)).one_of_le hx

/-- The uniform law on `[a, b]`. -/
@[cas_law]
theorem hasTail_uniform {a b x : ℝ} (h : a < b) (hx : a ≤ x) (hx' : x ≤ b) :
    HasTail (volume[|Set.Icc a b]) x ((x - a) / (b - a)) ((b - x) / (b - a)) := by
  have hab : 0 < b - a := sub_pos.mpr h
  have : IsProbabilityMeasure (volume[|Set.Icc a b]) :=
    cond_isProbabilityMeasure_of_finite (by simp [h]) (by simp)
  refine .of_below ?_ (by field_simp; ring)
  have : Set.Icc a b ∩ Iio x = Ico a x := by
    ext t
    simp only [mem_inter_iff, Set.mem_Icc, mem_Ico, mem_Iio]
    grind
  rw [measureReal_def, cond_apply measurableSet_Icc, this, volume_Icc, volume_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hab.le,
    ENNReal.toReal_ofReal (by linarith)]
  field_simp

/-- The uniform law on `[a, b]` gives the numbers below `x ≤ a` the probability `0`. -/
@[cas_law]
theorem hasTail_uniform_of_le {a b x : ℝ} (h : a < b) (hx : x ≤ a) :
    HasTail (volume[|Set.Icc a b]) x 0 1 :=
  ((hasTail_uniform h le_rfl h.le).congr (by simp)
    (div_self (sub_pos.mpr h).ne')).zero_of_le hx

/-- The uniform law on `[a, b]` gives the numbers below `x ≥ b` the probability `1`. -/
@[cas_law]
theorem hasTail_uniform_of_ge {a b x : ℝ} (h : a < b) (hx : b ≤ x) :
    HasTail (volume[|Set.Icc a b]) x 1 0 :=
  ((hasTail_uniform h h.le le_rfl).congr (div_self (sub_pos.mpr h).ne')
    (by simp)).one_of_le hx

/-- The Pareto law on `[b, ∞)`. -/
@[cas_law]
theorem hasTail_pareto {b r x : ℝ} (hb : 0 < b) (hr : 0 < r) (hx : b ≤ x) :
    HasTail (paretoMeasure b r) x (1 - (b / x) ^ r) ((b / x) ^ r) := by
  have := isProbabilityMeasure_paretoMeasure hb hr
  refine .of_below ?_ (by ring)
  have h0 (t : ℝ) : 0 ≤ paretoPDFReal b r t := paretoPDFReal_nonneg hb.le hr.le t
  rw [paretoMeasure]
  refine (real_Iio_withDensity (measurable_paretoPDFReal b r) h0 x).trans ?_
  rw [setIntegral_Iio_eq hx fun t ht ↦ by simp [paretoPDFReal, ht.not_ge]]
  have hd (t : ℝ) (ht : t ∈ uIcc b x) :
      HasDerivAt (fun t ↦ -(b ^ r * t ^ (-r))) (paretoPDFReal b r t) t := by
    rw [uIcc_of_le hx] at ht
    have h := (((hasDerivAt_rpow_const (p := -r) (.inl (hb.trans_le ht.1).ne')).const_mul
      (b ^ r)).fun_neg)
    convert h using 1
    simp only [paretoPDFReal, ht.1, ↓reduceIte]
    rw [show -(r + 1) = -r - 1 by ring]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · have hx0 := hb.trans_le hx
    rw [div_rpow hb.le hx0.le, rpow_neg hx0.le, rpow_neg hb.le,
      mul_inv_cancel₀ (rpow_pos_of_pos hb r).ne']
    ring
  · refine (ContinuousOn.congr (f := fun t ↦ r * b ^ r * t ^ (-(r + 1))) ?_
      fun t ht ↦ ?_).intervalIntegrable
    · refine continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ .inl ?_)
      rw [uIcc_of_le hx] at ht
      exact (hb.trans_le ht.1).ne'
    · rw [uIcc_of_le hx] at ht
      simp only [paretoPDFReal, ht.1, ↓reduceIte]

/-- The Pareto law on `[b, ∞)` gives the numbers below `x ≤ b` the probability `0`. -/
@[cas_law]
theorem hasTail_pareto_of_le {b r x : ℝ} (hb : 0 < b) (hr : 0 < r) (hx : x ≤ b) :
    HasTail (paretoMeasure b r) x 0 1 :=
  ((hasTail_pareto hb hr le_rfl).congr (by simp [hb.ne']) (by simp [hb.ne'])).zero_of_le hx

/-- The normal law has no atoms. -/
@[cas_law]
theorem nullSingletonClass_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    NullSingletonClass (gaussianReal m v) :=
  nullSingletonClass_gaussianReal (by rintro rfl; simp at hv)

/-- The gamma law has no atoms. -/
@[cas_law]
theorem nullSingletonClass_gamma (a r : ℝ) : NullSingletonClass (gammaMeasure a r) :=
  nullSingletonClass_withDensity _

/-- The beta law has no atoms. -/
@[cas_law]
theorem nullSingletonClass_beta (a b : ℝ) : NullSingletonClass (betaMeasure a b) :=
  nullSingletonClass_withDensity _

/-- The Pareto law has no atoms. -/
@[cas_law]
theorem nullSingletonClass_pareto (b r : ℝ) : NullSingletonClass (paretoMeasure b r) :=
  nullSingletonClass_withDensity _

/-- The uniform law on an interval has no atoms. -/
@[cas_law]
theorem nullSingletonClass_uniform (a b : ℝ) : NullSingletonClass (volume[|Set.Icc a b]) :=
  ⟨fun x ↦ cond_absolutelyContinuous (measure_singleton x)⟩

/-! ## Laws on the natural numbers and the integers -/

/-- The lower tail of a law on the natural numbers as a finite sum. -/
theorem real_Iio_nat (ν : Measure ℕ) [IsFiniteMeasure ν] (k : ℕ) :
    ν.real (Iio k) = ∑ j ∈ Finset.range k, ν.real {j} := by
  rw [sum_measureReal_singleton, Finset.coe_range]

/-- The Poisson law with the rate `r`. -/
@[cas_law]
theorem hasTail_poisson {r : ℝ≥0} {k : ℕ} (hk : 0 < k) :
    HasTail (poissonMeasure r) k (igammac k r) (igamma k r) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine .of_below ?_ (by rw [igammac]; ring)
  push_cast
  rw [real_Iio_nat, igammac_natCast_add_one k r.coe_nonneg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [poissonMeasure_real_singleton]; ring

/-- The probability of one value under the Poisson law. -/
@[cas_law]
theorem hasMass_poisson (r : ℝ≥0) (k : ℕ) :
    HasMass (poissonMeasure r) {k} (exp (-r) * r ^ k / k !) :=
  ⟨measurableSet_singleton k, poissonMeasure_real_singleton r k⟩

/-- The geometric law, the number of failures before the first success. -/
@[cas_law]
theorem hasTail_geometric {p : I} {k : ℕ} (hp : 0 < (p : ℝ)) :
    HasTail (geometricMeasure p) k (1 - (1 - p) ^ k) ((1 - p) ^ k) := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  refine .of_below ?_ (by ring)
  rw [real_Iio_nat]
  simp only [geometricMeasure_real_singleton hp0]
  rw [← Finset.sum_mul]
  have := geom_sum_mul (1 - (p : ℝ)) k
  linear_combination -this

/-- The probability of one value under the geometric law. -/
@[cas_law]
theorem hasMass_geometric {p : I} (hp : 0 < (p : ℝ)) (k : ℕ) :
    HasMass (geometricMeasure p) {k} ((1 - p) ^ k * p) :=
  ⟨measurableSet_singleton k,
    geometricMeasure_real_singleton (fun h ↦ by simp [h] at hp) k⟩

/-- The binomial law. -/
@[cas_law]
theorem hasTail_binomial {n k : ℕ} {p : I} (hk : 0 < k) (hn : k ≤ n) :
    HasTail (ProbabilityTheory.binomial n p) k (betainc (n - k + 1) k (1 - p))
      (betainc k (n - k + 1) p) := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < n - k + 1 := by have : (k : ℝ) ≤ n := by exact_mod_cast hn
                                      linarith
  refine .of_above ?_ (by linarith [betainc_add_betainc h1 h2 p.property.1 p.property.2])
  rw [← sum_choose_eq_betainc hk hn, ← Finset.sum_congr rfl fun j _ ↦ binomial_real_singleton n j p,
    sum_measureReal_singleton, Finset.coe_Icc]
  refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (n := n) (p := p) (X := id) .id] with j hj
  simp only [id_eq] at hj
  exact ⟨fun h ↦ ⟨h, hj⟩, fun h ↦ h.1⟩

/-- The binomial law gives the numbers above `n` the probability `0`. -/
@[cas_law]
theorem hasTail_binomial_of_lt {n k : ℕ} {p : I} (hn : n < k) :
    HasTail (ProbabilityTheory.binomial n p) k 1 0 := by
  refine .of_above ?_ (by simp)
  rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
  filter_upwards [ae_le_of_hasLaw_binomial (n := n) (p := p) (X := id) .id] with j hj
  simp only [id_eq] at hj
  exact fun h ↦ absurd (hn.trans_le h) (not_lt.mpr hj)

/-- The probability of one value under the binomial law. -/
@[cas_law]
theorem hasMass_binomial (n k : ℕ) (p : I) :
    HasMass (ProbabilityTheory.binomial n p) {k} (n.choose k * p ^ k * (1 - p) ^ (n - k)) :=
  ⟨measurableSet_singleton k, binomial_real_singleton n k p⟩

/-- The uniform law on the integers `a, …, b`. -/
@[cas_law]
theorem hasTail_uniformOn {a b k : ℤ} (ha : a ≤ k) (hb : k ≤ b) :
    HasTail (uniformOn (Set.Icc a b)) k ((k - a) / (b - a + 1)) ((b - k + 1) / (b - a + 1)) := by
  have hab : a ≤ b := ha.trans hb
  have : IsProbabilityMeasure (uniformOn (Set.Icc a b)) :=
    isProbabilityMeasure_uniformOn (Set.finite_Icc a b) (Set.nonempty_Icc.mpr hab)
  have hR : (0 : ℝ) < b - a + 1 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  refine .of_below ?_ (by field_simp; ring)
  have hs : Set.Icc a b ∩ Iio k = (Finset.Ico a k : Set ℤ) := by
    ext t
    simp only [mem_inter_iff, Set.mem_Icc, mem_Iio, Finset.coe_Ico, mem_Ico]
    lia
  have h1 : ((k - a).toNat : ℝ) = k - a := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr ha)
  have h2 : ((b + 1 - a).toNat : ℝ) = b - a + 1 := by
    have : ((b + 1 - a).toNat : ℤ) = b - a + 1 := by lia
    exact_mod_cast this
  rw [measureReal_def, uniformOn, cond_apply measurableSet_Icc, hs, ← Finset.coe_Icc,
    Measure.count_apply_finset, Measure.count_apply_finset, Int.card_Icc, Int.card_Ico,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, h1, h2]
  field_simp

/-- The uniform law on `a, …, b` gives each of these integers the same probability. -/
@[cas_law]
theorem hasMass_uniformOn {a b k : ℤ} (ha : a ≤ k) (hb : k ≤ b) :
    HasMass (uniformOn (Set.Icc a b)) {k} (1 / (b - a + 1)) := by
  have h : (0 : ℝ) < b - a + 1 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast ha.trans hb
    linarith
  refine ⟨measurableSet_singleton k, ?_⟩
  have hc : ((b + 1 - a).toNat : ℝ) = b - a + 1 := by
    have : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by lia)
    rw [← Int.cast_natCast, this]
    push_cast
    ring
  rw [measureReal_def, uniformOn, cond_apply measurableSet_Icc,
    show Set.Icc a b ∩ {k} = {k} by ext; simp; lia, Measure.count_singleton,
    Measure.count_apply_finite _ (Set.finite_Icc a b)]
  simp [hc]

/-- The uniform law on `a, …, b` gives the integers below `k ≤ a` the probability `0`. -/
@[cas_law]
theorem hasTail_uniformOn_of_le {a b k : ℤ} (hab : a ≤ b) (hk : k ≤ a) :
    HasTail (uniformOn (Set.Icc a b)) k 0 1 := by
  have : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact ((hasTail_uniformOn le_rfl hab).congr (by simp) (div_self (by linarith))).zero_of_le hk

/-- The uniform law on `a, …, b` gives the integers above `b` the probability `0`. -/
@[cas_law]
theorem hasTail_uniformOn_of_lt {a b k : ℤ} (hab : a ≤ b) (hk : b < k) :
    HasTail (uniformOn (Set.Icc a b)) k 1 0 := by
  have h := hasTail_uniformOn (b := b) (k := b) hab le_rfl
  have := h.isProbabilityMeasure
  refine .of_above ?_ (by simp)
  rw [measureReal_def, uniformOn, cond_apply measurableSet_Icc,
    show Set.Icc a b ∩ Ici k = ∅ by ext; simp; lia]
  simp

/-! ## Laws with finitely many values -/

/-- The probability of an event under the Bernoulli law on two values. -/
theorem real_bernoulli {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (x y : X)
    (p : I) (s : Set X) [Decidable (x ∈ s)] [Decidable (y ∈ s)] : (bernoulliMeasure x y p).real s =
      (if x ∈ s then (p : ℝ) else 0) + if y ∈ s then 1 - (p : ℝ) else 0 := by
  rw [measureReal_def, bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  have hp : (unitInterval.toNNReal p : ℝ) = p := rfl
  have hq : (unitInterval.toNNReal (unitInterval.symm p) : ℝ) = 1 - p := rfl
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [hx, hy, ENNReal.toReal_add, ENNReal.smul_def, hp, hq]

/-- The probability of an event under the Bernoulli law on two values, from its truth at the
values. -/
theorem real_bernoulli_of_iff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {x y : X}
    (p : I) {q : X → Prop} {a b : Prop} [Decidable a] [Decidable b] (hx : q x ↔ a) (hy : q y ↔ b) :
    (bernoulliMeasure x y p).real {z | q z} =
      (if a then (p : ℝ) else 0) + if b then 1 - (p : ℝ) else 0 := by
  classical
  rw [real_bernoulli]
  simp only [Set.mem_ofPred_eq, hx, hy]

end CAS.Probability

end
