/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Expectation
public meta import CAS.Tactic.LawRegistry
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Moments of continuous laws, with power and exponential weights

## Main results

* `hasMoments_gaussian`: the normal law with the weight `exp (t x)`, in powers of
  `x - (μ + v t)`. The weight moves the mean and leaves the variance.
* `hasMoments_gamma`: the gamma law with the weight `x ^ s * exp (t x)` for real `s > -a`.
  The exponential law is the case `a = 1`.
* `hasMoments_beta`: the beta law with the weight `x ^ s * (1 - x) ^ u`.
* `hasMoments_pareto`: the Pareto law with the weight `x ^ s`, for the finite moments.
* `hasMoments_uniform`, `hasMoments_uniform_exp`: the uniform law on `[a, b]`, in powers of
  `x - a`, without and with the weight `exp (t x)`.

The laws are the measures of Mathlib. In each basis the moments are products of linear factors, or
satisfy a recurrence of the first order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped Nat NNReal

namespace CAS.Probability

/-- The expectation for a law with a density is the integral with the density as a factor. -/
theorem hasExpectation_withDensity_iff {p f : ℝ → ℝ} {a : ℝ} (hp : Measurable p)
    (h0 : ∀ x, 0 ≤ p x) :
    HasExpectation (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) f a ↔
      HasExpectation volume (fun x ↦ p x * f x) a := by
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (p x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hval : (fun x ↦ (ENNReal.ofReal (p x)).toReal • f x) = fun x ↦ p x * f x := by
    funext x
    rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  have hint := integrable_withDensity_iff_integrable_smul' (g := f) hp.ennreal_ofReal hfin
  have hintegral := integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal hfin f
  rw [hval] at hint hintegral
  exact ⟨fun h ↦ ⟨hint.mp h.integrable, hintegral ▸ h.integral_eq⟩,
    fun h ↦ ⟨hint.mpr h.integrable, hintegral.trans h.integral_eq⟩⟩

/-- Change of the density: when the density `p` times `f` is `c` times the density `q` times `g`,
the expectation of `f` under `p` is `c` times the expectation of `g` under `q`. A weight that turns
a law into another law of its family is of this form. -/
theorem HasExpectation.change_density {p q f g : ℝ → ℝ} {a c : ℝ}
    (h : HasExpectation (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) g a)
    (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hpq : ∀ᵐ x, p x * f x = c * (q x * g x)) :
    HasExpectation (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) f (c * a) := by
  have h := ((hasExpectation_withDensity_iff hq hq0).mp h).const_mul c
  exact (hasExpectation_withDensity_iff hp hp0).mpr
    ⟨h.integrable.congr (hpq.mono fun _ hx ↦ hx.symm), (integral_congr_ae hpq).trans h.integral_eq⟩

/-- A weight that turns a density into the density of a probability law has the constant factor as
its expectation. -/
private theorem hasExpectation_of_weight {p q f : ℝ → ℝ} {c : ℝ}
    (hq1 : ∫⁻ x, ENNReal.ofReal (q x) = 1) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (hpq : ∀ᵐ x, p x * f x = c * q x) :
    HasExpectation (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) f c := by
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq1]⟩
  have h : HasExpectation (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) (fun _ ↦ 1) 1 :=
    ⟨integrable_const _, by simp⟩
  simpa using h.change_density (c := c) hq hq0 hp hp0 (hpq.mono fun x hx ↦ by rw [hx, mul_one])

/-! ## The normal law -/

/-- The moments of the centred normal law. -/
theorem hasExpectation_pow_gaussian (v : ℝ≥0) (k : ℕ) :
    HasExpectation (gaussianReal 0 v) (fun x ↦ x ^ k)
      (if Even k then (v : ℝ) ^ (k / 2) * (k - 1)‼ else 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]
    refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
    rcases k with _ | _ | k
    · simp
    · simp
    · split_ifs <;> simp
  have hint (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := id)
      (by rw [integrableExpSet_id_gaussianReal]; simp) k
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hrec (k : ℕ) : ∫ x, x ^ (k + 2) ∂(gaussianReal 0 v) =
      v * (k + 1) * ∫ x, x ^ k ∂(gaussianReal 0 v) := by
    have hint' (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal 0 v x) := by
      have := hint k
      rw [gaussianReal_of_var_ne_zero _ hv,
        integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at this
      refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp [toReal_gaussianPDF, mul_comm]
    have hderiv (x : ℝ) : HasDerivAt (fun x ↦ x ^ (k + 1) * gaussianPDFReal 0 v x)
        ((k + 1) * (x ^ k * gaussianPDFReal 0 v x) -
          (v : ℝ)⁻¹ * (x ^ (k + 2) * gaussianPDFReal 0 v x)) x := by
      have h₁ : HasDerivAt (fun x : ℝ ↦ rexp (-(x - 0) ^ 2 / (2 * v)))
          (rexp (-(x - 0) ^ 2 / (2 * v)) * (-(2 * (x - 0)) / (2 * v))) x := by
        have h : HasDerivAt (fun x : ℝ ↦ -(x - 0) ^ 2 / (2 * v))
            (-(2 * (x - 0)) / (2 * v)) x := by
          simpa using (((hasDerivAt_id' x).sub_const 0).pow 2).neg.div_const (2 * (v : ℝ))
        exact h.exp
      have h₂ := (hasDerivAt_pow (k + 1) x).mul (h₁.const_mul (√(2 * π * v))⁻¹)
      rw [gaussianPDFReal_def]
      convert h₂ using 1
      push_cast
      field_simp
      ring
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      (((hint' k).const_mul _).sub ((hint' (k + 2)).const_mul _)) (hint' (k + 1))
    rw [integral_sub ((hint' k).const_mul _) ((hint' (k + 2)).const_mul _), integral_const_mul,
      integral_const_mul] at h
    simp_rw [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul,
      mul_comm (gaussianPDFReal 0 v _)]
    field_simp at h
    linarith
  refine ⟨hint k, ?_⟩
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    rw [hrec, ih]
    by_cases hk : Even k
    · have hd : ((k + 2 - 1)‼ : ℝ) = (k + 1) * (k - 1)‼ := by
        rcases k with _ | k
        · simp
        · rw [show k + 1 + 2 - 1 = k + 2 by lia, Nat.doubleFactorial_add_two]
          push_cast
          ring
      rw [ite_eq_left hk, ite_eq_left (by simpa [parity_simps] using hk), hd,
        show (k + 2) / 2 = k / 2 + 1 by lia]
      ring
    · rw [ite_eq_right hk, ite_eq_right (by simpa [parity_simps] using hk), mul_zero]

/-- The moments of the normal law with the weight `exp (t x)`: the weight is a factor and a shift of
the mean by `v t`. -/
@[cas_law]
theorem hasMoments_gaussian (m : ℝ) (v : ℝ≥0) (t : ℝ) (d : ℕ) :
    HasMoments (gaussianReal m v) (fun x ↦ exp (t * x)) (fun _ ↦ m + v * t)
      (fun k ↦ exp (m * t + v * t ^ 2 / 2) *
        if Even k then (v : ℝ) ^ (k / 2) * (k - 1)‼ else 0) d := by
  intro k _
  have hshift : HasExpectation (gaussianReal (m + v * t) v) (fun x ↦ (x - (m + v * t)) ^ k)
      (if Even k then (v : ℝ) ^ (k / 2) * (k - 1)‼ else 0) := by
    have hlaw : HasLaw (fun x ↦ x - (m + v * t)) (gaussianReal 0 v)
        (gaussianReal (m + v * t) v) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_sub_const, sub_self]
    exact (hasExpectation_pow_gaussian v k).comp hlaw
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [NNReal.coe_zero, zero_mul, add_zero, gaussianReal_zero_var] at hshift ⊢
    refine ⟨integrable_dirac eNorm_lt_top, ?_⟩
    rw [integral_dirac, ← hshift.integral_eq, integral_dirac, newton_const]
    simp [mul_comm]
  have hpdf (x : ℝ) : gaussianPDFReal m v x * exp (t * x) =
      exp (m * t + v * t ^ 2 / 2) * gaussianPDFReal (m + v * t) v x := by
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only
    rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
    congr 2
    field_simp
    ring
  have hG (m : ℝ) : gaussianReal m v =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal m v x) :=
    gaussianReal_of_var_ne_zero _ hv
  rw [hG] at hshift ⊢
  refine hshift.change_density (measurable_gaussianPDFReal _ v) (gaussianPDFReal_nonneg _ v)
    (measurable_gaussianPDFReal m v) (gaussianPDFReal_nonneg m v) (ae_of_all _ fun x ↦ ?_)
  rw [newton_const]
  linear_combination (x - (m + v * t)) ^ k * hpdf x

/-- The central moments of the normal law. -/
@[cas_law]
theorem hasMoments_gaussian_one (m : ℝ) (v : ℝ≥0) (d : ℕ) :
    HasMoments (gaussianReal m v) (fun _ ↦ 1) (fun _ ↦ m)
      (fun k ↦ if Even k then (v : ℝ) ^ (k / 2) * (k - 1)‼ else 0) d := by
  simpa using hasMoments_gaussian m v 0 d

/-! ## The gamma law -/

/-- The value of the gamma function at `x + k` for a natural number `k`. -/
theorem gamma_add_natCast {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Gamma (x + k) = (∏ i ∈ Finset.range k, (x + i)) * Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih]
    ring

/-- The moments of the gamma law with the shape `a` and the rate `r`, with the weight
`x ^ s * exp (t x)`. -/
@[cas_law]
theorem hasMoments_gamma {a r s t : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < a + s) (ht : t < r)
    (d : ℕ) :
    HasMoments (gammaMeasure a r) (fun x ↦ x ^ s * exp (t * x)) (fun _ ↦ 0)
      (fun k ↦ r ^ a * Gamma (a + s) / (Gamma a * (r - t) ^ (a + s)) *
        ((∏ i ∈ Finset.range k, (a + s + i)) / (r - t) ^ k)) d := by
  intro k _
  have hrt : 0 < r - t := sub_pos.mpr ht
  have hk : 0 < a + s + k := by positivity
  refine hasExpectation_of_weight (q := gammaPDFReal (a + s + k) (r - t))
    (lintegral_gammaPDF_eq_one hk hrt) (measurable_gammaPDFReal ..) (gammaPDFReal_nonneg hk hrt)
    (measurable_gammaPDFReal a r) (gammaPDFReal_nonneg ha hr) ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  rcases hx.lt_or_gt with hx | hx
  · rw [gammaPDFReal, gammaPDFReal, ite_eq_right hx.not_ge, ite_eq_right hx.not_ge]
    simp
  · have := Gamma_pos_of_pos hs
    have := Gamma_pos_of_pos ha
    have : 0 < ∏ i ∈ Finset.range k, (a + s + i) := Finset.prod_pos fun i _ ↦ by positivity
    rw [gammaPDFReal, gammaPDFReal, ite_eq_left hx.le, ite_eq_left hx.le, newton_const, sub_zero,
      show a + s + k - 1 = (a - 1) + s + k by ring, rpow_add hx, rpow_add hx, rpow_natCast,
      show -((r - t) * x) = -(r * x) + t * x by ring, exp_add, gamma_add_natCast hs,
      rpow_add hrt (a + s), rpow_natCast]
    field_simp

/-- The moments of the gamma law with the weight `x ^ s`. -/
@[cas_law]
theorem hasMoments_gamma_rpow {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < a + s) (d : ℕ) :
    HasMoments (gammaMeasure a r) (fun x ↦ x ^ s) (fun _ ↦ 0)
      (fun k ↦ Gamma (a + s) / (Gamma a * r ^ s) *
        ((∏ i ∈ Finset.range k, (a + s + i)) / r ^ k)) d :=
  (hasMoments_gamma (t := 0) ha hr hs hr d).congr (fun _ ↦ by simp) fun k _ ↦ by
    have := (Gamma_pos_of_pos ha).ne'
    have := (rpow_pos_of_pos hr a).ne'
    have := (rpow_pos_of_pos hr s).ne'
    rw [sub_zero, rpow_add hr]
    field_simp

/-- The moments of the gamma law with the weight `exp (t x)`. -/
@[cas_law]
theorem hasMoments_gamma_exp {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) (d : ℕ) :
    HasMoments (gammaMeasure a r) (fun x ↦ exp (t * x)) (fun _ ↦ 0)
      (fun k ↦ r ^ a / (r - t) ^ a * ((∏ i ∈ Finset.range k, (a + i)) / (r - t) ^ k)) d :=
  (hasMoments_gamma (s := 0) ha hr (by simpa using ha) ht d).congr (fun _ ↦ by simp) fun k _ ↦ by
    have := (Gamma_pos_of_pos ha).ne'
    simp only [add_zero]
    field_simp

/-- The moments of the gamma law. -/
@[cas_law]
theorem hasMoments_gamma_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : ℕ) :
    HasMoments (gammaMeasure a r) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ (∏ i ∈ Finset.range k, (a + i)) / r ^ k) d :=
  (hasMoments_gamma_exp (t := 0) ha hr hr d).congr (fun _ ↦ by simp) fun k _ ↦ by
    simp [(rpow_pos_of_pos hr a).ne']

/-- A law with a density that vanishes outside a set is concentrated on the set. -/
private theorem ae_withDensity {p : ℝ → ℝ} {s : ℝ → Prop} (hp : Measurable p)
    (h : ∀ᵐ x, ¬ s x → p x = 0) :
    ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)), s x := by
  rw [ae_withDensity_iff hp.ennreal_ofReal]
  filter_upwards [h] with x hx hp
  by_contra hs
  exact hp (by rw [hx hs, ENNReal.ofReal_zero])

/-- The gamma law is concentrated on the positive numbers. -/
@[cas_law]
theorem ae_pos_gamma (a r : ℝ) : ∀ᵐ x ∂(gammaMeasure a r), 0 < x := by
  refine ae_withDensity (measurable_gammaPDFReal a r) ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx h
  rw [gammaPDFReal, ite_eq_right fun h' ↦ h (lt_of_le_of_ne h' hx.symm)]

/-! ## The beta law -/

private theorem betaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 hα hβ).le
  · rw [betaPDFReal, ite_eq_right hx]

/-- The moments of the beta law with the weight `x ^ s * (1 - x) ^ u`. -/
@[cas_law]
theorem hasMoments_beta {α β s u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < α + s) (hu : 0 < β + u)
    (d : ℕ) :
    HasMoments (betaMeasure α β) (fun x ↦ x ^ s * (1 - x) ^ u) (fun _ ↦ 0)
      (fun k ↦ beta (α + s) (β + u) / beta α β *
        ((∏ i ∈ Finset.range k, (α + s + i)) / ∏ i ∈ Finset.range k, (α + s + (β + u) + i))) d := by
  intro k _
  have hk : 0 < α + s + k := by positivity
  refine hasExpectation_of_weight (q := betaPDFReal (α + s + k) (β + u))
    (lintegral_betaPDF_eq_one hk hu) (measurable_betaPDFReal ..) (betaPDFReal_nonneg hk hu)
    (measurable_betaPDFReal α β) (betaPDFReal_nonneg hα hβ) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have h₁ := Gamma_pos_of_pos hs
    have h₂ := Gamma_pos_of_pos hu
    have h₃ := Gamma_pos_of_pos (add_pos hs hu)
    have h₄ := beta_pos hα hβ
    have h₅ : 0 < ∏ i ∈ Finset.range k, (α + s + i) := Finset.prod_pos fun i _ ↦ by positivity
    have h₆ : 0 < ∏ i ∈ Finset.range k, (α + s + (β + u) + i) :=
      Finset.prod_pos fun i _ ↦ by positivity
    have hb : beta (α + s + k) (β + u) = beta (α + s) (β + u) *
        ((∏ i ∈ Finset.range k, (α + s + i)) / ∏ i ∈ Finset.range k, (α + s + (β + u) + i)) := by
      rw [beta, beta, gamma_add_natCast hs, show α + s + k + (β + u) = α + s + (β + u) + k by ring,
        gamma_add_natCast (add_pos hs hu)]
      field_simp
    have h₇ := beta_pos hs hu
    rw [betaPDFReal, betaPDFReal, ite_eq_left hx, ite_eq_left hx, newton_const, sub_zero, hb,
      show α + s + k - 1 = (α - 1) + s + k by ring, show β + u - 1 = (β - 1) + u by ring,
      rpow_add hx.1, rpow_add hx.1, rpow_natCast, rpow_add hx']
    field_simp
  · rw [betaPDFReal, betaPDFReal, ite_eq_right hx, ite_eq_right hx]
    simp

/-- The moments of the beta law with the weight `x ^ s`. -/
@[cas_law]
theorem hasMoments_beta_rpow {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < α + s) (d : ℕ) :
    HasMoments (betaMeasure α β) (fun x ↦ x ^ s) (fun _ ↦ 0)
      (fun k ↦ beta (α + s) β / beta α β *
        ((∏ i ∈ Finset.range k, (α + s + i)) / ∏ i ∈ Finset.range k, (α + s + β + i))) d :=
  (hasMoments_beta (u := 0) hα hβ hs (by simpa using hβ) d).congr
    (fun _ ↦ by simp) fun k _ ↦ by simp

/-- The moments of the beta law. -/
@[cas_law]
theorem hasMoments_beta_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (d : ℕ) :
    HasMoments (betaMeasure α β) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun k ↦ (∏ i ∈ Finset.range k, (α + i)) / ∏ i ∈ Finset.range k, (α + β + i)) d :=
  (hasMoments_beta (s := 0) (u := 0) hα hβ (by simpa using hα) (by simpa using hβ) d).congr
    (fun _ ↦ by simp) fun k _ ↦ by simp [(beta_pos hα hβ).ne']

/-- The beta law is concentrated on the open unit interval. -/
@[cas_law]
theorem ae_mem_beta (α β : ℝ) : ∀ᵐ x ∂(betaMeasure α β), 0 < x ∧ x < 1 :=
  ae_withDensity (measurable_betaPDFReal α β) <| ae_of_all _ fun x hx ↦ by
    rw [betaPDFReal, ite_eq_right hx]

/-! ## The Pareto law -/

/-- The moments of the Pareto law on `[b, ∞)` with the exponent `r`, with the weight `x ^ s`. They
exist for the orders `k < r - s`. -/
@[cas_law]
theorem hasMoments_pareto {b r s : ℝ} (hb : 0 < b) (hr : 0 < r) {d : ℕ} (hd : d + s < r) :
    HasMoments (paretoMeasure b r) (fun x ↦ x ^ s) (fun _ ↦ 0)
      (fun k ↦ b ^ s * (r * b ^ k / (r - s - k))) d := by
  intro k hk
  have hk : 0 < r - s - k := by
    have : (k : ℝ) ≤ d := by exact_mod_cast hk
    linarith
  refine hasExpectation_of_weight (q := paretoPDFReal b (r - s - k))
    (lintegral_paretoPDF_eq_one hb hk) (measurable_paretoPDFReal ..)
    (paretoPDFReal_nonneg hb.le hk.le) (measurable_paretoPDFReal b r)
    (paretoPDFReal_nonneg hb.le hr.le) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : b ≤ x
  · have hx' : 0 < x := hb.trans_le hx
    have := rpow_pos_of_pos hb s
    have := rpow_pos_of_pos hb r
    rw [paretoPDFReal, paretoPDFReal, ite_eq_left hx, ite_eq_left hx, newton_const, sub_zero,
      show -(r - s - k + 1) = -(r + 1) + s + k by ring, rpow_add hx', rpow_add hx', rpow_natCast,
      rpow_sub hb, rpow_sub hb, rpow_natCast]
    field_simp
  · rw [paretoPDFReal, paretoPDFReal, ite_eq_right hx, ite_eq_right hx]
    simp

/-- The moments of the Pareto law on `[b, ∞)` with the exponent `r`, for the orders `k < r`. -/
@[cas_law]
theorem hasMoments_pareto_one {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {d : ℕ} (hd : d < r) :
    HasMoments (paretoMeasure b r) (fun _ ↦ 1) (fun _ ↦ 0) (fun k ↦ r * b ^ k / (r - k)) d :=
  (hasMoments_pareto (s := 0) hb hr (by simpa using hd)).congr (fun _ ↦ by simp) fun k _ ↦ by simp

/-- The Pareto law on `[b, ∞)` with `b > 0` is concentrated on the positive numbers. -/
@[cas_law]
theorem ae_pos_pareto {b : ℝ} (hb : 0 < b) (r : ℝ) : ∀ᵐ x ∂(paretoMeasure b r), 0 < x :=
  ae_withDensity (measurable_paretoPDFReal b r) <| ae_of_all _ fun x hx ↦ by
    rw [paretoPDFReal, ite_eq_right fun h ↦ hx (hb.trans_le h)]

/-! ## The uniform law -/

/-- The expectation for the uniform law on `[a, b]` from a primitive. -/
theorem hasExpectation_uniform {a b : ℝ} (h : a < b) {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    HasExpectation (ProbabilityTheory.cond volume (Set.Icc a b)) f ((F b - F a) / (b - a)) := by
  have hint : IntegrableOn f (Set.Icc a b) := hf.integrableOn_Icc
  constructor
  · exact hint.smul_measure (by simp [h])
  · rw [ProbabilityTheory.cond, integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hf.intervalIntegrable _ _),
      Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul,
      inv_mul_eq_div]

/-- The moments of the uniform law on `[a, b]` in powers of `x - a`. -/
@[cas_law]
theorem hasMoments_uniform {a b : ℝ} (h : a < b) (d : ℕ) :
    HasMoments (ProbabilityTheory.cond volume (Set.Icc a b)) (fun _ ↦ 1) (fun _ ↦ a)
      (fun k ↦ (b - a) ^ k / (k + 1)) d := by
  intro k _
  have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'
  refine (hasExpectation_uniform h (f := fun x ↦ (x - a) ^ k)
    (F := fun x ↦ (x - a) ^ (k + 1) / (k + 1)) (by fun_prop) fun x ↦ ?_).congr (fun x ↦ ?_) ?_
  · convert (((hasDerivAt_id' x).sub_const a).pow (k + 1)).div_const ((k : ℝ) + 1) using 1
    push_cast
    field_simp
  · rw [newton_const, mul_one]
  · beta_reduce
    rw [sub_self]
    field_simp
    simp [pow_succ']

/-- The values of `hasMoments_uniform_exp`, by integration by parts. -/
noncomputable def uniformExpMoment (a b t : ℝ) : ℕ → ℝ
  | 0 => (exp (t * b) - exp (t * a)) / (t * (b - a))
  | k + 1 => (exp (t * b) * (b - a) ^ k - (k + 1) * uniformExpMoment a b t k) / t

/-- The moments of the uniform law on `[a, b]` with the weight `exp (t x)`, in powers of `x - a`. -/
@[cas_law]
theorem hasMoments_uniform_exp {a b t : ℝ} (h : a < b) (ht : t ≠ 0) (d : ℕ) :
    HasMoments (ProbabilityTheory.cond volume (Set.Icc a b)) (fun x ↦ exp (t * x)) (fun _ ↦ a)
      (uniformExpMoment a b t) d := by
  intro k _
  have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'
  have hexp (x : ℝ) : HasDerivAt (fun x ↦ exp (t * x)) (exp (t * x) * t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).exp
  induction k with
  | zero =>
    refine (hasExpectation_uniform h (f := fun x ↦ exp (t * x)) (F := fun x ↦ exp (t * x) / t)
      (by fun_prop) fun x ↦ ?_).congr (fun x ↦ by simp) ?_
    · simpa [ht] using (hexp x).div_const t
    · rw [uniformExpMoment]
      field_simp
  | succ k ih =>
    have h₁ := hasExpectation_uniform h
      (f := fun x ↦ (k + 1) * (x - a) ^ k * exp (t * x) + (x - a) ^ (k + 1) * (exp (t * x) * t))
      (F := fun x ↦ (x - a) ^ (k + 1) * exp (t * x)) (by fun_prop) fun x ↦ by
        have := (((hasDerivAt_id' x).sub_const a).pow (k + 1)).mul (hexp x)
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at this
        exact this
    refine ((h₁.const_mul t⁻¹).add ((ih (by lia)).const_mul (-(k + 1) / t))).congr
      (fun x ↦ ?_) ?_
    · rw [newton_const, newton_const]
      field_simp
      ring
    · rw [uniformExpMoment, sub_self]
      field_simp
      simp
      ring

end CAS.Probability

end
