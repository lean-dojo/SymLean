/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Erf
public import FloatLib.Numerics.SpecialFunctions.IncompleteBeta
public import FloatLib.Numerics.SpecialFunctions.IncompleteGamma
public import FloatLib.Numerics.SpecialFunctions.Ndtr

/-!
# The incomplete gamma and beta functions

`FloatLib` defines the regularized incomplete gamma functions `igamma a x = P(a, x)` and
`igammac a x = Q(a, x)`, the regularized incomplete beta function `betainc a b x = I_x(a, b)`, the
normal distribution function `ndtr`, and enclosures of their values. This file adds what the
distribution functions of the laws of Mathlib need.

## Main results

* `igamma_mono`, `betainc_mono`: the functions increase in `x`.
* `igamma_one`, `igamma_add_one`, `igammac_natCast_add_one`: the values at natural `a`.
* `sum_choose_eq_betainc`: the upper tail of a binomial law is a value of `betainc`.
* `ndtr_eq`: the normal distribution function by the error function `CAS.erf`.
-/

@[expose] public section

open Real MeasureTheory Set
open FloatLib.Numerics
open scoped Nat

namespace CAS.Analysis.SpecialFunctions

/-! ## The incomplete gamma function -/

/-- The integrand of the gamma function is integrable on every interval. -/
theorem intervalIntegrable_gamma {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * exp (-t)) volume x y :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)

/-- `P(a, x)` increases in `x ≥ 0`. -/
theorem igamma_mono {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    igamma a x ≤ igamma a y := by
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos ha).le
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_gamma ha 0 x)
    (intervalIntegrable_gamma ha x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t ht ↦
    mul_nonneg (rpow_nonneg (hx.trans ht.1) _) (exp_pos _).le)

/-- `P(1, x) = 1 - e^(-x)`. -/
theorem igamma_one (x : ℝ) : igamma 1 x = 1 - exp (-x) := by
  have h : ∀ t : ℝ, HasDerivAt (fun t ↦ -exp (-t)) (t ^ ((1 : ℝ) - 1) * exp (-t)) t := fun t ↦ by
    have := (hasDerivAt_neg t).exp.fun_neg
    simpa using this
  rw [igamma, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
    (intervalIntegrable_gamma one_pos 0 x)]
  simp
  ring

/-- `P(a + 1, x) = P(a, x) - x ^ a e^(-x) / Γ(a + 1)`. -/
theorem igamma_add_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    igamma (a + 1) x = igamma a x - x ^ a * exp (-x) / Real.Gamma (a + 1) := by
  have hi := intervalIntegrable_gamma ha 0 x
  have hi' := intervalIntegrable_gamma (by linarith : 0 < a + 1) 0 x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (f := fun t ↦ -(t ^ a * exp (-t)))
    (f' := fun t ↦ t ^ (a + 1 - 1) * exp (-t) - a * (t ^ (a - 1) * exp (-t)))
    (((continuous_id.rpow_const fun _ ↦ .inr ha.le).mul (by fun_prop)).neg.continuousOn)
    (fun t ht ↦ by
      convert ((hasDerivAt_rpow_const (p := a) (.inl ht.1.ne')).mul (hasDerivAt_neg t).exp).neg
        using 1
      rw [add_sub_cancel_right]
      ring) (hi'.sub (hi.const_mul a))
  rw [intervalIntegral.integral_sub hi' (hi.const_mul a), intervalIntegral.integral_const_mul,
    zero_rpow ha.ne'] at h
  have hG := Real.Gamma_pos_of_pos ha
  rw [igamma, igamma, Real.Gamma_add_one ha.ne', sub_eq_iff_eq_add.mp h]
  field_simp
  ring

/-- The upper incomplete gamma function at a natural number: the lower tail of a Poisson law. -/
theorem igammac_natCast_add_one (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    igammac (k + 1) x = exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / j ! := by
  induction k with
  | zero => simp [igammac, igamma_one]
  | succ k ih =>
    rw [igammac] at ih ⊢
    have hG := Real.Gamma_nat_eq_factorial (k + 1)
    have hx' := rpow_natCast x (k + 1)
    push_cast at hG hx' ⊢
    rw [igamma_add_one (by positivity) hx, Finset.sum_range_succ, mul_add, ← ih, hG, hx']
    ring

/-! ## The incomplete beta function -/

/-- `I_x(a, b)` increases in `0 ≤ x ≤ 1`. -/
theorem betainc_mono {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : betainc a b x ≤ betainc a b y := by
  have hB := ProbabilityTheory.beta_pos ha hb
  have h : MonotoneOn (betainc a b) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun t ht ↦ (hasDerivAt_betainc_right ha ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [interior_Ioo] at ht
    · exact (hasDerivAt_betainc_right ha ht.1 ht.2).differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_betainc_right ha ht.1 ht.2).deriv]
      have := rpow_nonneg ht.1.le (a - 1)
      have := rpow_nonneg (sub_nonneg.mpr ht.2.le) (b - 1)
      positivity
  rcases hx.eq_or_lt with rfl | hx'
  · simpa using betainc_nonneg ha hb hxy hy
  rcases hy.eq_or_lt with rfl | hy'
  · simpa [betainc_one ha hb] using betainc_le_one ha hb hx hxy
  exact h ⟨hx', hxy.trans_lt hy'⟩ ⟨hx'.trans_le hxy, hy'⟩ hxy

/-- The upper tail of a binomial law as a sum over the number of failures before the success number
`m + 1`. -/
private theorem sum_choose_mul_pow (m d : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (d + 1), ((m + 1 + d).choose (m + 1 + i) : ℝ) * p ^ (m + 1 + i) *
        (1 - p) ^ (d - i) =
      p ^ (m + 1) * ∑ i ∈ Finset.range (d + 1), ((m + i).choose i : ℝ) * (1 - p) ^ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ (fun i ↦ ((m + i).choose i : ℝ) * (1 - p) ^ i) (d + 1), mul_add,
      ← ih]
    have pascal (i : ℕ) : ((m + 1 + (d + 1)).choose (m + 1 + i) : ℝ) =
        (m + 1 + d).choose (m + i) + (m + 1 + d).choose (m + 1 + i) := by
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by ring, show m + 1 + i = m + i + 1 by ring,
        Nat.choose_succ_succ']
      push_cast
      rfl
    simp only [pascal, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ (fun i ↦
      ((m + 1 + d).choose (m + 1 + i) : ℝ) * p ^ (m + 1 + i) * (1 - p) ^ (d + 1 - i)) (d + 1),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 + d < m + 1 + (d + 1))]
    have first : ∑ i ∈ Finset.range (d + 1), ((m + 1 + d).choose (m + (i + 1)) : ℝ) *
        p ^ (m + 1 + (i + 1)) * (1 - p) ^ (d + 1 - (i + 1)) =
        p * ∑ i ∈ Finset.range (d + 1), ((m + 1 + d).choose (m + 1 + i) : ℝ) *
          p ^ (m + 1 + i) * (1 - p) ^ (d - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show m + (i + 1) = m + 1 + i by ring, show d + 1 - (i + 1) = d - i by omega]
      ring
    have second : ∑ i ∈ Finset.range (d + 1), ((m + 1 + d).choose (m + 1 + i) : ℝ) *
        p ^ (m + 1 + i) * (1 - p) ^ (d + 1 - i) =
        (1 - p) * ∑ i ∈ Finset.range (d + 1), ((m + 1 + d).choose (m + 1 + i) : ℝ) *
          p ^ (m + 1 + i) * (1 - p) ^ (d - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show d + 1 - i = d - i + 1 by have := Finset.mem_range.mp hi; omega, pow_succ]
      ring
    rw [first, second, show (m + (d + 1)).choose (d + 1) = (m + 1 + d).choose (m + 0) by
      rw [show m + 1 + d = m + (d + 1) by ring, add_zero, Nat.choose_symm_add]]
    simp only [Nat.sub_zero, add_zero, Nat.cast_zero, zero_mul]
    ring

/-- The upper tail of a binomial law is a value of the incomplete beta function. -/
theorem sum_choose_eq_betainc {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) (p : ℝ) :
    ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) =
      betainc k (n - k + 1) p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcast : ((k + d : ℕ) : ℝ) - k + 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hcast, betainc_natCast hk (by omega), Nat.add_sub_cancel, ← sum_choose_mul_pow,
    ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1; simp; omega) fun i _ ↦ ?_
  rw [show m + 1 + d - (m + 1 + i) = d - i by omega]

/-! ## The normal distribution function -/

/-- The normal distribution function by the error function. -/
theorem ndtr_eq (x : ℝ) : ndtr x = (1 + CAS.erf (x / √2)) / 2 := by
  rw [ndtr_eq_erf, FloatLib.Numerics.erf, CAS.erf]

end CAS.Analysis.SpecialFunctions

end
