/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Taylor series of a real analytic function as a formal power series

`taylorSeries f a` is the formal power series with the coefficients `f⁽ᵏ⁾ (a) / k!`. For functions
that are analytic at `a` it turns sums, products and derivatives of functions into those of formal
power series, so a differential equation between functions, such as `(exp f)' = f' exp f`, becomes
a recurrence between coefficients. `CAS.Calculus.Jets` computes with these recurrences.

## Main definitions

* `taylorSeries`: the formal Taylor series at a point.

## Main results

* `taylorSeries_add`, `taylorSeries_mul`, `derivative_taylorSeries`: sums, products, derivatives.
* `taylorSeries_congr`: functions that are equal near `a` have the same series.
* `isLittleO_taylorSeries`: Taylor's theorem, with a little-o remainder.
-/

public section

namespace CAS

open Filter Asymptotics Topology PowerSeries

/-- The formal power series with the coefficients `f⁽ᵏ⁾ (a) / k!`. -/
noncomputable def taylorSeries (f : ℝ → ℝ) (a : ℝ) : ℝ⟦X⟧ :=
  .mk fun k ↦ iteratedDeriv k f a / k.factorial

/-- The coefficient of order `k` is `f⁽ᵏ⁾ (a) / k!`. -/
theorem coeff_taylorSeries (f : ℝ → ℝ) (a : ℝ) (k : ℕ) :
    coeff k (taylorSeries f a) = iteratedDeriv k f a / k.factorial := by
  simp [taylorSeries]

/-- The constant coefficient is the value at `a`. -/
@[simp] theorem constantCoeff_taylorSeries (f : ℝ → ℝ) (a : ℝ) :
    constantCoeff (taylorSeries f a) = f a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries]
  simp

/-- The series of the derivative is the derivative of the series. -/
theorem derivative_taylorSeries (f : ℝ → ℝ) (a : ℝ) :
    d⁄dX (taylorSeries f a) = taylorSeries (deriv f) a := by
  ext k
  rw [coeff_derivative, coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ]
  push_cast
  field_simp

/-- Functions that are equal near `a` have the same series at `a`. -/
theorem taylorSeries_congr {f g : ℝ → ℝ} {a : ℝ} (h : f =ᶠ[𝓝 a] g) :
    taylorSeries f a = taylorSeries g a := by
  ext k
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

/-- The series of a constant function. -/
theorem taylorSeries_const (c a : ℝ) : taylorSeries (fun _ ↦ c) a = C c := by
  ext k
  rw [coeff_taylorSeries, iteratedDeriv_const, coeff_C]
  split_ifs with h <;> simp [h]

/-- The series of the identity is `a + X`. -/
theorem taylorSeries_id (a : ℝ) : taylorSeries (fun x ↦ x) a = C a + X := by
  ext k
  rw [coeff_taylorSeries, iteratedDeriv_fun_id, map_add, coeff_C, coeff_X]
  rcases k with _ | _ | k <;> simp

/-- The series of a sum of analytic functions. -/
theorem taylorSeries_add {f g : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    taylorSeries (fun x ↦ f x + g x) a = taylorSeries f a + taylorSeries g a := by
  ext k
  rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

/-- The series of a product of analytic functions. -/
theorem taylorSeries_mul {f g : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    taylorSeries (fun x ↦ f x * g x) a = taylorSeries f a * taylorSeries g a := by
  ext k
  rw [coeff_taylorSeries, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ k := Finset.mem_range_succ_iff.mp hi
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose ℝ hi]
  field_simp

/-- **Taylor's theorem.** For `f` analytic at `a`,
`f x = ∑ k ≤ n, c_k (x - a) ^ k + o ((x - a) ^ n)` as `x → a`, with the coefficients `c_k` of
`taylorSeries f a`. -/
theorem isLittleO_taylorSeries {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) (n : ℕ) :
    (fun x ↦ f x - ∑ k ∈ Finset.range (n + 1), coeff k (taylorSeries f a) * (x - a) ^ k)
      =o[𝓝 a] fun x ↦ (x - a) ^ n := by
  have h := (hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (n + 2)).comp_tendsto
    (tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 a)))
  have hpow (m : ℕ) (hm : n < m) : (fun x : ℝ ↦ (x - a) ^ m) =o[𝓝 a] fun x ↦ (x - a) ^ n :=
    (isLittleO_pow_pow (𝕜 := ℝ) hm).comp_tendsto
      (tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 a)))
  have h2 := (h.trans_isLittleO ((hpow (n + 2) (by omega)).norm_left.congr_left fun x ↦ by
    simp)).add ((hpow (n + 1) (by omega)).const_mul_left (coeff (n + 1) (taylorSeries f a)))
  refine h2.congr_left fun x ↦ ?_
  simp only [Function.comp_apply, id_eq, add_sub_cancel, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, coeff_taylorSeries, smul_eq_mul]
  rw [Finset.sum_range_succ _ (n + 1)]
  ring

end CAS
