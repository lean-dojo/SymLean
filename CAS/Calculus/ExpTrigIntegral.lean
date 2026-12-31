/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Expectation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of `x ^ k e ^ (a x + c) cos (b x + d)` by parts

The integrals of `x ^ k e ^ (a x + c) cos (b x + d)` and of the same function with the sine, over an
interval, satisfy a recursion in `k` when `a ^ 2 + b ^ 2 ≠ 0` (`CosIntegral.zero`,
`CosIntegral.succ`, `SinIntegral.zero`, `SinIntegral.succ`). The numbers `a`, `b`, `c` and `d` are
arbitrary, so they can contain parameters. The cases without the exponential and without the
trigonometric function follow, with one integral on the right side instead of two.

An integral is stated as an expectation under the measure restricted to the interval, which also
says that the function is integrable.
-/

@[expose] public section

namespace CAS.ExpTrig

open MeasureTheory Set Real CAS.Probability

/-- The integral of an integrable function over an interval, as an expectation under the restricted
measure. -/
theorem hasExpectation_of_eq {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∫ x in a..b, f x = v) :
    HasExpectation (volume.restrict (Ioc a b)) f v :=
  ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf,
    (intervalIntegral.integral_of_le hab).symm.trans h⟩

/-- The integral of a continuous derivative over an interval, as an expectation under the restricted
measure. -/
theorem hasExpectation_of_hasDerivAt {f F : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    HasExpectation (volume.restrict (Ioc p q)) f (F q - F p) :=
  hasExpectation_of_eq hpq (hf.intervalIntegrable p q)
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hf.intervalIntegrable p q))

variable {a b c d p q C S : ℝ} {k : ℕ}

/-- A sum of two squares is not zero when the first is not. -/
theorem sq_add_sq_ne_zero_of_left (h : a ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by positivity

/-- A sum of two squares is not zero when the second is not. -/
theorem sq_add_sq_ne_zero_of_right (h : b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by positivity

/-- `∫ x in p..q, x ^ k * (exp (a * x + c) * cos (b * x + d)) = C`, with integrability. -/
abbrev CosIntegral (p q a b c d : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  HasExpectation (volume.restrict (Ioc p q))
    (fun x ↦ x ^ k * (exp (a * x + c) * cos (b * x + d))) C

/-- `∫ x in p..q, x ^ k * (exp (a * x + c) * sin (b * x + d)) = S`, with integrability. -/
abbrev SinIntegral (p q a b c d : ℝ) (k : ℕ) (S : ℝ) : Prop :=
  HasExpectation (volume.restrict (Ioc p q))
    (fun x ↦ x ^ k * (exp (a * x + c) * sin (b * x + d))) S

/-- The sine is a cosine with another phase. -/
theorem CosIntegral.toSin (h : CosIntegral p q a b c (d - π / 2) k S) :
    SinIntegral p q a b c d k S :=
  h.congr (fun x ↦ by rw [← add_sub_assoc, cos_sub_pi_div_two]) rfl

/-- The start `k = 0` of the recursion for the cosine. -/
theorem CosIntegral.zero (hpq : p ≤ q) (h : a ^ 2 + b ^ 2 ≠ 0) :
    CosIntegral p q a b c d 0
      ((exp (a * q + c) * (a * cos (b * q + d) + b * sin (b * q + d)) -
        exp (a * p + c) * (a * cos (b * p + d) + b * sin (b * p + d))) / (a ^ 2 + b ^ 2)) := by
  refine (hasExpectation_of_hasDerivAt hpq (by fun_prop)
    (F := fun x ↦ exp (a * x + c) * (a * cos (b * x + d) + b * sin (b * x + d)) /
      (a ^ 2 + b ^ 2)) fun x ↦ ?_).congr (fun x ↦ rfl) (by ring)
  have he := (((hasDerivAt_id' x).const_mul a).add_const c).exp
  have ht := ((hasDerivAt_id' x).const_mul b).add_const d
  refine ((he.fun_mul ((ht.cos.const_mul a).fun_add
    (ht.sin.const_mul b))).div_const _).congr_deriv ?_
  field_simp
  ring

/-- The start `k = 0` of the recursion for the sine. -/
theorem SinIntegral.zero (hpq : p ≤ q) (h : a ^ 2 + b ^ 2 ≠ 0) :
    SinIntegral p q a b c d 0
      ((exp (a * q + c) * (a * sin (b * q + d) - b * cos (b * q + d)) -
        exp (a * p + c) * (a * sin (b * p + d) - b * cos (b * p + d))) / (a ^ 2 + b ^ 2)) := by
  convert (CosIntegral.zero (d := d - π / 2) hpq h).toSin using 1
  simp only [← add_sub_assoc, cos_sub_pi_div_two, sin_sub_pi_div_two]
  ring

/-- Integration by parts for the cosine: the integral with `x ^ (k + 1)` from those with `x ^ k`. -/
theorem CosIntegral.succ (hpq : p ≤ q) (h : a ^ 2 + b ^ 2 ≠ 0)
    (hC : CosIntegral p q a b c d k C) (hS : SinIntegral p q a b c d k S) :
    CosIntegral p q a b c d (k + 1)
      ((q ^ (k + 1) * (exp (a * q + c) * (a * cos (b * q + d) + b * sin (b * q + d))) -
        p ^ (k + 1) * (exp (a * p + c) * (a * cos (b * p + d) + b * sin (b * p + d))) -
        (k + 1) * (a * C + b * S)) / (a ^ 2 + b ^ 2)) := by
  have total := hasExpectation_of_hasDerivAt hpq
    (F := fun x ↦ x ^ (k + 1) * (exp (a * x + c) * (a * cos (b * x + d) + b * sin (b * x + d))))
    (f := fun x ↦ (k + 1) * x ^ k * (exp (a * x + c) *
        (a * cos (b * x + d) + b * sin (b * x + d))) +
      x ^ (k + 1) * ((a ^ 2 + b ^ 2) * (exp (a * x + c) * cos (b * x + d))))
    (by fun_prop) fun x ↦ by
      have he := (((hasDerivAt_id' x).const_mul a).add_const c).exp
      have ht := ((hasDerivAt_id' x).const_mul b).add_const d
      refine ((hasDerivAt_pow (k + 1) x).fun_mul (he.fun_mul ((ht.cos.const_mul a).fun_add
        (ht.sin.const_mul b)))).congr_deriv ?_
      push_cast
      ring
  refine ((total.add (((hC.const_mul a).add (hS.const_mul b)).const_mul
    (-(k + 1 : ℝ)))).const_mul (1 / (a ^ 2 + b ^ 2))).congr (fun x ↦ ?_) ?_
  · field_simp
    ring
  · ring

/-- Integration by parts for the sine. -/
theorem SinIntegral.succ (hpq : p ≤ q) (h : a ^ 2 + b ^ 2 ≠ 0)
    (hC : CosIntegral p q a b c d k C) (hS : SinIntegral p q a b c d k S) :
    SinIntegral p q a b c d (k + 1)
      ((q ^ (k + 1) * (exp (a * q + c) * (a * sin (b * q + d) - b * cos (b * q + d))) -
        p ^ (k + 1) * (exp (a * p + c) * (a * sin (b * p + d) - b * cos (b * p + d))) -
        (k + 1) * (a * S - b * C)) / (a ^ 2 + b ^ 2)) := by
  have hC' : CosIntegral p q a b c (d - π / 2) k S :=
    hS.congr (fun x ↦ by rw [← add_sub_assoc, cos_sub_pi_div_two]) rfl
  have hS' : SinIntegral p q a b c (d - π / 2) k (-1 * C) :=
    (hC.const_mul (-1)).congr
      (fun x ↦ by rw [← add_sub_assoc, sin_sub_pi_div_two]; ring) rfl
  convert (CosIntegral.succ hpq h hC' hS').toSin using 1
  simp only [← add_sub_assoc, cos_sub_pi_div_two, sin_sub_pi_div_two]
  ring

/-- A continuous function has an integral. -/
theorem exists_hasExpectation (hpq : p ≤ q) {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ v, HasExpectation (volume.restrict (Ioc p q)) f v :=
  ⟨_, hasExpectation_of_eq hpq (hf.intervalIntegrable p q) rfl⟩

/-- `∫ x ^ (k + 1) cos (b x + d)` from the integral of `x ^ k sin (b x + d)`. -/
theorem hasExpectation_pow_mul_cos (hpq : p ≤ q) (hb : b ≠ 0)
    (hS : HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ k * sin (b * x + d)) S) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ (k + 1) * cos (b * x + d))
      ((q ^ (k + 1) * sin (b * q + d) - p ^ (k + 1) * sin (b * p + d) - (k + 1) * S) / b) := by
  obtain ⟨C, hC⟩ := exists_hasExpectation hpq
    (by fun_prop : Continuous fun x ↦ x ^ k * (exp (0 * x + 0) * cos (b * x + d)))
  refine (CosIntegral.succ (a := 0) (c := 0) hpq (by positivity) hC
    (hS.congr (fun x ↦ by simp) rfl)).congr (fun x ↦ by simp) ?_
  simp
  field_simp

/-- `∫ x ^ (k + 1) sin (b x + d)` from the integral of `x ^ k cos (b x + d)`. -/
theorem hasExpectation_pow_mul_sin (hpq : p ≤ q) (hb : b ≠ 0)
    (hC : HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ k * cos (b * x + d)) C) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ (k + 1) * sin (b * x + d))
      ((p ^ (k + 1) * cos (b * p + d) - q ^ (k + 1) * cos (b * q + d) + (k + 1) * C) / b) := by
  obtain ⟨S, hS⟩ := exists_hasExpectation hpq
    (by fun_prop : Continuous fun x ↦ x ^ k * (exp (0 * x + 0) * sin (b * x + d)))
  refine (SinIntegral.succ (a := 0) (c := 0) hpq (by positivity)
    (hC.congr (fun x ↦ by simp) rfl) hS).congr (fun x ↦ by simp) ?_
  simp
  field_simp
  ring

/-- `∫ x ^ (k + 1) e ^ (a x + c)` from the integral of `x ^ k e ^ (a x + c)`. -/
theorem hasExpectation_pow_mul_exp (hpq : p ≤ q) (ha : a ≠ 0)
    (hC : HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ k * exp (a * x + c)) C) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ (k + 1) * exp (a * x + c))
      ((q ^ (k + 1) * exp (a * q + c) - p ^ (k + 1) * exp (a * p + c) - (k + 1) * C) / a) := by
  obtain ⟨S, hS⟩ := exists_hasExpectation hpq
    (by fun_prop : Continuous fun x ↦ x ^ k * (exp (a * x + c) * sin (0 * x + 0)))
  refine (CosIntegral.succ (b := 0) (d := 0) hpq (by positivity)
    (hC.congr (fun x ↦ by simp) rfl) hS).congr (fun x ↦ by simp) ?_
  simp
  field_simp

/-- The integral of a cosine over `[p, q]`. -/
theorem hasExpectation_cos (hpq : p ≤ q) (hb : b ≠ 0) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ 0 * cos (b * x + d))
      ((sin (b * q + d) - sin (b * p + d)) / b) := by
  refine (CosIntegral.zero (a := 0) (b := b) (c := 0) (d := d) hpq (by positivity)).congr
    (fun x ↦ by simp) ?_
  simp
  field_simp

/-- The integral of a sine over `[p, q]`. -/
theorem hasExpectation_sin (hpq : p ≤ q) (hb : b ≠ 0) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ 0 * sin (b * x + d))
      ((cos (b * p + d) - cos (b * q + d)) / b) := by
  refine (SinIntegral.zero (a := 0) (b := b) (c := 0) (d := d) hpq (by positivity)).congr
    (fun x ↦ by simp) ?_
  simp
  field_simp
  ring

/-- The integral of an exponential over `[p, q]`. -/
theorem hasExpectation_exp (hpq : p ≤ q) (ha : a ≠ 0) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ 0 * exp (a * x + c))
      ((exp (a * q + c) - exp (a * p + c)) / a) := by
  refine (CosIntegral.zero (a := a) (b := 0) (c := c) (d := 0) hpq (by positivity)).congr
    (fun x ↦ by simp) ?_
  simp
  field_simp

/-- The integral of a power over `[p, q]`. -/
theorem hasExpectation_pow (hpq : p ≤ q) (k : ℕ) :
    HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ x ^ k)
      ((q ^ (k + 1) - p ^ (k + 1)) / (k + 1)) :=
  hasExpectation_of_eq hpq ((continuous_pow k).intervalIntegrable p q) (integral_pow k)

/-! ## Arguments with a multiple of `n * π` -/

/-- An even multiple of `n * π` can be left out of the argument of a sine. -/
theorem sin_of_even_mul {x u : ℝ} {j : ℤ} {n : ℕ} (h : x = 2 * j * (n * π) + u) :
    sin x = sin u := by
  rw [h, show 2 * (j : ℝ) * (n * π) + u = u + (j * n : ℤ) * (2 * π) by push_cast; ring,
    sin_add_int_mul_two_pi]

/-- An even multiple of `n * π` can be left out of the argument of a cosine. -/
theorem cos_of_even_mul {x u : ℝ} {j : ℤ} {n : ℕ} (h : x = 2 * j * (n * π) + u) :
    cos x = cos u := by
  rw [h, show 2 * (j : ℝ) * (n * π) + u = u + (j * n : ℤ) * (2 * π) by push_cast; ring,
    cos_add_int_mul_two_pi]

/-- An odd multiple of `n * π` in the argument of a sine is a factor `(-1) ^ n`. -/
theorem sin_of_odd_mul {x u : ℝ} {j : ℤ} {n : ℕ} (h : x = (2 * j + 1) * (n * π) + u) :
    sin x = (-1) ^ n * sin u := by
  rw [sin_of_even_mul (u := u + n * π) (by rw [h]; ring), sin_add_nat_mul_pi]

/-- An odd multiple of `n * π` in the argument of a cosine is a factor `(-1) ^ n`. -/
theorem cos_of_odd_mul {x u : ℝ} {j : ℤ} {n : ℕ} (h : x = (2 * j + 1) * (n * π) + u) :
    cos x = (-1) ^ n * cos u := by
  rw [cos_of_even_mul (u := u + n * π) (by rw [h]; ring), cos_add_nat_mul_pi]

end CAS.ExpTrig
