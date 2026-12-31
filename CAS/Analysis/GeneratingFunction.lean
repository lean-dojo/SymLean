/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Sums of generating functions

A generating function `∑ a n * x ^ n` is found from a recurrence of its coefficients. This file
proves that its value is the expected function at every point of the disc on which that function is
analytic, and not only near `0`.

The argument is the same for all functions. Let `f` be analytic on the closed disc of radius
`|x|`. Then its Taylor series converges to `f` at `x`. When `f` satisfies a linear equation with
polynomial coefficients, its Taylor coefficients satisfy a recurrence, and so does `a`. The
recurrence and the first value determine the sequence, so `a` is the sequence of Taylor
coefficients. The equation is `Q f = P` for rational functions and `p f' = q f + g` for the others.

## Main definitions

* `Represents F f`: the formal power series `F` converges to `f` near `0`.
* `taylor f`: the Taylor series of `f` at `0`.
* `NoZero l ρ`: the polynomial with the coefficients `l` has no complex zero with `|z| ≤ ρ`.
* `horner l x`: the value of the polynomial with the coefficients `l`, the constant one first.
* `convolve l a`: the coefficients of the product of this polynomial with `∑ a n * x ^ n`.

## Main results

* `hasSum_of_represents`: a power series converges to an analytic function on every closed disc on
  which the function is analytic.
* `hasSum_of_mul_eq`, `hasSum_of_ode`: the two kinds of equations, over `ℂ`.
* `hasSum_rational_of_mul`, `hasSum_rational`, `hasSum_of_differentialEquation`: the same for real
  sequences and points, with the equations as recurrences.
* `hasSum_exp`, `hasSum_rpow`, `hasSum_natPow`, `hasSum_natPow_inv`, `hasSum_sqrt`,
  `hasSum_sqrt_inv`, `hasSum_log`: the sequences with the recurrences of `exp y`, of powers of
  `1 - y` and of `log (1 - y)`.
* `hasSum_combination`: sequences that are combinations of shifts of one of these.
* `hasSum_convolve`, `hasSum_div_pow`: products with polynomials, and quotients by powers of `x`.
* `inSlitPlane_linear`, `inSlitPlane_quadratic`, `inSlitPlane_of_sum_lt`: conditions for a
  polynomial not to vanish on a disc, of degree 1, 2 and any degree.
* `Solves.hasSum`: recurrences with coefficients linear in `n`, whose generating functions are
  products of powers of polynomials and exponential functions.
* `cos_rule` and its variants: the recurrences of `cos (n * t + s)` and of similar sequences.

## References

* Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press
  (2009), chapter IV and appendix B.4.
-/

@[expose] public section

open PowerSeries Filter Topology

namespace CAS.GeneratingFunction

/-- The formal power series `F` converges to `f` at every point near `0`. -/
def Represents (F : ℂ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n F * z ^ n) (f z)

namespace Represents
variable {F G : ℂ⟦X⟧} {f g : ℂ → ℂ}

/-- A power series represents every function that is equal to `f` near `0`. -/
theorem congr (hF : Represents F f) (h : f =ᶠ[𝓝 0] g) : Represents F g := by
  filter_upwards [hF, h] with z hz he using he ▸ hz

/-- The sum of two power series represents the sum of the functions. -/
theorem add (hF : Represents F f) (hG : Represents G g) : Represents (F + G) fun z ↦ f z + g z := by
  filter_upwards [hF, hG] with z hf hg
  simpa [add_mul] using hf.add hg

/-- The product of two power series represents the product of the functions. -/
theorem mul (hF : Represents F f) (hG : Represents G g) : Represents (F * G) fun z ↦ f z * g z := by
  filter_upwards [hF, hG] with z hf hg
  have key := summable_norm_sum_mul_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm
  have hs := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm
    hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at hs
  rw [hs]
  refine key.of_norm.hasSum.congr_fun ?_ |> fun h ↦ h
  intro n
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hi, pow_add]
  ring

/-- A polynomial represents its own values. -/
theorem coe (P : Polynomial ℂ) : Represents (P : ℂ⟦X⟧) fun z ↦ P.eval z := by
  refine Eventually.of_forall fun z ↦ ?_
  simp only [Polynomial.coeff_coe, Polynomial.eval_eq_sum, Polynomial.sum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

/-- A function is represented by one power series only. -/
theorem unique (hF : Represents F f) (hG : Represents G f) : F = G := by
  have key (H : ℂ⟦X⟧) (hH : Represents H f) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n H) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hH] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hz
  have := (key F hF).eq_formalMultilinearSeries (key G hG)
  ext n
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) this

end Represents

/-- The Taylor series of `f` at `0`. -/
noncomputable def taylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- The Taylor series converges to `f` on every open disc on which `f` is differentiable. -/
theorem hasSum_taylor {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) : HasSum (fun n ↦ coeff n (taylor f) * z ^ n) (f z) := by
  simpa [taylor, mul_comm, mul_left_comm, mul_assoc] using Complex.hasSum_taylorSeries_on_ball hf hz

/-- The Taylor series of a function that is analytic at `0` represents it. -/
theorem represents_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : Represents (taylor f) f := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  exact hasSum_taylor (fun w hw ↦ (h w hw).differentiableAt.differentiableWithinAt) hz

/-- The derivative of the Taylor series is the Taylor series of the derivative. -/
theorem derivative_taylor (f : ℂ → ℂ) : d⁄dX (taylor f) = taylor (deriv f) := by
  ext n
  rw [coeff_derivative, taylor, taylor, coeff_mk, coeff_mk, iteratedDeriv_succ', Nat.factorial_succ]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- A power series that represents `f` near `0` converges to `f x` when `f` is analytic on the
closed disc of radius `‖x‖`. -/
theorem hasSum_of_represents {F : ℂ⟦X⟧} {f : ℂ → ℂ} {x : ℂ} (hF : Represents F f)
    (hf : ∀ z, ‖z‖ ≤ ‖x‖ → AnalyticAt ℂ f z) : HasSum (fun n ↦ coeff n F * x ^ n) (f x) := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) fun z hz ↦ hf z (by simpa using hz)
  rw [thickening_closedBall hδ (norm_nonneg x)] at h
  rw [hF.unique (represents_taylor (hf 0 (by simp)))]
  exact hasSum_taylor (fun z hz ↦ (h hz).differentiableAt.differentiableWithinAt)
    (by simpa using hδ)

/-- When `Q * ∑ a n Xⁿ = P` as formal power series and `Q` has no zero in the closed disc of radius
`‖x‖`, then `∑ a n * x ^ n = P x / Q x`. -/
theorem hasSum_of_mul_eq {P Q : Polynomial ℂ} {a : ℕ → ℂ} {x : ℂ}
    (hQ : ∀ z : ℂ, ‖z‖ ≤ ‖x‖ → Q.eval z ≠ 0) (h : (Q : ℂ⟦X⟧) * PowerSeries.mk a = P) :
    HasSum (fun n ↦ a n * x ^ n) (P.eval x / Q.eval x) := by
  have analytic : ∀ z : ℂ, ‖z‖ ≤ ‖x‖ → AnalyticAt ℂ (fun z ↦ P.eval z / Q.eval z) z := fun z hz ↦
    (P.differentiable.analyticAt z).div (Q.differentiable.analyticAt z) (hQ z hz)
  have h0 : Q.eval 0 ≠ 0 := hQ 0 (by simp)
  have hr := represents_taylor (analytic 0 (by simp))
  have hP : (Q : ℂ⟦X⟧) * taylor (fun z ↦ P.eval z / Q.eval z) = P := by
    refine (((Represents.coe Q).mul hr).congr ?_).unique (Represents.coe P)
    filter_upwards [Q.differentiable.continuous.continuousAt.eventually_ne h0] with z hz
    field_simp
  have hne : (Q : ℂ⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]
    rintro rfl
    simp at h0
  have := mul_left_cancel₀ hne (hP.trans h.symm)
  simpa using hasSum_of_represents (F := PowerSeries.mk a) (this ▸ hr) analytic

/-- Let `f` be analytic on the closed disc of radius `‖x‖`, with `p f' = q f + g` near `0` for
polynomials with `p 0 ≠ 0`. When `∑ a n Xⁿ` satisfies this equation as a formal power series and
`a 0 = f 0`, then `∑ a n * x ^ n = f x`. -/
theorem hasSum_of_ode {p q g : Polynomial ℂ} {f : ℂ → ℂ} {a : ℕ → ℂ} {x : ℂ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ ‖x‖ → AnalyticAt ℂ f z)
    (ode : ∀ᶠ z in 𝓝 (0 : ℂ), p.eval z * deriv f z = q.eval z * f z + g.eval z)
    (hp : p.eval 0 ≠ 0) (h : (p : ℂ⟦X⟧) * d⁄dX (PowerSeries.mk a) = q * PowerSeries.mk a + g)
    (h0 : a 0 = f 0) :
    HasSum (fun n ↦ a n * x ^ n) (f x) := by
  have hr := represents_taylor (hf 0 (by simp))
  have hT : (p : ℂ⟦X⟧) * d⁄dX (taylor f) = q * taylor f + g := by
    refine (((Represents.coe p).mul (derivative_taylor f ▸
      represents_taylor (hf 0 (by simp)).deriv)).congr ode).unique
      (((Represents.coe q).mul hr).add (Represents.coe g))
  -- the difference solves the homogeneous equation
  set D : ℂ⟦X⟧ := PowerSeries.mk a - taylor f with hD
  have hom : (p : ℂ⟦X⟧) * d⁄dX D = q * D := by
    rw [hD, map_sub, mul_sub, mul_sub, h, hT]; ring
  have zero : ∀ n, coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [hD, taylor, h0]
      · have := congrArg (coeff n) hom
        rw [coeff_mul, coeff_mul, Finset.sum_eq_single (0, n), Finset.sum_eq_zero] at this
        · rw [coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero] at this
          have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
          simpa [hp, h1] using this
        · intro i hi
          rw [ih i.2 (by have := Finset.mem_antidiagonal.mp hi; omega), mul_zero]
        · intro i hi hne
          have hi := Finset.mem_antidiagonal.mp hi
          have : i.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simp at *; omega))
          rw [coeff_derivative, ih (i.2 + 1) (by omega), zero_mul, mul_zero]
        · simp
  have : PowerSeries.mk a = taylor f := sub_eq_zero.mp (PowerSeries.ext zero)
  simpa using hasSum_of_represents (F := PowerSeries.mk a) (this ▸ hr) hf


/-! ## Polynomials as lists of coefficients -/

/-- `horner [c₀, c₁, …] x = c₀ + c₁ x + ⋯`. -/
def horner {K : Type*} [CommSemiring K] : List K → K → K
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

/-- `convolve [c₀, c₁, …] a n = c₀ a n + c₁ a (n - 1) + ⋯`, terms with `n - i ≥ 0`. -/
def convolve {K : Type*} [CommSemiring K] : List K → (ℕ → K) → ℕ → K
  | [], _, _ => 0
  | c :: _, a, 0 => c * a 0
  | c :: cs, a, n + 1 => c * a (n + 1) + convolve cs a n

/-- The convolution with the empty list is zero. -/
@[simp] theorem convolve_nil {K : Type*} [CommSemiring K] (a : ℕ → K) (n : ℕ) :
    convolve [] a n = 0 := by cases n <;> rfl

/-- The convolution at the index `0`. -/
@[simp] theorem convolve_zero {K : Type*} [CommSemiring K] (c : K) (cs : List K) (a : ℕ → K) :
    convolve (c :: cs) a 0 = c * a 0 := rfl

/-- The convolution at the index `n + 1`, by the first coefficient of the list. -/
@[simp] theorem convolve_succ {K : Type*} [CommSemiring K] (c : K) (cs : List K) (a : ℕ → K)
    (n : ℕ) : convolve (c :: cs) a (n + 1) = c * a (n + 1) + convolve cs a n := rfl

/-- The complex polynomial with the real coefficients `l`, the constant one first. -/
noncomputable def polynomial : List ℝ → Polynomial ℂ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℂ) + Polynomial.X * polynomial cs

/-- The value of the complex polynomial of a list is `horner` of the list. -/
theorem eval_polynomial (l : List ℝ) (z : ℂ) :
    (polynomial l).eval z = horner (l.map Complex.ofReal) z := by
  induction l with
  | nil => simp [polynomial, horner]
  | cons c cs ih => simp [polynomial, horner, ih]

/-- `horner` commutes with the map from the real to the complex numbers. -/
theorem ofReal_horner (l : List ℝ) (x : ℝ) :
    ((horner l x : ℝ) : ℂ) = horner (l.map Complex.ofReal) (x : ℂ) := by
  induction l with
  | nil => simp [horner]
  | cons c cs ih => simp [horner, ih]

/-- The coefficients of a polynomial times a power series are the convolution. -/
theorem coeff_polynomial_mul (l : List ℝ) (a : ℕ → ℝ) (n : ℕ) :
    coeff n ((polynomial l : ℂ⟦X⟧) * PowerSeries.mk fun n ↦ (a n : ℂ)) = convolve l a n := by
  induction l generalizing n with
  | nil => simp [polynomial, convolve]
  | cons c cs ih =>
    rw [polynomial, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      add_mul, map_add, coeff_C_mul, mul_assoc]
    cases n with
    | zero => simp [convolve]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [convolve]

/-- The coefficients of the polynomial of a list are the entries of the list. -/
theorem coeff_polynomial (l : List ℝ) (n : ℕ) :
    coeff n (polynomial l : ℂ⟦X⟧) = (l.getD n 0 : ℝ) := by
  induction l generalizing n with
  | nil => simp [polynomial]
  | cons c cs ih =>
    rw [polynomial, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      map_add]
    cases n with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul, ih]; simp

/-- The polynomial with the real coefficients `l` has no complex zero of absolute value at most
`ρ`. -/
def NoZero (l : List ℝ) (ρ : ℝ) : Prop := ∀ z : ℂ, ‖z‖ ≤ ρ → horner (l.map Complex.ofReal) z ≠ 0

/-- Two complex polynomials are equal when they agree at the real numbers. -/
theorem polynomial_ext {p q : Polynomial ℂ} (h : ∀ y : ℝ, p.eval (y : ℂ) = q.eval (y : ℂ)) :
    p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n : ℝ) : ℂ)) (fun m n hmn ↦ by simpa using hmn) fun n ↦ h n)

/-- An identity of polynomials for real numbers holds for complex numbers. -/
theorem polynomial_eq_mul {l a b : List ℝ} (h : ∀ y : ℝ, horner l y = horner a y * horner b y) :
    polynomial l = polynomial a * polynomial b := polynomial_ext fun y ↦ by
  simp only [Polynomial.eval_mul, eval_polynomial, ← ofReal_horner, h]
  push_cast
  rfl

/-- The product of two polynomials without zeros in a disc. -/
theorem NoZero.mul {l a b : List ℝ} {ρ : ℝ} (ha : NoZero a ρ) (hb : NoZero b ρ)
    (h : ∀ y : ℝ, horner l y = horner a y * horner b y) : NoZero l ρ := fun z hz ↦ by
  rw [← eval_polynomial, polynomial_eq_mul h, Polynomial.eval_mul, eval_polynomial, eval_polynomial]
  exact mul_ne_zero (ha z hz) (hb z hz)

/-- The value at the point `x` itself. -/
theorem NoZero.horner_ne_zero {l : List ℝ} {x : ℝ} (h : NoZero l |x|) : horner l x ≠ 0 := by
  have := h x (by simp)
  rwa [← ofReal_horner, Complex.ofReal_ne_zero] at this

/-- A real power series whose complexification has a real value. -/
theorem hasSum_of_complex {a : ℕ → ℝ} {x v : ℝ} {w : ℂ}
    (h : HasSum (fun n ↦ (a n : ℂ) * (x : ℂ) ^ n) w) (hw : w = v) :
    HasSum (fun n ↦ a n * x ^ n) v := by
  subst hw
  exact_mod_cast h

/-- Let `R * Q * ∑ a n * x ^ n = R * P` coefficient by coefficient, where `R 0 ≠ 0`. When `Q` has no
complex zero of absolute value at most `|x|`, then `∑ a n * x ^ n = P x / Q x`. The zeros of the
common factor `R` do not matter. -/
theorem hasSum_rational_of_mul {P Q R P' Q' : List ℝ} {a : ℕ → ℝ} {x : ℝ} (hQ : NoZero Q |x|)
    (hR : R.headD 0 ≠ 0) (hQ' : ∀ y : ℝ, horner Q' y = horner R y * horner Q y)
    (hP' : ∀ y : ℝ, horner P' y = horner R y * horner P y)
    (h : ∀ n, convolve Q' a n = P'.getD n 0) :
    HasSum (fun n ↦ a n * x ^ n) (horner P x / horner Q x) := by
  refine hasSum_of_complex (w := (polynomial P).eval (x : ℂ) / (polynomial Q).eval (x : ℂ)) ?_ ?_
  · refine hasSum_of_mul_eq (fun z hz ↦ eval_polynomial Q z ▸ hQ z ?_) ?_
    · rwa [Complex.norm_real] at hz
    · have hne : (polynomial R : ℂ⟦X⟧) ≠ 0 := by
        intro h0
        have := congrArg (coeff 0) h0
        rw [coeff_polynomial] at this
        cases R <;> simp_all
      refine mul_left_cancel₀ hne ?_
      rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← polynomial_eq_mul hQ',
        ← polynomial_eq_mul hP']
      ext n
      rw [coeff_polynomial_mul, coeff_polynomial, h]
  · rw [eval_polynomial, eval_polynomial, Complex.ofReal_div, ofReal_horner, ofReal_horner]

/-- When `Q * ∑ a n * x ^ n = P` coefficient by coefficient, and `Q` has no complex zero of absolute
value at most `|x|`, then `∑ a n * x ^ n = P x / Q x`. -/
theorem hasSum_rational {P Q : List ℝ} {a : ℕ → ℝ} {x : ℝ} (hQ : NoZero Q |x|)
    (h : ∀ n, convolve Q a n = P.getD n 0) :
    HasSum (fun n ↦ a n * x ^ n) (horner P x / horner Q x) :=
  hasSum_rational_of_mul (R := [1]) hQ (by simp) (by simp [horner]) (by simp [horner]) h

/-- Let `f` be analytic at the complex numbers of absolute value at most `|x|`, with
`p f' = q f + g` near `0` and `p 0 ≠ 0`. When `a` satisfies the recurrence that this equation gives
for the coefficients, and `a 0 = f 0`, then `∑ a n * x ^ n = f x`. -/
theorem hasSum_of_differentialEquation {p q g : List ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ} {x v : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ |x| → AnalyticAt ℂ f z)
    (ode : ∀ᶠ z in 𝓝 (0 : ℂ), horner (p.map Complex.ofReal) z * deriv f z =
      horner (q.map Complex.ofReal) z * f z + horner (g.map Complex.ofReal) z)
    (hp : p.headD 0 ≠ 0)
    (h : ∀ n, convolve p (fun n ↦ (n + 1) * a (n + 1)) n = convolve q a n + g.getD n 0)
    (h0 : (a 0 : ℂ) = f 0) (hv : f x = v) : HasSum (fun n ↦ a n * x ^ n) v := by
  refine hasSum_of_complex (hasSum_of_ode (p := polynomial p) (q := polynomial q)
    (g := polynomial g) (fun z hz ↦ hf z (by rwa [Complex.norm_real] at hz))
    (by simpa only [eval_polynomial] using ode) ?_ (PowerSeries.ext fun n ↦ ?_) h0) hv
  · rw [eval_polynomial]
    cases p <;> simp_all [horner]
  · have hd : d⁄dX (PowerSeries.mk fun n ↦ (a n : ℂ)) =
        PowerSeries.mk fun n ↦ (((n + 1) * a (n + 1) : ℝ) : ℂ) := by
      ext n
      simp [coeff_derivative, mul_comm]
    rw [hd, coeff_polynomial_mul, h, map_add, coeff_polynomial_mul, coeff_polynomial]
    push_cast
    rfl

private theorem hasSum_shift {a : ℕ → ℝ} {x v : ℝ} (h : HasSum (fun n ↦ a n * x ^ n) v) :
    HasSum (fun n ↦ Nat.rec 0 (fun n _ ↦ a n) n * x ^ n) (x * v) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h.mul_left x

/-- The product with a polynomial. -/
theorem hasSum_convolve (l : List ℝ) {a : ℕ → ℝ} {x v : ℝ} (h : HasSum (fun n ↦ a n * x ^ n) v) :
    HasSum (fun n ↦ convolve l a n * x ^ n) (horner l x * v) := by
  induction l with
  | nil => simp [horner]
  | cons c cs ih =>
    convert (h.mul_left c).add (hasSum_shift ih) using 1
    · ext n
      cases n with
      | zero => simp
      | succ n => rw [convolve_succ]; ring
    · simp [horner]; ring

/-- A polynomial is the sum of its terms. -/
theorem hasSum_getD (l : List ℝ) (x : ℝ) : HasSum (fun n ↦ l.getD n 0 * x ^ n) (horner l x) := by
  have := hasSum_rational (P := l) (Q := [1]) (a := fun n ↦ l.getD n 0) (x := x)
    (by simp [NoZero, horner]) (by intro n; cases n <;> simp)
  simpa [horner] using this

/-- The quotient by `x ^ j` of a power series without the terms below `x ^ j`. -/
theorem hasSum_div_pow {a b : ℕ → ℝ} {x v : ℝ} {j : ℕ} (hx : x ≠ 0)
    (h : HasSum (fun n ↦ b n * x ^ n) v) (low : ∀ n < j, b n = 0) (hb : ∀ n, a n = b (n + j)) :
    HasSum (fun n ↦ a n * x ^ n) (v / x ^ j) := by
  rw [← hasSum_nat_add_iff' j, Finset.sum_eq_zero fun n hn ↦ by
    simp [low n (Finset.mem_range.mp hn)], sub_zero] at h
  have hj : x ^ j ≠ 0 := pow_ne_zero j hx
  have := h.div_const (x ^ j)
  simpa only [hb, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hj] using this

/-! ## Exponentials, powers and logarithms -/

/-- A sequence with the ratio `1 / (n + 1)` has a multiple of the exponential function as its
generating function. -/
theorem hasSum_exp {c : ℕ → ℝ} (h : ∀ n : ℕ, (n + 1) * c (n + 1) = c n) (y : ℝ) :
    HasSum (fun n ↦ c n * y ^ n) (c 0 * Real.exp y) := by
  have hc (n : ℕ) : c n = c 0 / n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, div_mul_eq_div_div_swap, ← ih, ← h n]
      push_cast
      field_simp
  have := (NormedSpace.expSeries_div_hasSum_exp y).mul_left (c 0)
  rw [← Real.exp_eq_exp_ℝ] at this
  convert this using 2 with n
  rw [hc]
  ring

/-- The squares of `a < b` for `0 ≤ a`. -/
theorem sq_lt_sq_of_lt {a b : ℝ} (h : a < b) (ha : 0 ≤ a) : a ^ 2 < b ^ 2 :=
  pow_lt_pow_left₀ h ha two_ne_zero

/-- `1 - y` is positive for `|y| < 1`. -/
theorem one_sub_pos {y : ℝ} (h : |y| < 1) : 0 < 1 - y := sub_pos.mpr ((le_abs_self _).trans_lt h)

/-- For `|y| < 1` the values `1 - z` with `‖z‖ ≤ |y|` are not in `(-∞, 0]`. -/
theorem one_sub_mem_slitPlane {y : ℝ} {z : ℂ} (h : |y| < 1) (hz : ‖z‖ ≤ |y|) :
    1 - z ∈ Complex.slitPlane := by
  have := Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz.trans_lt h)
  rwa [← sub_eq_add_neg] at this

private theorem hasDerivAt_one_sub (z : ℂ) : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) z :=
  (hasDerivAt_id z).const_sub 1

private theorem hasSum_pow_aux {c : ℕ → ℝ} {β y v : ℝ} {E : ℂ → ℂ}
    (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n - β) * c n)
    (hE : ∀ z : ℂ, ‖z‖ ≤ |y| → AnalyticAt ℂ E z) (h0 : E 0 = 1)
    (ode : ∀ᶠ z in 𝓝 (0 : ℂ), (1 - z) * deriv E z = -β * E z) (hv : E y = v) :
    HasSum (fun n ↦ c n * y ^ n) (c 0 * v) := by
  refine hasSum_of_differentialEquation (p := [1, -1]) (q := [-β]) (g := [])
    (f := fun z ↦ c 0 * E z) (fun z hz ↦ analyticAt_const.mul (hE z hz)) ?_ (by simp)
    (fun n ↦ ?_) (by simp [h0]) (by push_cast; rw [hv])
  · filter_upwards [ode, (hE 0 (by simp)).eventually_analyticAt] with z hz ha
    rw [deriv_const_mul _ ha.differentiableAt]
    simp only [List.map, horner]
    push_cast
    linear_combination (c 0 : ℂ) * hz
  · cases n with
    | zero => have := h 0; simp at *; linear_combination this
    | succ n => have := h (n + 1); cases n <;> simp at * <;> linear_combination this

/-- A sequence with the ratio `(n - β) / (n + 1)` has a multiple of `(1 - y) ^ β` as its generating
function, for `|y| < 1`. -/
theorem hasSum_rpow {c : ℕ → ℝ} {β : ℝ} (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n - β) * c n) {y : ℝ}
    (hy : |y| < 1) : HasSum (fun n ↦ c n * y ^ n) (c 0 * (1 - y) ^ β) := by
  refine hasSum_pow_aux h (E := fun z ↦ (1 - z) ^ (β : ℂ)) (fun z hz ↦ ?_) (by simp) ?_ ?_
  · exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) z).cpow analyticAt_const
      (one_sub_mem_slitPlane hy hz)
  · filter_upwards [(by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z) 0).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (one_sub_mem_slitPlane hy (by simp)))] with z hz
    have h0 := Complex.slitPlane_ne_zero hz
    rw [((hasDerivAt_one_sub z).cpow_const hz).deriv, Complex.cpow_sub _ _ h0,
      Complex.cpow_one]
    field_simp
  · rw [Complex.ofReal_cpow (one_sub_pos hy).le]
    push_cast
    rfl

/-- For a natural number `m` the generating function of `hasSum_rpow` is a polynomial, and the
equation holds for every `y`. -/
theorem hasSum_natPow {c : ℕ → ℝ} {m : ℕ} (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n - m) * c n)
    (y : ℝ) : HasSum (fun n ↦ c n * y ^ n) (c 0 * (1 - y) ^ m) := by
  refine hasSum_pow_aux h (E := fun z ↦ (1 - z) ^ m) (fun z _ ↦ by fun_prop) (by simp)
    (Eventually.of_forall fun z ↦ ?_) (by push_cast; rfl)
  rw [show deriv (fun z : ℂ ↦ (1 - z) ^ m) z = _ from
    ((hasDerivAt_one_sub z).pow m).deriv]
  rcases m with _ | m
  · simp
  · simp; ring

/-- A sequence with the ratio `(n + m) / (n + 1)` for a natural number `m`. -/
theorem hasSum_natPow_inv {c : ℕ → ℝ} {m : ℕ} (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n + m) * c n)
    {y : ℝ} (hy : |y| < 1) : HasSum (fun n ↦ c n * y ^ n) (c 0 * ((1 - y) ^ m)⁻¹) := by
  have := hasSum_rpow (β := -m) (by simpa using h) hy
  rwa [Real.rpow_neg (one_sub_pos hy).le, Real.rpow_natCast] at this

/-- A sequence with the ratio `(n + 1 / 2 + m) / (n + 1)` for a natural number `m`. -/
theorem hasSum_sqrt_inv {c : ℕ → ℝ} {m : ℕ}
    (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n + 1 / 2 + m) * c n) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n ↦ c n * y ^ n) (c 0 * (((1 - y) ^ m)⁻¹ * (√(1 - y))⁻¹)) := by
  have := hasSum_rpow (β := -m - 1 / 2) (fun n ↦ (h n).trans (by ring)) hy
  rwa [Real.rpow_sub (one_sub_pos hy), Real.rpow_neg (one_sub_pos hy).le, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv] at this

/-- A sequence with the ratio `(n - 1 / 2 - m) / (n + 1)` for a natural number `m`. -/
theorem hasSum_sqrt {c : ℕ → ℝ} {m : ℕ}
    (h : ∀ n : ℕ, (n + 1) * c (n + 1) = (n - 1 / 2 - m) * c n) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n ↦ c n * y ^ n) (c 0 * ((1 - y) ^ m * √(1 - y))) := by
  have := hasSum_rpow (β := m + 1 / 2) (fun n ↦ (h n).trans (by ring)) hy
  rwa [Real.rpow_add (one_sub_pos hy), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at this

/-- The logarithmic series, where the term for `n = 0` is `0`. -/
theorem hasSum_log {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ)⁻¹ * y ^ n) (-Real.log (1 - y)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [div_eq_inv_mul] using Real.hasSum_pow_div_log_of_abs_lt_one hy

/-- The generating function of `(∑ i, P i * c (n + j - i) + Q (n + j)) * r ^ n`. With `y = r * x` it
is `(P y * e + Q y) / y ^ j` for the generating function `e` of `c` at `y`. -/
theorem hasSum_combination {P Q : List ℝ} {c : ℕ → ℝ} {r x e : ℝ} {j : ℕ}
    (h : HasSum (fun n ↦ c n * (r * x) ^ n) e) (hy : r * x ≠ 0 ∨ j = 0)
    (low : ∀ l < j, convolve P c l + Q.getD l 0 = 0) :
    HasSum (fun n ↦ (convolve P c (n + j) + Q.getD (n + j) 0) * r ^ n * x ^ n)
      ((horner P (r * x) * e + horner Q (r * x)) / (r * x) ^ j) := by
  have key : HasSum (fun n ↦ (convolve P c n + Q.getD n 0) * (r * x) ^ n)
      (horner P (r * x) * e + horner Q (r * x)) := by
    simpa only [add_mul] using (hasSum_convolve P h).add (hasSum_getD Q (r * x))
  rcases hy with hy | rfl
  · simpa only [mul_pow, mul_assoc] using hasSum_div_pow hy key low fun n ↦ rfl
  · simpa only [mul_pow, mul_assoc, pow_zero, div_one, add_zero] using key

/-- One more index of a statement about the indices below `j`. -/
theorem forall_lt_succ {f : ℕ → ℝ} {j : ℕ} (h : ∀ l < j, f l = 0) (hj : f j = 0) :
    ∀ l < j + 1, f l = 0 := fun l hl ↦
  (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (h l) fun e ↦ e ▸ hj

/-- A statement about natural numbers from the first one and the others. -/
theorem forall_of_zero_of_succ {P : ℕ → Prop} (zero : P 0) (succ : ∀ n, P (n + 1)) (n : ℕ) : P n :=
  n.casesOn zero succ

/-! ## Solutions of `p f' = q f` -/

/-- The polynomial with the coefficients `l` has no value in `(-∞, 0]` at the complex numbers of
absolute value at most `ρ`. -/
def InSlitPlane (l : List ℝ) (ρ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ ρ → horner (l.map Complex.ofReal) z ∈ Complex.slitPlane

/-- A value in the slit plane is not zero. -/
theorem InSlitPlane.noZero {l : List ℝ} {ρ : ℝ} (h : InSlitPlane l ρ) : NoZero l ρ :=
  fun z hz ↦ Complex.slitPlane_ne_zero (h z hz)

/-- Two lists with the same polynomial. -/
theorem InSlitPlane.congr {l l' : List ℝ} {ρ : ℝ} (h : InSlitPlane l ρ)
    (same : ∀ y : ℝ, horner l y = horner l' y) : InSlitPlane l' ρ := fun z hz ↦ by
  have : polynomial l = polynomial l' := polynomial_ext fun y ↦ by
    rw [eval_polynomial, eval_polynomial, ← ofReal_horner, ← ofReal_horner, same]
  rw [← eval_polynomial, ← this, eval_polynomial]
  exact h z hz

/-- The value at the point `x` itself is positive. -/
theorem InSlitPlane.pos {l : List ℝ} {x : ℝ} (h : InSlitPlane l |x|) : 0 < horner l x := by
  have := h x (by simp)
  rwa [← ofReal_horner, Complex.ofReal_mem_slitPlane] at this

/-- The derivative of the polynomial with the coefficients `l` at `y`. -/
def slope {K : Type*} [CommSemiring K] : List K → K → K
  | [], _ => 0
  | _ :: cs, y => horner cs y + y * slope cs y

/-- `slope` is the value of the formal derivative. -/
theorem eval_derivative_polynomial (l : List ℝ) (z : ℂ) :
    (polynomial l).derivative.eval z = slope (l.map Complex.ofReal) z := by
  induction l with
  | nil => simp [polynomial, slope]
  | cons c cs ih => simp [polynomial, slope, ih, eval_polynomial]

/-- `slope` commutes with the inclusion of the real numbers. -/
theorem ofReal_slope (l : List ℝ) (y : ℝ) :
    ((slope l y : ℝ) : ℂ) = slope (l.map Complex.ofReal) (y : ℂ) := by
  induction l with
  | nil => simp [slope]
  | cons c cs ih => simp [slope, ih, ofReal_horner]

/-- There is a function `E` that is analytic for `|z| ≤ |x|`, with `m E' = n E` near `0`, where
`m 0 ≠ 0`, and with the values `E 0 = 1` and `E x = e`. -/
def Solves (n m : List ℝ) (e x : ℝ) : Prop :=
  ∃ E : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ |x| → AnalyticAt ℂ E z) ∧ E 0 = 1 ∧ E x = e ∧
    (polynomial m).eval 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), (polynomial m).eval z * deriv E z = (polynomial n).eval z * E z

namespace Solves
variable {n m n₁ m₁ n₂ m₂ l W D p q : List ℝ} {e e₁ e₂ x γ : ℝ}

/-- The product of two solutions. -/
theorem mul (h₁ : Solves n₁ m₁ e₁ x) (h₂ : Solves n₂ m₂ e₂ x)
    (hn : ∀ y : ℝ, horner n y = horner n₁ y * horner m₂ y + horner n₂ y * horner m₁ y)
    (hm : ∀ y : ℝ, horner m y = horner m₁ y * horner m₂ y) : Solves n m (e₁ * e₂) x := by
  obtain ⟨E, hE, E0, Ex, hm₁, ode₁⟩ := h₁
  obtain ⟨F, hF, F0, Fx, hm₂, ode₂⟩ := h₂
  have hn' : polynomial n = polynomial n₁ * polynomial m₂ + polynomial n₂ * polynomial m₁ :=
    polynomial_ext fun y ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_polynomial, ← ofReal_horner, hn]
      push_cast
      rfl
  refine ⟨fun z ↦ E z * F z, fun z hz ↦ (hE z hz).mul (hF z hz), by simp [E0, F0],
    by simp [Ex, Fx], ?_, ?_⟩
  · rw [polynomial_eq_mul hm, Polynomial.eval_mul]
    exact mul_ne_zero hm₁ hm₂
  · filter_upwards [ode₁, ode₂, (hE 0 (by simp)).eventually_analyticAt,
      (hF 0 (by simp)).eventually_analyticAt] with z o₁ o₂ a₁ a₂
    have hd : deriv (fun z ↦ E z * F z) z = deriv E z * F z + E z * deriv F z :=
      deriv_fun_mul a₁.differentiableAt a₂.differentiableAt
    rw [hd, hn', polynomial_eq_mul hm]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    linear_combination (polynomial m₂).eval z * F z * o₁ + (polynomial m₁).eval z * E z * o₂

/-- A real power of a polynomial with the constant coefficient `1`. -/
theorem rpow (h : InSlitPlane (1 :: l) |x|)
    (hn : ∀ y : ℝ, horner n y = γ * slope (1 :: l) y) :
    Solves n (1 :: l) (horner (1 :: l) x ^ γ) x := by
  have hn' : polynomial n = Polynomial.C (γ : ℂ) * (polynomial (1 :: l)).derivative :=
    polynomial_ext fun y ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_derivative_polynomial, eval_polynomial,
        ← ofReal_horner, ← ofReal_slope, hn]
      push_cast
      rfl
  have slit : ∀ z : ℂ, ‖z‖ ≤ |x| → (polynomial (1 :: l)).eval z ∈ Complex.slitPlane :=
    fun z hz ↦ eval_polynomial (1 :: l) z ▸ h z hz
  have h0 := slit 0 (by simp)
  refine ⟨fun z ↦ (polynomial (1 :: l)).eval z ^ (γ : ℂ), fun z hz ↦
    ((polynomial (1 :: l)).differentiable.analyticAt z).cpow analyticAt_const (slit z hz),
    by simp [polynomial], ?_, Complex.slitPlane_ne_zero h0, ?_⟩
  · beta_reduce
    rw [Complex.ofReal_cpow h.pos.le, eval_polynomial, ofReal_horner]
  · filter_upwards [(polynomial (1 :: l)).differentiable.continuous.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds h0)] with z hz
    have hne := Complex.slitPlane_ne_zero hz
    rw [(((polynomial (1 :: l)).hasDerivAt z).cpow_const hz).deriv, Complex.cpow_sub _ _ hne,
      Complex.cpow_one, hn', Polynomial.eval_mul, Polynomial.eval_C]
    field_simp

/-- A natural power of a polynomial with the constant coefficient `1`, without a condition on `x`.
-/
theorem pow (k : ℕ) (x : ℝ) (hn : ∀ y : ℝ, horner n y = k * slope (1 :: l) y) :
    Solves n (1 :: l) (horner (1 :: l) x ^ k) x := by
  have hn' : polynomial n = Polynomial.C (k : ℂ) * (polynomial (1 :: l)).derivative :=
    polynomial_ext fun y ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_derivative_polynomial, eval_polynomial,
        ← ofReal_horner, ← ofReal_slope, hn]
      push_cast
      rfl
  refine ⟨fun z ↦ (polynomial (1 :: l)).eval z ^ k, fun z _ ↦
    ((polynomial (1 :: l)).differentiable.analyticAt z).pow k, by simp [polynomial], ?_,
    by simp [polynomial], Eventually.of_forall fun z ↦ ?_⟩
  · beta_reduce
    rw [eval_polynomial, ← ofReal_horner]
    push_cast
    rfl
  · rw [(((polynomial (1 :: l)).hasDerivAt z).fun_pow k).deriv, hn', Polynomial.eval_mul,
      Polynomial.eval_C]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring

/-- The exponential function of a rational function `W / D` with `W 0 = 0`. -/
theorem exp (hD : NoZero D |x|) (hW : W.headD 0 = 0)
    (hn : ∀ y : ℝ, horner n y = slope W y * horner D y - horner W y * slope D y)
    (hm : ∀ y : ℝ, horner m y = horner D y * horner D y) :
    Solves n m (Real.exp (horner W x / horner D x)) x := by
  have hn' : polynomial n = (polynomial W).derivative * polynomial D -
      polynomial W * (polynomial D).derivative := polynomial_ext fun y ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_derivative_polynomial,
      eval_polynomial, ← ofReal_horner, ← ofReal_slope, hn]
    push_cast
    rfl
  have ne : ∀ z : ℂ, ‖z‖ ≤ |x| → (polynomial D).eval z ≠ 0 :=
    fun z hz ↦ eval_polynomial D z ▸ hD z hz
  have h0 := ne 0 (by simp)
  have hW0 : (polynomial W).eval 0 = 0 := by
    cases W <;> simp_all [polynomial]
  refine ⟨fun z ↦ Complex.exp ((polynomial W).eval z / (polynomial D).eval z), fun z hz ↦
    (((polynomial W).differentiable.analyticAt z).div ((polynomial D).differentiable.analyticAt z)
      (ne z hz)).cexp, by simp [hW0], ?_, ?_, ?_⟩
  · beta_reduce
    rw [eval_polynomial, eval_polynomial, ← ofReal_horner, ← ofReal_horner]
    push_cast
    rfl
  · rw [polynomial_eq_mul hm, Polynomial.eval_mul]
    exact mul_ne_zero h0 h0
  · filter_upwards [(polynomial D).differentiable.continuous.continuousAt.eventually_ne h0]
      with z hz
    have hd := ((((polynomial W).hasDerivAt z).fun_div ((polynomial D).hasDerivAt z) hz).cexp).deriv
    rw [hd, hn', polynomial_eq_mul hm]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub]
    field_simp

/-- The constant function `1`. -/
theorem one (x : ℝ) : Solves [] [1] 1 x :=
  ⟨fun _ ↦ 1, fun _ _ ↦ analyticAt_const, rfl, by simp, by simp [polynomial], by simp [polynomial]⟩

/-- The value in another form. -/
theorem value_eq (h : Solves n m e₁ x) (he : e₁ = e₂) : Solves n m e₂ x := he ▸ h

/-- When `a` satisfies the recurrence that `p f' = q f` gives for the coefficients, and
`q / p = n / m`, then `∑ a n * x ^ n = a 0 * e`. -/
theorem hasSum {a : ℕ → ℝ} (h : Solves n m e x) (hp : p.headD 0 ≠ 0)
    (same : ∀ y : ℝ, horner q y * horner m y = horner p y * horner n y)
    (rec : ∀ n, convolve p (fun n ↦ (n + 1) * a (n + 1)) n = convolve q a n) :
    HasSum (fun n ↦ a n * x ^ n) (a 0 * e) := by
  obtain ⟨E, hE, E0, Ex, hm, ode⟩ := h
  have same' : polynomial q * polynomial m = polynomial p * polynomial n :=
    polynomial_ext fun y ↦ by
      simp only [Polynomial.eval_mul, eval_polynomial, ← ofReal_horner]
      exact_mod_cast same y
  refine hasSum_of_differentialEquation (p := p) (q := q) (g := []) (f := fun z ↦ a 0 * E z)
    (fun z hz ↦ analyticAt_const.mul (hE z hz)) ?_ hp (fun n ↦ by simp [rec]) (by simp [E0])
    (by simp [Ex])
  filter_upwards [ode, (hE 0 (by simp)).eventually_analyticAt,
    (polynomial m).differentiable.continuous.continuousAt.eventually_ne hm] with z hz ha hne
  rw [deriv_const_mul _ ha.differentiableAt]
  have key := congrArg (Polynomial.eval z) same'
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at key
  simp only [← eval_polynomial]
  refine mul_left_cancel₀ hne ?_
  simp only [polynomial, Polynomial.eval_zero, add_zero]
  linear_combination (polynomial p).eval z * a 0 * hz - a 0 * E z * key

end Solves

/-- The reciprocal of a natural power as a real power. -/
theorem rpow_neg_natCast {b : ℝ} (hb : 0 < b) (k : ℕ) : b ^ (-(k : ℝ)) = (b ^ k)⁻¹ := by
  rw [Real.rpow_neg hb.le, Real.rpow_natCast]

/-- A half-integral real power. -/
theorem rpow_natCast_add_half {b : ℝ} (hb : 0 < b) (k : ℕ) : b ^ (k + 1 / 2 : ℝ) = b ^ k * √b := by
  rw [Real.rpow_add hb, Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- A negative half-integral real power. -/
theorem rpow_neg_natCast_add_half {b : ℝ} (hb : 0 < b) (k : ℕ) :
    b ^ (-(k + 1 / 2) : ℝ) = (b ^ k * √b)⁻¹ := by
  rw [Real.rpow_neg hb.le, rpow_natCast_add_half hb]

/-! ## Polynomials without zeros in a disc -/

/-- Under Schur's two conditions the values of `1 - b * z + c * z ^ 2` with `‖z‖ ≤ ρ` are not in
`(-∞, 0]`. In particular the polynomial has no zero in this disc. -/
theorem quadratic_mem_slitPlane {b c : ℝ} {ρ : ℝ} {z : ℂ} (h1 : |c| * ρ ^ 2 < 1)
    (h2 : |b| * ρ < 1 + c * ρ ^ 2) (hz : ‖z‖ ≤ ρ) :
    1 - b * z + c * z ^ 2 ∈ Complex.slitPlane := by
  by_contra hs
  obtain ⟨u, v⟩ := z
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  obtain ⟨hre, him⟩ := hs
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hz
  have huv : u ^ 2 + v ^ 2 ≤ ρ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← sq, ← sq] at this
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.mul_im, add_zero, zero_sub] at hre him
  have hc : |c| * (u ^ 2 + v ^ 2) < 1 := (mul_le_mul_of_nonneg_left huv (abs_nonneg c)).trans_lt h1
  have him' : v * (2 * c * u - b) = 0 := by linear_combination him
  rcases mul_eq_zero.mp him' with rfl | hb
  · have hu : |u| ≤ ρ := abs_le_of_sq_le_sq (by simpa using huv) hρ
    have e1 : b * u ≤ |b| * |u| := by rw [← abs_mul]; exact le_abs_self _
    have hu0 := abs_nonneg u
    have e2 : c * (ρ * |u|) < 1 := by
      calc c * (ρ * |u|) ≤ |c| * (ρ * |u|) := by gcongr; exact le_abs_self c
        _ ≤ |c| * (ρ * ρ) := by gcongr
        _ < 1 := by nlinarith
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    rcases hu0.eq_or_lt with h0 | h0
    · have : u = 0 := abs_eq_zero.mp h0.symm
      subst this; norm_num at hre
    · have : |b| * ρ * |u| < (1 + c * ρ ^ 2) * |u| := by gcongr
      have hp : 0 < ρ := h0.trans_le hu
      have e3 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr e2.le)
      have e4 : ρ * (1 - b * u + c * (u * u - 0 * 0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hρ hre
      have e5 := mul_le_mul_of_nonneg_left e1 hρ
      have e6 : c * ρ * |u| ^ 2 = c * ρ * u ^ 2 := by rw [hu2]
      nlinarith
  · have : c * (u ^ 2 + v ^ 2) ≤ |c| * (u ^ 2 + v ^ 2) := by gcongr; exact le_abs_self c
    have e : c * (u ^ 2 + v ^ 2) = 1 - (1 - b * u + c * (u * u - v * v)) := by
      linear_combination u * hb
    linarith

/-- A polynomial with the constant coefficient `1` has no value in `(-∞, 0]` on a disc on which its
other terms have the sum of absolute values below `1`. The converse holds on the discs about `0`
when no other coefficient is positive. -/
theorem inSlitPlane_of_sum_lt {l : List ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ρ * horner (l.map fun c ↦ |c|) ρ < 1) : InSlitPlane (1 :: l) ρ := by
  have bound : ∀ (l : List ℝ) (z : ℂ), ‖z‖ ≤ ρ →
      ‖horner (l.map Complex.ofReal) z‖ ≤ horner (l.map fun c ↦ |c|) ρ := by
    intro l z hz
    induction l with
    | nil => simp [horner]
    | cons c cs ih =>
      simp only [List.map, horner]
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_mul]
      exact mul_le_mul hz ih (norm_nonneg _) hρ
  intro z hz
  have h1 : ‖z * horner (l.map Complex.ofReal) z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul hz (bound l z hz) (norm_nonneg _) hρ).trans_lt h
  simpa [horner] using Complex.mem_slitPlane_of_norm_lt_one h1

/-- `1 - r * z` has no value in `(-∞, 0]` for `|z| ≤ |x|` when `|r * x| < 1`. -/
theorem inSlitPlane_linear {r x : ℝ} (h : |r * x| < 1) : InSlitPlane [1, -r] |x| := by
  refine inSlitPlane_of_sum_lt (abs_nonneg x) ?_
  rw [abs_mul] at h
  simpa [horner, mul_comm] using h

/-- Schur's conditions for `1 - b * z + c * z ^ 2`. -/
theorem inSlitPlane_quadratic {b c x : ℝ} (h1 : |c| * x ^ 2 < 1) (h2 : |b| * |x| < 1 + c * x ^ 2) :
    InSlitPlane [1, -b, c] |x| := by
  intro z hz
  have := quadratic_mem_slitPlane (by rwa [sq_abs]) (by rwa [sq_abs]) hz
  convert this using 1
  simp [horner]
  ring

/-- The polynomial `1 - 2 r c z + r ^ 2 z ^ 2` for the sequences `r ^ n * cos (n * t)`, with
`c = cos t`. -/
theorem inSlitPlane_cos {r c x : ℝ} (hc : |c| ≤ 1) (h : |r * x| < 1) :
    InSlitPlane [1, -(2 * r * c), r ^ 2] |x| := by
  have h0 := abs_nonneg (r * x)
  have hs : r ^ 2 * x ^ 2 = |r * x| ^ 2 := by rw [sq_abs]; ring
  refine inSlitPlane_quadratic ?_ ?_
  · rw [abs_of_nonneg (sq_nonneg r), hs]
    exact pow_lt_one₀ h0 h two_ne_zero
  · have : |2 * r * c| * |x| = 2 * |r * x| * |c| := by simp only [abs_mul, abs_two]; ring
    rw [hs, this]
    nlinarith [mul_le_mul_of_nonneg_left hc h0]

/-- The polynomial `1 - 2 r c z + r ^ 2 z ^ 2` for the sequences `r ^ n * cosh (n * t)`, with
`c = cosh t`. -/
theorem inSlitPlane_cosh {r t c x : ℝ} (hc : Real.cosh t = c) (h : Real.exp |t| * |r * x| < 1) :
    InSlitPlane [1, -(2 * r * c), r ^ 2] |x| := by
  have h0 := abs_nonneg (r * x)
  have hs : r ^ 2 * x ^ 2 = |r * x| ^ 2 := by rw [sq_abs]; ring
  have he : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have hinv : Real.exp |t| * Real.exp (-|t|) = 1 := by rw [← Real.exp_add]; simp
  have h1 : |r * x| < 1 := (le_mul_of_one_le_left h0 he).trans_lt h
  have h2 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hc' : 2 * c = Real.exp |t| + Real.exp (-|t|) := by
    rw [← hc, ← Real.cosh_abs, Real.cosh_eq]; ring
  have hpos : 0 < c := hc ▸ Real.cosh_pos t
  refine inSlitPlane_quadratic ?_ ?_
  · rw [abs_of_nonneg (sq_nonneg r), hs]
    exact pow_lt_one₀ h0 h1 two_ne_zero
  · have : |2 * r * c| * |x| = 2 * c * |r * x| := by
      simp only [abs_mul, abs_two, abs_of_pos hpos]; ring
    rw [hs, this, hc']
    have h3 : Real.exp (-|t|) * |r * x| < 1 :=
      (mul_le_of_le_one_left h0 h2).trans_lt h1
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h3)]

/-! ## Recurrent sequences -/

section Rules
variable {L : ℕ → ℝ} {t c : ℝ} (h : ∀ n, L (n + 1) = L n + t)
include h

/-- The recurrence of `exp (n * t + s)`. -/
theorem exp_rule (hc : Real.exp t = c) (n : ℕ) :
    Real.exp (L (n + 1)) = c * Real.exp (L n) := by
  rw [h, Real.exp_add, hc, mul_comm]

/-- The recurrence of `cos (n * t + s)`. -/
theorem cos_rule (hc : Real.cos t = c) (n : ℕ) :
    Real.cos (L (n + 2)) = -1 * Real.cos (L n) + 2 * c * Real.cos (L (n + 1)) := by
  have : L n = L (n + 1) - t := by rw [h]; ring
  rw [h (n + 1), this, Real.cos_add, Real.cos_sub, hc]; ring

/-- The recurrence of `sin (n * t + s)`. -/
theorem sin_rule (hc : Real.cos t = c) (n : ℕ) :
    Real.sin (L (n + 2)) = -1 * Real.sin (L n) + 2 * c * Real.sin (L (n + 1)) := by
  have : L n = L (n + 1) - t := by rw [h]; ring
  rw [h (n + 1), this, Real.sin_add, Real.sin_sub, hc]; ring

/-- The recurrence of `cosh (n * t + s)`. -/
theorem cosh_rule (hc : Real.cosh t = c) (n : ℕ) :
    Real.cosh (L (n + 2)) = -1 * Real.cosh (L n) + 2 * c * Real.cosh (L (n + 1)) := by
  have : L n = L (n + 1) - t := by rw [h]; ring
  rw [h (n + 1), this, Real.cosh_add, Real.cosh_sub, hc]; ring

/-- The recurrence of `sinh (n * t + s)`. -/
theorem sinh_rule (hc : Real.cosh t = c) (n : ℕ) :
    Real.sinh (L (n + 2)) = -1 * Real.sinh (L n) + 2 * c * Real.sinh (L (n + 1)) := by
  have : L n = L (n + 1) - t := by rw [h]; ring
  rw [h (n + 1), this, Real.sinh_add, Real.sinh_sub, hc]; ring

end Rules

/-- Cassini's identity `F (a + 1) ^ 2 - F (a + 1) F a - F a ^ 2 = (-1) ^ a`. -/
theorem fib_cassini (a : ℕ) :
    (Nat.fib (a + 1) : ℝ) ^ 2 - Nat.fib (a + 1) * Nat.fib a - Nat.fib a ^ 2 = (-1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + 1 = a + 2 from rfl, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

/-- The recurrence of the Fibonacci numbers along an arithmetic progression. -/
theorem fib_rule {K : ℕ → ℕ} {a : ℕ} {c₀ c₁ : ℝ} (h : ∀ n, K (n + 1) = K n + (a + 1))
    (h0 : (-1) ^ a = c₀) (h1 : (2 * Nat.fib a + Nat.fib (a + 1) : ℝ) = c₁) (n : ℕ) :
    (Nat.fib (K (n + 2)) : ℝ) = c₀ * Nat.fib (K n) + c₁ * Nat.fib (K (n + 1)) := by
  have e1 : K (n + 1) = K n + a + 1 := h n
  have e2 : K (n + 2) = K n + a + (a + 1) + 1 := by rw [h (n + 1), h n]; ring
  have f1 := Nat.fib_add (K n) a
  have f2 := Nat.fib_add (K n) (a + 1)
  have f3 := Nat.fib_add (K n + a) (a + 1)
  rw [show K n + (a + 1) + 1 = K n + a + 1 + 1 from rfl, show a + 1 + 1 = a + 2 from rfl,
    Nat.fib_add_two, Nat.fib_add_two (n := a)] at f2
  rw [show a + 1 + 1 = a + 2 from rfl, Nat.fib_add_two] at f3
  have hc := fib_cassini a
  rw [e1, e2, ← h0, ← h1, ← hc, f3]
  have g1 := congrArg (Nat.cast (R := ℝ)) f1
  have g2 := congrArg (Nat.cast (R := ℝ)) f2
  push_cast at g1 g2 ⊢
  have g5 : (Nat.fib (K n + a) : ℝ) = Nat.fib (K n) * Nat.fib (a + 1) +
      Nat.fib (K n + 1) * (Nat.fib a + Nat.fib (a + 1)) -
      (Nat.fib (K n) * Nat.fib a + Nat.fib (K n + 1) * Nat.fib (a + 1)) := by
    linear_combination g2 - g1
  rw [g1, g5]
  ring

end CAS.GeneratingFunction

end
