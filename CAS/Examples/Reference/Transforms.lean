/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Integral transforms

The compiled examples of the docstrings of the Transforms family: Laplace transforms and their
inverses, Fourier series and their coefficients, sine and cosine series on `[0, L]`, and Fourier
transforms of Gaussians. Each section pins the report lines that a docstring shows and proves its
theorem, and checks the axioms of that proof.
-/

@[expose] public section

namespace CAS.Examples.Reference.Transforms

set_option linter.hashCommand false

/-! ## laplace -/

/--
Output (Laplace transform): 1/(s + 1)^2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [laplace t s] (t * exp (-t))

/--
Output (Laplace transform): 4*s/(s^2 + 4)^2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [laplace t s] (t * sin (2 * t))

/--
Output (Laplace transform): 6/(s - 2)^3 + s/(s^2 + 25)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [laplace t s] (3 * t ^ 2 * exp (2 * t) + cos (5 * t))

/-- For real `s > 0`, the integral of `exp (-(s * t)) * 1` over `t > 0`, the Laplace transform of
the constant `1`, is `1 / s`. -/
theorem laplace_one (s : ℝ) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * 1 = 1 / s := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.laplace_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laplace_one

/--
laplace: expected a sum of terms c tⁿ e ^ (a t) g (b t) with g one of cos, sin, cosh, sinh, or
c tⁿ e ^ (a t), with rational a, b, c and b ≠ 0 (parameters are not supported)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [laplace t s] (cosh t * cos t)

/--
laplace accepts powers t ^ n with n ≤ 8
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [laplace t s] (t ^ 9)

/-! ## inverseLaplace -/

/--
Output (an inverse Laplace transform (its transform is F for s > σ; uniqueness is not claimed)):
1/2*sin(2*t)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] (1 / (s ^ 2 + 4))

/--
Output (an inverse Laplace transform (its transform is F for s > σ; uniqueness is not claimed)):
1/3*exp(t) - 1/3*exp(-2*t)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] (1 / ((s - 1) * (s + 2)))

/--
Output (an inverse Laplace transform (its transform is F for s > σ; uniqueness is not claimed)):
1/4*exp(-t) - 1/4*exp(-t)*cos(2*t) + exp(-t)*sin(2*t)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] ((2 * s + 3) / ((s + 1) * (s ^ 2 + 2 * s + 5)))

/--
Domain: s > √(1/2)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] (1 / (s ^ 2 - 1/2))

/-- If the integral of `exp (-(s * t)) * (1 / 2 * sin (2 * t))` over `t > 0` is `1 / (s ^ 2 + 4)`
for every real `s > 0`, then at `s = 1` it is `1 / 5`. -/
theorem inverseLaplace_at_one
    (h : ∀ s : ℝ, 0 < s → ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(s * t)) * (1 / 2 * Real.sin (2 * t)) = 1 / (s ^ 2 + 4)) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 * t)) * (1 / 2 * Real.sin (2 * t)) = 1 / 5 := by
  rw [h 1 one_pos]
  norm_num

/--
info: 'CAS.Examples.Reference.Transforms.inverseLaplace_at_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inverseLaplace_at_one

/--
inverseLaplace: F is not proper; its polynomial part (Dirac deltas and their derivatives) is not
supported
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] (s ^ 2 / (s + 1))

/--
inverseLaplace: expected a proper rational function of s with rational coefficients (parameters
are not supported)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseLaplace s t] (exp (-s) / s)

/-! ## fourier -/

/--
Output (Fourier coefficients): a₀ = 0, aₙ = 0, bₙ = 2*(-1)^(n + 1)/n
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourier x n] (x)

/--
Output (Fourier coefficients): a₀ = 2/3*pi^2, aₙ = 4*(-1)^n/n^2, bₙ = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourier x n] (x^2)

/--
Output (Fourier coefficients): a₀ = 2, aₙ = if n = 1 then -(1/2) else
2*(-1)^(n + 1)/((n + 1)*(n - 1)), bₙ = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourier x n] (x * sin x)

/-- `1 / π` times the integral of `x * sin x` over `[-π, π]` is `2`, the value at `n = 1` of the
`bₙ` of the first example. -/
theorem fourier_b_one : 1 / Real.pi * ∫ x in -Real.pi..Real.pi, x * Real.sin x = 2 := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.fourier_b_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_b_one

/--
fourier: the function must be a sum of products of polynomials, exponentials, sines and cosines
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourier x n] (exp (x ^ 2))

/--
fourier: trigonometric frequencies must be integers on [-π, π]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourier x n] (sin (x / 2))

/-! ## fourierSin -/

/--
Output (sine series coefficients): bₙ = 4*(1 - (-1)^n)/(n^3*pi)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSin x n pi] (x * (pi - x))

/--
Output (sine series coefficients): bₙ = 2*(-1)^(n + 1)/(n*pi)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSin x n 1] (x)

/-- The integral of `x * (π - x) * sin x` over `[0, π]` is `4`. -/
theorem fourierSin_b_one : ∫ x in (0 : ℝ)..Real.pi, x * (Real.pi - x) * Real.sin x = 4 := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.fourierSin_b_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierSin_b_one

/--
fourierSin: L must be positive
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSin x n 0] (x)

/--
fourierSin: on [0, L] the function must be a sum of terms c x ^ j e ^ (a x)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSin x n pi] (exp (x ^ 2))

/-! ## fourierCos -/

/--
Output (cosine series coefficients): a₀ = 1, aₙ = -(2*(1 - (-1)^n)/(n^2*pi^2))
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCos x n 1] (x)

/--
Output (cosine series coefficients): a₀ = 8/3, aₙ = 16*(-1)^n/(n^2*pi^2)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCos x n 2] (x ^ 2)

/-- The integral of `x * cos (π * x)` over `[0, 1]` is `-(2 / π ^ 2)`. -/
theorem fourierCos_a_one :
    ∫ x in (0 : ℝ)..1, x * Real.cos (Real.pi * x) = -(2 / Real.pi ^ 2) := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.fourierCos_a_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierCos_a_one

/--
fourierCos: on [0, L] the function must be a sum of terms c x ^ j e ^ (a x)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCos x n pi] (sin x)

/--
fourierCos: L must be a positive rational number or a rational multiple of π
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCos x n (sqrt 2)] (x)

/-! ## fourierTransform -/

/--
Output (Fourier transform 𝓕 f ξ = ∫ e ^ (-2 π i x ξ) f x dx (Mathlib)):
sqrt(pi)*exp(-(pi^2*ξ^2))
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierTransform x ξ] (exp (-x ^ 2))

/--
Output (Fourier transform 𝓕 f ξ = ∫ e ^ (-2 π i x ξ) f x dx (Mathlib)):
3*sqrt(pi)*exp(1 - pi^2*ξ^2)*exp(-(2*pi*ξ)*i)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierTransform x ξ] (3 * exp (-(x ^ 2) + 2 * x))

/-- If the Fourier transform of `exp (-x ^ 2)` at every real `ξ` is
`√π * exp (-(π ^ 2 * ξ ^ 2))`, then at `0` it is `√π`. -/
theorem fourierTransform_at_zero
    (h : ∀ ξ : ℝ, FourierTransform.fourier (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) ξ =
      ((√Real.pi * Real.exp (-(Real.pi ^ 2 * ξ ^ 2)) : ℝ) : ℂ)) :
    FourierTransform.fourier (fun x : ℝ ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)) 0 = (√Real.pi : ℂ) := by
  rw [h 0]
  simp

/--
info: 'CAS.Examples.Reference.Transforms.fourierTransform_at_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierTransform_at_zero

/--
fourierTransform: expected c * exp (-α x ^ 2 + β x + γ) with rational c, α, β, γ and α > 0
(parameters are not supported)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierTransform x ξ] (exp (-pi * x ^ 2))

/--
fourierTransform: expected c * exp (-α x ^ 2 + β x + γ) with rational c, α, β, γ and α > 0
(parameters are not supported)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierTransform x ξ] (exp (x ^ 2))

/-! ## fourierSeries -/

/--
Output (Fourier series): pi^2/3 + ∑ (n ≥ 1) 4*(-1)^n/n^2*cos(n*x)
Equal to f: -pi ≤ x ≤ pi
Sum of squares: ∑ (n ≥ 1) 16/n^4 = 8*pi^4/45
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] x^2

/--
Output (Fourier series): ∑ (n ≥ 1) 2*(1 - (-1)^n)/(n*pi)*sin(n*x)
Equal to f: -pi < x < pi, x ≠ 0
Value at x = -pi, 0, pi: 0
Sum of squares: ∑ (n ≥ 1) 8*(1 - (-1)^n)/(n^2*pi^2) = 2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (if x < 0 then -1 else 1)

/--
Output (Fourier series): A*d/T + ∑ (k ≥ 1) 2*A*sin(k*pi*d/T)/(k*pi)*cos(2*k*pi*t/T)
Equal to f: -(T/2) ≤ t ≤ T/2, t ≠ -(d/2), t ≠ d/2
Value at t = -(d/2), d/2: A/2
Sum of squares: ∑ (k ≥ 1) 4*A^2*sin(k*pi*d/T)^2/(k^2*pi^2) = 2*(T - d)*A^2*d/T^2
Conditions: 0 < d, d < T
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries t k in [-T/2, T/2], 0 < d, d < T] (if |t| < d/2 then A else 0)

/-- The series of `x` on `[-π, π]`. -/
theorem fourierSeries_id (x : ℝ) (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 2 * (-1 : ℝ) ^ (n + 1) / n * Real.sin (n * x))
      Filter.atTop (nhds x) := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.fourierSeries_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierSeries_id

/--
fourierSeries: no antiderivative of
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [0, 1]] (1/x)

/--
fourierSeries: the interval needs 1 < 0: the formula needs 1 < 0, which is false here
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSeries x n in [1, 0]] x

/-! ## fourierCosSeries -/

/--
Output (cosine series): L/2 + ∑ (n ≥ 1) 2*L*((-1)^n - 1)/(n^2*pi^2)*cos(n*pi*x/L)
Equal to f: 0 ≤ x ≤ L
Sum of squares: ∑ (n ≥ 1) 8*L^2*(1 - (-1)^n)/(n^4*pi^4) = L^2/6
Conditions: 0 < L
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCosSeries x n in [0, L]] x

/--
Output (cosine series): 2/pi + ∑ (n ≥ 2) 2*((-1)^n + 1)/((1 - n)*(n + 1)*pi)*cos(n*x)
Equal to f: 0 ≤ x ≤ pi
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCosSeries x n in [0, pi]] sin x

/-- The cosine series of `x` on `[0, π]`. -/
theorem fourierCosSeries_id (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ Real.pi / 2 + ∑ n ∈ Finset.Icc 1 N,
      2 * ((-1 : ℝ) ^ n - 1) / (n ^ 2 * Real.pi) * Real.cos (n * x)) Filter.atTop (nhds x) := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.fourierCosSeries_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierCosSeries_id

/--
fourierCosSeries: the interval starts at 0, as in [0, L]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierCosSeries x n in [1, 2]] x

/-! ## fourierSinSeries -/

/--
Output (sine series): ∑ (n ≥ 1) 4*L^2*(1 - (-1)^n)/(n^3*pi^3)*sin(n*pi*x/L)
Equal to f: 0 ≤ x ≤ L
Sum of squares: ∑ (n ≥ 1) 32*L^4*(1 - (-1)^n)/(n^6*pi^6) = L^4/15
Conditions: 0 < L
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, L]] (x*(L - x))

/--
Output (sine series): ∑ (n ≥ 2) 2*n*((-1)^n + 1)/((n - 1)*(n + 1)*pi)*sin(n*x)
Equal to f: 0 < x < pi
Value at x = 0, pi: 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, pi]] cos x

/-- The coefficients of the sine series of `1`. -/
theorem halfSinCoeff_one (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    CAS.Fourier.halfSinCoeff (fun _ ↦ 1) L n = 2 * (1 - (-1) ^ n) / (n * Real.pi) := by
  cas

/--
info: 'CAS.Examples.Reference.Transforms.halfSinCoeff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms halfSinCoeff_one

/--
fourierSinSeries: the interval starts at 0, as in [0, L]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [1, 2]] x

end CAS.Examples.Reference.Transforms
