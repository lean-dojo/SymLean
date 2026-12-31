/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Fourier series

`#cas [fourierSeries x n in [a, b]]`, `#cas [fourierSinSeries x n in [0, L]]` and
`#cas [fourierCosSeries x n in [0, L]]`: functions with jumps and corners, coefficients with
exceptional indices, parameters, and the refusals. The theorems in a proof, and the integrals of
functions with several formulas, are at the end.
-/

@[expose] public section

namespace CAS.Examples.FourierSeries

open Real Filter Topology

set_option linter.hashCommand false

/-! ## Jumps and corners -/

/-! The ends of the interval are a jump of the periodic function. -/

/--
Output (Fourier series): -∑ (n ≥ 1) 2*(-1)^n/n*sin(n*x)
Equal to f: -pi < x < pi
Value at x = -pi, pi: 0
Sum of squares: ∑ (n ≥ 1) 4/n^2 = 2*pi^2/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] x

/--
Output (Fourier series): 1/4 + ∑ (n ≥ 1) 4*(1 - cos(n*pi/2))/(n^2*pi^2)*cos(n*pi*x/2)
Equal to f: -2 ≤ x ≤ 2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-2, 2]] (max (1 - |x|) 0)

/-! A rectified sine. -/

/--
Output (Fourier series): 1/pi + sin(x)/2 + ∑ (n ≥ 2) ((-1)^n + 1)/((1 - n)*(n + 1)*pi)*cos(n*x)
Equal to f: -pi ≤ x ≤ pi
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (max (sin x) 0)

/-! Three pieces, and a value at the jump that is not the one of the function. -/

/--
Equal to f: 0 ≤ x ≤ 2, x ≠ 3/2
Value at x = 3/2: 1/2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [0, 2]] (if x < 1 then x else if x < 3/2 then 1 else 0)

/-! ## Indices with values of their own -/

/--
Output (Fourier series): 1 - cos(x)/2 + ∑ (n ≥ 2) 2*(-1)^n/((1 - n)*(n + 1))*cos(n*x)
Equal to f: -pi ≤ x ≤ pi
Sum of squares: 1/4 + ∑ (n ≥ 2) 4/((n - 1)^2*(n + 1)^2) = (2*pi^2 - 15)/6
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (x*sin x)

/--
Output (Fourier series): 1/3 + cos(x)/4 - cos(3*x)/6 +
  ∑ (n ≥ 2, n ≠ 3) 6*(-1)^n/((3 - n)*(n + 3))*cos(n*x)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (x*sin (3*x) + cos x)

/-! A finite series. -/

/--
Output (Fourier series): 3*sin(x)/4 - sin(3*x)/4
Equal to f: -pi ≤ x ≤ pi
Sum of squares: 9/16 + 1/16 = 5/8
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (sin x ^ 3)

/-! ## Parameters -/

/--
Output (Fourier series): sin(a*pi)/(pi*a) +
  ∑ (n ≥ 1) 2*(-1)^n*sin(a*pi)*a/((a - n)*(n + a)*pi)*cos(n*x)
Equal to f: -pi ≤ x ≤ pi
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (cos (a*x))

/--
Conditions: a ≠ n (n ≥ 1), a + n ≠ 0 (n ≥ 1), a ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (cos (a*x))

/-! Any interval. The coefficients depend on the phase at the left end. -/

/--
Output (Fourier series): (T + 2*a)/2 + ∑ (n ≥ 1) (T*sin(2*n*pi*a/T)/(n*pi)*cos(2*n*pi*x/T)
  - T*cos(2*n*pi*a/T)/(n*pi)*sin(2*n*pi*x/T))
Equal to f: a < x < a + T
Value at x = a, a + T: (2*a + T)/2
Sum of squares: ∑ (n ≥ 1) T^2/(n^2*pi^2) = T^2/6
Conditions: 0 < T
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [a, a + T]] x

/-! A plucked string: the corner is anywhere on it. -/

/--
Output (sine series): ∑ (n ≥ 1) 2*sin(n*pi*c)/(n^2*pi^2)*sin(n*pi*x)
Equal to f: 0 ≤ x ≤ 1
Sum of squares: ∑ (n ≥ 1) 4*sin(n*pi*c)^2/(n^4*pi^4) = 2*c^2*(c - 1)^2/3
Conditions: 0 < c, c < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, 1]] (if x ≤ c then x*(1 - c) else c*(1 - x))

/-! The report names the theorems for the sine series. -/

/--
Validation: proof term checked by the kernel against this proposition
Theorem: Fourier.tendsto_halfSum
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, 1]] x

/--
Validation: proof term checked by the kernel against this proposition
Theorem: Fourier.hasSum_sq_halfSinCoeff
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fourierSinSeries x n in [0, 1]] x

/-! ## Refusals -/

/--
fourierSeries: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fourierSeries e n in [0, 1]] e

/--
fourierSeries: it was not decided whether
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (cos (sqrt 4 * x))

/--
fourierSeries: no antiderivative of
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x n in [-pi, pi]] (exp (x^2))

/--
fourierSeries: the index n cannot occur in the input
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x n in [0, 1]] (n*x)

/--
fourierSeries: x is named twice
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x x in [0, 1]] x

/--
fourierSeries: x cannot occur in the interval or in an assumption
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x n in [0, x]] x

/--
fourierSeries: a condition is built from comparisons, such as x < 0 or |x| ≤ 1, with ∧, ∨ and ¬
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x n in [0, 1]] (if x then 1 else 2)

/--
the zeros of sin(x) are only known when its argument is a rational multiple of π at the ends
-/
#guard_msgs (error, substring := true) in
#cas [fourierSeries x n in [0, 1]] |sin x|

/-! ## In a proof -/

/-! Leibniz's series for `x / 2`, over `Finset.range`. -/

theorem leibniz (x : ℝ) (hx : x ∈ Set.Ioo (-π) π) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1) * sin ((n + 1) * x)) atTop
      (𝓝 (x / 2)) := by
  cas

/-! A square wave with its value at the jump. -/

example :
    (∀ x ∈ Set.Ioo (-π) π, x ≠ 0 → Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      2 * (1 - (-1 : ℝ) ^ n) / (n * π) * sin (n * x)) atTop (𝓝 (if x < 0 then (-1 : ℝ) else 1))) ∧
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      2 * (1 - (-1 : ℝ) ^ n) / (n * π) * sin (n * 0)) atTop (𝓝 0) := by
  cas

example (L : ℝ) (hL : 0 < L) : ∀ x ∈ Set.Icc 0 L, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
    4 * L ^ 2 * (1 - (-1 : ℝ) ^ n) / (n ^ 3 * π ^ 3) * sin (n * π * x / L)) atTop
      (𝓝 (x * (L - x))) := by
  cas

example : ∀ n : ℕ, 0 < n → Fourier.cosCoeff (fun x ↦ x * sin x) (-π) π n =
    if n = 1 then (-1 / 2 : ℝ) else 2 * (-1) ^ (n + 1) / ((n - 1) * (n + 1)) := by
  cas

example : Fourier.cosCoeff (fun x ↦ |x|) (-π) π 0 = π ∧
    Fourier.cosCoeff (fun x ↦ |x|) (-π) π 3 = -4 / (9 * π) := by
  cas

/-! At the ends of `[-π, π]` the series of `x` is `0`, so the theorem fails on the closed
interval. -/

/--
cas Fourier series route: the series is known to converge to the function when
-/
#guard_msgs (error, substring := true) in
example : ∀ x ∈ Set.Icc (-π) π, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
    2 * (-1 : ℝ) ^ (n + 1) / n * sin (n * x)) atTop (𝓝 x) := by
  cas

/-! ## Integrals with several formulas or a natural number -/

example : ∫ x in (0 : ℝ)..(2 * π), |sin x| = 4 := by cas

example (c : ℝ) (h : 0 < c) (h' : c < 1) :
    ∫ x in (0 : ℝ)..1, |x - c| = (c ^ 2 + (1 - c) ^ 2) / 2 := by
  cas

example : ∫ x in (0 : ℝ)..2, (if x < 1 then x else exp x) < 6 := by cas

example (n : ℕ) (hn : 0 < n) : ∫ x in (0 : ℝ)..π, x * sin (n * x) = -π * (-1) ^ n / n := by cas

/-! The sines are orthogonal. -/

theorem orthogonal (m n : ℕ) (h : m ≠ n) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..π, sin (m * x) * sin (n * x) = 0 := by
  cas

/--
cas integral route: the hypotheses do not give n ≠ 0
-/
#guard_msgs (error, substring := true) in
example (n : ℕ) : ∫ x in (0 : ℝ)..π, x * sin (n * x) = -π * (-1) ^ n / n := by cas

/--
cas integral route: the difference of
-/
#guard_msgs (error, substring := true) in
example : ∫ x in (-1 : ℝ)..1, |x| = 2 := by cas

/--
info: 'CAS.Examples.FourierSeries.leibniz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leibniz

/--
info: 'CAS.Examples.FourierSeries.orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms orthogonal

end CAS.Examples.FourierSeries
