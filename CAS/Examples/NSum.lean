/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Digits of series: `#cas [nsum k a ∞]`

The command with its refusals, and the route `series` of `cas`. Each command runs in the build
inside `#guard_msgs`.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CAS.Examples.NSum

/-! ## Digits -/

/--
Output (first 5 significant digits, truncated): 1.2020

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 5) [nsum k 1 ∞] (1/k^3)

/--
Output (first 50 significant digits, truncated): 1.2020569031595942853997381615114499907649862923404

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 50) [nsum k 1 ∞] (1/k^3)

/-! Irrational zeros of the denominator, a sum of several terms, and nested quotients. -/

/--
Output (first 10 significant digits, truncated): 2.076674047

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (1/(k^2+1))

/--
Output (first 10 significant digits, truncated): 3.449649631

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] ((k^2+k+1)/(k^6+k+1) + 1/2^k/(k^2+1))

/--
Output (first 10 significant digits, truncated): 0.7698370720

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(k+1/k)^2)

/-! Factorials, binomial coefficients and powers. The last two series converge slowly: their terms
have the sizes `k ^ (-3 / 2)` and `(99 / 100) ^ k`. -/

/--
Output (first 30 significant digits, truncated): 2.71828182845904523536028747135

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 30) [nsum k 0 ∞] (1/factorial k)

/--
Output (first 10 significant digits, truncated): 1.736399858

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (factorial k^2/factorial (2*k))

/--
Output (first 10 significant digits, truncated): 1.402182105

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (binomial (2*k) k/4^k/(3*k+1))

/--
Output (first 10 significant digits, truncated): 4.605170185

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] ((99/100)^k/k)

/-! A small sum has all its digits. -/

/--
Output (first 10 significant digits, truncated): 1.082224330 × 10^-158

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 100 ∞] (1/factorial k)

/-! ## Alternating series

Catalan's constant is an absolutely convergent series. The series of `-log 2` is not, and the
theorem is about the limit of its partial sums. -/

/--
Output (first 20 significant digits, truncated): 0.91596559417721901505

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 20) [nsum k 0 ∞] ((-1)^k/(2*k+1)^2)

/--
Output (first 10 significant digits, truncated): -0.6931471805

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] ((-1)^k/k)

/-! ## Rational sums

The denominators may have zeros that differ by integers, also at fractions. -/

/--
Output (exact sum of the series): 1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(k*(k+1)))

/--
Output (exact sum of the series): 1/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(4*k^2-1))

/--
Output (exact sum of the series): 1/4

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 3 ∞] (1/(k*(k-1)*(k-2)))

/--
Output (exact sum of the series): 2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (binomial (2*k) k/(4^k*(k+1)))

/--
Output (exact sum of the series): 1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (k/factorial (k+1))

/--
Output (exact sum of the series): -1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] ((-1)^k*(2*k+1)/(k*(k+1)))

/--
Output (sum of the series): 697/597

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [sum k 0 ∞] ((-1)^k*(99/100)^k/3 + 1/((k+1)*(k+2)))

/-! ## Refusals -/

/--
nsum: the terms have the size of k^(-1) for large k, so that the series diverges
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/k)

/--
nsum: the terms have the size of k^(-1) for large k, so that the series diverges
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(k+1/k))

/--
nsum: the terms do not tend to 0, so that the series diverges
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] ((-1)^k)

/--
nsum: the ratio of consecutive terms has a limit of absolute value above 1, so that the series
diverges
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (factorial k/10^k)

/--
nsum: the summand is not defined at 0, where a denominator is 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 0 ∞] (1/k^2)

/--
nsum: the summand contains the variable x, and only k is allowed
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (x/k^2)

/--
nsum: the summand contains pi, which is not a rational number
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (pi/k^2)

/--
nsum: the divisor 2^k + 1 is a sum with a factorial, a binomial coefficient or a power in it, and
the search does not take such terms
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(2^k+1))

/--
nsum: the lower bound is a numeral
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k n ∞] (1/k^2)

/--
nsum: at most 500 digits
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas (digits := 501) [nsum k 1 ∞] (1/k^2)

/--
sum: unsupported formula for the odd exponent 3 (ζ(3)); `#cas [nsum k 1 ∞]` computes its digits
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [sum k 1 ∞] (1/k^3)

/-! ## Goals

The tactic `cas` proves statements about these series: that they converge, inequalities with as many
digits as the goal needs, and equations when the sum is rational. -/

example : Summable fun k : ℕ ↦ (1 : ℝ) / (k + 1) ^ 3 := by cas

example : |∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 3 - 1.2020569| < 1e-7 := by cas

/-! In Lean `1 / 0 = 0`, so the first term here is `0`. -/

example : 1.644934 < ∑' n : ℕ, 1 / (n : ℝ) ^ 2 ∧ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 < 2 := by cas

example : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (k + 2).factorial = 1 := by cas

example : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 / 3 ^ k) (3 / 2) := by cas

/-! Other constants, functions of the series, and two series in one goal. -/

example : ∑' k : ℕ, (1 : ℝ) / k.factorial < Real.exp 1 + 1 / 1000 := by cas

example : (∑' k : ℕ, (1 : ℝ) / k.factorial) ^ 2 < 7.39 := by cas

example : ∑' k : ℕ, ((2 * k).choose k : ℝ) / 8 ^ k < √2 + 1 / 10 ^ 30 := by cas

example : ∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 3 ≠ ∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 4 := by cas

/-! The limit of the partial sums of a series that does not converge absolutely. -/

example : |∑'[SummationFilter.conditional ℕ] k : ℕ, (-1 : ℝ) ^ k / (k + 1) - Real.log 2| <
    1 / 10 ^ 8 := by cas

/-! False goals are refuted. An equation with an irrational value is not proved by digits. -/

/--
this goal is false: cas proved
  2718281828459 / 1000000000000 ≤ ∑' (k : ℕ), 1 / ↑k.factorial ∧
    ∑' (k : ℕ), 1 / ↑k.factorial ≤ 2718281828460 / 1000000000000
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∑' k : ℕ, (1 : ℝ) / k.factorial < 2.7 := by cas

/--
this goal is false: cas proved
  ∑' (b : ℕ), (1 / 2) ^ b = 2
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 3 := by cas

/--
cas series route: the sides of
    ∑' (n : ℕ), 1 / ↑n ^ 2 = Real.pi ^ 2 / 6
  agree up to the computed digits, and the route proves equations with series only for rational
  values
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by cas

/--
cas series route: the partial sums converge, but there is no certificate for absolute convergence.
Without it Summable is false and ∑' is 0 by definition; the limit of the partial sums is written
∑'[SummationFilter.conditional ℕ]
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∑' k : ℕ, (-1 : ℝ) ^ k / (k + 1) < 0.7 := by cas

end CAS.Examples.NSum
