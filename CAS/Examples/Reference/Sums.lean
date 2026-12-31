/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Sums, products and recurrences

The compiled examples of the docstrings of the Sums family: finite sums in closed form or by value,
series and their digits, generating functions, finite products, and linear recurrences. Each section
pins the report lines that a docstring shows, and most prove its theorem and check the axioms of
that proof.
-/

@[expose] public section

namespace CAS.Examples.Reference.Sums

set_option linter.hashCommand false

/-! ## sum -/

/--
Output (closed form): n*(n + 1)*(2*n + 1)/6
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 n] (k^2)

/--
Output (closed form (Gosper)): n/(n + 1)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 n] (1 / (k * (k + 1)))

/-- Output (closed form): choose(2*n, n) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k ^ 2)

/--
Output (closed form): (x^(n + 1) - 1)/(x - 1)
Conditions: x ≠ 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (x ^ k)

/--
Output (sum of the series (ζ value)): pi^2/6
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 ∞] (1/k^2)

/-- For every natural `n`, the sum of `k ^ 2` for `k` from `1` to `n` is
`n * (n + 1) * (2 * n + 1) / 6`. -/
theorem sum_squares :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  cas

/-- The sum of the squares of a row of Pascal's triangle. -/
theorem sum_choose_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 = (2 * n).choose n := by
  cas

/--
info: 'CAS.Examples.Reference.Sums.sum_squares' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_squares

/--
sum: Gosper's algorithm finds no closed form in hypergeometric terms for this summand
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 n] (1 / k)

/--
Output (exact value): 7381/2520
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 10] (1 / k)

/--
sum: the summand is not a sum of terms c k ^ j r ^ k with rational c and r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 n] (sin k)

/-! ## nsum -/

/--
Output (first 10 significant digits, truncated): 1.202056903

-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/k^3)

/-- Output (exact sum of the series): 1/2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/(4*k^2-1))

/-- The series `∑ 1 / k ^ 3` converges, and its sum has the digits `1.202056903`. -/
theorem nsum_zeta_three :
    (Summable fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 3) ∧
      1202056903 / 10 ^ 9 ≤ ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 3 ∧
        ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 3 < 1202056904 / 10 ^ 9 := by
  cas

/--
info: 'CAS.Examples.Reference.Sums.nsum_zeta_three' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nsum_zeta_three

/-- nsum: the terms have the size of k^(-1) for large k, so that the series diverges -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [nsum k 1 ∞] (1/k)

/-! ## generatingFunction -/

/--
Output (generating function): r*x*(1 + r*x)/(1 - r*x)^3
Conditions: |r*x| < 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [generatingFunction x n] (n^2 * r^n)

/--
Output (generating function): x/(1 - x - x^2)
Conditions: |x| + x^2 < 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 0, a 1 = 1] (a (n + 2) = a (n + 1) + a n)

/-- Where it converges, the power series of the squares times `r ^ n` is a rational function. -/
theorem generatingFunction_squares (r x : ℝ) (h : |r * x| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n * x ^ n)
      (r * x * (1 + r * x) / (1 - r * x) ^ 3) := by
  cas

/--
info: 'CAS.Examples.Reference.Sums.generatingFunction_squares' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generatingFunction_squares

/--
generatingFunction: the sequence contains x, the variable of the generating function
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (x^n)

/-! ## seriesCoefficient -/

/--
Output (coefficient): 3*3^n - 2*2^n
Conditions: |x| < 1/3
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/((1-2*x)*(1-3*x)))

/-! ## zTransform -/

/--
Output (Z-transform): z*r/(z - r)^2
Conditions: |r| < |z|
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [zTransform n z] (n * r^n)

/-! ## inverseZTransform -/

/--
Output (sequence): 2 - 2/2^n
Conditions: 1 < |z|
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z/((z-1)*(z-1/2)))

/-! ## product -/

/--
Output (closed form): (n + 1)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [product k 1 n] ((k + 1) / k)

/--
Output (closed form): 2^n*n!
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [product k 1 n] (2*k)

/-- For every natural `n`, the product of `(k + 1) / k` for `k` from `1` to `n` is `n + 1`. -/
theorem product_telescoping : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / k = n + 1 := by
  cas

/--
info: 'CAS.Examples.Reference.Sums.product_telescoping' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms product_telescoping

/--
product: the upper bound must be a variable
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [product k 1 5] (k)

/--
product: write the factor as a constant times powers of linear factors k + s with integer s
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [product k 2 n] (1 - 1 / k ^ 2)

/--
product: the expression is not a rational function: it has a function other than the field
operations and natural powers
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [product k 1 n] (sin k)

/-! ## rsolve -/

/--
Output (the sequence with these initial values): a n = -1 + 2*2^n
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [rsolve a n, a 0 = 1] (a (n + 1) = 2 * a n + 1)

/--
Output (general solution): a n = c₁*2^n + c₂*3^n
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [rsolve a n] (a (n + 2) = 5 * a (n + 1) - 6 * a n)

/-- A real sequence with `a (n + 1) = 2 * a n + 1` for every `n` and `a 0 = 1` has
`a n = -1 + 2 * 2 ^ n` for every `n`. -/
theorem rsolve_closed_form (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 2 * a n + 1) (h₀ : a 0 = 1) :
    ∀ n, a n = -1 + 2 * 2 ^ n := by
  cas

/--
info: 'CAS.Examples.Reference.Sums.rsolve_closed_form' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rsolve_closed_form

/--
rsolve: the terms in n must be sums of c n^j r^n
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [rsolve a n] (a (n + 1) = a n + sin n)

/--
rsolve: the equation is about the sequence b, but the mode names a; write #cas [rsolve b n]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [rsolve a n] (b (n + 1) = 2 * b n)

/--
rsolve: give the 2 initial values a k, …, a (k + 1) at consecutive indices
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [rsolve a n, a 0 = 1] (a (n + 2) = 5 * a (n + 1) - 6 * a n)

end CAS.Examples.Reference.Sums
