/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Generating functions and the Z-transform

`#cas [generatingFunction x n]`, `#cas [zTransform n z]`, `#cas [seriesCoefficient x n]`,
`#cas [inverseZTransform z n]` and the route of `cas` on power series, with their refusals. Each
command runs in the build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.GeneratingFunction

set_option linter.hashCommand false

/-! ## Polynomials, powers, factorials and binomial coefficients -/

/--
info: #cas [generatingFunction x n]
Domain: n ∈ ℕ, x ∈ ℝ
Input (sequence): (n^2 * r^n)
Output (generating function): r*x*(1 + r*x)/(1 - r*x)^3
Conditions: |r*x| < 1

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Sum of the power series
        Proposition: ∀ (r x : ℝ),
          |r * x| < 1 → HasSum (fun n ↦ ↑n ^ 2 * r ^ n * x ^ n) (r * x * (1 + r * x) / (1 - r * x)
            ^ 3)
        Validation: proof term checked by the kernel against this proposition
        Theorem: GeneratingFunction.hasSum_combination
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (whitespace := lax) in
#cas [generatingFunction x n] (n^2 * r^n)

/--
Output (generating function): exp(x)

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1/factorial n)

/--
Output (generating function): (2 + x - (2 - x)*exp(x))/x^2
Conditions: x ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (n / factorial (n + 2))

-- The central binomial coefficients and the Catalan numbers.
/--
Output (generating function): 1/sqrt(1 - 4*x)
Conditions: |x| < 1/4
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (binomial (2*n) n)

/--
Output (generating function): (1 - sqrt(1 - 4*x))/(2*x)
Conditions: |x| < 1/4, x ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (binomial (2*n) n / (n + 1))

-- The binomial series. The names in binomial coefficients are natural numbers.
/--
Output (generating function): 1/(1 - x)^(m + 1)
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (binomial (n + m) m)

/--
Output (generating function): (1 + x)^m

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (binomial m n)

-- A logarithm needs the case `x = 0`. In Lean `1 / 0 = 0` is the first term of the second series.
/--
Output (generating function): -(log(1 - x)/x)
Conditions: |x| < 1, x ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1/(n + 1))

/--
Output (generating function): -log(1 - x)
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1/n)

/--
Output (generating function): (2 - 5*x)/((1 - 2*x)*(1 - 3*x))
Conditions: |x| < 1/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (2^n + 3^n)

/--
Output (generating function): 1/(1 - x/t)
Conditions: |x/t| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1/t^n)

/--
Output (generating function): 1/(1 - x/(a*b)) + 1/(1 - c*x)
Conditions: |x/(a*b)| < 1, |c*x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1/(a^n*b^n) + c^n)

/--
Output (generating function): -(a*log(1 - a*x/b))
Conditions: |a*x/b| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (a^(n+1)/(b^n*n))

/-! ## Trigonometric and hyperbolic functions, Fibonacci numbers -/

/--
Output (generating function): x/(1 - x - x^2)
Conditions: |x| + x^2 < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (fibonacci n)

/--
Output (generating function): (1 - x)/(1 - 3*x + x^2)
Conditions: x^2 < 1, 3*|x| < 1 + x^2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (fibonacci (2*n + 1))

/--
Output (generating function): r*sin(t)*x/(1 - 2*r*cos(t)*x + r^2*x^2)
Conditions: |r*x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (r^n * sin (n*t))

/--
Output (generating function): x*(cos(t + s) - 2*cos(s)*x + 2*cos(t)*cos(s)*x^2 - cos(t + s)*x^2)/(1
- 2*cos(t)*x + x^2)^2
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (n * cos (n*t + s))

/--
Output (generating function): (1 - cosh(t)*x)/(1 - 2*cosh(t)*x + x^2)
Conditions: exp(|t|)*|x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (cosh (n*t))

/--
Output (generating function): 1/(1 - exp(-t)*x)
Conditions: |exp(-t)*x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (exp (-(n*t)))

-- Common factors of the numerator and the denominator cancel, here `1 + x` from `cos (n π)`.
/--
Output (generating function): 2/((1 - x)*(1 + x))
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (1 + cos (n*pi))

/--
Output (generating function): (2 - x)/(2*(1 - x + x^2))
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (cos (n*pi/3))

/-! ## Sequences given by a recurrence -/

/--
info: #cas [generatingFunction x n, a 0 = 0, a 1 = 1]
Domain: n ∈ ℕ, x ∈ ℝ
Input (recurrence): (a (n+2) = a (n+1) + 2 * a n), a(0) = 0, a(1) = 1
Output (generating function): x/((1 + x)*(1 - 2*x))
Conditions: |x| < 1/2

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Sum of the power series
        Proposition: ∀ (a : ℕ → ℝ),
          (∀ (n : ℕ), a (n + 2) = a (n + 1) + 2 * a n) →
            a 0 = 0 → a 1 = 1 → ∀ (x : ℝ), |x| < 1 / 2 → HasSum (fun n ↦ a n * x ^ n) (x / ((1 + x)
              * (1 - 2 * x)))
        Validation: proof term checked by the kernel against this proposition
        Theorem: GeneratingFunction.hasSum_rational_of_mul
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (whitespace := lax) in
#cas [generatingFunction x n, a 0 = 0, a 1 = 1] (a (n+2) = a (n+1) + 2 * a n)

/--
Output (generating function): (a(0) - a(0)*x + a(1)*x)/(1 - x - x^2)
Conditions: |x| + x^2 < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (a (n+2) = a (n+1) + a n)

/--
Output (generating function): (2*c - 6*c*x + x)/((2 - x)*(1 - 3*x))
Conditions: |x| < 1/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = c] (2 * a (n+1) = a n + 3^n)

/--
Output (generating function): x^2/(1 - x - x^2 - x^3)
Conditions: |x| + x^2 + |x|^3 < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 0, a 1 = 0, a 2 = 1] (a (n+3) = a (n+2) + a (n+1) + a n)

-- A factor of the denominator without real zeros, whose condition follows from the other one.
/--
Output (generating function): (1 + x + x^2)/((1 + x)*(1 + x^2))
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1, a 1 = 0, a 2 = 0] (a (n+3) = - a (n+2) - a (n+1) - a n)

-- The Chebyshev polynomials of the first kind. The disc is the largest one.
/--
Output (generating function): (1 - t*x)/(1 - 2*t*x + x^2)
Conditions: x^2 < 1, 2*|t|*|x| < 1 + x^2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1, a 1 = t] (a (n+2) = 2 * t * a (n+1) - a n)

/-! ## Recurrences with coefficients that depend on the index -/

-- The Legendre polynomials.
/--
Output (generating function): 1/sqrt(1 - 2*t*x + x^2)
Conditions: x^2 < 1, 2*|t|*|x| < 1 + x^2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, P 0 = 1, P 1 = t]
  ((n+2) * P (n+2) = (2*n+3) * t * P (n+1) - (n+1) * P n)

-- The Laguerre polynomials.
/--
Output (generating function): exp(-(t*x/(1 - x)))/(1 - x)
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, L 0 = 1, L 1 = 1 - t]
  ((n+2) * L (n+2) = (2*n+3-t) * L (n+1) - (n+1) * L n)

-- The Hermite polynomials, divided by `n!`.
/--
Output (generating function): exp(2*t*x - x^2)

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, h 0 = 1, h 1 = 2*t] ((n+2) * h (n+2) = 2*t*h (n+1) - 2*h n)

-- The derangement numbers, divided by `n!`.
/--
Output (generating function): exp(-x)/(1 - x)
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n, d 0 = 1, d 1 = 0] ((n+2) * d (n+2) = (n+1) * d (n+1) + d n)

/-! ## The Z-transform -/

/--
info: #cas [zTransform n z]
Domain: n ∈ ℕ, z ∈ ℝ
Input (sequence): (n * r^n)
Output (Z-transform): z*r/(z - r)^2
Conditions: |r| < |z|

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Sum of the series in the powers of 1/z
        Proposition: ∀ (r z : ℝ), |r| < |z| → HasSum (fun n ↦ ↑n * r ^ n / z ^ n) (z * r / (z - r)
          ^ 2)
        Validation: proof term checked by the kernel against this proposition
        Theorem: GeneratingFunction.hasSum_combination
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (whitespace := lax) in
#cas [zTransform n z] (n * r^n)

/--
Output (Z-transform): z/(z - 1)
Conditions: 1 < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] 1

/--
Output (Z-transform): exp(1/z)
Conditions: z ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] (1/factorial n)

/--
Output (Z-transform): 1/sqrt((z - 4)/z)
Conditions: 4 < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] (binomial (2*n) n)

/--
Output (Z-transform): z*(z - r*cos(t))/(z^2 + r^2 - 2*r*cos(t)*z)
Conditions: |r| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] (r^n * cos (n*t))

/--
Output (Z-transform): 2*z/(2*z - 1)
Conditions: 1/2 < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z, a 0 = 1] (a (n+1) = a n / 2)

/--
Output (Z-transform): 1/sqrt((z^2 + 1 - 2*t*z)/z^2)
Conditions: 1 < z^2, 2*|t|*|z| < z^2 + 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z, P 0 = 1, P 1 = t]
  ((n+2) * P (n+2) = (2*n+3) * t * P (n+1) - (n+1) * P n)

-- A quotient of parameters stays a quotient, since `b = 0` is allowed.
/--
Output (Z-transform): z/(z - a/b)
Conditions: |a/b| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] ((a/b)^n)

/--
Output (Z-transform): z/(z + b - a)
Conditions: |a - b| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] ((a-b)^n)

/--
Output (Z-transform): z*(a*cosh(t) + z)/(2*a*cosh(t)*z + z^2 + a^2)
Conditions: exp(|t|)*|a| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [zTransform n z] ((-a)^n * cosh (n*t))

/-! ## Coefficients of rational functions -/

/--
info: #cas [seriesCoefficient x n]
Domain: n ∈ ℕ, x ∈ ℝ
Input (function): (1/((1-2*x)*(1-3*x)))
Output (coefficient): 3*3^n - 2*2^n
Conditions: |x| < 1/3

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Sum of the power series
        Proposition: ∀ (x : ℝ),
          |x| < 1 / 3 → HasSum (fun n ↦ (3 * 3 ^ n - 2 * 2 ^ n) * x ^ n) (1 / ((1 - 2 * x) * (1 - 3
            * x)))
        Validation: proof term checked by the kernel against this proposition
        Theorem: GeneratingFunction.hasSum_rational_of_mul
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (whitespace := lax) in
#cas [seriesCoefficient x n] (1/((1-2*x)*(1-3*x)))

/--
Output (coefficient): (n + 1)^2
Conditions: |x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] ((1+x)/(1-x)^3)

/--
Output (coefficient): 0 for n = 1, 2^n/16 - (-2)^n/16 otherwise
Conditions: |x| < 1/2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (x^3/(1-4*x^2))

/--
Output (coefficient): -(1/(a*(a - b)*a^n)) + 1/((a - b)*b*b^n)
Conditions: a ≠ 0, b ≠ 0, a ≠ b, |x/a| < 1, |x/b| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/((a-x)*(b-x)))

/--
Output (coefficient): 1/(1 - a - b) + (a + b)*(a + b)^n/(a + b - 1)
Conditions: a + b ≠ 1, |x| < 1, |a*x + b*x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/((1-(a+b)*x)*(1-x)))

/--
Output (coefficient): a*(a*n + a - b*n - 2*b)*a^n/(a - b)^2 + b^2*b^n/(b - a)^2
Conditions: a ≠ b, |a*x| < 1, |b*x| < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/((1-a*x)^2*(1-b*x)))

-- A polynomial part changes the first coefficients.
/--
Output (coefficient): 1 for n = 0, 5 for n = 1, 16 for n = 2, 44 for n = 3, 7*(7*n + 4)*2^n/32
otherwise
Conditions: |x| < 1/2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] ((1+x+x^5)/(1-2*x)^2)

/--
Output (coefficient): 1 for n = 0, 1 for n = 2, 0 otherwise

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1+x^2)

/--
Output (sequence): 2 - 2/2^n
Conditions: 1 < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z/((z-1)*(z-1/2)))

/--
Output (sequence): 0 for n = 0, 2^n/2 otherwise
Conditions: 2 < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (1/(z-2))

/--
Output (sequence): n*r^n/r
Conditions: r ≠ 0, |r| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z/(z-r)^2)

/--
Output (sequence): 0 for n = 0, (n - 1)*(n - 2)*a^n/(2*a^3) otherwise
Conditions: a ≠ 0, |a| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (1/(z-a)^3)

-- The impulse response of a moving average with exponential weights.
/--
Output (sequence): a*(1 - a)^n
Conditions: |a - 1| < |z|
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (a*z/(z-(1-a)))

/-! The report names the theorem that the proof uses, here the one for finitely many terms. -/

/--
        Theorem: GeneratingFunction.hasSum_getD
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (0*n)

/-! ## Refusals -/

/--
generatingFunction: x is named twice
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x x] (2^x)

/--
generatingFunction: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, e 0 = 1] (e (n + 1) = 2 * e n)

/--
generatingFunction: the conditions contradict each other: 0 < r, r < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, r > 0, r < 0] (n^2 * r^n)

/--
zTransform: the conditions contradict each other: 0 < r, r < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [zTransform n z, r > 0, r < 0] (r^n)

/--
seriesCoefficient: the conditions contradict each other: 0 < r, r < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n, r > 0, r < 0] (1/(1 - r*x))

/--
generatingFunction: the difference (n - 1 : ℕ) may be negative, and Lean takes 0 for it then
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (2^(n - 1))

/--
zTransform: the difference (n - 1 : ℕ) may be negative, and Lean takes 0 for it then
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [zTransform n z] (2^(n - 1))

/--
generatingFunction: the sequence contains x, the variable of the generating function
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (x^n)

/--
generatingFunction: the base of the power n^n depends on the summation variable or on the upper
bound, so that the terms are not hypergeometric
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (n^n)

/--
generatingFunction: the argument ↑n ^ 2 is not a linear form in the index
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (sin (n^2))

/--
generatingFunction: a product of two sequences that are given by recurrences is not read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (cos n ^ 2)

/--
generatingFunction: the term (↑n.factorial)⁻¹ is not read next to a sequence with a linear
recurrence, only polynomials in the index and powers r ^ n are
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (cos n / factorial n)

/--
generatingFunction: an assumption is about the parameters of the input, and s is not one of them
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, s > 0] (r^n)

/--
generatingFunction: two initial values with the index 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1, a 0 = 2] (a (n+1) = a n)

/--
generatingFunction: the recurrence has the order 1, so an initial value has an index below 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 3 = 1] (a (n+1) = a n)

/--
generatingFunction: a product of two sequences that are given by recurrences is not read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1] (a (n+1) = a n ^ 2)

/--
generatingFunction: the leading coefficient of the recurrence, r, is not a number
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1] (r * a (n+1) = a n)

-- The series of `n!` converges only at `0`.
/--
generatingFunction: the leading coefficient of the recurrence does not contain the index and another
one does, so the power series may converge only at 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n] (a (n+1) = (n+1) * a n)

/--
generatingFunction: the coefficients of the recurrence depend on the index, and then every term must
contain the sequence
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [generatingFunction x n, a 0 = 1] ((n+1) * a (n+1) = a n + r^n)

/--
zTransform: the sequence contains z, the variable of the Z-transform
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [zTransform n z] (z^n)

/--
seriesCoefficient: the factor x^2 + x - 1 of the denominator has no rational roots. The coefficients
satisfy a linear recurrence, see generatingFunction
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/(1-x-x^2))

/--
seriesCoefficient: the function has a pole at 0, so it has no power series there
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (1/x)

/--
seriesCoefficient: the function √(1 - x) is not a rational function of x, since it contains √(1 - x)
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [seriesCoefficient x n] (sqrt (1-x))

/--
inverseZTransform: the function is not bounded at infinity, so it is not a Z-transform
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z)

-- The two sides differ at `z = r`.
/--
inverseZTransform: the function is different from its reduced form where a common factor of the
numerator and the denominator is zero, so cancel this factor first
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [inverseZTransform z n] (z*(z-r)/((z-r)*(z-s)))

/-! ## Power series in proofs -/

open scoped Nat

example (x : ℝ) (h : |x| < 1 / 2) : HasSum (fun n : ℕ ↦ 2 ^ n * x ^ n) (1 / (1 - 2 * x)) := by
  cas

example (x : ℝ) : ∑' n : ℕ, x ^ n / (n ! : ℝ) = Real.exp x := by
  cas

example (r : ℝ) (h₀ : 0 ≤ r) (h : r < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = r * (1 + r) / (1 - r) ^ 3 := by
  cas

example (r : ℝ) (h : |r| < 1) : Summable fun n : ℕ ↦ (n : ℝ) ^ 3 * r ^ n := by
  cas

example : ∑' n : ℕ, (Nat.fib n : ℝ) / 10 ^ n = 10 / 89 := by
  cas

example (t : ℝ) : ∑' n : ℕ, Real.cos (n * t) / 2 ^ n =
    (4 - 2 * Real.cos t) / (5 - 4 * Real.cos t) := by
  cas

/-- The generating function of the Legendre polynomials from their recurrence. -/
theorem legendre (x t : ℝ) (P : ℕ → ℝ)
    (h : ∀ n, (n + 2) * P (n + 2) = (2 * n + 3) * t * P (n + 1) - (n + 1) * P n)
    (h₀ : P 0 = 1) (h₁ : P 1 = t) (hx : x ^ 2 < 1) (hx' : 2 * |t| * |x| < 1 + x ^ 2) :
    ∑' n, P n * x ^ n = 1 / √(1 - 2 * t * x + x ^ 2) := by
  cas

-- The theorem that `inverseZTransform` prints.
example (z : ℝ) (h : 2 < |z|) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else (2 : ℝ) ^ n / 2) / z ^ n) (1 / (z - 2)) := by
  cas

-- The convergence needs a hypothesis.
/-- cas generatingFunction route: the hypotheses do not give |r| < 1 -/
#guard_msgs (error, whitespace := lax, substring := true) in
example (r : ℝ) : ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  cas

-- A wrong sum. The message has the right one.
/--
cas generatingFunction route: the sum of the series is r/(1 - r)^2, and the equation
r / (1 - r) ^ 2 = r / (1 - r) ^ 3 is not proved
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (r : ℝ) (h : |r| < 1) : ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 3 := by
  cas

end CAS.Examples.GeneratingFunction
