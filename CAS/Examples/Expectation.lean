/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Expectations: `#cas [expectation X ~ law]`, `variance` and `covariance`

The commands on every law, with their refusals, and the route of `cas` on expectations, variances,
covariances, moments and generating functions. Each command runs in the build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.Expectation

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

set_option linter.hashCommand false

/-! ## Moments of the laws -/

/--
Output (expectation): m^4 + 6*v*m^2 + 3*v^2
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] X^4

/--
Output (expectation): 15
Conditions: 0 < s
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m (s^2), s > 0] ((X - m)/s)^6

/--
Output (expectation): 120/r^5
Conditions: 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential r] X^5

/--
Output (expectation): a*(a + 1)*(a + 2)/r^3
Conditions: 0 < a, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Gamma a r, a > 0] X^3

/--
Output (variance): 2*k
Conditions: 0 < k
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ ChiSquared k] X

/--
Output (variance): a*b/((a + b)^2*(a + b + 1))
Conditions: 0 < a, 0 < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Beta a b] X

/--
Output (variance): (a - b)^2/12
Conditions: a < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Uniform a b] X

/--
Output (variance): r*b^2/((r - 1)^2*(r - 2))
Conditions: 0 < b, 2 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Pareto b r] X

/--
Output (expectation): r*(r^2 + 3*r + 1)
Conditions: 0 ≤ r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Poisson r] N^3

/--
Output (variance): n*p*(1 - p)
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance N ~ Binomial n p] N

/--
Output (expectation): p
Conditions: 0 ≤ p, p ≤ 1, n ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Binomial n p] (N/n)

/--
Output (variance): p*(1 - p)
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Bernoulli p] X

/--
Output (variance): (1 - p)/p^2
Conditions: p ≤ 1, 0 < p
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance N ~ Geometric p] N

/--
Output (variance): 35/12

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance N ~ DiscreteUniform 1 6] N

/--
Output (variance): (a - b)*(a - b - 2)/12
Conditions: a ≤ b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance N ~ DiscreteUniform a b] N

/--
Output (expectation): p*(1 - p)/n
Conditions: 0 < n, 0 < p, p < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Binomial n p, n > 0, p > 0, p < 1] (N/n - p)^2

/-! ## Powers with real exponents, and roots -/

/--
Output (expectation): r/(a - 1)
Conditions: 0 < r, 1 < a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Gamma a r] 1/X

/--
Output (expectation): Gamma(s + 1)/r^s
Conditions: 0 < r, -1 < s
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential r] X^s

/--
Output (expectation): Gamma(k/2 + 1/2)*sqrt(2)/Gamma(k/2)
Conditions: 0 < k
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ ChiSquared k] sqrt X

/--
Output (expectation): a/(b - 1)
Conditions: 0 < a, 1 < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Beta a b] X/(1 - X)

/--
Output (expectation): 2/pi

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Beta (1/2) (1/2)] sqrt X

/--
Output (variance): (4 - pi)/(4*r)
Conditions: 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Exponential r] sqrt X

/--
Output (expectation): r/(b^2*(r + 2))
Conditions: 0 < b, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Pareto b r] 1/X^2

-- `X^2 / X` is `X` almost everywhere, so there is no condition for `1/X`.
/--
Output (expectation): 1/r
Conditions: 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential r] X^2/X

/--
Output (expectation): 2*p
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Bernoulli p] 1/X + sqrt X

/--
Output (expectation): m*(15*m^2 + 45*v + 8)/15
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v, Y ~ Beta 1 2] X^3 + X * sqrt Y

/-! ## Exponentials -/

/--
Output (expectation): exp(t^2*v/2 + t*m)
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] exp (t*X)

/--
Output (expectation): (t^2*v^2 + 2*t*m*v + m^2 + v)*exp(v*t^2/2 + t*m)
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] X^2 * exp (t*X)

/--
Output (variance): exp(2*m + 2*v) - exp(2*m + v)
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Normal m v] exp X

/--
Output (expectation): 2*r/(r - t)^3
Conditions: 0 < r, t < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential r] X^2 * exp (t*X)

/--
Output (expectation): (exp(t*b) - exp(t*a))/(t*(b - a))
Conditions: a < b, t ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Uniform a b] exp (t*X)

/--
Output (variance): 2*e - exp(2)/2 - 3/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X ~ Uniform 0 1] exp X

/--
Output (expectation): exp(r*exp(t) - r)
Conditions: 0 ≤ r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Poisson r] exp (t*N)

/--
Output (expectation): (1 - p + p*exp(t))^n
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Binomial n p] exp (t*N)

/--
Output (expectation): p/(exp(t)*p + 1 - exp(t))
Conditions: p ≤ 1, 0 < p, exp(t) < exp(t)*p + 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ Geometric p] exp (t*N)

/--
Output (expectation): 205/72

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential 3, Y ~ Exponential 3] X*exp (X + Y) + exp Y + X^2

/-! ## Several variables -/

/--
Output (expectation): (m^2 + v)/r
Conditions: 0 ≤ v, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v, Y ~ Exponential r] X^2*Y

/--
Output (variance): v/3
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [variance X₁ X₂ X₃ ~ Normal m v] ((X₁ + X₂ + X₃)/3)

-- The sample variance of two observations is an unbiased estimator of the variance.
/--
Output (expectation): v
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X Y ~ Normal m v] ((X - (X + Y)/2)^2 + (Y - (X + Y)/2)^2)

/--
Output (covariance): 1 - a

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [covariance X Y ~ Normal 0 1] (X + a*Y, X - Y)

/--
Output (covariance): 1/12

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [covariance X ~ Uniform 0 1] (X, X^2)

/--
Output (expectation): exp(a^2/2 + r*exp(b) - r)
Conditions: 0 ≤ r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1, N ~ Poisson r] exp (a*X + b*N)

/-! ## Measures of Mathlib, and constants -/

/--
Output (expectation): 1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ gaussianReal 0 1] X^2

/--
Output (expectation): 6

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation N ~ poissonMeasure 2] N^2

/--
Output (expectation): 9

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Measure.dirac 3] X^2

/--
Output (expectation): c
Conditions: 0 ≤ v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] c

/-! ## Refusals -/

/--
variance: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [variance X ~ Normal m v, e ~ Normal 0 s] X + e

/--
expectation: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation e ~ Normal 0 1] e^2

-- The second moment is infinite.
/--
expectation: the formula needs 2 < 2, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Pareto 1 2] X^2

/--
expectation: the formula needs 1 < 1, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Exponential 1] exp X

/--
expectation: the formula needs 2 < 1, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Uniform 2 1] X

/--
expectation: the formula needs 0 ≤ -1, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 (-1)] X

/--
expectation: the formula needs 2 ≤ 1, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation N ~ Binomial n 2] N

/--
expectation: no formula is known for the expectation of x^(-1) times powers of the variable under
the law gaussianReal 0 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1] 1/X

/--
expectation: the function has the term sin(x), and only polynomials, powers x ^ s and exponentials
of linear forms in the variables are read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1] sin X

/--
expectation: the function has the term exp(X*Y), and only polynomials, powers x ^ s and exponentials
of linear forms in the variables are read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X Y ~ Normal 0 1] exp (X*Y)

/--
expectation: the function has degree over 40
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1] X^50

/--
expectation: the function has over 200 terms in the basis of its laws
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation A B C D E ~ Normal 0 1] (A + B + C + D + E)^6

/--
expectation: Cauchy 0 1 is not a law. The laws are Normal m v, Exponential r, Gamma a r,
ChiSquared k, Beta a b, Uniform a b, Pareto b r, Poisson r, Binomial n p, Bernoulli p, Geometric p,
DiscreteUniform a b, and the measures of Mathlib on ℝ, ℕ and ℤ
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Cauchy 0 1] X

/--
expectation: the law is written Normal m v
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 1] X

/--
expectation: no moments are known for the law ℙ A theorem with the attribute `cas_law` would
give them.
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ volume] X

/--
expectation: X has two laws
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1, X ~ Exponential 1] X

/--
expectation: the law depends on the random variable X
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1, Y ~ Normal X 1] Y

/--
expectation: an assumption is about the parameters, not about X
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1, X > 0] X

/--
expectation: an assumption on the parameters is an inequality, such as r > 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v, m] X

/--
expectation: a random variable is given with its law, as in #cas [expectation X ~ Normal 0 1]
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [expectation r > 0] X

/--
covariance: the input is a pair (f, g) of functions
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [covariance X ~ Normal 0 1] X

/-! ## In a proof: laws -/

/-- The fourth moment of a normal variable. -/
theorem integral_pow_four_gaussian (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal m v = m ^ 4 + 6 * m ^ 2 * v + 3 * v ^ 2 := by cas

example (m : ℝ) (v : ℝ≥0) : Var[id; gaussianReal m v] = v := by cas

example (r : ℝ≥0) : ∫ k, (k : ℝ) ^ 2 ∂poissonMeasure r = r ^ 2 + r := by cas

example (p : I) (n : ℕ) : Var[fun k : ℕ ↦ (k : ℝ); binomial n p] = n * p * (1 - p) := by cas

example (a b : ℤ) (h : a < b) : ∫ k, (k : ℝ) ∂uniformOn (Set.Icc a b) = (a + b) / 2 := by cas

example (m t : ℝ) (v : ℝ≥0) : mgf id (gaussianReal m v) t = Real.exp (m * t + v * t ^ 2 / 2) := by
  cas

example (m : ℝ) (v : ℝ≥0) : centralMoment id 4 (gaussianReal m v) = 3 * v ^ 2 := by cas

example (a r : ℝ) (ha : 1 < a) (hr : 0 < r) : ∫ x, x⁻¹ ∂gammaMeasure a r = r / (a - 1) := by cas

example (r : ℝ) (hr : 0 < r) : Integrable (fun x ↦ x ^ 3 * Real.exp (-x)) (expMeasure r) := by cas

/-- The second moment of the exponential law is twice the square of the first. -/
example (r : ℝ) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂expMeasure r = 2 * (∫ x, x ∂expMeasure r) ^ 2 := by cas

example (m : ℝ) (v : ℝ≥0) : (∫ x, x ∂gaussianReal m v) ^ 2 ≤ ∫ x, x ^ 2 ∂gaussianReal m v := by cas

/-! ## In a proof: random variables -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

example {X Y : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (gaussianReal 1 2) P)
    (hY : HasLaw Y (expMeasure r) P) (h : IndepFun X Y P) : Var[X + Y; P] = 2 + 1 / r ^ 2 := by cas

example {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 3 1) P)
    (h : IndepFun Y X P) : ∫ ω, X ω * Y ω ∂P = 3 := by cas

-- Members of a family of independent variables.
example {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (h : iIndepFun X P) :
    ∫ ω, (X 0 ω + X 1 ω + X 2 ω) ^ 2 ∂P = 3 := by cas

example {X : Fin 3 → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (expMeasure 2) P) (h : iIndepFun X P) :
    Var[∑ i, X i; P] = 3 / 4 := by cas

example {X Y Z : Ω → ℝ} (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 3) P) (h : iIndepFun ![X, Y, Z] P) :
    cov[X + Y, X + Z; P] = 2 := by cas

-- Linearity needs no independence.
example {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 1 2) P) :
    ∫ ω, X ω ∂P + ∫ ω, Y ω ∂P = 2 := by cas

-- A variable with values in the natural numbers.
example {N : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw N (poissonMeasure r) P) :
    Var[fun ω ↦ (N ω : ℝ); P] = r := by cas

-- Refused: nothing says that the variables are independent, and then the value is not determined.
/--
cas expectation route: the function depends on X, Y, and no hypothesis says that they are
independent
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 1 2) P) :
    ∫ ω, X ω * Y ω ∂P = 1 := by cas

end

/--
cas expectation route: the hypotheses do not give 0 < r
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (r : ℝ) : ∫ x, x ∂expMeasure r = 1 / r := by cas

/--
cas expectation route: the values of the expectations give 2 = 1 which does not follow from the
hypotheses by algebra
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∫ x, x ^ 2 ∂expMeasure 1 = 1 := by cas

end CAS.Examples.Expectation

end
