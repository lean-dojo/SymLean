/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Expectations, probabilities, quantiles and Markov chains

The compiled examples of the docstrings of `#cas [expectation X ~ law]`, `#cas [variance X ~ law]`,
`#cas [covariance X ~ law]`, `#cas [probability X ~ law]`, `#cas [quantile X ~ law]`,
`#cas [stationary] P`, `#cas [hittingProbability A] P` and `#cas [hittingTime A] P`. Each
section pins the report lines that a docstring shows and proves its theorem, and checks the axioms
of that proof.
-/

@[expose] public section

namespace CAS.Examples.Reference.Probability

set_option linter.hashCommand false

/-! ## expectation -/

/--
Output (expectation): m^4 + 6*v*m^2 + 3*v^2
Conditions: 0 ≤ v
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v] X^4

/--
Output (expectation): r/(a - 1)
Conditions: 0 < r, 1 < a
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Gamma a r] 1/X

/--
Output (expectation): (m^2 + v)/r
Conditions: 0 ≤ v, 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Normal m v, Y ~ Exponential r] (X^2*Y)

open MeasureTheory ProbabilityTheory in
/-- The mean of a log-normal variable. -/
theorem expectation_lognormal (m : ℝ) (v : NNReal) :
    ∫ x, Real.exp x ∂gaussianReal m v = Real.exp (m + v / 2) := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.expectation_lognormal' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms expectation_lognormal

/--
expectation: the formula needs 2 < 2, which is false here
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Pareto 1 2] X^2

/--
expectation: the function has the term sin(x), and only polynomials, powers x ^ s and exponentials
of linear forms in the variables are read
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expectation X ~ Normal 0 1] sin X

/-! ## variance -/

/--
Output (variance): n*p*(1 - p)
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [variance X ~ Binomial n p] X

/--
Output (variance): (4 - pi)/(4*r)
Conditions: 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [variance X ~ Exponential r] sqrt X

open MeasureTheory ProbabilityTheory in
/-- The variance of a sum of two independent variables. -/
theorem variance_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (expMeasure r) P)
    (h : IndepFun X Y P) : Var[X + Y; P] = 2 + 1 / r ^ 2 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.variance_sum' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms variance_sum

/--
variance: the formula needs 2 < 1, which is false here
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [variance X ~ Uniform 2 1] X

/-! ## covariance -/

/--
Output (covariance): 1 - a

-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [covariance X Y ~ Normal 0 1] (X + a*Y, X - Y)

/--
Output (covariance): 1/12

-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [covariance X ~ Uniform 0 1] (X, X^2)

open MeasureTheory ProbabilityTheory in
/-- The covariance of two sums is the variance of the variable that they share. -/
theorem covariance_shared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 3) P) (h : iIndepFun ![X, Y, Z] P) :
    cov[X + Y, X + Z; P] = 2 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.covariance_shared' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covariance_shared

/--
covariance: the input is a pair (f, g) of functions
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [covariance X ~ Normal 0 1] X^2

/-! ## probability -/

/--
Output (probability): 1 - erf(49*sqrt(2)/50)
Digits: 0.04999579029
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] |X| ≥ 1.96

/--
Output (probability): exp(-(r*t))
Conditions: 0 ≤ t, 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability X ~ Exponential r, t ≥ 0] X > t

/--
Output (probability): betainc(60, 41, 1/2)
Digits: 0.02844396682
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability N ~ Binomial 100 (1/2)] N ≥ 60

open MeasureTheory ProbabilityTheory in
/-- A rare event for a random variable with a normal law. -/
theorem probability_rare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 4) P) : P.real {ω | |X ω - 1| ≥ 10} < 1 / 10 ^ 6 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.probability_rare' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probability_rare

/--
is not linear in the variable, and besides only squares, exponentials and absolute values are read
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] sin X > 0

/--
probability: the formula needs 0 < 0, which is false here
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [probability X ~ Pareto 0 1] X > 3

/-! ## quantile -/

/--
Output (quantile): ndtri(39/40)
Digits: 1.959963984
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 0.975

/--
Output (quantile): log(2)/r
Conditions: 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Exponential r] 1/2

/--
Output (quantile): 6
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile N ~ Poisson 3] 0.95

open MeasureTheory ProbabilityTheory in
/-- The critical value of a two-sided test. -/
theorem quantile_normal :
    |sInf {y | 0.975 ≤ (gaussianReal 0 1).real (Set.Iic y)} - 1.96| < 1 / 10 ^ 4 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.quantile_normal' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quantile_normal

/--
quantile: no closed form of the quantile is known for the law
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Gamma a r] p

/--
quantile: the formula needs 1 < 1, which is false here
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 1

/-! ## stationary -/

/--
Output (stationary distribution): ![b/(a + b), a/(a + b)]
Long run: P ^ n tends to the matrix with this distribution in every row
Conditions: a < 1, 0 < a, 0 < b, b < 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![1 - a, a; b, 1 - b]

/--
Output (stationary distributions): ![0, 1, 0], ![0, 0, 1]
All stationary distributions: the convex combinations of these
Probabilities to reach {1}, {2}: !![1/2, 1/2; 1, 0; 0, 1]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![1/2, 1/4, 1/4; 0, 1, 0; 0, 0, 1]

/--
Output (stationary distribution): ![m^2/(l^2 + m*l + m^2), l*m/(l^2 + m*l + m^2),
l^2/(l^2 + m*l + m^2)]
Long run: exp (t • G) tends to the matrix with this distribution in every row
Conditions: 0 < l, 0 < m
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![-l, l, 0; m, -m - l, l; 0, m, -m]

open Filter Topology in
/-- The powers of a transition matrix. -/
theorem powers_tendsto : Tendsto (fun n : ℕ ↦ !![(1 / 2 : ℝ), 1 / 2; 1 / 3, 2 / 3] ^ n) atTop
    (𝓝 !![2 / 5, 3 / 5; 2 / 5, 3 / 5]) := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.powers_tendsto' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powers_tendsto

/--
stationary: the row 0 has the sum 3/2, and the rows of a transition matrix have the sum 1
The columns have sum 1: here the entry in the row i and the column j is the probability to go
from i to j, so use the transposed matrix
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stationary] !![1/2, 1; 1/2, 0]

/-! ## hittingProbability -/

/--
Output (probability, for each first state): ![0, p^2/(p^2 + 1 - p), p/(p^2 + 1 - p), 1]
Conditions: p < 1, 0 < p
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [hittingProbability {3}] !![1, 0, 0, 0; 1 - p, 0, p, 0; 0, 1 - p, 0, p; 0, 0, 0, 1]

open MeasureTheory CAS.Probability.Markov in
/-- A fair game for a player who has as many coins as there are to win. -/
theorem ruin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) : μ.real {ω | ∃ n, X n ω = 2} = 1 / 2 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.ruin' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ruin

/--
hittingProbability: there is no state 2, the states are the numbers from 0 to 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [hittingProbability {2}] !![1/2, 1/2; 1/3, 2/3]

/-! ## hittingTime -/

/--
Output (expected number of steps, for each first state): ![(p + 1)/p^2, 1/p^2, 0]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [hittingTime {2}, 0 < p, p < 1] !![1 - p, p, 0; 1 - p, 0, p; 0, 0, 1]

open MeasureTheory CAS.Probability.Markov in
/-- Tosses of a fair coin until heads comes twice in a row. -/
theorem two_heads {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) : ∫⁻ ω, (hittingTime {2} (X · ω) : ENNReal) ∂μ = 6 := by
  cas

/--
info: 'CAS.Examples.Reference.Probability.two_heads' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_heads

/--
Output (expected number of steps, for each first state): ![∞, ∞, 0]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [hittingTime {2}] !![1, 0, 0; 1/2, 0, 1/2; 0, 0, 1]

end CAS.Examples.Reference.Probability
