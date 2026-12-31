/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Probabilities and quantiles: `#cas [probability X ~ law]` and `#cas [quantile X ~ law]`

The commands on every law, with their refusals, and the routes of `cas` on probabilities of events,
values of distribution functions and quantiles. Each command runs in the build inside
`#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

set_option linter.hashCommand false

/-! ## Laws on the real numbers -/

/--
Output (probability): (1 - erf((t - m)/(sqrt(v)*sqrt(2))))/2
Conditions: 0 < v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal m v] X > t

/--
Output (probability): erf(sqrt(2))
Conditions: 0 < s
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal m (s^2), s > 0] |X - m| ≤ 2*s

/--
Output (probability): exp(-(r*t))
Conditions: 0 ≤ t, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Exponential r, t ≥ 0] X > t

/--
Output (probability): igammac(a, r*t)
Conditions: 0 ≤ t, 0 < a, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Gamma a r, t ≥ 0] X > t

/--
Output (probability): 5*exp(-2)
Digits: 0.6766764161
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Gamma 3 2] X > 1

/--
Output (probability): igammac(5/2, 1107/200)
Digits: 0.05000961862
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ ChiSquared 5] X > 11.07

/--
Output (probability): 11/16
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Beta 2 3] X < 1/2

/--
Output (probability): betainc(5/2, 1/2, 1/3)
Digits: 0.02503101581
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Beta (5/2) (1/2)] X < 1/3

/--
Output (probability): (c - a)/(b - a)
Conditions: a < c, c < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Uniform a b, a < c, c < b] X ≤ c

/--
Output (probability): (b/t)^r
Conditions: b ≤ t, 0 < b, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Pareto b r, t ≥ b] X > t

/--
Output (probability): 1/(5*sqrt(5))
Digits: 0.08944271909
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Pareto 1 (3/2)] X > 5

/-! ## Laws on the integers -/

/--
Output (probability): 1 - (r + 1)*exp(-r)
Conditions: 0 ≤ r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Poisson r] N ≥ 2

/--
Output (probability): igamma(130, 100)
Digits: 0.002282093054
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Poisson 100] N ≥ 130

/--
Output (probability): 1140*p^3*(1 - p)^17
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Binomial 20 p] N = 3

/--
Output (probability): betainc(60, 41, 1/2)
Digits: 0.02844396682
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Binomial 100 (1/2)] N ≥ 60

/--
Output (probability): (1 - p)^k
Conditions: p ≤ 1, 0 < p
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Geometric p] N ≥ k

/--
Output (probability): 1/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ DiscreteUniform 1 6] N ≥ 5

/--
probability: the comparison of
  N ^ 2
with
  1
is not linear in the variable, and besides only absolute values are read for a law on the integers
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability N ~ DiscreteUniform (-2) 2] N^2 ≤ 1

/--
Output (probability): p
Conditions: 0 ≤ p, p ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability B ~ Bernoulli p] B = 1

/--
Output (probability): igamma(1000500, 1000000)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Poisson 1000000] N ≥ 1000500

/-! ## Events -/

/--
Output (probability): 7173*exp(-3)/560
Digits: 0.6377190025
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability N ~ Poisson 3] (2 ≤ N ∧ N < 5) ∨ N = 7

/--
Output (probability): erf(sqrt(2)/2)/2
Digits: 0.3413447460
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 1 4] ¬ (X > 1 ∨ X < -1)

/--
Output (probability): (erf(b/sqrt(2)) - erf(a/sqrt(2)))/2
Conditions: a ≤ b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X > a ∧ X < b

/--
Output (probability): 1 - erf(sqrt(2))
Digits: 0.04550026389
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X^2 > 4

/--
Output (probability): 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X^2 < -1

/--
Output (probability): (erf((log(t) - m)/(sqrt(v)*sqrt(2))) + 1)/2
Conditions: 0 < t, 0 < v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal m v, t > 0] exp X ≤ t

/--
Output (probability): 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X = 3

/--
Output (probability): 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X ≠ 3

/-! ## Digits far in the tail -/

/--
Output (probability): (1 - erf(5*sqrt(2)))/2
Digits: 7.619853024 × 10^-24
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X > 10

/--
Output (probability): (1 - erf(20*sqrt(2)))/2
Digits: 3.655893540 × 10^-350
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X > 40

/--
Output (probability): (1 - erf(640775783*sqrt(2)/1000000000))/2
Digits: 0.09999999992
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X ≤ -1.281551566

/--
Output (probability): (1 - erf(sqrt(2)))/2
Digits: 0.02275013194817920720028263716653343747177
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 40) [probability X ~ Normal 0 1] X > 2

/-! ## Refused events and laws -/

/--
probability: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability e ~ Normal 0 1] e > 1

/--
probability: the comparison of
  0
with
  Real.sin X
is not linear in the variable, and besides only squares, exponentials and absolute values are read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] sin X > 0

/--
probability: the input is about one random variable
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability X Y ~ Normal 0 1] X > Y

/--
probability: the formula needs 0 < 0, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability X ~ Pareto 0 1] X > 3

/--
probability: (7/2 : ℕ) is a rounded quotient of integers; multiply the comparison by the
denominator
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability N ~ Poisson 3] N > 7/2

/--
probability: an event is built from comparisons, such as X ≥ 2 or |X - 1| < 3, with ∧, ∨ and ¬
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [probability X ~ Normal 0 1] X + 1

/--
probability: at most 100 digits
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas (digits := 101) [probability X ~ Normal 0 1] X > 2

/-! ## Quantiles -/

/--
Output (quantile): m + sqrt(v)*ndtri(p)
Conditions: 0 < p, p < 1, 0 < v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal m v] p

/--
Output (quantile): ndtri(39/40)
Digits: 1.959963984
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 0.975

/--
Output (quantile): ndtri(1/10)
Digits: -1.281551565
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 0.1

/--
Output (quantile): m
Conditions: 0 < v
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal m v] 1/2

/--
Output (quantile): -(log(1 - p)/r)
Conditions: 0 < p, p < 1, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Exponential r] p

/--
Output (quantile): log(2)/r
Conditions: 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Exponential r] 1/2

/--
Output (quantile): a + p*(b - a)
Conditions: 0 < p, p < 1, a < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Uniform a b] p

/--
Output (quantile): b/(1 - p)^(1/r)
Conditions: 0 < p, p < 1, 0 < b, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Pareto b r] p

/--
Output (quantile): 11.07049769
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ ChiSquared 5] 0.95

/--
Output (quantile): 0.4088457235
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Gamma 3 2] 0.05

/--
Output (quantile): 0.3857275681
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Beta 2 3] 1/2

/--
Output (quantile): 6
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile N ~ Poisson 3] 0.95

/--
Output (quantile): 60
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile N ~ Binomial 100 (1/2)] 0.975

/--
Output (quantile): 2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile N ~ Binomial 5 (1/2)] 1/2

/--
Output (quantile): 12
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile N ~ Geometric (1/6)] 0.9

/--
Output (quantile): -3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile N ~ DiscreteUniform (-5) 6] 1/5

-- A number of the search at which the distribution function is the level, with smaller values
-- before it, is the quantile, and not the end of an interval for the digits.
/--
Output (quantile): 1/2
Digits: 0.50
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 2) [quantile X ~ Beta 1 1] 1/2

/--
Output (quantile): 1/2
Digits: 0.5000000000
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Beta 2 2] 1/2

/--
Output (quantile): 1/2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Beta 2 1] 1/4

/--
Output (quantile): 0.333
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 3) [quantile X ~ Beta 1 1] 1/3

/--
Output (quantile): 5001/10000
Digits: 0.500
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 3) [quantile X ~ Beta 1 1] 0.5001

-- The search starts at 0, a million standard deviations above the mean.
/--
Output (quantile): -1000 + 1/1000*ndtri(39/40)
Digits: -999.9980400
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal (-1000) (1/10^6)] 0.975

-- The search finds 100 digits, and their bounds are not proved. The exact value is the answer.
/--
Output (quantile): log(2)/exp(exp(7))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 100) [quantile X ~ Exponential (exp (exp 7))] 1/2

/--
Output (probability): exp(-exp(7))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas (digits := 100) [probability X ~ Exponential 1] X > exp 7

/-! ## Refused quantiles -/

/--
quantile: no closed form of the quantile is known for the law
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile X ~ Gamma a r] p

/--
quantile: the quantile of a law on the integers is searched for, so the parameters and the level
are numbers
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile N ~ Poisson r] 0.9

/--
quantile: the formula needs 1 < 1, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 1

/--
quantile: nothing is known about the quantiles of the law
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile B ~ Bernoulli (1/3)] 1/2

/--
quantile: the level is a number between 0 and 1, and it contains the random variable
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile X ~ Normal 0 1] 1/2 + X

/--
quantile: the distribution function has no enclosure at 1: the upper bound of the argument
of igammac is over 2000
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [quantile N ~ Poisson 1000000] 1/2

/-! ## In a proof: laws -/

example : (gaussianReal 0 1).real {x | x > 2} = (1 - CAS.erf √2) / 2 := by cas

example : (gaussianReal 0 1).real (Set.Ioi 10) < 1 / 10 ^ 23 := by cas

example : (gaussianReal 0 1).real (Set.Icc (-1.96) 1.96) > 0.95 := by cas

example : 0.15 < (gaussianReal 0 1).real {x | x > 1} ∧
    (gaussianReal 0 1).real {x | x > 1} < 0.16 := by cas

example : (gaussianReal 0 1).real {x | x > 1} < Real.exp (-1 / 2) := by cas

example : cdf (gaussianReal 0 1) 0 = 1 / 2 := by cas

example (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : (gaussianReal m v).real {x | m < x} = 1 / 2 := by cas

-- The exponential law has no memory.
example (r s t : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real {x | x > s + t} =
      (expMeasure r).real {x | x > s} * (expMeasure r).real {x | x > t} := by cas

example (r : ℝ≥0) : (poissonMeasure r).real {k | 1 ≤ k} = 1 - Real.exp (-r) := by cas

example : (poissonMeasure 3).real {k | 10 ≤ k} < 0.0012 := by cas

example (a b : ℝ) (h : a < b) : (volume[|Set.Icc a b]).real {x | x ≤ (a + b) / 2} = 1 / 2 := by cas

/--
this goal is false: cas proved
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : (poissonMeasure 3).real {k | 10 ≤ k} < 0.001 := by cas

/--
cas probability route: the hypotheses do not give 0 < r
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (r : ℝ) : (expMeasure r).real {x | x > 1} = Real.exp (-r) := by cas

/-! ## In a proof: random variables -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {N : Ω → ℕ}

example (hX : HasLaw X (gaussianReal 1 4) P) : P.real {ω | |X ω - 1| ≥ 2} < 1 / 3 := by cas

example (hX : HasLaw X (gaussianReal 1 4) P) : P.real (X ⁻¹' Set.Ioi 1) = 1 / 2 := by cas

example (hX : HasLaw X (gaussianReal 0 1) P) : P.real {ω | X ω ^ 2 > 1} ≤ 1 / 2 := by cas

example (hX : HasLaw X (gaussianReal 0 1) P) :
    P.real {ω | X ω > 1} ≤ P.real {ω | X ω > 0} := by cas

example (hN : HasLaw N (poissonMeasure 3) P) : P.real {ω | (N ω : ℝ) ≤ 1} = 4 * Real.exp (-3) := by
  cas

/-! ## In a proof: quantiles -/

example (r p : ℝ) (hr : 0 < r) (h0 : 0 < p) (h1 : p < 1) :
    IsLeast {y | p ≤ (expMeasure r).real (Set.Iic y)} (-Real.log (1 - p) / r) := by cas

example (r : ℝ) (hr : 0 < r) :
    sInf {y | 1 / 2 ≤ (expMeasure r).real (Set.Iic y)} = Real.log 2 / r := by cas

-- The search starts at the quantile. The second law has no theorem `IncreasesTo`.
example : |sInf {y | 1 / 2 ≤ (gaussianReal 0 1).real (Set.Iic y)}| < 1 / 10 ^ 20 := by cas

example : |sInf {y | 1 / 2 ≤ (volume[|Set.Icc (-1 : ℝ) 1]).real (Set.Iic y)}| < 1 / 10 ^ 6 := by cas

example (hX : HasLaw X (gaussianReal 0 1) P) :
    1.64 < sInf {y | 0.95 ≤ P.real {ω | X ω ≤ y}} := by cas

example (hN : HasLaw N (poissonMeasure 3) P) :
    IsLeast {k | 0.95 ≤ P.real {ω | N ω ≤ k}} 6 := by cas

/--
cas quantile route: the quantile is 6 and it does not follow from the hypotheses by algebra that
this is 7
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (hN : HasLaw N (poissonMeasure 3) P) :
    IsLeast {k | 0.95 ≤ P.real {ω | N ω ≤ k}} 7 := by cas

/--
cas proved
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : sInf {y | 0.975 ≤ (gaussianReal 0 1).real (Set.Iic y)} < 1.9 := by cas

/--
cas quantile route: the hypotheses do not give 0 < p, p < 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (p : ℝ) : sInf {y | p ≤ (expMeasure 1).real (Set.Iic y)} = -Real.log (1 - p) := by cas

end

/-! ## A law of one's own

The theorems give the tails of a law and say that it has no atoms, and the attribute `cas_law` adds
it to the commands and to `cas`. -/

/-- The exponential law with the rate `1`, shifted by `a`. -/
noncomputable def shifted (a : ℝ) : Measure ℝ := (expMeasure 1).map (· + a)

/-- The tails of the shifted law. -/
@[cas_law]
theorem hasTail_shifted {a x : ℝ} (h : a ≤ x) :
    CAS.Probability.HasTail (shifted a) x (1 - Real.exp (a - x)) (Real.exp (a - x)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (shifted a) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  refine .of_above ?_ rfl
  rw [shifted, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  have h : (expMeasure 1).real {y | x ≤ y + a} = Real.exp (a - x) := by cas
  exact h

/-- The shifted law has no atoms. -/
@[cas_law]
theorem nullSingletonClass_shifted (a : ℝ) : NullSingletonClass (shifted a) where
  measure_singleton x := by
    have := CAS.Probability.nullSingletonClass_gamma 1 1
    have h : (fun y ↦ y + a) ⁻¹' {x} = {x - a} := by ext y; exact eq_sub_iff_add_eq.symm
    rw [shifted, Measure.map_apply (by fun_prop) (measurableSet_singleton x), h]
    exact measure_singleton (μ := gammaMeasure 1 1) (x - a)

/--
Output (probability): exp(-2)
Digits: 0.1353352832
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [probability X ~ shifted 1] X > 3

example : (shifted 1).real {x | x ≤ 3} < 0.87 := by cas

end CAS.Examples.Probability

end
