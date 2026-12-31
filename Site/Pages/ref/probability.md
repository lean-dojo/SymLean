+++
id = "probability"
kind = "mode"
title = "probability"
summary = "The probability of an event of a random variable with a known law, as a formula and with certified digits, also far in the tail."
forms = ["CAS.Command.casProbabilityCommand"]
see_also = ["quantile", "expectation", "variance", "hittingProbability", "nintegrate", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [probability ‹X› ~ ‹law›] ‹event›`
: gives the probability of ‹event›, which is built from comparisons of the random variable ‹X› with `∧`, `∨` and `¬`.
`#cas [probability ‹X› ~ ‹law›, ‹t› ≥ 0, …] ‹event›`
: takes assumptions on the parameters.
`#cas (digits := ‹d›) [probability ‹X› ~ ‹law›] ‹event›`
: gives ‹d› significant digits.
:::

How likely is a normal variable to be more than ten standard deviations above its mean? Printed tables stop at three or four, and $1 - \Phi(10)$ in floating point is just $0$. The answer is about $7.6 \cdot 10^{-24}$, and `probability` proves its digits.

The same command works with parameters. It writes the event as a union of intervals, finds their probabilities from the tails of the law, and gives a formula together with the conditions under which it holds. The theorem is about the measures of Mathlib.

## Details and Options

- The laws are those of [[expectation]]: `Normal m v`, where $v$ is the *variance*, `Exponential r`, `Gamma a r`, `ChiSquared k`, `Beta a b`, `Uniform a b`, `Pareto b r`, `Poisson r`, `Binomial n p`, `Bernoulli p`, `Geometric p` and `DiscreteUniform a b`. A measure of Mathlib on `ℝ`, `ℕ` or `ℤ`, such as `gaussianReal 0 1`, is a law as well.
- An event consists of comparisons with `<`, `≤`, `>`, `≥`, `=` and `≠`, joined with `∧`, `∨` and `¬`. A comparison is linear in the variable, or it compares a constant with the absolute value of a linear form, with a square, or with an exponential.
- The report proves `μ.real {x | p x} = A` for the measure `μ`, and `HasLaw X μ P → P.real {ω | p (X ω)} = A` for every random variable with this law. For the digits it proves a lower and an upper bound.
- The normal law gives the error function `erf`. `Gamma` with a small integer $a$ and `Poisson` with small numbers give exponentials. `Beta` and `Binomial` with small integers give polynomials or numbers.
- Everything else has the regularized incomplete gamma functions `igamma` ($P$) and `igammac` ($Q$) or the regularized incomplete beta function `betainc` ($I_x(a, b)$). They are functions of FloatLib, and their digits are certified for rational arguments. The digits are left out for large parameters: over 2000 for `igamma` and `igammac`, and for `betainc` over 10000 when they are integers and over 1000 otherwise.
- The order of the ends of the intervals matters. When it doesn’t follow from your assumptions, as in `X > a ∧ X < b`, the command assumes the usual order and prints it under `Conditions`.
- For laws on `ℕ` and `ℤ` the parameters in the event are integers, and squares and exponentials are not read.
- There is one random variable. Its events are not combined with those of a second one.
- `digits` is 10 by default and at most 100. A value that is a short fraction has no digits, and neither has one whose digits cannot be proved.
- You can add a law of your own: prove its tails in the form `CAS.Probability.HasTail`, or its point masses as `CAS.Probability.HasMass`, and give the theorem the attribute `@[cas_law]`.

## Examples

### Basic Examples

Both tails of the standard normal law:

```lean
#cas [probability X ~ Normal 0 1] |X| ≥ 1.96
```

---

The survival function of the exponential law:

```lean
#cas [probability X ~ Exponential r, t ≥ 0] X > t
```

---

At least 60 heads in 100 tosses of a fair coin:

```lean
#cas [probability N ~ Binomial 100 (1/2)] N ≥ 60
```

### Scope

The normal law with parameters:

```lean
#cas [probability X ~ Normal m v] X > t
```

---

Several intervals at once, here for a law on the natural numbers:

```lean
#cas [probability N ~ Poisson 3] (2 ≤ N ∧ N < 5) ∨ N = 7
```

---

A comparison of an exponential is solved for the variable. This is the distribution function of the log-normal law:

```lean
#cas [probability X ~ Normal m v, t > 0] exp X ≤ t
```

---

The incomplete beta function with half-integers:

```lean
#cas [probability X ~ Beta (5/2) (1/2)] X < 1/3
```

### Options

More digits:

```lean
#cas (digits := 40) [probability X ~ Normal 0 1] X > 2
```

### Applications

The p-value of a chi-squared test with 5 degrees of freedom and the statistic $11.07$:

```lean
#cas [probability X ~ ChiSquared 5] X > 11.07
```

---

A server gets 100 requests per second on average. How often are there at least 130?

```lean
#cas [probability N ~ Poisson 100] N ≥ 130
```

---

The rule of two standard deviations holds for every mean and every standard deviation:

```lean
#cas [probability X ~ Normal m (s^2), s > 0] |X - m| ≤ 2*s
```

---

The bound in a proof. The random variable lives on any probability space, and its law is a hypothesis:

```lean
open MeasureTheory ProbabilityTheory in
theorem rare_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 4) P) : P.real {ω | |X ω - 1| ≥ 10} < 1 / 10 ^ 6 := by
  cas

#print axioms rare_event
```

---

[[cas]] proves equations with parameters too. The exponential law has no memory:

```lean
open MeasureTheory ProbabilityTheory in
example (r s t : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real {x | x > s + t} =
      (expMeasure r).real {x | x > s} * (expMeasure r).real {x | x > t} := by
  cas
```

### Properties and Relations

[[quantile]] is the inverse question:

```lean
#cas [quantile X ~ Normal 0 1] 0.975
```

---

[[nintegrate]] encloses the integral of a density that you write yourself:

```lean
#cas [nintegrate x in [0, 1]] (exp (-x^2/2) / sqrt (2*pi))
```

### Possible Issues

A single value of a law with a density has the probability $0$:

```lean
#cas [probability X ~ Normal 0 1] X = 3
```

---

Other functions of the variable are refused:

```lean error
#cas [probability X ~ Normal 0 1] sin X > 0
```

---

The law isn’t defined for these parameters:

```lean error
#cas [probability X ~ Pareto 0 1] X > 3
```

---

Two random variables can’t be compared. The difference of two independent normal variables is normal, so you can ask about that one instead:

```lean error
#cas [probability X Y ~ Normal 0 1] X > Y
```

### Neat Examples

Forty standard deviations:

```lean
#cas [probability X ~ Normal 0 1] X > 40
```
