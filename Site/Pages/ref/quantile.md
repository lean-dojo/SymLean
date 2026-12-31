+++
id = "quantile"
kind = "mode"
title = "quantile"
summary = "The quantile of a law at a level: a formula where one is known, certified digits otherwise, and the exact integer for discrete laws."
forms = ["CAS.Command.casQuantileCommand"]
see_also = ["probability", "expectation", "findRoot", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [quantile ‹X› ~ ‹law›] ‹p›`
: gives the least number $x$ with $p \le P(X \le x)$.
`#cas (digits := ‹d›) [quantile ‹X› ~ ‹law›] ‹p›`
: gives ‹d› significant digits.
:::

The number $1.96$ in a 95% confidence interval is a quantile of the normal law. `quantile` computes such critical values and proves their digits, so the constant in your statement is one that Lean has checked and not one from the back of a book.

It doesn’t need to trust the search that finds the digits. The distribution function is monotone, so two values of it are enough: one below the level, and one that reaches it. The kernel checks both.

## Details and Options

- The laws and the assumptions are those of [[probability]], without `Bernoulli`. The level satisfies $0 < p < 1$.
- `Normal`, `Exponential`, `Uniform` and `Pareto` have formulas in the parameters. The one for the normal law contains `ndtri`, the inverse of the standard normal distribution function, which is a function of FloatLib.
- For `Gamma`, `ChiSquared` and `Beta` the command gives digits, so the parameters and the level are numbers. The limits for large parameters are those of [[probability]], also for `Poisson` and `Binomial`.
- For a law on `ℕ` or `ℤ` the quantile is an integer. It is found by bisection, for numbers as parameters.
- The search for the digits can meet a number at which the distribution function is exactly the level. When its values at all smaller numbers are smaller, this number is the quantile, such as $1/2$ for `Beta 2 2` at the level $1/2$, and the output is the number. The second property is a theorem for the normal, gamma and beta laws (`CAS.Probability.IncreasesTo`). It matters: a distribution function that is constant before the number reaches the level earlier.
- For a formula, an integer or such a number the report proves `IsLeast {y | p ≤ μ.real (Set.Iic y)} x`, and the same for every random variable with this law. The digits are bounds of the infimum `sInf {y | p ≤ μ.real (Set.Iic y)}` for the law `μ`.
- `digits` is 10 by default and at most 100. When the digits of a formula cannot be proved, the formula is the answer without them.
- You can add a formula for a law of your own with a theorem `CAS.Probability.HasQuantile μ p x` that has the attribute `@[cas_law]`.

## Examples

### Basic Examples

The critical value of a two-sided test at the level $0.05$:

```lean
#cas [quantile X ~ Normal 0 1] 0.975
```

---

The median of the exponential law, which is the half-life:

```lean
#cas [quantile X ~ Exponential r] 1/2
```

---

A law on the natural numbers:

```lean
#cas [quantile N ~ Poisson 3] 0.95
```

### Scope

The formula for the normal law:

```lean
#cas [quantile X ~ Normal m v] p
```

---

A law without a formula:

```lean
#cas [quantile X ~ Beta 2 3] 1/2
```

---

The Pareto law:

```lean
#cas [quantile X ~ Pareto b r] p
```

### Options

More digits:

```lean
#cas (digits := 40) [quantile X ~ Normal 0 1] 0.975
```

### Applications

The critical value of the chi-squared test with 5 degrees of freedom:

```lean
#cas [quantile X ~ ChiSquared 5] 0.95
```

---

A service gets 100 requests per second on average. A capacity for this many is enough in 99.9% of the seconds:

```lean
#cas [quantile N ~ Poisson 100] 0.999
```

---

How many rolls of a die come before the first six, with a probability of at least 90%?

```lean
#cas [quantile N ~ Geometric (1/6)] 0.9
```

---

The rounded constant in a proof:

```lean
open MeasureTheory ProbabilityTheory in
theorem critical_value :
    |sInf {y | 0.975 ≤ (gaussianReal 0 1).real (Set.Iic y)} - 1.96| < 1 / 10 ^ 4 := by
  cas

#print axioms critical_value
```

### Properties and Relations

[[probability]] gives the level back, up to the rounding of the number:

```lean
#cas [probability X ~ Normal 0 1] X ≤ 1.959963985
```

### Possible Issues

A gamma law with parameters has no formula, so numbers are needed:

```lean error
#cas [quantile X ~ Gamma a r] p
```

---

The level $1$ isn’t reached by a normal variable:

```lean error
#cas [quantile X ~ Normal 0 1] 1
```
