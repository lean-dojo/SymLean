+++
id = "variance"
kind = "mode"
title = "variance"
summary = "The variance of a function of random variables with known laws, with the conditions on the parameters."
forms = ["CAS.Command.casVarianceCommand"]
see_also = ["expectation", "covariance", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [variance ‹X› ~ ‹law›] ‹f›`
: gives the variance of ‹f›, a function of the random variable ‹X› with the given law.
`#cas [variance ‹X› ~ ‹law₁›, ‹Y› ~ ‹law₂›, …] ‹f›`
: does the same for a function of independent variables, with assumptions on the parameters where you need them.
:::

`variance` tells you how far a random quantity spreads around its mean. It takes the laws and the functions of [[expectation]], and it proves a theorem about `Var[f; μ]` of Mathlib.

## Details and Options

- The value is the expectation of `f^2` minus the square of that of `f`. The report proves it for the law, and for every random variable with this law.
- The laws, the functions and the assumptions are those of [[expectation]]. Remember that the second parameter of `Normal m v` is already the variance.
- The conditions make the second moment finite, so they can be stronger than those for the expectation.
- There are no options. In a proof, [[cas]] proves equations with `Var[f; P]` for random variables whose laws are hypotheses.

## Examples

### Basic Examples

The variance of a binomial variable:

```lean
#cas [variance N ~ Binomial n p] N
```

---

A die:

```lean
#cas [variance N ~ DiscreteUniform 1 6] N
```

### Scope

The variance of a Pareto variable needs a larger exponent than its mean:

```lean
#cas [variance X ~ Pareto b r] X
```

---

A function that is not a polynomial:

```lean
#cas [variance X ~ Exponential r] sqrt X
```

### Applications

The mean of three measurements has a third of the variance of one:

```lean
#cas [variance X₁ X₂ X₃ ~ Normal m v] ((X₁ + X₂ + X₃)/3)
```

---

The same quantity in a proof, for a sum of independent variables:

```lean
open MeasureTheory ProbabilityTheory in
theorem variance_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (expMeasure r) P)
    (h : IndepFun X Y P) : Var[X + Y; P] = 2 + 1 / r ^ 2 := by
  cas

#print axioms variance_sum
```

### Properties and Relations

The variance is the [[covariance]] of a function with itself:

```lean
#cas [covariance X ~ Uniform a b] (X, X)
```

```lean
#cas [variance X ~ Uniform a b] X
```

### Possible Issues

For these numbers the interval is empty:

```lean error
#cas [variance X ~ Uniform 2 1] X
```
