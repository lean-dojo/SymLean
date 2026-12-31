+++
id = "covariance"
kind = "mode"
title = "covariance"
summary = "The covariance of two functions of random variables with known laws."
forms = ["CAS.Command.casCovarianceCommand"]
see_also = ["expectation", "variance", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [covariance ‹X› ~ ‹law₁›, ‹Y› ~ ‹law₂›, …] (‹f›, ‹g›)`
: gives the covariance of ‹f› and ‹g›, two functions of independent random variables with the given laws.
:::

Two quantities that share a source of noise are correlated. `covariance` computes how much, with the laws and the functions of [[expectation]], and proves a theorem about `cov[f, g; P]` of Mathlib.

## Details and Options

- The variables are independent. Dependence comes from functions that share a variable, such as `(X + Y, X - Y)`.
- The value is the expectation of `f*g` minus the product of the expectations. The conditions also make the second moments of ‹f› and ‹g› finite.
- The laws, the functions and the assumptions are those of [[expectation]].
- There are no options. In a proof, [[cas]] proves equations with `cov[f, g; P]` for random variables whose laws are hypotheses.

## Examples

### Basic Examples

Two sums that share a normal variable:

```lean
#cas [covariance X Y ~ Normal 0 1] (X + a*Y, X - Y)
```

### Scope

One variable and its square:

```lean
#cas [covariance X ~ Uniform 0 1] (X, X^2)
```

### Applications

Two sensors measure the same signal $S$ with their own noise. Only the signal is left in the covariance:

```lean
#cas [covariance S ~ Normal m v, M N ~ Normal 0 w] (S + M, S + N)
```

---

In a proof, for members of an independent family:

```lean
open MeasureTheory ProbabilityTheory in
theorem covariance_shared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 3) P) (h : iIndepFun ![X, Y, Z] P) :
    cov[X + Y, X + Z; P] = 2 := by
  cas

#print axioms covariance_shared
```

### Properties and Relations

A covariance of $0$ doesn’t mean that the functions are independent. For a symmetric law, $X$ and $X^2$ are uncorrelated:

```lean
#cas [covariance X ~ Normal 0 v] (X, X^2)
```

### Possible Issues

The input is a pair:

```lean error
#cas [covariance X ~ Normal 0 1] X^2
```
