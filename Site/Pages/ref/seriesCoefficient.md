+++
id = "seriesCoefficient"
kind = "mode"
title = "seriesCoefficient"
summary = "The general coefficient of the power series of a rational function, with a theorem about the sum of the series."
forms = ["CAS.Command.casSeriesCoefficientCommand"]
see_also = ["generatingFunction", "inverseZTransform", "series", "apart", "coefficient"]
guide = "sums"
tutorials = ["proving"]
+++

::: usage
`#cas [seriesCoefficient ‹x› ‹n›] ‹f›`
: gives the coefficient of $x^n$ in the power series of the rational function ‹f› at $0$, as a formula in ‹n›.
`#cas [seriesCoefficient ‹x› ‹n›, ‹h›, …] ‹f›`
: uses assumptions ‹h› about the parameters of ‹f›, such as `a > 0`.
:::

[[series]] gives the first coefficients of an expansion. `seriesCoefficient` gives all of them at once, as a formula in $n$, for a rational function. The theorem says that the power series with these coefficients converges to the function on a disc.

Partial fractions explain the answer. A factor $(1 - rx)^k$ of the denominator contributes $p(n)\,r^n$ with a polynomial $p$ of degree below $k$. SymLean finds these polynomials from the first coefficients, and proves the sum with the theorem of [[generatingFunction]].

## Details and Options

- The theorem is `∀ x : ℝ, conditions → HasSum (fun n : ℕ ↦ a n * x ^ n) (f x)`, after the parameters and their assumptions. The conditions say that $|x|$ is less than the absolute value of every pole.
- ‹f› is a rational function of ‹x› without a pole at $0$. Its coefficients may contain parameters and constants such as `sqrt 2`.
- The denominator has to split into linear factors whose roots are rational, or rational functions of the parameters. For the other denominators the coefficients satisfy a linear recurrence, which [[rsolve]] solves.
- When the numerator does not have a lower degree than the denominator, the first coefficients do not follow the formula. They are printed as cases, `1 for n = 0, … otherwise`, and the theorem has them as `if n = 0 then 1 else …`.
- The answer is checked by an identity between rational functions of ‹x› and the parameters. With three or more roots that are parameters this takes more than the default heartbeats, so raise them with `set_option maxHeartbeats`.
- There are no options.

## Examples

### Basic Examples

```lean
#cas [seriesCoefficient x n] (1/((1-2*x)*(1-3*x)))
```

---

A multiple root gives a polynomial in $n$:

```lean
#cas [seriesCoefficient x n] ((1+x)/(1-x)^3)
```

### Scope

Parameters. The formula needs $a \ne b$, and the condition is printed:

```lean
#cas [seriesCoefficient x n] (1/((1-a*x)*(1-b*x)))
```

---

A numerator of high degree changes the first coefficients:

```lean
#cas [seriesCoefficient x n] ((1+x+x^5)/(1-2*x)^2)
```

---

A polynomial has finitely many coefficients:

```lean
#cas [seriesCoefficient x n] (1+x^2)
```

### Applications

How many ways are there to pay $n$ cents with coins of 1 and 2 cents? The answer is the coefficient of $x^n$ in $1/((1 - x)(1 - x^2))$:

```lean
#cas [seriesCoefficient x n] (1/((1-x)*(1-x^2)))
```

### Properties and Relations

[[generatingFunction]] is the inverse:

```lean
#cas [generatingFunction x n] (3*3^n - 2*2^n)
```

---

[[apart]] shows the partial fractions behind the formula:

```lean
#cas [apart x] (1/((1-2*x)*(1-3*x)))
```

---

[[series]] takes functions that are not rational, for finitely many coefficients:

```lean
#cas [series x 0 5] (1/((1-2*x)*(1-3*x)))
```

### Possible Issues

The denominator $1 - x - x^2$ has no rational roots:

```lean error
#cas [seriesCoefficient x n] (1/(1-x-x^2))
```

Its coefficients are the Fibonacci numbers, and [[rsolve]] gives them with $\sqrt5$:

```lean
#cas [rsolve a n, a 0 = 1, a 1 = 1] (a (n+2) = a (n+1) + a n)
```

---

There is no power series at a pole:

```lean error
#cas [seriesCoefficient x n] (1/x)
```

---

Only rational functions are read:

```lean error
#cas [seriesCoefficient x n] (sqrt (1-x))
```
