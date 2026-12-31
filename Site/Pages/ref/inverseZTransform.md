+++
id = "inverseZTransform"
kind = "mode"
title = "inverseZTransform"
summary = "The sequence with a given rational Z-transform, with a theorem about the sum of the series."
forms = ["CAS.Command.casInverseZTransformCommand"]
see_also = ["zTransform", "seriesCoefficient", "inverseLaplace", "rsolve"]
guide = "sums"
tutorials = ["proving"]
+++

::: usage
`#cas [inverseZTransform ‹z› ‹n›] ‹F›`
: gives the sequence $a(n)$ with $\sum_n a(n)/z^n = F(z)$ for the rational function ‹F› of ‹z›.
`#cas [inverseZTransform ‹z› ‹n›, ‹h›, …] ‹F›`
: uses assumptions ‹h› about the parameters of ‹F›, such as `r > 0`.
:::

`inverseZTransform` reads the impulse response of a discrete-time filter off its transfer function. The sequence starts at $n = 0$, and the series converges for every $|z|$ larger than the absolute values of the poles. This is the causal sequence. The other expansions of the same function, inside the circle of the poles, belong to sequences with negative indices and are not considered.

## Details and Options

- The theorem is `∀ z : ℝ, conditions → HasSum (fun n : ℕ ↦ a n / z ^ n) (F z)`, after the parameters and their assumptions.
- ‹F› is a rational function of ‹z› that is bounded at infinity, so the degree of the numerator is at most the degree of the denominator. A function such as $z$ is no one-sided transform and is refused.
- The denominator has to split into linear factors whose roots are rational, or rational functions of the parameters. A pole at $0$ is fine.
- When $a(0)$ or more values do not follow the general formula, they are printed as cases, `0 for n = 0, … otherwise`.
- A common factor of the numerator and the denominator has to be cancelled first, when it can be zero in the region of convergence. At its zero, ‹F› is $0$ in Lean, and the sum of the series is not.
- There are no options.

## Examples

### Basic Examples

Two poles:

```lean
#cas [inverseZTransform z n] (z/((z-1)*(z-1/2)))
```

---

A double pole at a parameter:

```lean
#cas [inverseZTransform z n] (z/(z-r)^2)
```

### Scope

Without the factor $z$ in the numerator the sequence is delayed by one step:

```lean
#cas [inverseZTransform z n] (1/(z-2))
```

---

A pole at $0$ delays it further:

```lean
#cas [inverseZTransform z n] (1/(z*(z-1)))
```

---

Two poles that depend on one parameter:

```lean
#cas [inverseZTransform z n] (z^2/(z^2-3*r*z+2*r^2))
```

### Applications

An exponential moving average $y_n = \alpha u_n + (1 - \alpha)y_{n-1}$ has the transfer function $\alpha z/(z - (1 - \alpha))$. Its impulse response shows how fast the past is forgotten:

```lean
#cas [inverseZTransform z n] (α*z/(z-(1-α)))
```

### Properties and Relations

[[zTransform]] is the inverse:

```lean
#cas [zTransform n z] (2 - 2/2^n)
```

---

The same sequence as the coefficients of a power series in $x = 1/z$:

```lean
#cas [seriesCoefficient x n] (x/((1-x)*(1-x/2)))
```

### Possible Issues

A function that is not bounded at infinity:

```lean error
#cas [inverseZTransform z n] (z)
```

---

A common factor that is zero at $z = r$:

```lean error
#cas [inverseZTransform z n] (z*(z-r)/((z-r)*(z-s)))
```

---

Poles that are not rational:

```lean error
#cas [inverseZTransform z n] (z/(z^2+1))
```

The sequence is $\sin(n\pi/2)$, and `zTransform` confirms it:

```lean
#cas [zTransform n z] (sin (n*pi/2))
```
