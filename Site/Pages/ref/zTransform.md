+++
id = "zTransform"
kind = "mode"
title = "zTransform"
summary = "The Z-transform of a sequence, with a theorem about the sum of the series outside a disc."
forms = ["CAS.Command.casZTransformCommand"]
see_also = ["inverseZTransform", "generatingFunction", "laplace", "schurStable", "rsolve"]
guide = "sums"
tutorials = ["proving"]
+++

::: usage
`#cas [zTransform ‹n› ‹z›] ‹a›`
: gives the Z-transform $\sum_n a(n)/z^n$ of the sequence ‹a› in ‹n›, and the ‹z› for which it holds.
`#cas [zTransform ‹n› ‹z›, ‹a› 0 = ‹v₀›, …] ‹eq›`
: does the same for the sequence ‹a› with the linear recurrence ‹eq› and these first values.
`#cas [zTransform ‹n› ‹z›, ‹h›, …] ‹a›`
: uses assumptions ‹h› about the parameters, such as `r > 0`.
:::

The Z-transform is to a discrete-time system what the Laplace transform is to a continuous one. A filter such as $y_{n+1} = y_n/2 + u_n$ becomes a rational function of $z$, and its poles decide whether it is stable. The theorem gives a region of convergence with the transform, because the formula is only true there.

This is the one-sided transform, with $n \ge 0$. It is the generating function of the sequence at $x = 1/z$, so `zTransform` reads the same sequences as [[generatingFunction]].

## Details and Options

- The theorem is `∀ z : ℝ, conditions → HasSum (fun n : ℕ ↦ a n / z ^ n) (F z)`, after the parameters and their assumptions.
- ‹z› is a real number. The conditions bound $|z|$ from below. They imply $z \ne 0$, or contain it.
- The sequences are those of [[generatingFunction]]: hypergeometric terms with parameters, polynomials and powers times a trigonometric or hyperbolic function or a Fibonacci number, and linear recurrences.
- A rational transform is printed as a quotient of polynomials in ‹z›. Other transforms contain such quotients inside `exp`, `log` or powers.
- In a proof, [[cas]] proves `HasSum`, `Summable` and equations with `∑' n, a n / z ^ n`.
- There are no options.

## Examples

### Basic Examples

The unit step and a geometric sequence with a factor $n$:

```lean
#cas [zTransform n z] 1
```

```lean
#cas [zTransform n z] (n * r^n)
```

---

A damped oscillation:

```lean
#cas [zTransform n z] (r^n * cos (n*t))
```

### Scope

A transform that is not rational:

```lean
#cas [zTransform n z] (1/factorial n)
```

---

A sequence from its recurrence:

```lean
#cas [zTransform n z, a 0 = 1] (a (n+1) = a n / 2)
```

---

A parameter as a coefficient of the recurrence, and the first values:

```lean
#cas [zTransform n z, a 0 = 1, a 1 = t] (a (n+2) = 2 * t * a (n+1) - a n)
```

### Applications

The filter $y_{n+1} = y_n/2 + 1$ with $y_0 = 0$ is a running average that answers a step input. The transform has the poles $1$, from the input, and $1/2$, from the filter:

```lean
#cas [zTransform n z, y 0 = 0] (y (n+1) = y n / 2 + 1)
```

[[inverseZTransform]] gives the answer in time, which settles at $2$:

```lean
#cas [inverseZTransform z n] (2*z/((z-1)*(2*z-1)))
```

### Properties and Relations

The generating function at $1/z$:

```lean
#cas [generatingFunction x n] (n * r^n)
```

---

[[schurStable]] tests whether all poles of a filter are inside the unit disc:

```lean
#cas [schurStable z] (z^2 - z/2 + k)
```

### Possible Issues

The variable of the transform is not a parameter of the sequence:

```lean error
#cas [zTransform n z] (z^n)
```

---

The sum starts at $n = 0$, and a term with a zero denominator is $0$ in Lean. So this is the transform of $1/n$ for $n \ge 1$:

```lean
#cas [zTransform n z] (1/n)
```
