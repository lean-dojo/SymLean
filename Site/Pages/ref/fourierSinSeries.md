+++
id = "fourierSinSeries"
kind = "mode"
title = "fourierSinSeries"
summary = "The sine series of a function on [0, L], with jumps, corners and parameters, and the theorem that it converges to the function."
forms = ["CAS.Command.casFourierSinSeriesCommand"]
see_also = ["fourierCosSeries", "fourierSeries", "fourierSin", "integrate"]
guide = "differential-equations"
tutorials = ["proving"]
+++

::: usage
`#cas [fourierSinSeries ‹x› ‹n› in [0, ‹L›]] ‹f›`
: gives the sine series of ‹f› on the interval from 0 to ‹L›, a sum over $n \ge 1$, and proves that it converges to ‹f›.
`#cas [fourierSinSeries ‹x› ‹n› in [0, ‹L›], ‹h›, …] ‹f›`
: does the same under assumptions ‹h› on the parameters.
:::

A string of length $L$ with fixed ends moves in the modes $\sin(n \pi x/L)$, and its first shape decides how much of each mode there is. That is the sine series $\sum_{n \ge 1} b_n \sin(n \pi x/L)$ of the shape, and separation of variables for the heat equation starts with the same step.

The length can stay a parameter, and the shape can have corners, as for a plucked string. The theorem says where the series is equal to the function.

## Details and Options

- The coefficients are $b_n = \tfrac{2}{L} \int_0^L f(x) \sin \tfrac{n \pi x}{L}\,dx$, in Lean `CAS.Fourier.halfSinCoeff f L n`. The report proves their values for every $n \ge 1$.
- The sine series is the Fourier series on $[-L, L]$ of the odd continuation of ‹f›. At 0 and $L$ it is 0, and at a jump it has the mean of the two one-sided limits.
- The functions, the printed lines and the conditions are those of [[fourierSeries]].
- `Sum of squares` is Parseval’s identity, $\sum_{n \ge 1} b_n^2 = \tfrac{2}{L} \int_0^L f^2$.
- There are no options. In a proof, [[cas]] proves the convergence at the points of the interval and the values of the coefficients.

## Examples

### Basic Examples

A parabola that is 0 at both ends:

```lean
#cas [fourierSinSeries x n in [0, L]] (x*(L - x))
```

---

The constant 1. The series is 0 at the ends, so it is equal to the function only between them:

```lean
#cas [fourierSinSeries x n in [0, pi]] 1
```

### Scope

A string of length 1 that is plucked at the point $c$:

```lean
#cas [fourierSinSeries x n in [0, 1]] (if x ≤ c then x*(1 - c) else c*(1 - x))
```

---

A cosine has a sine series too. Only the even $n$ have a coefficient that is not 0:

```lean
#cas [fourierSinSeries x n in [0, pi]] cos x
```

### Applications

The coefficients of the constant 1 in a proof, for every length:

```lean
theorem halfSinCoeff_one (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    CAS.Fourier.halfSinCoeff (fun _ ↦ 1) L n = 2 * (1 - (-1) ^ n) / (n * Real.pi) := by
  cas

#print axioms halfSinCoeff_one
```

### Properties and Relations

The odd function $x$ has the same series on $[0, \pi]$ as its [[fourierSeries]] on $[-\pi, \pi]$:

```lean
#cas [fourierSinSeries x n in [0, pi]] x
```

```lean
#cas [fourierSeries x n in [-pi, pi]] x
```

### Possible Issues

The interval starts at 0:

```lean error
#cas [fourierSinSeries x n in [1, 2]] x
```
