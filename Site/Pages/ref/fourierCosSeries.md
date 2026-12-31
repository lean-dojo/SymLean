+++
id = "fourierCosSeries"
kind = "mode"
title = "fourierCosSeries"
summary = "The cosine series of a function on [0, L], with jumps, corners and parameters, and the theorem that it converges to the function."
forms = ["CAS.Command.casFourierCosSeriesCommand"]
see_also = ["fourierSinSeries", "fourierSeries", "fourierCos", "integrate"]
guide = "differential-equations"
tutorials = ["proving"]
+++

::: usage
`#cas [fourierCosSeries ‹x› ‹n› in [0, ‹L›]] ‹f›`
: gives the cosine series of ‹f› on the interval from 0 to ‹L›, a constant and a sum over $n \ge 1$, and proves that it converges to ‹f›.
`#cas [fourierCosSeries ‹x› ‹n› in [0, ‹L›], ‹h›, …] ‹f›`
: does the same under assumptions ‹h› on the parameters.
:::

The cosine series $A + \sum_{n \ge 1} a_n \cos(n \pi x/L)$ belongs to a rod with insulated ends. For a continuous function it is the friendlier one of the two half-range series, because it is equal to the function on the whole closed interval, ends included.

## Details and Options

- The coefficients are $a_n = \tfrac{2}{L} \int_0^L f(x) \cos \tfrac{n \pi x}{L}\,dx$, in Lean `CAS.Fourier.halfCosCoeff f L n`, and $A$ is the mean of ‹f›. The report proves their values for every $n \ge 1$.
- The cosine series is the Fourier series on $[-L, L]$ of the even continuation of ‹f›. At 0 and $L$ it has the limits of ‹f› there, and at a jump the mean of the two one-sided limits.
- The functions, the printed lines and the conditions are those of [[fourierSeries]].
- `Sum of squares` is Parseval’s identity, $\sum_{n \ge 1} a_n^2 = \tfrac{2}{L} \int_0^L f^2 - 2A^2$.
- There are no options. In a proof, [[cas]] proves the convergence at the points of the interval and the values of the coefficients.

## Examples

### Basic Examples

The function $x$ on an interval of any length:

```lean
#cas [fourierCosSeries x n in [0, L]] x
```

---

A sine has a cosine series too. For $n = 1$ the general formula would divide by zero, and the coefficient is 0:

```lean
#cas [fourierCosSeries x n in [0, pi]] sin x
```

### Scope

An exponential:

```lean
#cas [fourierCosSeries x n in [0, 1]] exp x
```

---

A step at the point $c$:

```lean
#cas [fourierCosSeries x n in [0, 1], 0 < c, c < 1] (if x < c then 1 else 0)
```

### Applications

The series of $x$ in a proof:

```lean
theorem cosSeries_id (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ Real.pi / 2 + ∑ n ∈ Finset.Icc 1 N,
      2 * ((-1 : ℝ) ^ n - 1) / (n ^ 2 * Real.pi) * Real.cos (n * x)) Filter.atTop (nhds x) := by
  cas

#print axioms cosSeries_id
```

### Properties and Relations

On $[0, \pi]$ it is the [[fourierSeries]] of the even function $|x|$ on $[-\pi, \pi]$:

```lean
#cas [fourierSeries x n in [-pi, pi]] |x|
```

---

The sine series of $x(1 - x)$ decays like $1/n^3$ and its cosine series like $1/n^2$, because the even continuation has corners:

```lean
#cas [fourierCosSeries x n in [0, 1]] (x*(1 - x))
```

```lean
#cas [fourierSinSeries x n in [0, 1]] (x*(1 - x))
```

### Possible Issues

The interval starts at 0:

```lean error
#cas [fourierCosSeries x n in [1, 2]] x
```
