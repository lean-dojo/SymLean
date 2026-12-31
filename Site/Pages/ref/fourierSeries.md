+++
id = "fourierSeries"
kind = "mode"
title = "fourierSeries"
summary = "The Fourier series of a function on an interval, with jumps, corners and parameters, and the theorem that it converges to the function."
forms = ["CAS.Command.casFourierSeriesCommand"]
see_also = ["fourierSinSeries", "fourierCosSeries", "fourier", "integrate", "fit"]
guide = "differential-equations"
tutorials = ["proving"]
+++

::: usage
`#cas [fourierSeries ‹x› ‹n› in [‹a›, ‹b›]] ‹f›`
: gives the Fourier series of ‹f› on the interval from ‹a› to ‹b›, a sum over $n \ge 1$, and proves that it converges to ‹f›.
`#cas [fourierSeries ‹x› ‹n› in [‹a›, ‹b›], ‹h›, …] ‹f›`
: does the same under assumptions ‹h› on the parameters, such as `0 < d`.
:::

A square wave is not differentiable, not even continuous, and still its Fourier series is one of the first ones we learn. What the series does at the jump is the interesting part, and it is where a formula for the coefficients says nothing. `fourierSeries` gives the coefficients and also says at which points the series is equal to the function, and which value it has everywhere else.

The function can have several formulas, and it can contain parameters. The theorem is about the partial sums at each point, $\lim_{N \to \infty} \big(A + \sum_{n=1}^N t_n(x)\big) = f(x)$, stated with Mathlib’s `Filter.Tendsto`.

## Details and Options

- With $L = b - a$, the series is $A + \sum_{n \ge 1} \big(a_n \cos \tfrac{2 \pi n x}{L} + b_n \sin \tfrac{2 \pi n x}{L}\big)$. The report proves the values of $a_n = \tfrac{2}{L} \int_a^b f(x) \cos \tfrac{2 \pi n x}{L}\,dx$ and $b_n$ for every $n \ge 1$. In Lean they are `CAS.Fourier.cosCoeff f a b n` and `CAS.Fourier.sinCoeff f a b n`.
- ‹f› is built from polynomials, exponentials, sines and cosines, and from `if … then … else …`, `|u|`, `max u v` and `min u v`. The conditions compare terms that are linear in ‹x›, or a sine or cosine with 0, as in `|sin x|`.
- `Equal to f` lists the points where the series converges to the function. At a jump it has the mean of the two one-sided limits, and at both ends of the interval the mean of the limits there. These values are printed when they differ from those of ‹f›.
- `Sum of squares` is Parseval’s identity, $\sum_{n \ge 1} (a_n^2 + b_n^2) = \tfrac{2}{L} \int_a^b f^2 - 2A^2$. It is left out when no antiderivative of $f^2$ is found.
- When the general formula has a pole at an index, this index is written separately, in front of the sum.
- The conditions on the parameters are printed under `Conditions`. A condition with `(n ≥ 1)` after it holds for every such $n$.
- The theorem is about convergence at each point. It doesn’t say anything about the speed or about uniform convergence.
- There are no options. In a proof, [[cas]] proves the convergence at the points of the interval and the values of the coefficients.

## Examples

### Basic Examples

The parabola $x^2$. Its values at $-\pi$ and $\pi$ agree, so the series is equal to it on the closed interval:

```lean
#cas [fourierSeries x n in [-pi, pi]] x^2
```

---

A square wave. At the jump the series has the value 0, not the 1 of the function:

```lean
#cas [fourierSeries x n in [-pi, pi]] (if x < 0 then -1 else 1)
```

---

Any other interval works the same way:

```lean
#cas [fourierSeries x n in [0, 1]] (x*(1 - x))
```

### Scope

Absolute values, `max` and `min` divide the interval too. This is the output of a half-wave rectifier:

```lean
#cas [fourierSeries x n in [-pi, pi]] (max (sin x) 0)
```

---

A pulse of width $d$ and height $A$ that repeats with the period $T$:

```lean
#cas [fourierSeries t k in [-T/2, T/2], 0 < d, d < T] (if |t| < d/2 then A else 0)
```

---

Without assumptions, the command finds the conditions. Here $\cos ax$ has an integer frequency exactly when $a = \pm n$, and then the formula divides by zero:

```lean
#cas [fourierSeries x n in [-pi, pi]] (cos (a*x))
```

---

The frequency 3 is resonant in $x \sin 3x$, so the term for $n = 3$ is not the general one. For $n = 1$ the $\cos x$ is added:

```lean
#cas [fourierSeries x n in [-pi, pi]] (x*sin (3*x) + cos x)
```

---

The left end of the interval can be a parameter as well:

```lean
#cas [fourierSeries x n in [a, a + T]] x
```

### Applications

The series of $x/2$ in a proof, summed over `Finset.range N`. At $x = \pi/2$ it is Leibniz’s series for $\pi/4$:

```lean
theorem half_id (x : ℝ) (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n / (n + 1) * Real.sin ((n + 1) * x)) Filter.atTop (nhds (x / 2)) := by
  cas

#print axioms half_id
```

---

A single coefficient, with its special case:

```lean
example : ∀ n : ℕ, 0 < n →
    CAS.Fourier.cosCoeff (fun x ↦ x * Real.sin x) (-Real.pi) Real.pi n =
      if n = 1 then (-1 / 2 : ℝ) else 2 * (-1) ^ (n + 1) / ((n - 1) * (n + 1)) := by
  cas
```

---

The integrals behind the coefficients are goals for [[cas]] on their own, with a natural number $n$ in them. The sines are orthogonal:

```lean
example (m n : ℕ) (h : m ≠ n) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..Real.pi, Real.sin (m * x) * Real.sin (n * x) = 0 := by
  cas
```

### Properties and Relations

Parseval’s identity for $x$ is $\sum_{n \ge 1} 4/n^2 = 2\pi^2/3$, the Basel sum:

```lean
#cas [fourierSeries x n in [-pi, pi]] x
```

---

[[fourier]] gives only the coefficients on $[-\pi, \pi]$, in the convention with $a_0/2$ in front of the series:

```lean
#cas [fourier x n] (x^2)
```

---

The partial sums are the best approximations in the mean square, so [[fit]] finds the same first coefficients:

```lean
#cas [fit a b, x in [-pi, pi]] (x^2 ≈ a + b*cos x)
```

### Possible Issues

Every product of ‹f› with a sine or cosine needs an antiderivative:

```lean error
#cas [fourierSeries x n in [0, 1]] (1/x)
```

---

The points where $|\sin x|$ has a corner must be known, so the argument is a rational multiple of $\pi$ at both ends:

```lean error
#cas [fourierSeries x n in [0, 1]] |sin x|
```

---

The theorem needs the right set of points. The series of $x$ is 0 at $x = \pi$, and on the closed interval the statement is false:

```lean error
example : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      2 * (-1 : ℝ) ^ (n + 1) / n * Real.sin (n * x)) Filter.atTop (nhds x) := by
  cas
```

### Neat Examples

A power of the sine is a finite series, and Parseval’s identity becomes a sum of two fractions:

```lean
#cas [fourierSeries x n in [-pi, pi]] (sin x ^ 3)
```
