+++
id = "fit"
kind = "mode"
title = "fit"
summary = "The exact least squares fit of a model to data, to a function on an interval, or to random variables, with the theorem that no other values of the unknowns do better."
forms = ["CAS.Command.casFitCommand"]
see_also = ["leastSquares", "minimize", "interpolatingPolynomial", "expectation", "integrate"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [fit ‹a› ‹b›, (‹x›, ‹y›) ∈ [‹points›]] (‹y› ≈ ‹model›)`
: gives the values of the unknowns ‹a›, ‹b› for which the sum of the squares of `y - model` over the points is as small as possible.
`#cas [fit ‹a› ‹b›, ‹x› in [‹s›, ‹t›]] (‹f› ≈ ‹model›)`
: does the same with the integral of the square over the interval from ‹s› to ‹t›.
`#cas [fit ‹a› ‹b›, ‹X› ~ ‹law›, …] (‹f› ≈ ‹model›)`
: does the same with the expectation of the square, for independent random variables with these laws.
`#cas [fit ‹a› ‹b›, …, weight := ‹w›] (‹f› ≈ ‹model›)`
: multiplies the square by ‹w›, a function of the variables.
:::

A line through noisy points, the first Fourier coefficients of a function, and the best linear guess for a signal from a noisy measurement are the same problem. In each of them a mean of squares is a quadratic function of a few unknowns, and we want its minimum. The three forms of `fit` only differ in the mean.

The answer is exact, so it has fractions, $\pi$ and $e$ in it, or the parameters of your problem. The theorem says that the printed value is a lower bound for every choice of the unknowns, and that it is attained exactly at the printed values.

## Details and Options

- The model is linear in the unknowns and can contain any function of the variables, such as `a + b*exp x`. A model like `exp (a*x)` is refused.
- The report proves $m \le S \wedge (S = m \leftrightarrow a = \dots \wedge b = \dots)$ for all real $a$, $b$, where $S$ is the sum over the points, the integral or the expectation.
- When the data do not determine the unknowns, the equations give some of them in terms of the others. This is still a full description of the best fits.
- Points, endpoints and weights are exact numbers or contain parameters. The conditions on the parameters under which the formula holds are printed under `Conditions`.
- Points can have more than two components, as in `(x, y, z) ∈ [(1, 0, 1), (0, 1, 2)]`, or only one, as in `y ∈ [p, q, r]`.
- On an interval, products of the functions in the model need an antiderivative that [[integrate]] finds. Products of sines and cosines with different frequencies are first written as sums.
- The laws and the functions of random variables are those of [[expectation]].
- The model has to be defined at every data point, so $\log x$ with a point at $x = 0$ is refused. A real power $x^p$ is defined at $x = 0$ when $p \ge 0$, and at a negative $x$ when $p$ is an integer. For a parameter $p$ `fit` does not decide that, so write the number, as in $x^2$.
- The theorem is about the weighted sum as it is. When a negative weight makes it unbounded below, the command says so.

## Examples

### Basic Examples

A line through three points:

```lean
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)
```

---

The best line for $e^x$ on $[0, 1]$:

```lean
#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)
```

---

The best line for $X^3$ when $X$ is uniform:

```lean
#cas [fit a b, X ~ Uniform 0 1] (X^3 ≈ a + b*X)
```

### Scope

A parabola:

```lean
#cas [fit a b c, (x, y) ∈ [(-1, 1), (0, 0), (1, 2), (2, 3)]] (y ≈ a + b*x + c*x^2)
```

---

The data can be symbolic. This is the formula for three equally spaced points:

```lean
#cas [fit a b, (x, y) ∈ [(0, p), (1, q), (2, r)]] (y ≈ a + b*x)
```

---

Two points with the same $x$ do not determine a line. All lines through their midpoint are equally good:

```lean
#cas [fit a b, (x, y) ∈ [(1, p), (1, q)]] (y ≈ a + b*x)
```

---

The endpoints can be symbolic too:

```lean
#cas [fit a b, x in [s, t]] (x^2 ≈ a + b*x)
```

### Options

A weight:

```lean
#cas [fit a b, x in [-1, 1], weight := 1 - x^2] (x^3 ≈ a + b*x)
```

### Applications

The first Fourier coefficients of $x^2$ on $[-\pi, \pi]$:

```lean
#cas [fit a b c, x in [-pi, pi]] (x^2 ≈ a + b*cos x + c*cos (2*x))
```

---

A signal $S$ is measured with an independent error $N$, and we only see $S + N$. The best linear estimate of $S$ moves the measurement towards the mean $m$, more so when the error is large:

```lean
#cas [fit a b, S ~ Normal m (s^2), N ~ Normal 0 (r^2), 0 < s, 0 < r] (S ≈ a + b*(S + N))
```

---

In a proof, `cas` closes the theorem that the command prints:

```lean
theorem fit_square (a b : ℝ) :
    1 / 180 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
      (∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 180 ↔ a = -1 / 6 ∧ b = 1) := by
  cas

#print axioms fit_square
```

### Properties and Relations

A constant fitted to numbers is their mean:

```lean
#cas [fit m, y ∈ [p, q, r]] (y ≈ m)
```

---

[[leastSquares]] solves the same problem when it is given as a matrix and a vector:

```lean
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])
```

### Possible Issues

The model has to be linear in the unknowns:

```lean error
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ exp (a*x))
```

---

The integral of the square needs an antiderivative, and $e^{2x^2}$ has no elementary one:

```lean error
#cas [fit a, x in [0, 1]] (exp (x^2) ≈ a)
```

### Neat Examples

The sine series of $x$ on an interval of any length:

```lean
#cas [fit a b, x in [-L, L]] (x ≈ a*sin (pi*x/L) + b*sin (2*pi*x/L))
```
