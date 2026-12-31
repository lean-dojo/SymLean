+++
id = "generatingFunction"
kind = "mode"
title = "generatingFunction"
summary = "The generating function of a sequence, with a theorem about the sum of the power series on a disc."
forms = ["CAS.Command.casGeneratingFunctionCommand"]
see_also = ["seriesCoefficient", "zTransform", "rsolve", "sum", "nsum", "series", "cas"]
guide = "sums"
tutorials = ["proving"]
+++

::: usage
`#cas [generatingFunction ‹x› ‹n›] ‹a›`
: gives the sum of the power series $\sum_n a(n)\,x^n$ of the sequence ‹a› in ‹n›, and the ‹x› for which it holds.
`#cas [generatingFunction ‹x› ‹n›, ‹a› 0 = ‹v₀›, …] ‹eq›`
: does the same for the sequence ‹a› with the linear recurrence ‹eq› and these first values.
`#cas [generatingFunction ‹x› ‹n›, ‹h›, …] ‹a›`
: uses assumptions ‹h› about the parameters, such as `r > 0` or `m ∈ ℕ`.
:::

A generating function packs a whole sequence into one function: the Fibonacci numbers become $x/(1 - x - x^2)$. In combinatorics the series is often formal, and nobody asks where it converges. Here it is a series of real numbers. The theorem says that it converges for every $x$ under the printed conditions, and that its sum is the function.

The sequence satisfies a recurrence, and the recurrence becomes an equation for the generating function, algebraic or differential. SymLean solves this equation and finds a disc on which the solution has no singularity. The proof goes the other way round: the Taylor coefficients of the solution satisfy the same recurrence, so they are your sequence, and the Taylor series of an analytic function converges on the whole disc.

## Details and Options

- The theorem is `∀ x : ℝ, conditions → HasSum (fun n : ℕ ↦ a n * x ^ n) (f x)`, after the parameters and their assumptions. The index starts at $0$.
- There are three kinds of sequences. The first is a sum of products of polynomials in ‹n›, factorials, binomial coefficients and powers $r^{un+v}$, with parameters. Its terms must have a generating function built from powers of a linear function of $x$, `exp` or `log`. So $1/n^2$ is refused, because its generating function is a dilogarithm.
- The second is a sum of terms $c\,n^k r^n w(un + v)$, where $w$ is one of `cos`, `sin`, `cosh`, `sinh`, `exp` and `fibonacci`. The generating function is rational in $x$. A product of two such functions is refused. Write $\cos^2 n$ as $(1 + \cos 2n)/2$.
- The third is a linear recurrence for a sequence, such as `a (n + 2) = a (n + 1) + a n`. The coefficients are constant, with a number as the leading one, or linear in ‹n›, with a multiple of $n + d$ in front of `a (n + d)`. A recurrence with constant coefficients may have further terms without ‹a›, which are polynomials times $r^n$. First values that you leave out stay in the answer as `a(0)`, `a(1)` and so on.
- The conditions describe a disc around $0$. It is the largest one when the factors of the denominator have degree 1 or 2. For a factor $1 - q_1x - q_2x^2 - \cdots$ of a higher degree the condition is $\sum |q_i||x|^i < 1$. This is the largest disc when all $q_i \ge 0$, as for the tribonacci numbers, and otherwise the series may converge on a larger one.
- A term that is undefined at some ‹n› counts as Lean defines it. For $a(n) = 1/n$ the first term is $1/0 = 0$, so the sum starts at $n = 1$. A difference of natural numbers that can be negative, such as the exponent in $2^{n-1}$, is refused, because Lean takes $0$ for it at $n = 0$. Write $2^n/2$.
- In a proof, [[cas]] proves `HasSum`, `Summable` and equations with `∑' n, a n * x ^ n` for these sequences, also with a recurrence among the hypotheses. The hypotheses must give the conditions.
- The kernel checks the proof for $n^2 r^n$ in 0.2 seconds, and the one for the Legendre polynomials, whose coefficients depend on $n$, in 0.04 seconds.
- There are no options.

## Examples

### Basic Examples

The Fibonacci numbers:

```lean
#cas [generatingFunction x n] (fibonacci n)
```

---

Squares times powers of a parameter:

```lean
#cas [generatingFunction x n] (n^2 * r^n)
```

---

A sequence that is given by its recurrence:

```lean
#cas [generatingFunction x n, a 0 = 0, a 1 = 1] (a (n+2) = a (n+1) + 2 * a n)
```

### Scope

The exponential series converges everywhere, so there are no conditions:

```lean
#cas [generatingFunction x n] (1/factorial n)
```

---

Binomial coefficients. The central ones give a square root, and those with a fixed difference give a power:

```lean
#cas [generatingFunction x n] (binomial (2*n) n)
```

```lean
#cas [generatingFunction x n] (binomial (n + m) m)
```

---

A logarithm:

```lean
#cas [generatingFunction x n] (1/(n + 1))
```

---

Trigonometric and hyperbolic functions of the index:

```lean
#cas [generatingFunction x n] (r^n * sin (n*t))
```

```lean
#cas [generatingFunction x n] (cosh (n*t))
```

---

A recurrence of order 3, for the tribonacci numbers, and one with a term $3^n$ and a parameter as the first value:

```lean
#cas [generatingFunction x n, a 0 = 0, a 1 = 0, a 2 = 1] (a (n+3) = a (n+2) + a (n+1) + a n)
```

```lean
#cas [generatingFunction x n, a 0 = c] (2 * a (n+1) = a n + 3^n)
```

---

Without first values they stay in the answer:

```lean
#cas [generatingFunction x n] (a (n+2) = a (n+1) + a n)
```

---

When the coefficients of the recurrence depend on $n$, the generating function solves a differential equation. This is the one of the Legendre polynomials $P_n(t)$:

```lean
#cas [generatingFunction x n, P 0 = 1, P 1 = t] ((n+2) * P (n+2) = (2*n+3) * t * P (n+1) - (n+1) * P n)
```

---

The Laguerre polynomials $L_n(t)$:

```lean
#cas [generatingFunction x n, L 0 = 1, L 1 = 1 - t] ((n+2) * L (n+2) = (2*n+3-t) * L (n+1) - (n+1) * L n)
```

### Applications

The number of permutations of $n$ things without a fixed point is $D_n$, with $D_{n+2} = (n + 1)(D_{n+1} + D_n)$. Divided by $n!$ it is the probability $d_n$ that a random permutation has no fixed point:

```lean
#cas [generatingFunction x n, d 0 = 1, d 1 = 0] ((n+2) * d (n+2) = (n+1) * d (n+1) + d n)
```

The factor $1/(1 - x)$ adds up the coefficients of $e^{-x}$, so $d_n = \sum_{k \le n} (-1)^k/k!$, which tends to $1/e$.

---

The mean number of trials until the first success is a power series at $r = 1 - p$. In a proof, `cas` finds its sum:

```lean
example (r : ℝ) (h : |r| < 1) : ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  cas
```

---

A sequence of a hypothesis, at the point $x = 1/2$:

```lean
example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (h₁ : a 1 = 1) :
    ∑' n, a n / 2 ^ n = 2 := by
  cas
```

### Properties and Relations

[[seriesCoefficient]] goes back from a rational function to the sequence:

```lean
#cas [generatingFunction x n] (2^n + 3^n)
```

```lean
#cas [seriesCoefficient x n] ((2 - 5*x)/((1 - 2*x)*(1 - 3*x)))
```

---

[[zTransform]] is the generating function at $1/z$:

```lean
#cas [zTransform n z] (2^n + 3^n)
```

---

[[rsolve]] solves a recurrence with constant coefficients itself:

```lean
#cas [rsolve a n, a 0 = 0, a 1 = 1] (a (n+2) = a (n+1) + 2 * a n)
```

### Possible Issues

The disc is not always the largest one. The complex zeros of $1 + x^2 + x^3$ next to $0$ have the absolute value $0.826$, so the series converges for $|x| < 0.826$. The printed condition holds for $|x| < 0.754$:

```lean
#cas [generatingFunction x n, a 0 = 1, a 1 = 0, a 2 = 0] (a (n+3) = - a (n+1) - a n)
```

---

A generating function that is no elementary function:

```lean error
#cas [generatingFunction x n] (1/n^2)
```

---

A product of two trigonometric functions:

```lean error
#cas [generatingFunction x n] (cos n ^ 2)
```

---

The series $\sum n!\,x^n$ converges only at $0$:

```lean error
#cas [generatingFunction x n] (a (n+1) = (n+1) * a n)
```

---

A proof needs the convergence among its hypotheses:

```lean error
example (r : ℝ) : ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  cas
```

### Neat Examples

The decimal digits of $10/89$ start with the Fibonacci numbers, $0.1123595\ldots$, until the carries mix them up. The fraction is their generating function at $1/10$:

```lean
example : ∑' n : ℕ, (Nat.fib n : ℝ) / 10 ^ n = 10 / 89 := by
  cas
```
