+++
id = "sums"
kind = "guide"
title = "Sums and recurrences"
summary = "Finite sums and products in closed form, sums and digits of series, generating functions, and linear recurrences, each with a theorem."
related_guides = ["number-theory", "series-limits", "special-functions", "algebra"]
tutorials = ["first-hour", "proving"]
+++

What I usually want from a sum is a formula, not a number. With a symbolic upper bound $n$ you get a closed form, and SymLean proves it for every $n$. With a fixed upper bound the sum is evaluated exactly. A finite product in closed form also comes with a theorem for every upper bound. The sum of a series comes with a `HasSum` theorem, which also says that the series converges, and a linear recurrence with constant coefficients gets its general solution, or the only sequence with the given initial values. A generating function puts a whole sequence into one function, and its theorem says for which $x$ the power series converges to it.

::: commands
### Sums and products
- sum
- product
- nsum
### Recurrences
- rsolve
- schurStable
### Generating functions
- generatingFunction
- seriesCoefficient
- zTransform
- inverseZTransform
:::

The Basel problem, with Mathlib’s `HasSum`. The theorem says that the series converges and that its sum is $\pi^2/6$. The sum starts at $k = 1$, so the theorem writes the shift out as $k + 1$:

```lean
#cas [sum k 1 ∞] (1/k^2)
```

When a series has no closed form, its digits are what is left. `nsum` proves the convergence and every digit, here for $\zeta(3)$:

```lean
#cas (digits := 30) [nsum k 1 ∞] (1/k^3)
```

Binet’s formula for the Fibonacci numbers. The theorem is an equivalence about every sequence `a : ℕ → ℝ`: it has the recurrence and these initial values exactly when it is the closed form, so no other sequence has them:

```lean
#cas [rsolve a n, a 0 = 0, a 1 = 1] (a (n + 2) = a (n + 1) + a n)
```

The same recurrence gives the generating function, which is much shorter. The theorem says that the power series converges to it on the printed disc:

```lean
#cas [generatingFunction x n, a 0 = 0, a 1 = 1] (a (n + 2) = a (n + 1) + a n)
```

The closed forms of sums cover terms $c\,k^j r^k$, which include polynomials, geometric terms and their products, and hypergeometric terms through Gosper’s algorithm. Summands with factorials, binomial coefficients, parameters or the upper bound itself go to creative telescoping, which finds a closed form or a recurrence for the sum. The harmonic numbers have no closed form in hypergeometric terms, so $\sum 1/k$ is refused. A fixed upper bound sums at most 200 terms. A series takes terms $c\,k^j r^k$ with $|r| < 1$, or $c/k^{2m}$ through the values of the zeta function, and other hypergeometric series when their sum is rational. Odd zeta values such as $\zeta(3)$ have no such formula, so `sum` refuses them and `nsum` gives their digits. A product takes a constant times powers of linear factors $k + s$ with integer shifts. Write those factors out, or import `CASHex.Factor` from the optional [Hex library](guide:hex), with which `product` factors the numerator and the denominator over $\mathbb{Q}$ itself. In a proof, `cas` proves the closed forms of finite sums, those with binomial coefficients and parameters included, and of products, and the closed form of a recurrence from the recurrence and its initial values among the hypotheses. It also proves bounds for series, their convergence, and their sums when these are rational.

Generating functions cover hypergeometric terms whose sum is built from powers, `exp` and `log`, polynomials times powers and trigonometric functions, and linear recurrences with coefficients that are constant or linear in $n$. Going back, `seriesCoefficient` takes rational functions whose poles are rational. The Z-transform is the generating function at $1/z$, and takes the same sequences. In a proof, `cas` proves these sums from hypotheses that give the convergence.
