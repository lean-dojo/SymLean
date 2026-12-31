+++
id = "sum"
kind = "mode"
title = "sum"
summary = "A finite sum in closed form, by a recurrence or by its exact value, or the sum of a series, with a theorem."
forms = ["CAS.Command.casSumCommand", "CAS.Command.casInfiniteSumCommand"]
see_also = ["product", "nsum", "rsolve", "zeta", "series", "generatingFunction", "cas"]
tutorials = ["first-hour", "proving"]
+++

::: usage
`#cas [sum ‹k› ‹a› ‹b›] ‹e›`
: sums ‹e› for ‹k› from the natural number ‹a› to ‹b›, in closed form or by a recurrence when ‹b› contains a variable and by its exact value when ‹b› is a numeral, with a theorem about the sum over `Finset.Icc a b`.
`#cas [sum ‹k› ‹a› ‹b›, ‹h›, …] ‹e›`
: uses assumptions on the parameters of ‹e›, such as `x > 0` or `m ∈ ℕ`.
`#cas [sum ‹k› ‹a› ∞] ‹e›`
: sums the series of ‹e› from ‹a›, for polynomials times geometric terms, for even zeta values and for other series with a rational sum, with a `HasSum` theorem, which states that the series converges and has that sum.
:::

`sum` gives a finite sum in closed form, including sums with a symbolic upper bound, and the sums of some series. With a variable upper bound $n$, SymLean finds the closed form and proves it for every $n$. The summand may contain $n$, parameters, factorials and binomial coefficients. When such a sum has no closed form that SymLean finds, you get a recurrence for it instead. With a numeral upper bound, it adds the terms one by one and gives the exact rational value. And with ∞ as the upper bound, it finds the sum of the series and proves that the series converges to it.

The closed forms come from three places. Sums of terms $c\,k^j r^k$ cover polynomials, geometric terms and their products, and Gosper’s algorithm covers hypergeometric terms in $k$ alone, such as the telescoping $1/(k(k+1))$. The other summands $F(n, k)$ go to creative telescoping, the method of Zeilberger. It finds polynomials $c_j(n)$ and a term $G(n, k)$ with $\sum_j c_j(n) F(n + j, k) = G(n, k + 1) - G(n, k)$, and the sum over $k$ gives a recurrence for the sum. When its order is 1, SymLean solves it with factorials, binomial coefficients and powers. The series form takes the terms $c\,k^j r^k$ with $|r| < 1$, and $c/k^{2m}$ through the values of the zeta function. Other series of hypergeometric terms go to the search of [[nsum]], which finds rational sums such as $\sum 1/(k(k+1)) = 1$.

## Details and Options

- For a variable upper bound $n$ and the printed closed form $F$, the theorem is `∀ n : ℕ, ∑ k ∈ Finset.Icc a n, e = F`, and `∀ n : ℕ, a - 1 ≤ n → ∑ k ∈ Finset.Icc a n, e = F` when $a \ge 2$, where the output ends in `for n ≥ a - 1`. For a numeral $b$ it is `∑ k ∈ Finset.Icc a b, e = v` with the exact rational $v$.
- The terms $c\,k^j r^k$ may be written in any way that rational arithmetic can read: with a quotient by a power, such as `k ^ 11 / 2 ^ k` or `2 ^ k / 6 ^ k`, with products of powers, and with an exponent $m k + b$ for integers $m$ and $b$, such as `2 ^ (k + 1)`. This holds for sums with a variable bound and for series.
- Gosper’s algorithm takes hypergeometric terms `c ^ k * R k` with a rational function `R` and a rational $c > 0$, and the label of the answer then says “(Gosper)”. Its work is bounded where it grows. It needs the shifts between the factors of the ratio of consecutive terms: they are tested one by one up to a bound on the distance of their roots, as for `1 / k ^ 6 - 1 / (k + 1) ^ 6`, when that bound is small, and otherwise found as the integer roots of a resultant of degree at most 100. The polynomials of the closed form have degree at most 100: `1 / (k * (k + 101))` is the last of its family that the command proves, and `1 / (k * (k + 1000))`, which needs degree 999, is refused with that degree. The kernel check grows with the degree, and `1 / (k * (k + 96))` takes about 2 seconds. A summand outside these bounds is refused with what the command would need. The search checks `maxHeartbeats` at each step, except while it finds the integer roots of a resultant: for `1 / ((k ^ 10 + 10 ^ 40) * ((k + 1) ^ 10 + 10 ^ 40))` that step takes about two minutes.
- Creative telescoping takes sums of similar terms: polynomials times factorials `factorial m`, binomial coefficients `binomial m j` and powers. The arguments of factorials and binomial coefficients and the exponents are linear forms in $k$, $n$ and natural parameters with integer coefficients, and a difference such as `n - k` must not be negative in the range. A divisor is a product of these and of linear factors that are positive in the range. The upper bound is a linear form $un + v$ in one variable. A sum up to $n - 1$ is empty for $n = 0$, and from $0$ on its theorem uses `Finset.range n`.
- A name is a natural number when it occurs in a factorial, a binomial coefficient or an exponent, or when you write the assumption `m ∈ ℕ`. The other parameters are real numbers. An assumption is an inequality with `<`, `≤`, `>`, `≥` or `≠`. It becomes a hypothesis of the theorem, and so does a condition that the closed form needs and that you didn’t give, such as $x \ne 1$ for a geometric sum. The report prints both.
- For a recurrence the theorem is `∀ S : ℕ → ℝ, (∀ n, S n = ∑ k ∈ Finset.Icc a b, e) → ∀ n, c₀ * S n + ⋯ + c_J * S (n + J) = R`. Its order $J$ is the smallest one that the method finds, and at most 4. The theorem starts at a later $n$ when the first values do not satisfy the equation.
- The kernel checks the certificates $c_j$ and $G$ by evaluating polynomials at large integers, and SymLean checks the last terms of the range and the first values separately. So the theorem holds for every $n$ in its statement, also where $G$ has a pole.
- With a numeral upper bound the summand contains the summation variable and nothing else.
- A summand that is undefined in the range is refused. A numeral upper bound sums at most 200 terms, and each term must be an exact rational number. The summand is then any expression with such values, for instance `2 ^ k / k`, `1 / (2 ^ k + 1)` or `sqrt (k ^ 2)`: a square root counts when its argument is the square of a rational number, and the other functions only at $0$, or at $1$ for `log` and `acos`.
- For a series the theorem is `HasSum (fun k : ℕ ↦ e (k + a)) S`, with the shift written out: the series converges and its sum is `S`. A term with $|r| \ge 1$ is refused before any proof: its series diverges. For $c/k^{2m}$ the lower bound is between 1 and 50, and $2m \le 60$. When the search of [[nsum]] finds no rational number for the sum, the command refuses the series and shows its first digits.
- There are no options. In a proof, [[cas]] proves the closed forms of finite sums, and the statements about series with a rational sum. It takes finite sums over `Finset.range`, `Icc`, `Ico`, `Ioc`, `Ioo`, `Iic` and `Iio`, over `Fin n` and over `Finset.antidiagonal n`, and values in `ℕ`, `ℤ`, `ℚ` and `ℝ`. The value comes from your goal, so `cas` also proves values that the command doesn’t find.
- With `CASOracle.Sum` imported, `#cas [sum k a n, oracle := sympy] ‹e›` asks an external system for the closed form $F$. `sage` and `giac` work the same way. Lean proves `∀ n : ℕ, a ≤ n → ∑ k ∈ Finset.Icc a n, e = F` by induction, or refuses. See [[oracle]].

## Examples

### Basic Examples

The sum of the first $n$ squares, with the theorem for every $n$:

```lean
#cas [sum k 1 n] (k^2)
```

---

A telescoping sum, by Gosper’s algorithm:

```lean
#cas [sum k 1 n] (1 / (k * (k + 1)))
```

---

A sum with binomial coefficients, by creative telescoping:

```lean
#cas [sum k 0 n] (binomial n k ^ 2)
```

---

A geometric series:

```lean
#cas [sum k 0 ∞] ((1/2)^k)
```

### Scope

A finite geometric sum, and a polynomial times a geometric term:

```lean
#cas [sum k 0 n] (2^k)
```

```lean
#cas [sum k 1 n] (k * 2^k)
```

---

A sum from 3. The theorem holds for $n \ge 2$, as the output says, and at $n = 2$ the sum is empty:

```lean
#cas [sum k 3 n] (2*k + 1)
```

---

A numeral upper bound gives the exact value:

```lean
#cas [sum k 1 10] (k^2)
```

```lean
#cas [sum k 1 5] (2^k / k)
```

---

Gosper’s algorithm on a sum that starts at 2, where the summand is defined:

```lean
#cas [sum k 2 n] (1 / (k ^ 2 - 1))
```

---

Parameters. The binomial theorem, and a geometric sum with the condition that it needs:

```lean
#cas [sum k 0 n] (binomial n k * x^k * y^(n - k))
```

```lean
#cas [sum k 0 n] (x^k)
```

---

Vandermonde’s identity. Here $m$ and $r$ are natural numbers, since they occur in binomial coefficients:

```lean
#cas [sum k 0 n] (binomial m k * binomial r (n - k))
```

---

An assumption makes the divisors positive:

```lean
#cas [sum k 0 n, x > 0] (1 / ((k + x) * (k + x + 1)))
```

---

A value of the beta function, for a natural number $m$:

```lean
#cas [sum k 0 n, m ∈ ℕ] (binomial n k * (-1)^k / (k + m + 1))
```

---

The upper bound $2n$. This is Dixon’s identity:

```lean
#cas [sum k 0 (2*n)] ((-1)^k * binomial (2*n) k ^ 3)
```

---

The cubes of binomial coefficients have no closed form of this kind, and their sums satisfy a recurrence of order 2:

```lean
#cas [sum k 0 n] (binomial n k ^ 3)
```

---

Series of polynomials times geometric terms, with a positive and with a negative ratio:

```lean
#cas [sum k 1 ∞] (k / 2^k)
```

```lean
#cas [sum k 0 ∞] ((k + 1) * (-1/2)^k)
```

---

The ratio may be a quotient of powers:

```lean
#cas [sum k 0 ∞] ((2^k + 3^k) / 5^k)
```

---

A telescoping series with a rational sum:

```lean
#cas [sum k 1 ∞] (1/(k*(k+1)))
```

---

The Basel problem, with a `HasSum` statement:

```lean
#cas [sum k 1 ∞] (1/k^2)
```

---

A zeta value with the first terms left out:

```lean
#cas [sum k 3 ∞] (6/k^2)
```

### Applications

A closed form in a proof. `cas` proves it by induction, and only the three standard axioms are used:

```lean
theorem sum_squares :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  cas

#print axioms sum_squares
```

---

An identity for natural numbers. `cas` proves it with the recurrence of the sum:

```lean
example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 = (2 * n).choose n := by
  cas
```

---

The mean of the binomial distribution, for every real $p$:

```lean
example (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), k * (n.choose k * p ^ k * (1 - p) ^ (n - k)) = n * p := by
  cas
```

### Properties and Relations

The partial sums $2 - (1/2)^n$ of the geometric series tend to its sum 2:

```lean
#cas [sum k 0 n] ((1/2)^k)
```

### Possible Issues

The harmonic numbers have no closed form in hypergeometric terms. The command reports this and states no theorem about it:

```lean error
#cas [sum k 1 n] (1 / k)
```

A numeral upper bound gives the exact value:

```lean
#cas [sum k 1 10] (1/k)
```

---

The closed forms cover polynomial, geometric and hypergeometric terms:

```lean error
#cas [sum k 1 n] (sin k)
```

---

A power with an exponent in $k$ or $n$ needs a base without $k$ and $n$. Otherwise the terms aren’t hypergeometric:

```lean error
#cas [sum k 0 n] (n^k)
```

---

The sum of $(-1)^k \binom{n}{k}$ is 1 for $n = 0$ and 0 for $n \ge 1$, and the theorem says $n \ge 1$. In a proof, `cas` needs this condition as a hypothesis:

```lean
#cas [sum k 0 n] ((-1)^k * binomial n k)
```

---

A series with ratio $|r| \ge 1$ diverges, and the message says why it matters in Mathlib:

```lean error
#cas [sum k 0 ∞] (2^k)
```

---

Odd zeta values, such as $\zeta(3)$, are refused. [[nsum]] gives their digits:

```lean error
#cas [sum k 1 ∞] (1/k^3)
```

---

The summand must be defined in the whole range. Start the sum at 1:

```lean error
#cas [sum k 0 ∞] (1/k^2)
```

### Neat Examples

The recurrence that Apéry used in his proof that $\zeta(3)$ is irrational:

```lean
#cas [sum k 0 n] (binomial n k ^ 2 * binomial (n + k) k ^ 2)
```

---

The Fibonacci numbers are the sums of the diagonals of Pascal’s triangle:

```lean
#cas [sum k 0 n] (binomial (n - k) k)
```

---

The sum of the first $n$ cubes is the square of the sum of the first $n$ integers:

```lean
#cas [sum k 1 n] (k^3)
```

---

The value $\zeta(4) = \pi^4/90$:

```lean
#cas [sum k 1 ∞] (1/k^4)
```
