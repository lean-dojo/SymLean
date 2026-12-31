+++
id = "nsum"
kind = "mode"
title = "nsum"
summary = "The digits of a series, with a theorem that the series converges and that every printed digit is right."
forms = ["CAS.Command.casNSumCommand"]
see_also = ["sum", "N", "zeta", "nintegrate", "cas"]
guide = "sums"
tutorials = ["trust"]
+++

::: usage
`#cas [nsum ‹k› ‹a› ∞] ‹f›`
: gives the first 10 digits of the sum of ‹f› over the natural numbers ‹k› from ‹a› on.
`#cas (digits := ‹d›) [nsum ‹k› ‹a› ∞] ‹f›`
: gives the first ‹d› digits, up to 500.
:::

Most series have no closed form. The sum of $1/k^3$ is just called $\zeta(3)$, and what you can ask for is its digits. Adding up terms is a slow way to get them: a million terms of this series give 12 digits. `nsum` adds a few terms and finds a good approximation of the rest, with a bound for the error. Fifty digits of $\zeta(3)$ take fewer than a hundred terms.

The theorem says that the series converges and puts the sum between the printed decimal and the next one. When the sum is a rational number that the search finds exactly, you get this number instead.

## Details and Options

- The summand ‹f› is built from ‹k›, rational numbers, factorials `factorial m`, binomial coefficients `binomial m j` and powers $b^{uk+v}$, with sums, products and quotients. A divisor is a polynomial, a product of factorials, binomial coefficients and powers, or a product of these. So $1/(2^k + 1)$ is refused.
- For an absolutely convergent series the theorem is `Summable f ∧ lo ≤ ∑' k, f k ∧ ∑' k, f k < hi`, with `f (k + a)` written out for the lower bound ‹a›. The printed digits are truncated, not rounded.
- A series such as $\sum (-1)^k/k$ converges only in the order of its terms. Mathlib’s `∑'` is $0$ for it by definition, so the theorem is about `∑'[SummationFilter.conditional ℕ] k, f k`, the limit of the partial sums. The report then says “Limit of the partial sums”.
- For a rational sum the theorem is `HasSum f v`. The search finds the sum when the tails of the series are rational multiples of the terms with simple poles, as for $1/(k(k+1))$ or $\binom{2k}{k}/(4^k(k+1))$. [[sum]] proves the same theorem for these series.
- The summand must be defined at every $k \ge a$. A series that diverges is refused with the size of its terms.
- The proof compares the terms $f(k)$ with $T(k) - T(k+1)$, where $T(k)$ is a guess for the tail that starts at $k$: the term times an expansion in the functions $1/(k(k+1)\cdots(k+i))$. The difference is a polynomial of low degree over a product. The kernel checks an identity of polynomials by one evaluation at a large integer, and signs of coefficients. The number of digits grows with the number of terms added plus the length of the expansion, for series like $\sum 1/k^2$ as well as for fast ones.
- For $\sum 1/k^3$ the kernel checks 100 digits in 0.4 seconds and 500 digits in 12 seconds. A denominator with large coefficients, as in $1/(k^2 + 10^6)$, takes longer, because the approximation is good only for large $k$.
- In a proof, [[cas]] proves the printed statements and others about the same series: `Summable f`, `HasSum f v`, and equations and inequalities with `∑' k, f k`, also with constants such as `Real.log 2` in them. There the sum starts at $0$, and a term with a zero denominator counts as Lean defines it, so `∑' n : ℕ, 1 / (n : ℝ) ^ 2` is fine.

## Examples

### Basic Examples

Apéry’s constant $\zeta(3)$:

```lean
#cas [nsum k 1 ∞] (1/k^3)
```

---

More digits:

```lean
#cas (digits := 50) [nsum k 1 ∞] (1/k^3)
```

---

The number $e$:

```lean
#cas (digits := 30) [nsum k 0 ∞] (1/factorial k)
```

### Scope

A denominator without rational zeros. The sum is $(1 + \pi \coth \pi)/2$:

```lean
#cas [nsum k 0 ∞] (1/(k^2+1))
```

---

Binomial coefficients in the denominator, and in a series whose terms decrease only like $k^{-3/2}$:

```lean
#cas [nsum k 0 ∞] (1/binomial (2*k) k)
```

```lean
#cas [nsum k 0 ∞] (binomial (2*k) k/4^k/(3*k+1))
```

---

Different kinds of terms in one summand:

```lean
#cas [nsum k 0 ∞] ((k^2+k+1)/(k^6+k+1) + 1/2^k/(k^2+1))
```

---

Series with rational sums:

```lean
#cas [nsum k 1 ∞] (1/(4*k^2-1))
```

```lean
#cas [nsum k 0 ∞] (binomial (2*k) k/(4^k*(k+1)))
```

---

Catalan’s constant, an alternating series that converges absolutely:

```lean
#cas (digits := 20) [nsum k 0 ∞] ((-1)^k/(2*k+1)^2)
```

### Applications

A bound for a series in a proof:

```lean
example : |∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 3 - 1.2020569| < 1e-7 := by
  cas
```

---

The first term of this series is $1/0$, which is $0$ in Lean:

```lean
example : 1.644934 < ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  cas
```

---

A series next to a constant. The sum is $\sqrt2$, and `cas` compares the two:

```lean
example : |∑' k : ℕ, ((2 * k).choose k : ℝ) / 8 ^ k - √2| < 1 / 10 ^ 20 := by
  cas
```

---

A rational sum:

```lean
example : HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 / 3 ^ k) (3 / 2) := by
  cas
```

### Properties and Relations

The alternating harmonic series has the sum $-\log 2$:

```lean
#cas [nsum k 1 ∞] ((-1)^k/k)
```

```lean
#cas [N 10] (-log 2)
```

In a proof the sum is written with the filter for sums in order:

```lean
example : |∑'[SummationFilter.conditional ℕ] k : ℕ, (-1 : ℝ) ^ k / (k + 1) - Real.log 2|
    < 1 / 10 ^ 8 := by
  cas
```

---

[[sum]] finds closed forms with $\pi$, which `nsum` gives as digits:

```lean
#cas [sum k 1 ∞] (1/k^2)
```

```lean
#cas [nsum k 1 ∞] (1/k^2)
```

### Possible Issues

The harmonic series diverges:

```lean error
#cas [nsum k 1 ∞] (1/k)
```

---

A power in a sum in the denominator:

```lean error
#cas [nsum k 1 ∞] (1/(2^k+1))
```

---

The constants in the summand are rational. Multiply the sum by $\pi$ afterwards:

```lean error
#cas [nsum k 1 ∞] (pi/k^2)
```

---

The first term has to be defined:

```lean error
#cas [nsum k 0 ∞] (1/k^2)
```

---

A false statement about a series is refuted:

```lean error
example : ∑' k : ℕ, (1 : ℝ) / k.factorial < 2.7 := by
  cas
```

### Neat Examples

Ramanujan’s series for $1/\pi$ adds about eight digits with each term. The terms of the sum have to be rational, so the square root stays outside. This is $9801/(2\sqrt2\,\pi)$:

```lean
#cas (digits := 40) [nsum k 0 ∞] (factorial (4*k)*(1103+26390*k)/(factorial k^4*396^(4*k)))
```

---

The sum of the reciprocals of the central binomial coefficients with alternating signs and $k^3$, times $5/2$, is $\zeta(3)$. Apéry used this series:

```lean
#cas [nsum k 1 ∞] (5/2*(-1)^(k+1)/(k^3*binomial (2*k) k))
```
