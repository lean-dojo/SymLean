+++
id = "number-theory"
kind = "guide"
title = "Number theory"
summary = "Divisors, congruences, digits and continued fractions, each with a theorem about Mathlib’s definitions, and with the optional Hex library prime factorizations and primality."
related_guides = ["algebra", "sums", "tactics"]
tutorials = ["first-hour", "proving"]
+++

In number theory the answers quickly get too big to check by hand, and that’s when I’m most tempted to trust a computer algebra system blindly. Here you don’t have to. You can work with divisors, congruences, digits, continued fractions and the usual combinatorial numbers, and each answer is a theorem about Mathlib’s definitions, such as `Nat.divisors`, `Nat.ModEq` or `Nat.digits`. Its proof checks the answer instead of trusting the search that found it.

::: commands
### Divisors and arithmetic functions
- divisors
- divisorSigma
- eulerPhi
### Modular arithmetic
- powerMod
- modularInverse
- chineseRemainder
- extendedGCD
- jacobiSymbol
### Digits and continued fractions
- integerDigits
- continuedFraction
- fromContinuedFraction
### Combinatorial numbers
- binomial
- factorial
- fibonacci
### Primes, with the Hex library
- primeQ
- factorInteger
- moebiusMu
:::

The *Sunzi Suanjing* asks for a number with the remainders 2, 3 and 2 on division by 3, 5 and 7. The answer is complete. The theorem says more than that 23 works: the solutions are exactly the numbers $23 + 105 k$:

```lean
#cas [chineseRemainder] ([2, 3, 2], [3, 5, 7])
```

A modular power with an exponent of 27 digits. The proof is repeated squaring, so it never builds the full power, and its size grows with the number of digits of the exponent:

```lean
#cas (powerMod 2 123456789123456789123456789 1000000007)
```

The divisor commands certify $n < 10^{12}$, `eulerPhi` counts up to $n \le 100000$ (with the optional [Hex library](guide:hex), up to the budget of Hex’s factor search), and `binomial`, `factorial` and `fibonacci` compute values of at most 10000 digits. `continuedFraction` takes rational numbers only, since an irrational number has an infinite expansion. `primeQ`, `factorInteger` and `moebiusMu` need primality certificates, which come from the optional [Hex library](guide:hex), and without it they refuse.
