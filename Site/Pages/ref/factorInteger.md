+++
id = "factorInteger"
kind = "mode"
title = "factorInteger"
summary = "The prime factorization of a natural number $n \\ge 2$ with a theorem about Mathlib’s `Nat.primeFactorsList`, through the optional Hex library."
forms = ["CAS.Command.casFactorIntegerCommand"]
see_also = ["divisors", "divisorSigma", "primeQ", "moebiusMu", "eulerPhi", "hex"]
+++

`#cas [factorInteger] ‹n›` gives the prime factorization of the natural number ‹n› ≥ 2 and proves `Nat.primeFactorsList ‹n› = [p₁, …, pₖ]`. That proof needs a primality certificate for every factor, and for those SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex). Hex finds the factors and a certificate that each one is prime, and the kernel checks the product and replays the certificates. With the optional library `CASHex` (the [Hex guide](guide:hex) shows how to build it) and `import CASHex.NumberTheory`:

```lean quote=CASHex/Examples.lean
#cas [factorInteger] 600851475143
```

Without `CASHex` the mode refuses:

```lean error
#cas [factorInteger] 360
```

[[divisors]], [[divisorSigma]] and [[eulerPhi]] work without a factorization.
