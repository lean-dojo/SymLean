+++
id = "moebiusMu"
kind = "call"
title = "moebiusMu"
summary = "The Möbius function of a positive natural number, from a factorization proved through the optional Hex library."
calls = ["moebiusMu"]
see_also = ["divisors", "eulerPhi", "factorInteger", "hex"]
guide = "number-theory"
+++

`#cas (moebiusMu ‹n›)` gives the Möbius function $\mu(n)$, which is $0$ when a square greater than $1$ divides ‹n› and $(-1)^k$ when ‹n› is a product of $k$ distinct primes. Computing it means factoring ‹n›, and a proof of the factorization needs primality certificates, for which SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex). With the optional library `CASHex` (the [Hex guide](guide:hex) shows how to build it) and `import CASHex.NumberTheory`:

```lean quote=CASHex/Examples.lean
#cas (moebiusMu 360)
```

Without `CASHex` the call refuses:

```lean error
#cas (moebiusMu 30)
```

[[divisors]] and [[eulerPhi]] work without a factorization.
