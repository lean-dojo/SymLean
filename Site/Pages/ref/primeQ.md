+++
id = "primeQ"
kind = "call"
title = "primeQ"
summary = "Whether a natural number is prime, with a theorem either way, through the optional Hex library."
calls = ["primeQ"]
see_also = ["cas", "jacobiSymbol", "factorInteger", "hex"]
guide = "number-theory"
+++

`#cas (primeQ ‹n›)` decides whether the natural number ‹n› is prime, with a theorem either way. A proof that a large number is prime needs a primality certificate, and for those SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex): a Pocklington certificate, which the kernel replays. With the optional library `CASHex` (the [Hex guide](guide:hex) shows how to build it) and `import CASHex.NumberTheory`, this proves that $2^{61} - 1$ is prime:

```lean quote=CASHex/Examples.lean
#cas (primeQ 2305843009213693951)
```

Without `CASHex` the call refuses:

```lean error
#cas (primeQ 97)
```

The other number theory calls, such as [[powerMod]] and [[jacobiSymbol]], don’t depend on Hex.
