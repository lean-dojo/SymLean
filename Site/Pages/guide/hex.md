+++
id = "hex"
kind = "guide"
title = "Hex"
summary = "The optional routes through Hex: irreducibility, determinants and primes in `cas`, factors over the rationals that are proved irreducible when Hex certifies every one, primality, and zeros of closed constants that need number fields, such as Cardano's identity."
related_guides = ["polynomials", "number-theory", "linear-algebra", "oracles"]
tutorials = ["trust"]
+++

[Hex](https://github.com/leanprover/hex) supplies verified exact algebra over the integers, rationals, finite fields and number fields. SymLean’s optional `CASHex` library uses it for factorization, irreducibility, determinants and primality certificates, and for the zero search of closed constants.

SymLean requires Hex’s release v0.14.0, which uses the same Lean and Mathlib as SymLean, but only with the option `-Khex=on`. Without it Lake neither fetches nor builds Hex, and no module of `CAS` imports `CASHex`. From your SymLean checkout:

```
lake -R -Khex=on build CASHex
```

::: table
Module | What it adds
`CASHex.Algebra` | the Hex route of bare [[cas]]: irreducibility, determinants and primality
`CASHex.Factor` | irreducible factors over `ℚ` for [[factor]], and the factorizer over `ℚ` of [[apart]], [[product]], [[rsolve]], [[dsolve]], [[inverseLaplace]], [[eigenvalues]], [[eigenvectors]] and rational [[integrate|integration]]
`CASHex.LinearAlgebra` | the Hex determinant of [[det]]
`CASHex.NumberTheory` | [[primeQ]], [[moebiusMu]] and [[factorInteger]], and [[eulerPhi]] from the factorization
`CASHex.Annihilator` | memberships for the zero search of closed constants, in [[sign]], [[round]], the exact values of [[N]] and bare [[cas]], from factorizations over number fields
:::

::: commands
### In proofs
- cas
### Factoring over the rationals
- factor
- apart
- integrate
- product
- rsolve
- dsolve
- inverseLaplace
- eigenvalues
- eigenvectors
### Numbers and matrices
- primeQ
- moebiusMu
- factorInteger
- eulerPhi
- det
### Closed constants
- sign
- round
### Settings
- options
:::

The examples below are quoted from `CASHex/Examples.lean` and `CASHex/Examples/Constant.lean`, which the Hex build compiles, and each one is checked by `#guard_msgs`, which pins its output, or by its theorem. With `import CASHex.Algebra`, bare `cas` proves that the AES polynomial is irreducible over `ZMod 2`, by a Rabin certificate that the kernel checks:

```lean quote=CASHex/Examples.lean
theorem irreducible_aes : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  cas
```

The proof uses only the three standard axioms:

```lean quote=CASHex/Examples.lean
#print axioms irreducible_aes
```

Factoring shows the difference best. Without Hex, [[factor|`#cas [factor]`]] splits off rational roots, perfect powers and homogeneous factors, so it leaves $x^4 + 4$ whole, although $x^4 + 4$ does factor over $\mathbb{Q}$. With `import CASHex.Factor`, the factors come with their irreducibility over $\mathbb{Q}$, proved in the kernel, whenever Hex certifies every one of them:

```lean quote=CASHex/Examples.lean
#cas [factor] (x ^ 4 + 4)
```

Primes work the same way. A prime is proved by Hex’s Pocklington certificate, which the kernel replays. This one is $2^{61} - 1$:

```lean quote=CASHex/Examples.lean
#cas (primeQ 2305843009213693951)
```

Closed constants are the last use. The zero search of [[sign|`#cas [sign]`]] and bare `cas` proves a constant is $0$ by putting its numerator, times a multiplier that it proves nonzero, in the ideal of the relations of its roots. When the relations over $\mathbb{Q}$ don’t suffice, `CASHex.Annihilator` factors them over number fields with Hex’s towers and proposes the multiplier and the cofactors. The zero search checks the membership and the sign of the multiplier, and the kernel checks the certificate. Cardano’s $\sqrt[3]{\sqrt5 + 2} - \sqrt[3]{\sqrt5 - 2} = 1$ is the example: over $\mathbb{Q}(\sqrt5)$, $u^3 - (\sqrt5 + 2)$ has the root $(1 + \sqrt5)/2$, and the other factor is the multiplier. Without Hex it is refused. Hex’s factorizations over number fields run in Lean’s interpreter, and pure code there doesn’t check heartbeats, so the provider bounds their size instead: it factors a relation only when its norm over $\mathbb{Q}$ has degree at most 36, and builds fields of degree at most 8 over $\mathbb{Q}$. A constant beyond these, such as $2^{1/12} - 4^{1/24}$, is refused with the bound it needs.

```lean quote=CASHex/Examples/Constant.lean
theorem cardano : (sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) = 1 := by
  cas
```

The Hex route of bare `cas` is kernel-only, because an optional library shouldn’t be where the trusted base grows. A proof that uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound` that the goal and its hypotheses don’t already use is rejected, and so is a proof with a hole. The `#cas` commands that call Hex state theorems that the kernel checks, as without Hex, and `bash scripts/audit.sh CAS CASHex` checks the axioms of every constant of `CASHex`. The Hex route of bare `cas` runs under the budget [[options|`cas.hexHeartbeats`]], and setting it to `0` turns the route off. The annihilator provider doesn’t use that budget. It has the bounds above instead, and it runs whenever `CASHex.Annihilator` is imported. Some of Hex’s packages are precompiled, so Lean loads them as shared libraries to elaborate a file that imports it. `lake build` and `lake lean ‹file›` pass them. A bare `lean` needs them from `.lake/build/ir/CASHex/Annihilator.setup.json`, with `--plugin` for each of its `plugins` and `--load-dynlib` for each of its `dynlibs`, and without them Lean aborts at the first zero search that reaches the provider.
