+++
id = "numerics"
kind = "guide"
title = "Numerics"
summary = "Digits, ranges, integrals, roots and eigenvalue bounds, each a proved enclosure, the signs, zeros and roundings of constants, and the tactic `cega` that proves numerical bounds."
related_guides = ["certificates", "calculus", "equations", "linear-algebra", "tactics"]
tutorials = ["first-hour", "trust"]
+++

Sooner or later a proof needs an actual number: some digits of a constant, the range of a function on a box, a definite integral, a root, or a bound on an eigenvalue. Every number here comes with a theorem. The printed digits are digits of the real value, and an enclosure holds at every point of its box, not at sample points. The arithmetic is exact rational interval arithmetic from [FloatLib](https://github.com/lean-dojo/FloatLib), so the error of finite precision is part of the bound, and there is no rounding left over for me to argue about.

::: commands
### Digits
- N
- nsum
### Constants
- sign
- round
### Ranges and extrema
- enclose
- maximize
- minimize
### Integrals, roots and differential equations
- nintegrate
- findRoot
- ndsolve
### Matrices
- eigenvalueBounds
### Bounds in proofs
- cega
- cega-using
- cega-query
### Settings
- options
:::

Fifty digits of $\pi$, each one proved. The theorem puts $\pi$ between the printed decimal and the next one up:

```lean
#cas [N 50] (pi)
```

Digits can’t settle everything. $e^{\pi\sqrt{163}}$ lies within $7.5 \cdot 10^{-13}$ of the integer $640320^3 + 744$, and $\sqrt{5 + 2\sqrt6} - (\sqrt2 + \sqrt3)$ is exactly $0$, which no number of digits proves. `#cas [sign]` gives the sign of a closed constant, an expression in rationals, $\pi$, $e$, roots, `exp`, `log` and real powers without variables, together with a theorem. For a value that isn’t $0$, it doubles the precision of an enclosure until the enclosure excludes $0$, and the kernel checks the last one. Ramanujan’s constant needs 118 bits:

```lean
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))
```

An enclosure of positive width never proves that a value is $0$, so for a value that may be $0$ the command looks for an algebraic proof instead. It collects the relations among the roots, logarithms and exponentials of the expression and finds a multiplier that writes the expression in terms of them, which the kernel checks:

```lean
#cas [sign] (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))
```

The multiplier is a product of conjugates, each removing one root. When the root removed first leads nowhere, the search goes back and tries the others. The order in which you write the terms doesn’t matter: $4^{1/6} - 2^{1/3}$ and $2^{1/3} - 4^{1/6}$ are proved $0$ by the same certificate. Exponents can be large, up to 10000 for the power of a single term, so $\sqrt2^{1000} = 2^{500}$ is proved too.

The idea is Richardson’s zero test, and Johansson’s Calcium computes with such constants in a similar way, in C and outside a proof assistant. Richardson’s test always ends if Schanuel’s conjecture holds, which is his theorem and not a Lean theorem in SymLean; the search here has budgets instead, and refuses a zero it doesn’t find within them. OpenAI’s openai/math repository states a [Lean proof of Schanuel’s conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15), which is their claim: SymLean doesn’t import it, and we haven’t checked it. With the optional [Hex library](guide:hex), the search also factors the relations over number fields, which proves Cardano’s $\sqrt[3]{\sqrt5 + 2} - \sqrt[3]{\sqrt5 - 2} = 1$.

`#cas [round binary64]` gives the correctly rounded float of a closed constant and proves it against FloatLib’s rounding, in any IEEE binary format and each of the six directions. On a value exactly halfway between two floats, doubling the precision alone may never decide the rounding, so the command proves that the value is the midpoint and rounds the tie, here to $1$:

```lean
#cas [round binary64] (exp (log (1 + 2^(-53))))
```

`cas` proves the same goals inside a proof: an order or an equality between closed constants, and a rounding `Model.roundReal fmt mode x = Model.ofNatBits w`. A value closer to $0$, or to a rounding boundary, than the last precision resolves, 1888 bits under the default `cas.constant.maxBits` of 2048, is refused with its last enclosure, unless the algebraic search above proves that it’s exactly there, possibly after rewriting a degenerate node such as $\log 0$ by the value that Lean’s total functions give it. For a zero, `#cas [sign]` and `cas` also try the identities of `cas`, which prove $\sin^2 1 + \cos^2 1 = 1$. [[sign]] and [[round]] list what is in reach.

The same arithmetic proves bounds inside a proof. A bound like the one below is obvious from a plot and tedious to prove by hand. Here `cega` reads the box $[0, 1]$ from the hypothesis and proves $e^x \le 2.72$ on it, which is tight, since $e \approx 2.71828$:

```lean
example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : Real.exp x ≤ 2.72 := by
  cega
```

An enclosure is always valid, but it isn’t always tight, and `(depth := n)` lets `cega` bisect the box when you need a closer bound. A box has rational endpoints and at most 8 coordinates by default, and every subexpression has to be defined on all of it: denominators stay away from zero and the arguments of `log` stay positive. `cega` needs rational bounds on every variable among the hypotheses. When a bound is false, or true but out of reach of the enclosures, it refuses, and the message proposes the next call to try. Every check stays in the kernel unless you turn on `cega.nativeCertificates`, which also trusts Lean’s compiler. The [trust tutorial](tutorial:trust) goes through what that adds to the trusted base. The enclosures are computed with exact rationals, and `cega [use_floats]` computes them with IEEE floats instead, in binary64 or in the format you name. [Certificates](guide:certificates#arithmetic) says what changes and what doesn’t.

One note on reading the theorems: Lean prints a decimal that has zeros right after the point as an integer with a power of ten, so 0.011437 appears as `11437e-6` and 0.000001 as `1e-6`.
