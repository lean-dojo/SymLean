+++
id = "sign"
kind = "mode"
title = "sign"
summary = "The sign of a closed real expression, positive, negative or zero, with a theorem that it is right."
forms = ["CAS.Command.casSignCommand"]
see_also = ["N", "round", "enclose", "cas", "cega", "options"]
guide = "numerics"
+++

::: usage
`#cas [sign] ‹e›`
: decides whether the closed real expression ‹e› is positive, negative or zero, with a theorem that says so.
:::

`sign` answers `positive`, `negative` or `zero` and proves it. The theorem is $0 < e$, $e < 0$ or $e = 0$, and for a difference $a - b$ it is $b < a$, $a < b$ or $a = b$. It is about Mathlib's real functions, such as `Real.pi`, `Real.exp`, `Real.log` and `Real.sqrt`, and Lean's kernel checks its proof. For $e^{\pi\sqrt{163}} - (640320^3 + 744)$ the theorem is $e^{\pi\sqrt{163}} < 640320^3 + 744$, although the two sides differ by less than $10^{-12}$.

A nonzero sign comes from an interval that encloses the value and excludes $0$. A value that the interval arithmetic computes exactly, such as $\sin 0$ or $\arccos 1$, has the interval $[0, 0]$, which proves the zero. No interval of positive width shows that a value is $0$, so any other zero comes from an algebraic certificate: relations among the roots, logarithms and exponentials of ‹e›, and a multiplier that puts its numerator in the ideal they generate.

## Details and Options

- ‹e› has no variables and uses the grammar of [[N]]: rational arithmetic, integer powers, `sqrt`, `exp`, `log`, the trigonometric functions and their inverses, the hyperbolic functions, real powers with a positive base, and the constants `pi` (or `π`) and `E`.
- The sign is read from an interval that encloses the value. `sign` tries 59, 118 and 236 bits in turn and stops at the first interval that excludes $0$. A value that none of the three separates from $0$ goes to the zero search, and only when that search doesn't prove it $0$ does `sign` go on to 472, 944 and 1888 bits. The report gives that interval, with five significant digits at each end, and the bits it took.
- The option `cas.constant.maxBits`, 2048 unless you set it, is the largest working precision of these intervals, before and after the zero search.
- A real power $a^b$ is enclosed as $e^{b \log a}$, which needs $a$ certified positive. A precision at which a base, the argument of a logarithm or a divisor is not certified gives no interval, and `sign` goes on in the same order: to the next precision, and after the third to the zero search.
- At each precision, an exponential $e^x$ or a power $a^n$ whose logarithm, $x$ or $n \log |a|$, may exceed $16$ times `cas.constant.maxBits` in absolute value, $32768$ unless you set it, is refused before its interval is computed: its value has about $1.44$ times as many binary digits before or after the point. The rule applies inside a moderate value such as $1 - e^{-50000}$ too, and doesn't check a power of an interval that contains $0$.
- The zero search starts from the relations $(\sqrt a)^2 = a$ and $(a^{p/q})^q = a^p$ of the square roots and rational powers whose radicand or base is certified positive. It reduces the numerator of ‹e› by a Gröbner basis of these relations and multiplies what is left by conjugates until nothing is left, each conjugate removing one root. The kernel checks each step and the sign of each multiplier, and the report gives the size of the certificate. This proves $\sqrt{5 + 2\sqrt6} = \sqrt2 + \sqrt3$ and $\sqrt2\,\sqrt8 = 4$.
- When these relations don't suffice, the search adds relations $\prod u_i^{k_i} = \prod u_j^{-k_j}$ between the roots, with integers $k_i$ of absolute value at most 4 on at most 3 roots, and proves each one the same way. Ramanujan's $\sqrt[3]{\sqrt[3]{2} - 1} = \sqrt[3]{1/9} - \sqrt[3]{2/9} + \sqrt[3]{4/9}$ goes through this way, from $\sqrt[3]{2/9} = \sqrt[3]{2}\,\sqrt[3]{1/9}$ and $\sqrt[3]{4/9} = \sqrt[3]{2}^2\,\sqrt[3]{1/9}$. The search also identifies $f(a)$ with $f(b)$, for $f$ a function of the grammar, when it proves $a = b$, as in $e^{\sqrt2\sqrt2} = e^2$ and $e^{\sqrt{5 + 2\sqrt6}} = e^{\sqrt2 + \sqrt3}$.
- It uses the functional equations of $\exp$ and $\log$ the same way. Each atom gives a pair $e^x = y$: $e^u$ itself, $e = e^1$, $e^{\log a} = a$ for $\log a$, and $e^{b \log a} = a^b$ for a real power $a^b$ whose exponent $b$ has no rational value, with $a$ certified positive. For a relation $\sum k_i x_i = 0$ between these $x$ that the enclosures allow, the search proves $\sum k_i x_i = 0$ or $\prod y_i^{k_i} = \prod y_j^{-k_j}$ and adds the other, as in $\log 6 = \log 2 + \log 3$, $(e^{\sqrt3})^2 = e^{\sqrt{12}}$ and $e^{\pi e} = (e^\pi)^e$.
- A package can propose more relations with `@[cas_route relation]`, and a multiplier with cofactors that put the numerator in the ideal of the relations with `@[cas_route annihilator]`. The search checks every proposal before it uses it, so a provider is trusted for nothing. SymLean registers no annihilator. The optional [Hex library](guide:hex) registers one, `CASHex.Annihilator`, which factors the relations over number fields and proves Cardano's $\sqrt[3]{\sqrt5 + 2} - \sqrt[3]{\sqrt5 - 2} = 1$.
- The search follows Richardson's zero test, which always ends if Schanuel's conjecture holds. This one has budgets instead, and it refuses what it doesn't find within them, with the last interval and the reason. The [numerics guide](guide:numerics) says more.
- Within these budgets, a zero that needs another relation, such as Machin's $4 \arctan(1/5) - \arctan(1/239) = \pi/4$, is refused, and so is a value closer to $0$ than the largest precision resolves. So is a zero that the products with conjugates don't reach, such as Cardano's identity without Hex, and one that needs a conjugate or a certificate of more than 400 terms, such as $(\sqrt2 + \sqrt3)^{40} = (5 + 2\sqrt2\sqrt3)^{20}$.
- Large exponents are in reach. The certificate computes a power by repeated squaring wherever that takes fewer products than repeated multiplication, a relation such as $(\sqrt2)^2 = 2$ is raised to a power in one step, and positive $p$ and $s$ with $p^k = s^k$ are equal, so $\sqrt2^{1000} = 2^{500}$ and $4^{1/6000} = 8^{1/9000}$ each check in under a second. Before it starts, the search refuses an expression with an exponent above 10000, a natural power or the numerator or the denominator of a rational exponent, since the intervals of such a power take too long to compute.
- It refuses a sum raised to a power above 120, such as $(1 + \sqrt2)^{200}$, since a power of a sum has many terms and the check of this one would take over a minute and 10 GB of memory. It also refuses an expression whose polynomial over its atoms may have more than 600 terms, such as $(\sqrt2 + \sqrt3 + \sqrt5 + \sqrt7)^{30}$, with 5456.
- The order of the terms doesn't matter. The search puts the roots in an order of its own, so $4^{1/6} - 2^{1/3} = 0$ and $2^{1/3} - 4^{1/6} = 0$ get the same certificate. When the root it removes first leads nowhere, it goes back and tries the others, within a budget (`Search.maxWork`).
- When neither search answers, `sign` rewrites a degenerate node by the value that Lean's total functions give it: $x/0 = 0$, $\log 0 = 0$, $\log(-b) = \log b$, $\sqrt b = 0$ for $b \le 0$, a real power $b^c$ whose exponent is an integer $n$ and whose base is not certified positive is $b^n$, $0^c = 0$ for $c \ne 0$, and $b^0 = 1$. The guard, such as the divisor, gets its sign from the same searches, and the rewritten expression is answered in turn, with one rewrite for each degenerate node and guards up to 4 rewrites deep. The report lists the rewrites with the Mathlib lemmas that give them, and the kernel checks the guards, the values and the last certificate. So $1/(\sqrt2\sqrt2 - 2) + 1 = 1$ by `div_zero`, and $\log(-2) = \log 2$ by `Real.log_neg_eq_log`.
- When the rewrites give no answer either, `sign` tries the identity path: the checked normalizer of the identity routes of [[cas]] reduces ‹e› to $0$, the kernel checks that run, and the sign search certifies each condition the run records, such as a divisor that is not $0$. This proves $\sin^2 1 + \cos^2 1 = 1$ and $(1 - \cos^2 1)/\sin 1 = \sin 1$, whose atoms the zero search doesn't relate. Heartbeats don't interrupt the kernel's run of the normalizer, so the path takes no expression with an exponent above 12 or with a node whose polynomial over its atoms may have more than 12 terms, and the refusal says which bound it hit.
- Bare [[cas]] proves $a < b$, $a \le b$, $a > b$, $a \ge b$, $a \ne b$ and $a = b$ between closed real terms of this grammar, not all rational, with the same searches, and proves $a \le b$ and $a \ge b$ that hold with equality by the zero search, the rewrites or the identity path. It leaves a goal with a cast such as `((2 : ℕ) : ℝ)` to its other routes. A goal that the search shows false makes `cas` fail with "this goal is false" and the statement it proved when every local is a local definition; otherwise `cas` goes on to its other routes.

## Examples

### Basic Examples

The near-integer $e^{\pi\sqrt{163}}$ is below $640320^3 + 744$:

```lean
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))
```

---

A constant on its own gets $0 < e$ or $e < 0$:

```lean
#cas [sign] (log 2)
```

---

A nested square root that denests, with the theorem $\sqrt{5 + 2\sqrt6} = \sqrt2 + \sqrt3$:

```lean
#cas [sign] (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))
```

### Scope

Near misses: $e^\pi - \pi$ is just below $20$, and $355/113$ is just above $\pi$:

```lean
#cas [sign] (exp pi - pi - 20)
```

```lean
#cas [sign] (pi - 355/113)
```

---

A real power, and a square root that differs from $1$ by about $5 \times 10^{-31}$:

```lean
#cas [sign] (exp pi - pi ^ E)
```

```lean
#cas [sign] (sqrt (1 + 1/10^30) - 1)
```

---

Zeros that need relations between logarithms, from $6 = 2 \cdot 3$ and $(1 + \sqrt2)(\sqrt2 - 1) = 1$:

```lean
#cas [sign] (log 6 - log 2 - log 3)
```

```lean
#cas [sign] (log (1 + sqrt 2) + log (sqrt 2 - 1))
```

---

Ramanujan's denesting of $\sqrt[3]{\sqrt[3]{2} - 1}$, which needs two relations between the cube roots:

```lean
#cas [sign] ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))
```

---

The same root written with two exponents, in either order of the terms:

```lean
#cas [sign] (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))
```

```lean
#cas [sign] (4 ^ (1/6 : ℝ) - 2 ^ (1/3 : ℝ))
```

---

A large power of a root, and two roots with large denominators:

```lean
#cas [sign] (sqrt 2 ^ 1000 - 2 ^ 500)
```

```lean
#cas [sign] (4 ^ (1/6000 : ℝ) - 8 ^ (1/9000 : ℝ))
```

---

A logarithm of $0$, which Lean defines as $0$:

```lean
#cas [sign] (log (sqrt 2 * sqrt 2 - 2) + 1 - 1)
```

---

The atoms $\sin 1$ and $\cos 1$ have no relation for the zero search, and the identity path proves the zero:

```lean
#cas [sign] (sin 1 ^ 2 + cos 1 ^ 2 - 1)
```

### Applications

The same search proves order relations in a proof. Only the three standard axioms are used:

```lean
theorem exp_pi_sqrt_163_lt : Real.exp (Real.pi * Real.sqrt 163) < 640320 ^ 3 + 744 := by
  cas

#print axioms exp_pi_sqrt_163_lt
```

```lean
example : Real.exp Real.pi ≠ 23 := by
  cas
```

```lean
example : Real.sqrt (3 + 2 * Real.sqrt 2) - Real.sqrt (3 - 2 * Real.sqrt 2) = 2 := by
  cas
```

### Properties and Relations

[[N]] proves digits instead of a sign. Its first 18 digits of $e^{\pi\sqrt{163}}$ imply the same inequality:

```lean
#cas [N 18] (exp (pi * sqrt 163))
```

### Possible Issues

`sign` evaluates closed expressions only:

```lean error
#cas [sign] (x - 1)
```

---

A value closer to $0$ than the largest precision resolves is refused, and the message names the option to raise:

```lean error
set_option cas.constant.maxBits 64 in
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))
```

---

A zero that needs a relation between arctangents is refused, with the last interval:

```lean error
#cas [sign] (4 * atan (1/5) - atan (1/239) - pi / 4)
```

---

Cardano's identity is refused without the [Hex library](guide:hex). Once a conjugate has removed one cube root, the other occurs in three different powers, and no conjugate removes it:

```lean error
#cas [sign] ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1)
```

---

A real power of a negative base has no interval, and the zero search refuses it unless the zero does not depend on its value, as in $(-8)^{1/3} - (-8)^{1/3}$. `Real.rpow` of a negative base is $e^{b \log |a|} \cos(\pi b)$ (`Real.rpow_def_of_neg`), which `sign` does not use:

```lean error
#cas [sign] ((-2) ^ pi)
```

---

An exponential of a huge argument is refused before its interval is computed. $e^{e^{20}}$ has about 700 million binary digits:

```lean error
#cas [sign] (exp (exp 20))
```

---

A false goal makes `cas` fail, with the statement it proved:

```lean error
example : 640320 ^ 3 + 744 < Real.exp (Real.pi * Real.sqrt 163) := by
  cas
```
