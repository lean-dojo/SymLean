+++
id = "findRoot"
kind = "mode"
title = "findRoot"
summary = "A certified simple root of an equation in an interval, or of a system in a box, to a chosen number of decimals, with a uniqueness theorem."
forms = ["CAS.Command.casFindRootCommand", "CAS.Command.casFindRootSystemCommand"]
see_also = ["roots", "solve", "linearSolve", "enclose", "N", "cas"]
guide = "equations"
tutorials = ["proving"]
+++

::: usage
`#cas [findRoot ‹x› in [‹a›, ‹b›]] ‹f›`
: finds a simple root of ‹f› in $[a, b]$, prints it with 10 decimal places, and proves that an interval around the printed value, of half-width at most $10^{-10}$, contains exactly one root. ‹f› is an expression or an equation `‹g› = ‹h›`.
`#cas [findRoot ‹x› in [‹a›, ‹b›], ‹y› in [‹c›, ‹d›], …] (‹e₁› ∧ ‹e₂› ∧ …)`
: finds a common solution of as many equations as unknowns, and proves that exactly one solution has every coordinate within $10^{-10}$ of the printed one.
`#cas (digits := ‹d›) [findRoot …] …`
: the same with ‹d› decimal places, from 1 to 30.
:::

For an equation such as $\cos x = x$ I don’t need a formula. I need a root I can trust, in an interval I chose, and that is what `findRoot` gives you.

The search is simple. SymLean samples ‹f› at 65 equally spaced points of the interval and narrows the first sign change from the left by bisection. The check is the part that matters. The kernel verifies opposite signs at the two ends of a small interval, and an enclosure of the derivative that has one sign on it, so the interval holds exactly one root. The sign change alone would only give existence, and the derivative is what gives uniqueness.

For a system there is no sign change to look for. The search is Newton’s method from the centers of a grid of cells in the box, and the check is an approximate inverse $R$ of the Jacobian. When $R$ is good on the whole cube of half-width $10^{-d}$ around the printed point, and the residual there is small, the cube holds exactly one solution.

## Details and Options

- For the printed `x = m ± 10^-d`, the theorem is `∃! x, x ∈ Set.Icc lo hi ∧ f x = 0`, where $[lo, hi]$ is $[m - 10^{-d}, m + 10^{-d}]$ clipped to the bracket of the sign change. For an equation `g = h` the statement is `g x = h x`.
- For a system with the printed point $m$, the theorem is `∃! x : Fin n → ℝ, (∀ i, |x i - m i| ≤ 1 / 10 ^ d) ∧ e₁ ∧ … ∧ eₙ`, with `x 0`, `x 1`, … for the unknowns in the order of the brackets. The kernel checks that every row sum of $\lvert I - R J \rvert$ is at most $q < 1$ for the Jacobian $J$ on the cube, and that $\lVert R f(m) \rVert \le (1 - q) 10^{-d}$ in the maximum norm. This is Krawczyk’s test, and the bound on the error is the one in [Certificates](guide:certificates#residuals).
- For a system the box says where to search: the theorem is about the printed point, and the box may hold other solutions. The grid has at most 256 cells, and Newton’s method starts from the 24 with the smallest residuals. A solution where the Jacobian is singular is refused. On an x86-64 Linux server the kernel takes 0.2 s for the system in two unknowns below and 0.7 s for the one in four.
- The endpoints $a < b$ are closed rational expressions, such as `-1`, `3/2` or `10^200`. ‹f› is an expression or an equation in ‹x› alone, in the calculator grammar of [[N]].
- A root where the derivative vanishes and a sign change across a pole are refused. Two roots between the same two sample points show no sign change and are not found. A root at an end of $[a, b]$ needs a wider interval, because the certificate has a sign on both sides of the root. `log` and `sqrt` are evaluated only at positive arguments. Sample points where such an argument is 0 or less are skipped, so $[a, b]$ may contain them away from the root. A sign change across such points is refused, even where Mathlib’s total functions have a root.
- `(digits := d)` is the number of decimal places, from 1 to 30, by default 10.
- In a proof, [[cas]] proves that a root lies between two rational bounds, such as `∃ x : ℝ, Real.cos x = x ∧ 0.739 < x ∧ x < 0.74`, and that it is unique in an interval where the derivative has one sign.
- With `CASOracle.Numeric` imported, `#cas [nsolve x in [a, b], oracle := sympy] (g = h)` asks an external system for the roots in the interval. Lean proves that a root lies within $10^{-d}$ of each decimal with $d$ places, and does not check that the root is simple or that the list is complete. See [[oracle]].

## Examples

### Basic Examples

The root of $\cos x = x$, with the theorem that it is the only one within $10^{-10}$ of the printed value:

```lean
#cas [findRoot x in [0, 1]] (cos x = x)
```

---

An expression stands for the equation $f = 0$:

```lean
#cas [findRoot x in [1, 2]] (x^2 - 2)
```

### Scope

A logarithm, on an interval of positive numbers:

```lean
#cas [findRoot x in [1, 3]] (log x + x - 2)
```

---

The root of $\sin x$ between 2 and 4 is $\pi$:

```lean
#cas [findRoot x in [2, 4]] (sin x)
```

---

The interval may be wide, with a large endpoint:

```lean
#cas [findRoot x in [0, 10^200]] (x - 1)
```

---

Two equations in two unknowns. Each unknown gets an interval, and the equations are joined by `∧`:

```lean
#cas [findRoot x in [0, 1], y in [0, 1]] (cos x = y ∧ sin y = x)
```

---

Four unknowns. An expression alone stands for the equation $f = 0$ here too:

```lean
#cas [findRoot x in [0, 1], y in [0, 1], z in [0, 1], w in [0, 1]]
  (x + y + z + w - 1 ∧ x = y * exp w ∧ z = sin x ∧ w = x * y)
```

### Options

`(digits := 20)` gives 20 decimal places, here of $\log 3$:

```lean
#cas (digits := 20) [findRoot x in [0, 2]] (exp x - 3)
```

---

At most 30 places:

```lean
#cas (digits := 30) [findRoot x in [1, 2]] (x^2 - 2)
```

### Applications

Bounds on the root in a proof. `cas` proves them, and only the three standard axioms are used:

```lean
theorem findRoot_cos : ∃ x : ℝ, Real.cos x = x ∧ 0.739 < x ∧ x < 0.74 := by
  cas

#print axioms findRoot_cos
```

---

Uniqueness on the whole interval needs a derivative of one sign on it, and $-\sin x - 1 < 0$ on $[0, 1]$:

```lean
example : ∃! x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ Real.cos x = x := by cas
```

### Properties and Relations

For a polynomial, [[roots]] finds every real root at once, here both square roots of 2:

```lean
#cas (digits := 40) [roots x] (x^2 = 2)
```

### Possible Issues

A double root does not change sign. Find the root of the derivative, or use [[roots]] for a polynomial:

```lean error
#cas [findRoot x in [-1, 1]] (x^2)
```

---

At a triple root the derivative vanishes too, and the sign near the root cannot be decided:

```lean error
#cas [findRoot x in [-1, 1]] (x^3)
```

---

$1/(x - 1)$ changes sign at its pole and has no root. Choose an interval without poles:

```lean error
#cas [findRoot x in [0, 2]] (1 / (x - 1))
```

---

A system needs as many equations as unknowns. The circle alone has a curve of solutions:

```lean error
#cas [findRoot x in [-1, 2], y in [-1, 2]] (x^2 + y^2 = 1)
```

---

The Jacobian is singular at $(0, 0)$, the only solution of this system, so there is no certificate:

```lean error
#cas [findRoot x in [-1, 2], y in [-1, 2]] (x^2 + y^2 = 0 ∧ x = y)
```

---

[[cas]] proves goals about one unknown, and not the statement printed for a system.

### Neat Examples

The omega constant, the root of $x e^x = 1$:

```lean
#cas [findRoot x in [0, 1]] (x * exp x - 1)
```

---

The same root as a goal:

```lean
example : ∃ x ∈ Set.Icc (0 : ℝ) 1, x * Real.exp x = 1 := by cas
```
