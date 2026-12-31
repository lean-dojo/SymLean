+++
id = "minimize"
kind = "mode"
title = "minimize"
summary = "The minimum of a polynomial on the real line or on an interval, and of a quadratic or linear function of several unknowns with parameters, under linear equations and inequalities, with a theorem."
forms = ["CAS.Command.casMinimizeCommand", "CAS.Command.casMinimizeInCommand", "CAS.Command.casMinimizeSeveralCommand"]
see_also = ["maximize", "fit", "leastSquares", "derive", "roots", "reduce", "enclose", "cega"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [minimize ‹x›] ‹p›`
: gives the global minimum of the polynomial ‹p›, as an exact value when a rational point attains it and otherwise as a certified enclosure, and proves that no value of ‹p› is smaller.
`#cas [minimize ‹x› in [‹a›, ‹b›]] ‹p›`
: gives the minimum of ‹p› on the closed interval $[a, b]$ with rational endpoints $a < b$, with a point of the interval that attains it or comes within the enclosure.
`#cas (digits := ‹d›) [minimize ‹x›] ‹p›`
: the same with an enclosure of width at most $2 \cdot 10^{-d}$, for ‹d› from 1 to 6. The interval form takes ‹d› too.
`#cas [minimize ‹x› ‹y›, …] ‹q›`
: gives the minimum of a quadratic function of several unknowns, with all points where it is attained. Further parts are linear constraints, such as `x + y = 1` and `0 ≤ x`, and assumptions on the parameters, such as `0 < a`.
:::

`minimize` looks for the smallest value of a polynomial and proves that nothing goes below it. When a rational point attains the minimum, the answer is exact, and the theorem says $m \le p(x)$ for every real $x$, and $p(x_0) = m$.

Often the minimizer is irrational, as for $x^4 - x$, whose minimizer is $4^{-1/3}$. Then the answer is an enclosure $[lo, hi]$ of the minimum, and the theorem says $lo \le p(x)$ for every $x$, and $p(x_1) \le hi$ at a rational point $x_1$ near the minimizer. What it bounds is the value of the minimum, not the position of the minimizer.

For a quadratic function there is a formula, also with several unknowns, symbolic coefficients and linear constraints. Completing squares finds it, and the answer contains all minimizers. When there is no minimum, you get a line on which the function goes to $-\infty$, with a proof.

The constraints can be inequalities too. Then `minimize` solves linear programs, where $q$ is linear, and quadratic programs, and $q$ need not be convex. The answer is exact, and with parameters it has one formula for each case.

## Details and Options

- ‹p› is a polynomial in ‹x› with rational coefficients and no other variable, or a function of degree at most 2 in ‹x›, whose coefficients can have parameters and numbers such as `pi`.
- For a quadratic function $q$ of ‹x›, ‹y›, … the theorem is $m \le q \wedge (q = m \leftrightarrow x = s \wedge y = t)$, for all values that satisfy the constraints. When there are equations as constraints, the theorem also says that a point satisfies them and attains $m$. Without a minimum it is $\forall B,\; \exists x\, y,\; q < B$. The conditions on the parameters are printed under `Conditions`; they are sufficient, and sometimes stronger than necessary.
- With inequalities between the unknowns the theorem is $(\forall x\, y,\; C \to m \le q \wedge (q = m \leftrightarrow p)) \wedge \exists x\, y,\; C \wedge q = m$, where $C$ are the constraints and $p$ lists the minimizers, joined by “or”. For a strict inequality that leaves out the minimizers it says $m < q$ and that $q < m + \varepsilon$ is possible for every $\varepsilon > 0$. When the constraints contradict each other, it says that.
- A convex function is minimized with the multipliers of its active constraints, and the proof is the identity $q - m = \sum \lambda_i g_i + \text{squares}$ with $\lambda_i \ge 0$. Where the function is not convex, its minimum is on the boundary, and the search goes through the faces, at most 400. For $n$ unknowns in a box there can be $3^n$ of them.
- Constraints such as `x = a, x = b` need an equation between the parameters, here $a = b$. It is one case of the answer, and in the other case, $a \ne b$, the report proves that no point satisfies the constraints.
- With parameters there can be up to 8 cases. `minimize` tries to prove that they cover all values that the assumptions allow, and says so in the output when it can't.
- The exact theorem is $(\forall x,\; m \le p) \wedge p(x_0) = m$, and the enclosure theorem is $(\forall x,\; lo \le p) \wedge p(x_1) \le hi$. Lean writes the value at the point as `(fun x ↦ p) x₀`.
- The candidates are the real roots of the derivative $p'$. The bound comes from the sign certificate that [[cas]] uses for $p - m \ge 0$, and the value at the point from `norm_num`.
- A polynomial of odd degree, or of positive even degree with a negative leading coefficient, is unbounded below and is refused. On a closed interval every polynomial has a minimum.
- On $[a, b]$ the theorem is $(\forall x \in [a, b],\; m \le p) \wedge x_0 \in [a, b] \wedge p(x_0) = m$, stated with `Set.Icc a b`, or its enclosure form with a witness $x_1$ in the interval.
- `(digits := d)` makes the enclosure at most $2 \cdot 10^{-d}$ wide, for $d$ from 1 to 6, by default 3. More digits make the sign certificate slower.
- [[maximize]] is `minimize` of $-p$. In a proof, [[cas]] proves the bound $\forall x,\; m \le p$, and [[cega]] proves bounds on an interval for functions other than polynomials.

## Examples

### Basic Examples

A quadratic, with an exact minimum at a rational point:

```lean
#cas [minimize x] (x^2 - 2*x + 4)
```

---

The minimizer of $x^4 - x$ is $4^{-1/3}$, so the minimum is enclosed:

```lean
#cas [minimize x] (x^4 - x)
```

---

The minimum on an interval:

```lean
#cas [minimize x in [0, 2]] (x^2 - 2*x)
```

### Scope

A quartic with a rational minimizer and a rational minimum:

```lean
#cas [minimize x] (x^4 - x^3)
```

---

A quartic with two local minima. The global one is at an irrational point:

```lean
#cas [minimize x] (x^4 - 3*x^2 + x)
```

---

On an interval, the candidates are the critical points inside and the two endpoints:

```lean
#cas [minimize x in [-1, 2]] (x^3 - 3*x)
```

```lean
#cas [minimize x in [1, 2]] (x)
```

---

A polynomial of odd degree has a minimum on a closed interval, here at $\sqrt{2/3}$:

```lean
#cas [minimize x in [0, 2]] (x^3 - 2*x)
```

---

Rational endpoints:

```lean
#cas [minimize x in [1/2, 3/2]] (x^5 - 5*x)
```

Two unknowns:

```lean
#cas [minimize x y] (x^2 + x*y + y^2 - 3*x)
```

---

A linear constraint with a parameter:

```lean
#cas [minimize x y, x + y = s] (x^2 + y^2)
```

---

The vertex of a parabola, with the condition that it opens upwards:

```lean
#cas [minimize x] (a*x^2 + b*x + c)
```

---

The minimizers can form a line:

```lean
#cas [minimize x y] ((x + y - 1)^2)
```

---

Inequalities between the unknowns. The minimum is at a corner here, and without $x \ge 2/3$ it is $1/2$:

```lean
#cas [minimize x y, x + y ≥ 1, x ≥ 2/3] (x^2 + y^2)
```

---

A function that is not convex, with two minimizers:

```lean
#cas [minimize x y, -1 ≤ y, y ≤ 1] (x^2 + x*y - y^2)
```

---

A parameter in the function. The answer has a case for each side of $a = l$:

```lean
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)
```

### Options

`(digits := 4)` makes the enclosure at most $2 \cdot 10^{-4}$ wide:

```lean
#cas (digits := 4) [minimize x] (x^4 - x)
```

### Applications

The bound in a proof. `cas` proves it, and only the three standard axioms are used:

```lean
theorem minimize_quadratic : ∀ x : ℝ, 3 ≤ x ^ 2 - 2 * x + 4 := by
  cas

#print axioms minimize_quadratic
```

---

The exact minimum of $x^4 - x^3$ is a sharp bound:

```lean
example : ∀ x : ℝ, (-27 : ℝ) / 256 ≤ x ^ 4 - x ^ 3 := by cas
```

The shares $u$ and $v$ of two assets with standard deviations $s$, $t$ and correlation $r$ for which the variance of the portfolio is smallest:

```lean
#cas [minimize u v, u + v = 1, 0 < s, 0 < t, -1 < r, r < 1] (s^2*u^2 + 2*r*s*t*u*v + t^2*v^2)
```

---

The line $a + bx$ whose largest distance $t$ from the points $(0, 0)$, $(1, 1)$ and $(2, 4)$ is smallest is a linear program:

```lean
#cas [minimize a b t, a ≤ t, -a ≤ t, a + b - 1 ≤ t, 1 - a - b ≤ t, a + 2*b - 4 ≤ t, 4 - a - 2*b ≤ t] (t)
```

---

The line $w x + v y + b = 0$ that separates $(1, 0)$, $(2, 1)$ from $(0, 1)$, $(-1, -2)$ with the largest margin:

```lean
#cas [minimize w v b, w + b ≥ 1, 2*w + v + b ≥ 1, -v - b ≥ 1, w + 2*v - b ≥ 1] ((w^2 + v^2)/2)
```

---

[[cas]] proves inequalities whose difference is quadratic in several variables. It finds the minimum of the difference and checks its sign:

```lean
example (a b c : ℝ) : a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by cas
```

```lean
example (x y : ℝ) (h : 2 * x + 3 * y = 5) : 25 / 13 ≤ x ^ 2 + y ^ 2 := by cas
```

```lean
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : x * y ≤ 1 / 4 := by cas
```

### Properties and Relations

The minimizer $3/4$ is a root of the derivative:

```lean
#cas [derive x] (x^4 - x^3)
```

---

[[maximize]] of $-p$ gives the same point:

```lean
#cas [maximize x] (x^3 - x^4)
```

---

The library [lp](https://github.com/leanprover/lp) has tactics for linear programs with rational data. They call an external solver and prove a bound. `minimize` needs no other program, and it also gives the minimizers, for quadratic functions and with parameters.

### Possible Issues

A polynomial of odd degree has no global minimum:

```lean error
#cas [minimize x] (x^3 - x)
```

On a closed interval it has one:

```lean
#cas [minimize x in [-1, 1]] (x^3 - x)
```

---

A saddle has no minimum. This is an answer with a theorem, and not an error:

```lean
#cas [minimize x y] (x*y)
```

---

With several unknowns, only quadratic functions:

```lean error
#cas [minimize x y] (x^4 + y^2)
```

---

The constraints are linear. A disk is not read:

```lean error
#cas [minimize x y, x^2 + y^2 ≤ 1] (x + y)
```

---

A strict inequality can leave out the minimizer. The answer is then the infimum:

```lean
#cas [minimize x y, x > 0, y ≥ 0] (x + y)
```

---

The cases can leave out values of the parameters on a boundary, here $p = q$, where every point of the line $px + qy = 1$ is a minimizer:

```lean
#cas [minimize x y, p*x + q*y = 1, x ≥ 0, y ≥ 0, p > 0, q > 0] (x + y)
```

---

Only polynomials. For other functions on an interval, [[cega]] proves bounds:

```lean error
#cas [minimize x] (sin x)
```

---

The smaller endpoint comes first:

```lean error
#cas [minimize x in [1, 0]] (x)
```

---

At most 6 digits:

```lean error
#cas (digits := 7) [minimize x] (x^4 - x)
```

### Neat Examples

On $[-2, 2]$ the minimum of $x^4 - 3x^2 + x$ is the global one, with a witness in the interval:

```lean
#cas [minimize x in [-2, 2]] (x^4 - 3*x^2 + x)
```
