+++
id = "solve"
kind = "mode"
title = "solve"
summary = "Every real solution of a polynomial equation or system, or of an equation with parameters where its conditions hold, with a theorem that the list is complete."
forms = ["CAS.Command.casSolveCommand", "CAS.Command.casSolveSystemCommand"]
see_also = ["reduce", "roots", "findRoot", "linearSolve", "groebner", "cas"]
tutorials = ["first-hour", "proving"]
+++

::: usage
`#cas [solve ‹x›] (‹lhs› = ‹rhs›)`
: describes every real solution of a polynomial equation in ‹x› and proves that the description is complete.
`#cas [solve ‹t›] (‹lhs› = ‹rhs›)`
: with other symbols in the equation, solves it for ‹t› with them as parameters, and proves that the printed roots are all the solutions wherever the printed conditions hold.
`#cas [solve ‹x›, ‹y›, …] (‹e₁› ∧ … ∧ ‹eₘ›)`
: lists every real solution of a system of equations in several unknowns, linear or polynomial, and proves that the list is complete.
:::

`solve` finds all real solutions of a supported equation and proves that the list is complete. Checking that a value solves the equation is easy, since you can plug it back in. Knowing that you haven’t missed one is the harder half, and that is the half I wanted proved. So the theorem is an equivalence: the equation holds exactly when ‹x› is one of the printed values. `False` means that there is no real solution, and `True` that every real number is one.

Up to degree 2 the roots are written with square roots. From degree 3 on, a rational root is written exactly, and an irrational one as a named algebraic number `ρ0`, `ρ1`, … with an interval of width at most $10^{-8}$ that contains no other root.

When the equation names symbols besides the unknown, they are parameters, and the answer holds where the printed conditions hold. These are meant to be only the conditions that the equivalence needs: `a * t = b` gives $t = b/a$ under $a \ne 0$, and `1 / t = b` gives $t = 1/b$ with no condition, since with Lean’s $1/0 = 0$ the equivalence holds at $b = 0$ too. Possible Issues shows where they are more.

## Details and Options

- Without parameters, for one unknown the theorem is `∀ x : ℝ, lhs = rhs ↔ P x`, where `P x` is `x = r₁ ∨ … ∨ x = rₖ`, `True` or `False`. A multiple root is listed once.
- Without parameters, ‹lhs› and ‹rhs› are polynomials in ‹x› alone with rational coefficients, of any degree. From degree 3 on, the search for the real roots works with cells, intervals with no root or exactly one, and an equation that needs more than 1024 cells is refused. An irrational root of an equation of degree 3 or more is `AlgRoot.real a lo hi`, the only root of the polynomial with coefficient list `a` in $(lo, hi)$, and the theorem also states `lo < AlgRoot.real a lo hi < hi`.
- With parameters, the theorem is `∀ p₁ … pₘ : ℝ, P₁ → … → Pⱼ → ∀ t : ℝ, T₁ → … → Tₖ → (lhs = rhs ↔ t = r₁ ∨ … ∨ t = rₙ)` about the terms as typed, where `p₁ … pₘ` are the parameters, `P₁ … Pⱼ` the conditions without ‹t› and `T₁ … Tₖ` those with it. The equation has degree 1 or 2 in ‹t›, or in the inverse of the one divisor that holds ‹t›, as in `1 / (t - 1) = b`, and ‹t› occurs inside no function. Degree 3 or more is refused. The roots come from `isolate`, a function that programs can call, with its theorem `isolate_sound` (under Applications).
- Each condition of the theorem is `c ≠ 0` or `0 ≤ c`. The Conditions line prints it in an equivalent form, which can be simpler: `c ≥ 0`, a factor that is always positive left out, or `a > 0` for $\sqrt{a} \ne 0$. They are meant to be only those that the equivalence needs under Lean’s division, where $1/0 = 0$, and one that can never fail, such as $a^2 + 1 \ne 0$, is dropped. A condition that mentions ‹t›, from a divisor that holds ‹t›, is stated after `∀ t`, and then the roots are exactly the solutions among the values of ‹t› that meet it. The answer is generic: it makes no case split on the parameters, such as $a = 0$ in `a * t = b`, while a linear system with one parameter is solved by cases (under Scope). Possible Issues shows where a condition is more than the equivalence needs, a root that a condition on ‹t› excludes, where the conditions never hold, and a double root listed twice.
- A system is a conjunction of equations, with two or more unknowns in brackets, and the theorem is `∀ x y … : ℝ, e₁ ∧ … ∧ eₘ ↔ S` for the printed solutions `S`.
- A linear system with rational coefficients is solved by exact elimination, with free parameters when it has infinitely many solutions.
- A square linear system whose coefficients are polynomials in one parameter is solved by the cases of the parameter. Its theorem covers every real value of the parameter when the determinant is constant or splits into rational linear factors. Otherwise the real roots of the remaining factor of the determinant are not treated, and the report says so. A system whose determinant vanishes for every value of the parameter is refused.
- A polynomial system with finitely many complex solutions goes through a lexicographic [[groebner|Gröbner basis]] and the certified real roots of its eliminant, the polynomial of the basis in a single unknown or in one combination of the unknowns. The theorem names those roots with intervals of width at most $10^{-20}$. In the output, `…` marks a coordinate truncated from its enclosure, and `≈` a decimal value of the exact formula in the theorem. A system with a repeated complex solution may be refused: the search can then fail to find a basis of the form it needs.
- Without parameters there are no options. With parameters, `set_option cas.suggest true` adds the theorem as an `example` to paste in place of the command, where [[cas]] proves it: for `a*t = b`, but not for a quadratic, which gets none. In a proof, [[cas]] proves the equivalence for one unknown without parameters. With parameters, a program calls `isolate` and `isolate_sound`, as under Applications. For inequalities, [[reduce]] is the mode, and for equations with other functions, [[findRoot]] certifies a root in an interval.
- With `CASOracle.Solve` imported, `#cas [solve x, y, oracle := sympy] (e₁ ∧ e₂)` asks an external system for the real solutions of a system of equations. `sage` and `giac` work the same way. Lean proves that each solution satisfies every equation in its domain, with nonzero denominators, nonnegative arguments of roots and positive arguments of logarithms, and does not check that the list is complete. See [[oracle]].

## Examples

### Basic Examples

A quadratic equation:

```lean
#cas [solve x] (x ^ 2 = 1)
```

---

A cubic with one irrational root, named `ρ0` with its interval:

```lean
#cas [solve x] (x ^ 3 - 2 = 0)
```

---

A linear system, with the theorem about all pairs $(x, y)$:

```lean
#cas [solve x, y] (2*x + y = 1 ∧ x - y = 2)
```

---

A parameter, and the condition that the root needs:

```lean
#cas [solve t] (a * t = b)
```

### Scope

Square roots from the quadratic formula:

```lean
#cas [solve x] (x ^ 2 = 2)
```

---

No real solution gives `False`, and every real number gives `True`:

```lean
#cas [solve x] (x ^ 2 + 1 = 0)
```

```lean
#cas [solve x] (x = x)
```

---

Three unknowns:

```lean
#cas [solve x, y, z] (x + y + z = 6 ∧ x - y = 0 ∧ x + 2*z = 7)
```

---

A system with a free parameter, and one with no solution:

```lean
#cas [solve x, y, z] (x + y + z = 1 ∧ x - z = 2)
```

```lean
#cas [solve x, y, z] (x + y + z = 6 ∧ x - y = 0 ∧ 2*x + z = 5)
```

---

A parameter in the coefficients. The answer splits into the cases $a \ne \pm 1$, $a = 1$ and $a = -1$:

```lean
#cas [solve x, y] (a*x + y = 1 ∧ x + a*y = 1)
```

---

A polynomial system with four rational solutions:

```lean
#cas [solve x, y] (x^2 + y^2 = 5 ∧ x * y = 2)
```

---

The circle and the parabola $y = x^2$ meet at two irrational points:

```lean
#cas [solve x, y] (x^2 + y^2 = 1 ∧ y = x^2)
```

---

Three unknowns, two of them fixed by the third:

```lean
#cas [solve x, y, z] (x^2 + y^2 + z^2 = 3 ∧ x = y ∧ y = z)
```

---

With a parameter, `1 / t = b` needs no condition: at $b = 0$ the only solution is $t = 0 = 1/0$. A divisor that holds the unknown with other terms needs none either:

```lean
#cas [solve t] (1 / t = b)
```

```lean
#cas [solve t] (1 / (t - 1) = b)
```

---

Any symbol can be the unknown. Here the root needs $m \ne 0$, and neither $f \ne 0$ nor $M + m \ne 0$:

```lean
#cas [solve M] (m / (M + m) = f)
```

---

The condition $4a^2 + 4 \ge 0$ can never fail, so it is dropped:

```lean
#cas [solve t] (t ^ 2 = a ^ 2 + 1)
```

---

The kinematics equation $x_1 = x_0 + v_0 t + a t^2/2$ solved for $t$, with four parameters. The roots need $a \ne 0$ and a nonnegative discriminant:

```lean
#cas [solve t] (x1 = x0 + v0*t + a*t^2/2)
```

### Applications

The equivalence for one unknown in a proof. `cas` proves it, and only the three standard axioms are used:

```lean
theorem solve_square : ∀ x : ℝ, x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  cas

#print axioms solve_square
```

---

A program calls `isolate`, the function behind `solve` with parameters, on expressions with named variables. `#eval` gives its roots. The kernel computes its answer, and `isolate_sound` turns the answer into a theorem for every value of the names where the conditions hold. Only the three standard axioms are used:

```lean
open CAS.Verified.Expr.Alg in
#eval (isolate (.var "a" * .var "t" : CAS.Verified.Expr String) (.var "b") "t").toOption.map
  (·.roots)

open CAS.Verified.Expr.Alg in
theorem isolate_product :
    (isolate (.var "a" * .var "t" : CAS.Verified.Expr String) (.var "b") "t").toOption =
      some ⟨[.var "b" / .var "a"], [.var "a"], []⟩ := by
  decide +kernel

open CAS.Verified.Expr.Alg in
theorem isolate_product_sound (ρ : String → ℝ) (ha : ρ "a" ≠ 0) :
    ρ "a" * ρ "t" = ρ "b" ↔ ρ "t" = ρ "b" / ρ "a" := by
  have h := isolate_sound (CAS.Command.eq_ok_of_toOption_eq_some isolate_product) ρ
    (by simpa [SideHolds] using ha) (by simp)
  simpa using h

#print axioms isolate_product_sound
```

### Properties and Relations

For an inequality, [[reduce]] gives the equivalent condition, here between the two roots of $x^2 = 2$:

```lean
#cas [reduce x] (x^2 < 2)
```

### Possible Issues

With a parameter, a condition can be more than the equivalence needs. In `t + 1 / t = b`, $t \ne 0$ comes from the quotient $1/t$, since $t$ occurs both inside and outside it. It is not needed: where $b^2 - 4 \ge 0$, $t = 0$ is neither a solution nor a root:

```lean
#cas [solve t] (t + 1 / t = b)
```

---

Here the conditions on $t$ are needed. At $b = 1$, $t = 0$ solves the equation under Lean’s division, $1/0 + 1/1 = 1$, but is not a root, so the theorem says nothing about $t = 0$ and $t = -1$:

```lean
#cas [solve t] (1 / t + 1 / (t + 1) = b)
```

---

A root can be one that a condition on $t$ excludes. Here the only root is $t = 0$, under $t \ne 0$, so the theorem says that there is no solution where $b \ne 1$, and nothing about $b = 1$, where every $t \ne 0$ is one:

```lean
#cas [solve t] (t / t = b)
```

---

A condition can come from how the root is written. The lens equation solved for $i$ needs $f \ne 0$ and $o \ne 0$ for this root, while the root $1/(1/f - 1/o)$ would need neither:

```lean
#cas [solve i] (1 / f = 1 / o + 1 / i)
```

---

A divisor made only of parameters keeps its own condition, as when the equation is cleared of fractions. Here $a \ne 0$ is not needed, since $1/t = 1/a$ exactly when $t = a$, for all real $t$ and $a$:

```lean
#cas [solve t] (1 / t = 1 / a)
```

---

With parameters, a double root is listed twice, as `a + 1/2*sqrt(0)` and `a - 1/2*sqrt(0)`, which are both $a$:

```lean
#cas [solve t] (t^2 - 2*a*t + a^2 = 0)
```

---

The conditions can be such that they never hold. Here the condition is $-4a^2 - 4 \ge 0$, printed as `-4 ≥ 0` without its positive factor $a^2 + 1$. It holds for no $a$, so the theorem is true and says nothing. The equation has no real solution, and saying so would need a case split on the parameters, which `solve` does not make. The conditions of `(1 / t^2)^2 = b` are similar: they hold together only at $b = 0$.

```lean
#cas [solve t] (t^2 + a^2 + 1 = 0)
```

---

Only polynomial equations. For other equations, the message points to [[findRoot]]:

```lean error
#cas [solve x] (sin x = 0)
```

---

An inequality is not an equation, and the message points to [[reduce]]:

```lean error
#cas [solve x] (x < 1)
```

---

A circle alone has infinitely many points, and the nonlinear solver needs finitely many complex solutions:

```lean error
#cas [solve x, y] (x^2 + y^2 = 1)
```

---

A system with a repeated complex solution may be refused, as this one is. The method needs the complex solutions to be distinct in one combination of the unknowns:

```lean error
#cas [solve x, y] (x^2 = 0 ∧ y^2 = 0)
```

---

With parameters, the degree in the unknown is at most 2:

```lean error
#cas [solve t] (t ^ 3 = b)
```

---

With parameters, the unknown inside a function is refused, and the message names the function. With numbers for the parameters, [[findRoot]] certifies a root in an interval:

```lean error
#cas [solve t] (sin (a * t) = b)
```

---

When the unknown cancels out of the equation cleared of fractions, there is no equation in it left to solve:

```lean error
#cas [solve t] (a * (t + 1) = a * t + b)
```

---

Without parameters, a quotient by the unknown is refused, though `1 / t = b` is solved under Scope:

```lean error
#cas [solve x] (1 / x = 2)
```

### Neat Examples

The real and imaginary parts of $(x + iy)^3 = 1$. The three solutions are the cube roots of unity:

```lean
#cas [solve x, y] (x^3 - 3*x*y^2 = 1 ∧ 3*x^2*y - y^3 = 0)
```

---

The four points $(\pm 1/\sqrt{2}, \pm 1/\sqrt{2})$ share their coordinates in pairs, so neither $x$ nor $y$ tells them apart, and the report separates them by $x + 2y$:

```lean
#cas [solve x, y] (x^2 + y^2 = 1 ∧ x^2 - y^2 = 0)
```
