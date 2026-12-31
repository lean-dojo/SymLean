+++
id = "equilibria"
kind = "mode"
title = "equilibria"
summary = "All equilibria of a system of differential equations with parameters, and for each one the conditions under which it is stable or unstable, as theorems about the solutions."
forms = ["CAS.Command.casEquilibriaCommand"]
see_also = ["fixedPoints", "stable", "ndsolve", "solve", "dsolve", "eigenvalues", "cas"]
guide = "differential-equations"
tutorials = ["proving"]
+++

::: usage
`#cas [equilibria ‹x› ‹y›] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: finds all points where ‹f› and ‹g› are zero, and decides for each one whether it is stable.
`#cas [equilibria ‹x› ‹y›, 0 < ‹a›, …] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: takes assumptions on the parameters and on the unknowns.
`#cas [equilibria ‹x› ‹y›, ‹x› = ‹a›, ‹y› = ‹b›] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: only decides whether the point $(a, b)$ is stable.
:::

Most nonlinear differential equations have no solution in closed form, and often I don’t need one. I want to know where the system can rest, and whether it goes back there after a small push. Does a disease die out, or does it stay in the population? Does a reaction settle down or oscillate?

`equilibria` answers with your parameters in the equations. It solves the system, and then it looks at the matrix of the partial derivatives at each point. When all of its eigenvalues have negative real part, the solutions near the point come back, and when one of them has positive real part, some solutions leave. That is Lyapunov’s indirect method, and the report states what it says about the solutions of the nonlinear system, not only about the matrix.

## Details and Options

- The left sides are the unknowns with a prime, `x'` and `y'`, one equation for each unknown. All other names on the right sides are parameters.
- The first theorem is `f = 0 ∧ g = 0 ↔ x = a ∧ y = b ∨ …`, so there are no other equilibria.
- `CAS.Dynamics.StableEquilibrium f a` says that from every start near $a$ there is a solution for all times $t \ge 0$, and that every solution $x(t)$ satisfies $\lVert x(t) - a\rVert \le C e^{-ct} \lVert x(0) - a\rVert$, with constants $C, c > 0$ that depend on the system only.
- `CAS.Dynamics.UnstableEquilibrium f a` says that there is a ball around $a$ which some solutions leave, from starts as near to $a$ as you like.
- For a system `f` is the function `fun v ↦ ![…]` of the vector `v` of all unknowns, in the order in the brackets.
- The condition after `stable when` is exactly the one that all eigenvalues are in the open left half plane. The condition after `unstable when` is sufficient. An eigenvalue with positive real part can be missed when an entry of the Routh table is zero, and then the report says that it found no condition. When an eigenvalue is on the imaginary axis and none has positive real part, the linear part decides nothing.
- Points that aren’t isolated, such as $(x, 0)$ for every $x$, get their conditions too. The arbitrary unknown is a parameter in them.
- The search for all equilibria takes rational functions of the unknowns. It splits products, solves equations that are linear in an unknown, and equations that are quadratic in a power of an unknown. The solutions can contain square roots of the parameters, with the condition that the number under the root isn’t negative.
- With a given point the right sides can also contain `sin`, `cos`, `tan`, `exp`, `log`, `sqrt`, `arctan`, `sinh`, `cosh`, `tanh` and powers with a constant real exponent. Assumptions such as `V - V^3/3 - W + J = 0` describe a point that has no formula.
- An assumption with an unknown, such as `0 ≤ x`, restricts the equilibria. An equation such as `x + y = 1` is solved together with the system.
- A condition that your assumptions don’t give, such as a divisor that isn’t zero, is added and printed under `Conditions`.
- There are no options. In a proof, [[cas]] proves the statements about a point, and the equivalence for a system.

## Examples

### Basic Examples

A population that grows until it reaches the capacity $K$:

```lean
#cas [equilibria x, 0 < r, 0 < K] (x' = r*x*(1 - x/K))
```

---

Predators and prey. The first point is unstable. At the second one the eigenvalues are imaginary, so the linear part decides nothing:

```lean
#cas [equilibria x y, 0 < a, 0 < b, 0 < c, 0 < d] (x' = a*x - b*x*y ∧ y' = -c*y + d*x*y)
```

### Scope

Two equilibria that appear when the parameter $m$ becomes positive:

```lean
#cas [equilibria x] (x' = m - x^2)
```

---

The pendulum with friction $d$ at its lowest point:

```lean
#cas [equilibria x y, x = 0, y = 0, 0 < d] (x' = y ∧ y' = -sin x - d*y)
```

---

A model of a nerve cell. The equilibrium is the root of a cubic polynomial, so I name it $(V, W)$ and give its equations:

```lean
#cas [equilibria v w, v = V, w = W, V - V^3/3 - W + J = 0, V + a - b*W = 0, 0 < t] (v' = v - v^3/3 - w + J ∧ w' = t*(v + a - b*w))
```

---

Every point of a line can be an equilibrium:

```lean
#cas [equilibria x y] (x' = x*y ∧ y' = -y)
```

### Applications

An epidemic. A healthy person is infected at the rate $b y$, the infection ends at the rate $g$, and people are born and die at the rate $m$. The point without the disease is unstable, and the one with it is stable, when $b / (m + g) > 1$. This number is called $R_0$:

```lean
#cas [equilibria x y, 0 < b, 0 < g, 0 < m] (x' = m - b*x*y - m*x ∧ y' = b*x*y - g*y - m*y)
```

---

A chemical reaction that starts to oscillate when $b$ is greater than $1 + a^2$:

```lean
#cas [equilibria x y, 0 < a, 0 < b] (x' = a - (b + 1)*x + x^2*y ∧ y' = b*x - x^2*y)
```

---

The Lorenz system, a model of the air over warm ground. For $s = 10$, $b = 8/3$ and $r = 28$ all three points are unstable, and the motion is chaotic:

```lean
#cas [equilibria x y z, 0 < s, 0 < b] (x' = s*(y - x) ∧ y' = x*(r - z) - y ∧ z' = x*y - b*z)
```

---

In a proof, the statement gives you the limit of the solutions:

```lean
open Filter Topology Set in
theorem pendulum_rests (d : ℝ) (hd : 0 < d) : ∃ r > 0, ∀ x : ℝ → Fin 2 → ℝ, ‖x 0 - ![0, 0]‖ < r →
    IsIntegralCurveOn x (fun _ v ↦ ![v 1, -Real.sin (v 0) - d * v 1]) (Ici 0) →
      Tendsto x atTop (𝓝 ![0, 0]) :=
  CAS.Dynamics.StableEquilibrium.tendsto (by cas)

#print axioms pendulum_rests
```

### Properties and Relations

For a linear system the only equilibrium is $0$, and the condition is the one of [[stable]] for the matrix:

```lean
#cas [stable] !![0, 1; -k, -d]
```

```lean
#cas [equilibria x y, 0 < k] (x' = y ∧ y' = -k*x - d*y)
```

---

[[fixedPoints]] does the same for a map. One step of Euler’s method with the step $h$ has the fixed point $K$ too, but it is stable only for small $h$:

```lean
#cas [fixedPoints x, x = K, 0 < h, 0 < K] (x' = x + h*x*(1 - x/K))
```

### Possible Issues

The linear part doesn’t decide this one, although every solution of $x' = -x^3$ tends to $0$:

```lean
#cas [equilibria x] (x' = -x^3)
```

---

The search for all equilibria needs rational functions. Give a point instead:

```lean error
#cas [equilibria x y] (x' = y ∧ y' = -sin x - d*y)
```

---

A polynomial of degree 3 or more that doesn’t split into factors:

```lean error
#cas [equilibria x] (x' = x^3 - x - 1)
```

---

A point that isn’t an equilibrium:

```lean error
#cas [equilibria x, x = 1] (x' = x^2 + 1)
```
