+++
id = "fixedPoints"
kind = "mode"
title = "fixedPoints"
summary = "All fixed points of a map with parameters, and for each one the conditions under which the iterates of nearby points tend to it or leave."
forms = ["CAS.Command.casFixedPointsCommand"]
see_also = ["equilibria", "schurStable", "rsolve", "findRoot", "solve", "cas"]
guide = "differential-equations"
tutorials = ["proving"]
+++

::: usage
`#cas [fixedPoints ‹x› ‹y›] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: finds all fixed points of the map $(x, y) \mapsto (f, g)$, and decides for each one whether it is stable. Here `x'` is the next value of `x`.
`#cas [fixedPoints ‹x› ‹y›, 0 < ‹a›, …] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: takes assumptions on the parameters and on the unknowns.
`#cas [fixedPoints ‹x› ‹y›, ‹x› = ‹a›, ‹y› = ‹b›] (‹x›' = ‹f› ∧ ‹y›' = ‹g›)`
: only decides whether the point $(a, b)$ is stable.
:::

This is [[equilibria]] for systems that move in steps: a population that is counted once a year, a market where prices follow last year’s, or an algorithm that repeats until nothing changes. A fixed point stays where it is, and the question is whether the iterates of the points around it come closer. They do when all eigenvalues of the matrix of the partial derivatives have absolute value less than $1$, and some of them leave when one eigenvalue has a greater one.

## Details and Options

- The left sides are the unknowns with a prime, one equation for each unknown. All other names on the right sides are parameters.
- The first theorem is `f = x ∧ g = y ↔ x = a ∧ y = b ∨ …`, so there are no other fixed points.
- `CAS.Dynamics.StableFixedPoint f a` says that for every $x$ near $a$ the iterates satisfy $\lVert f^n(x) - a\rVert \le C q^n \lVert x - a\rVert$, with $C > 0$ and $0 < q < 1$ that depend on the map only.
- `CAS.Dynamics.UnstableFixedPoint f a` says that there is a ball around $a$ which the iterates of some points leave, from starts as near to $a$ as you like.
- The condition after `stable when` is exactly the one that all eigenvalues are in the open unit disc. The condition after `unstable when` is sufficient. An eigenvalue outside the unit circle can be missed when an entry of the Routh table is zero, and then the report says that it found no condition. When an eigenvalue is on the unit circle and none is outside, the linear part decides nothing.
- Points that aren’t isolated, such as $(x, 0)$ for every $x$, get their conditions too. The arbitrary unknown is a parameter in them.
- The right sides, the search, given points and assumptions are those of [[equilibria]].
- There are no options. In a proof, [[cas]] proves the statements about a point, and the equivalence for a system.

## Examples

### Basic Examples

The logistic map. The second fixed point is stable for $1 < r < 3$, and then a cycle of length 2 takes over:

```lean
#cas [fixedPoints x, 0 < r] (x' = r*x*(1 - x))
```

---

Newton’s method for $x^2 = 2$ tends to the root from every start that is near enough:

```lean
#cas [fixedPoints x] (x' = x - (x^2 - 2)/(2*x))
```

### Scope

Square roots of a parameter:

```lean
#cas [fixedPoints x] (x' = x^2 + c)
```

---

A given point, and a function that isn’t rational. This is Ricker’s model of a population that is counted once a year:

```lean
#cas [fixedPoints x, x = 1] (x' = x*exp (r*(1 - x)))
```

### Applications

Two firms choose how much they produce, and each one answers what the other one did last. The answers tend to the equilibrium of Cournot:

```lean
#cas [fixedPoints x y, 0 < c, 0 < b] (x' = (1 - c - b*y)/(2*b) ∧ y' = (1 - c - b*x)/(2*b))
```

---

The limit of the iterates in a proof:

```lean
open Filter Topology in
theorem logistic_tendsto (r : ℝ) (h1 : 1 < r) (h3 : r < 3) :
    ∀ᶠ x in 𝓝 (1 - 1 / r), Tendsto (fun n ↦ (fun x ↦ r * x * (1 - x))^[n] x) atTop
      (𝓝 (1 - 1 / r)) :=
  CAS.Dynamics.StableFixedPoint.tendsto (by cas)

#print axioms logistic_tendsto
```

### Properties and Relations

The points of a cycle of length 2 are fixed points of the map applied twice. Here $x \mapsto 1 - a x^2$ goes back and forth between $0$ and $1$ for $a = 1$:

```lean
#cas [fixedPoints x, x = 0] (x' = 1 - (1 - x^2)^2)
```

---

For a linear map the condition is that of [[schurStable]]:

```lean
#cas [schurStable] !![0, 1; -b, -a]
```

### Possible Issues

At $r = 1$ the derivative of the logistic map at $0$ is $1$, and the linear part decides nothing:

```lean error
#cas [fixedPoints x, x = 0] (x' = x*(1 - x))
```

---

A point that isn’t fixed:

```lean error
#cas [fixedPoints x, x = 1] (x' = x/2)
```
