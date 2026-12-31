+++
id = "eliminate"
kind = "mode"
title = "eliminate"
summary = "Eliminates variables from equations between rational functions: the implicit equation of a curve or surface, all relations between some functions, or what a system says about the other variables."
forms = ["CAS.Command.casEliminateCommand"]
see_also = ["express", "groebner", "solve", "member", "cas"]
guide = "polynomials"
tutorials = ["proving"]
+++

::: usage
`#cas [eliminate ‹t›, ‹s›, …] (‹x› = ‹f› ∧ ‹y› = ‹g› ∧ …)`
: eliminates the variables ‹t›, ‹s›, … and gives equations between the others. When these are functions of the eliminated ones, as here, the theorem says that the equations generate all polynomial relations between the functions.
`#cas [eliminate ‹t›, …] (‹a› = ‹b› ∧ … ∧ ‹c› ≠ ‹d›)`
: does the same for any system of equations, with conditions ‹c› ≠ ‹d›, and proves that the result generates the elimination ideal.
:::

A curve often comes with a parameter, $x = t^2$ and $y = t^3$, when what you want is its equation, $x^3 = y^2$. Or a model has quantities that nobody can measure, and you’d like to know what it says about the ones you can. In both cases some variables have to go. `eliminate` removes them with a [[groebner|Gröbner basis]] for the lexicographic order and gives you what is left.

It’s easy to check that $x^3 - y^2$ vanishes on the curve. The more interesting question is whether you found everything, and the theorem answers that too: a polynomial with rational coefficients vanishes at $(t^2, t^3)$ for all real $t$ *exactly* when it is a multiple of $x^3 - y^2$.

## Details and Options

- When the system gives each remaining variable as a rational function of the eliminated ones, the theorem is `∀ P : MvPolynomial (Fin m) ℚ, (∀ t s : ℝ, conditions → aeval ![f, g, …] P = 0) ↔ P ∈ Ideal.span {p₁, …, pₖ}`. The remaining variables are `X 0`, `X 1`, … in the order of the domain line. When there is no relation, the right side is `P = 0`: the functions are algebraically independent.
- For any other system the theorem is about the elimination ideal, `Ideal.comap (rename (Fin.natAdd k)) (Ideal.span {…}) = Ideal.span {p₁, …, pₖ}`: the printed polynomials generate the polynomials in the remaining variables that lie in the ideal of the system.
- Both reports also prove that every real solution of the system satisfies the printed equations. When the system has no solution because $1$ is in its ideal, the output is `no solution`, and the theorem ends in `False`.
- The elimination ideal contains what follows from the equations by algebra. The real solutions of a system that is not given by functions can satisfy more: $x^2 + t^2 = 0$ implies $x = 0$, but its elimination ideal without $t$ is zero.
- A solution of the printed equations doesn’t have to come from a solution of the system, also when the system is given by functions: $x = (1 - t^2)/(1 + t^2)$, $y = 2t/(1 + t^2)$ misses the point $(-1, 0)$ of the circle.
- The equations are between rational functions with rational coefficients. Sines and cosines are allowed when the variables of their argument are all eliminated and occur in no other argument. They count as two more variables with $\cos^2\theta + \sin^2\theta = 1$.
- A denominator that can be zero becomes a condition of the theorem, printed under `Conditions`. One that `positivity` proves to be nonzero, such as $1 + t^2$, does not.
- The kernel checks one certificate for everything: the basis with its derivation, and Buchberger’s criterion with the product and chain criteria. All polynomial identities in it are checked by evaluating at a single integer point (`CAS.Polynomial.IntegerPoint.Certificate`).
- The search stops after 400 polynomials or 4000 pairs. The order of the variables matters for its speed, and you choose it through the order in which they appear.
- There are no options. In a proof, [[cas]] proves an equation that follows from hypotheses with further variables, and the theorem about all relations for any generators of the ideal.

## Examples

### Basic Examples

The equation of a cusp:

```lean
#cas [eliminate t] (x = t^2 ∧ y = t^3)
```

---

The unit circle from its rational parametrization. The denominator is positive, so there is no condition:

```lean
#cas [eliminate t] (x = 2*t/(1 + t^2) ∧ y = (1 - t^2)/(1 + t^2))
```

### Scope

A denominator that can be zero gives a condition. This is the folium of Descartes:

```lean
#cas [eliminate t] (x = 3*t/(1 + t^3) ∧ y = 3*t^2/(1 + t^3))
```

---

A surface with two parameters, Whitney’s umbrella:

```lean
#cas [eliminate u, v] (x = u*v ∧ y = u ∧ z = v^2)
```

---

A space curve needs more than one equation:

```lean
#cas [eliminate t] (x = t ∧ y = t^2 ∧ z = t^3)
```

---

An angle, with two parameters that stay:

```lean
#cas [eliminate θ] (x = a * cos θ ∧ y = b * sin θ ∧ a ≠ 0 ∧ b ≠ 0)
```

---

The sum and the product of two numbers have no relation:

```lean
#cas [eliminate x, y] (s = x + y ∧ p = x*y)
```

---

A system without a solution:

```lean
#cas [eliminate t] (x = t ∧ x = t + 1)
```

### Applications

A photon has energy $E = \hbar\omega$ and momentum $p = \hbar k$, and $\omega = ck$. Without the frequency and the wave number, $E = pc$ is left:

```lean
#cas [eliminate ω, k] (E = ħ*ω ∧ p = ħ*k ∧ ω = c*k)
```

---

The force on a body in a circular orbit, in terms of its kinetic energy:

```lean
#cas [eliminate v, a] (F = m*a ∧ a = v^2/r ∧ K = m*v^2/2)
```

---

The same in a proof. The parameter is only in the hypotheses, and the tactic [[cas]] gets rid of it:

```lean
theorem folium (t x y : ℝ) (ht : 1 + t ^ 3 ≠ 0) (hx : x = 3 * t / (1 + t ^ 3))
    (hy : y = 3 * t ^ 2 / (1 + t ^ 3)) : x ^ 3 + y ^ 3 = 3 * x * y := by
  cas

#print axioms folium
```

---

The theorem about all relations, with generators of your own. The command prints four for the twisted cubic, and these three generate the same ideal:

```lean
open MvPolynomial in
theorem relations_twisted_cubic : ∀ P : MvPolynomial (Fin 3) ℚ,
    (∀ t : ℝ, aeval ![t, t ^ 2, t ^ 3] P = 0) ↔
      P ∈ Ideal.span {X 1 - X 0 ^ 2, X 2 - X 0 * X 1, X 0 * X 2 - X 1 ^ 2} := by
  cas
```

### Properties and Relations

[[express]] answers the related question for one function, whether it is a polynomial in the others:

```lean
#cas [express s = x + y, p = x*y] (x^2 + y^2)
```

---

The elements of a lexicographic [[groebner]] basis without $t$ are the same equations:

```lean
#cas [groebner t, x, y] [x - t^2, y - t^3]
```

### Possible Issues

The exponential isn’t a rational function, and $e^t$ and $t$ have no polynomial relation to find:

```lean error
#cas [eliminate t] (x = exp t ∧ y = t)
```

---

Two different angles with the same variable are refused. Write them in terms of one:

```lean error
#cas [eliminate t] (x = sin t ∧ y = cos (2*t))
```

```lean
#cas [eliminate t] (x = sin t ∧ y = 1 - 2 * sin t ^ 2)
```

---

For a system that isn’t given by functions, real solutions can satisfy more than its ideal says. Here $x = 0$ is the only real solution, but the ideal has only $x^2 + t^2$, which contains $t$:

```lean
#cas [eliminate t] (x^2 + t^2 = 0)
```

### Neat Examples

Enneper’s minimal surface has degree 9, and its equation fills a few lines:

```lean
#cas [eliminate u, v] (x = 3*u + 3*u*v^2 - u^3 ∧ y = 3*v + 3*u^2*v - v^3 ∧ z = 3*u^2 - 3*v^2)
```
