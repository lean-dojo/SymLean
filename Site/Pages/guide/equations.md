+++
id = "equations"
kind = "guide"
title = "Equations"
summary = "Polynomial equations, systems and inequalities solved completely, equations with parameters under their conditions, certified roots of other equations and systems in an interval or a box, and the form of a law from the dimensions of its quantities."
related_guides = ["polynomials", "numerics", "linear-algebra", "algebra"]
tutorials = ["first-hour", "proving"]
+++

Before I solve anything, I ask myself whether I need every solution or one root in a particular interval. For a polynomial equation or system, SymLean gives every real solution, and the theorem says that the printed list holds all of them, so nothing is missing. That completeness is the important part. Rational solutions are exact. An irrational one is a closed form such as $\sqrt 2$ in [[solve]], or it is named by an interval that holds exactly one solution. An inequality is reduced to a union of intervals. And for an equation with other functions, such as $\cos x = x$, I ask for a certified root in an interval.

::: commands
### Exact solutions
- solve
- reduce
### Roots
- roots
- findRoot
### Laws of physics
- dimensionless
:::

Newton showed his method on this cubic. It has one real solution, and the theorem says that there are no others. The decimal is truncated to 20 places, and the theorem puts the root in a rational interval of width $10^{-20}$:

```lean
#cas [roots x] (x^3 - 2*x - 5 = 0)
```

No algebra solves this next equation, so I ask for a root in $[0, 1]$. The theorem says that exactly one solution lies within $10^{-10}$ of the printed value:

```lean
#cas [findRoot x in [0, 1]] (cos x = x)
```

A system of $n$ equations in $n$ unknowns gets an interval for each unknown. The theorem says that exactly one solution has every coordinate within $10^{-10}$ of the printed one:

```lean
#cas [findRoot x in [0, 1], y in [0, 1]] (cos x = y ∧ sin y = x)
```

With other symbols in the equation, `solve` treats them as parameters. The kinematics equation solved for $t$ needs $a \ne 0$ and a nonnegative discriminant, and the theorem has both as hypotheses:

```lean
#cas [solve t] (x1 = x0 + v0*t + a*t^2/2)
```

Sometimes the equation itself is unknown. If you only know which quantities a physical law relates, their dimensions already determine most of its form, because the law has to hold in all units. `dimensionless` finds this form and proves that there is no other. For the period of a pendulum only a constant is left:

```lean
#cas [dimensionless ℓ : L, g : L/T^2, m : M] (t : T)
```

The exact modes stop at polynomials. `solve` and `roots` take polynomial equations with rational coefficients, `reduce` takes polynomial relations and quotients compared with 0, and for other equations `findRoot` is the mode. With parameters, `solve` takes one equation of degree 1 or 2 in the unknown, as on the [[solve]] page. A nonlinear system goes through a Gröbner basis and needs finitely many complex solutions, so a circle on its own is refused. `findRoot` finds one simple root at a time. It samples the function at 65 points of the interval and narrows the first sign change from the left, and then the kernel checks opposite signs at the ends of a small interval and a derivative of one sign on it. That’s also where it stops. It refuses a double root, or any root where the derivative vanishes, two roots closer than the sample spacing, and a sign change across a pole. For a polynomial with a multiple root, `roots` is the mode to use. For a system, `findRoot` searches the box with Newton’s method, and the kernel checks an approximate inverse of the Jacobian near the printed point, so a solution where the Jacobian is singular is refused.

The report of a nonlinear system, as on the [[solve]] page, uses three words that need a gloss. `solve` looks for a lexicographic Gröbner basis in *shape position*: one polynomial $R(t)$ in a single quantity $t$, and for each unknown $v$ an equation $v = g_v(t)$ with a polynomial $g_v$. The polynomial $R$ is the *eliminant*. Its real roots are isolated with a certificate that the kernel checks, and each root gives one solution, read off the equations $v = g_v(t)$. The quantity $t$ is one of the unknowns when that gives such a basis. When each unknown takes the same value at two of the solutions, $t$ is a *separating form* instead: a combination $x + c\,y + c^2 z + \dots$ of the unknowns, tried for $c = 1, 2, \dots$, and the report names it.
