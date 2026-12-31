+++
id = "express"
kind = "mode"
title = "express"
summary = "Writes a function as a polynomial in given functions, or proves that there is none and gives a quotient or an equation."
forms = ["CAS.Command.casExpressCommand"]
see_also = ["eliminate", "groebner", "member", "simplify"]
guide = "polynomials"
tutorials = ["proving"]
+++

::: usage
`#cas [express ‹a› = ‹g›, ‹b› = ‹h›, …] (‹f›)`
: writes the function ‹f› in terms of the functions ‹g›, ‹h›, …, which get the names ‹a›, ‹b›, …
`#cas [express ‹a› = ‹g›, …, ‹p› ≠ ‹q›] (‹f›)`
: assumes a condition on the variables.
:::

Every symmetric polynomial in $x$ and $y$ is a polynomial in $x + y$ and $xy$. That’s a theorem, but it doesn’t tell you that $x^2 + y^2 = (x + y)^2 - 2xy$, and for higher powers finding the formula by hand gets tedious. `express` finds it, and not only for symmetric polynomials: you choose the functions that you want to see in the answer.

When there is no such polynomial, `express` proves that too. It then looks for a quotient, and otherwise gives you an equation for ‹f› whose coefficients are polynomials in the given functions.

## Details and Options

- For a polynomial the theorem is `∀ x … a b …, a = g → b = h → … → f = p`, with ‹p› in the names ‹a›, ‹b›, …. For a quotient $p/q$ it has the additional hypothesis $q \ne 0$, which is printed under `Conditions`.
- When ‹f› is not a polynomial in the given functions, the report proves `¬ ∃ P : MvPolynomial (Fin n) ℚ, ∀ x …, f = aeval ![g, h, …] P`.
- The equation for ‹f› has the smallest degree in ‹f› that the basis contains. When no element of the basis contains ‹f›, the output is `none`, under the heading “not a polynomial in the given functions”, which is what the theorem says.
- ‹f› and the given functions are rational functions with rational coefficients, and sines and cosines are allowed as in [[eliminate]]. With a sine or cosine, the report proves the formula or the equation, but not that a polynomial doesn’t exist.
- That a quotient doesn’t exist is not proved.
- A name on the left of `=` is new: it can’t be one of the variables.
- There are no options. In a proof, [[cas]] proves the printed formula from the definitions of ‹a›, ‹b›, … as hypotheses.

## Examples

### Basic Examples

The sum of two squares in the sum and the product:

```lean
#cas [express a = x + y, b = x*y] (x^2 + y^2)
```

---

A quotient, because there is no polynomial:

```lean
#cas [express a = x + y, b = x*y] (1/x + 1/y)
```

### Scope

Three variables, with the elementary symmetric polynomials:

```lean
#cas [express p = x + y + z, q = x*y + y*z + z*x, r = x*y*z] (x^3 + y^3 + z^3)
```

---

The given functions don’t have to be polynomials:

```lean
#cas [express a = x + 1/x] (x^4 + 1/x^4)
```

---

The difference isn’t symmetric. It satisfies a quadratic equation:

```lean
#cas [express a = x + y, b = x*y] (x - y)
```

---

The triple angle, starting from $\cos 3t = \cos^3 t - 3\cos t\,\sin^2 t$:

```lean
#cas [express c = cos t] (cos t^3 - 3 * cos t * sin t^2)
```

### Applications

The first example in a proof:

```lean
theorem express_power_sum (x y a b : ℝ) (ha : a = x + y) (hb : b = x * y) :
    x ^ 2 + y ^ 2 = a ^ 2 - 2 * b := by
  cas

#print axioms express_power_sum
```

### Properties and Relations

[[eliminate]] gives all relations between several functions, and the formula is one of them:

```lean
#cas [eliminate x, y] (f = x^2 + y^2 ∧ a = x + y ∧ b = x*y)
```

### Possible Issues

A quotient can need a condition that the functions themselves don’t have. Here $x$ is a function of $x^2$ and $x^3$, except at $0$:

```lean
#cas [express a = x^2, b = x^3] x
```

---

The names are for the answer, and the functions are written in the variables:

```lean error
#cas [express p = 2*x] (p*x)
```

---

With a cosine alone, `express` gives the equation for the sine, but it doesn’t claim that no polynomial exists:

```lean
#cas [express c = cos t] (sin t)
```

### Neat Examples

The discriminant $(x - y)^2 (y - z)^2 (z - x)^2$ in the coefficients of the cubic with roots $x$, $y$ and $z$:

```lean
#cas [express p = x + y + z, q = x*y + y*z + z*x, r = x*y*z] ((x - y)^2 * (y - z)^2 * (z - x)^2)
```
