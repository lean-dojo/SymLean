+++
id = "dimensionless"
kind = "mode"
title = "dimensionless"
summary = "Finds the dimensionless products of physical quantities and the most general law for another quantity that holds in all units."
forms = ["CAS.Command.casDimensionlessCommand"]
see_also = ["eliminate", "fit", "solve", "cas"]
guide = "equations"
tutorials = ["proving"]
+++

::: usage
`#cas [dimensionless ‹x› : ‹d›, ‹y› : ‹e›, …] (‹F› : ‹D›)`
: finds the most general law for a quantity ‹F› of the dimension ‹D› that depends on ‹x›, ‹y›, ….
`#cas [dimensionless ‹x› : ‹d›, …, ‹x› ∈ ℝ] (‹F› : ‹D›)`
: lets the quantity ‹x› have any sign.
`#cas [dimensionless ‹x› : ‹d›, ‹y› : ‹e›, …]`
: finds the independent dimensionless products of the quantities.
:::

A formula in physics can’t depend on whether you measure in meters or in feet. That sounds harmless, but it says a lot. If the period of a pendulum depends only on its length $\ell$, the mass and the gravitational acceleration $g$, then the period is a constant times $\sqrt{\ell/g}$, and the mass has no influence. No equation of motion is needed. Buckingham’s theorem is the general statement: a law that holds in all units is a relation between dimensionless products, such as the Reynolds number.

You give the quantities with their dimensions, and `dimensionless` finds the products. The theorem is about an arbitrary function $F$ of real numbers. It says that $F$ changes with the units as its dimension says if and only if it has the printed form.

## Details and Options

- A dimension is a product of powers of names, such as `M*L/T^2`, and the exponents can be fractions. The names are the base dimensions, and you can choose any names. The dimension `1` is for a number without dimension, such as an angle.
- The quantities are positive. The exceptions are quantities of dimension `1` and those listed as `‹x› ∈ ℝ`, which can be any real number. The dimension of such a quantity has to be a product of powers of the dimensions of the positive ones.
- In the theorem the factors of the units are positive numbers `M`, `L`, …, one for each base dimension. For the drag force below the hypothesis is `F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ`, for all of them.
- The report also proves that the function of the products is ‹F› itself, with some of the quantities equal to `1`.
- The first quantities with independent dimensions serve as units, and each other quantity gives one product. So the order of the quantities decides which products you see. Any other choice describes the same laws.
- When there is no dimensionless product, the law has a constant ‹c› that dimensional analysis can’t find.
- When the dimension of ‹F› is not a product of powers of the other dimensions, the report proves that ‹F› is `0`.
- Without ‹F› the theorem is about a relation between the quantities, and a second one says that the products take all positive values, so none of them is a function of the others.
- There are no options. In a proof, [[cas]] uses the hypothesis about the units. The products and the monomial are then those of the goal.

## Examples

### Basic Examples

The drag force on a body of size $d$ in a flow. It depends on one number, the inverse of the Reynolds number:

```lean
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T)] (F : M*L/T^2)
```

---

The period of a pendulum. The mass is in the list, and it doesn’t appear in the answer:

```lean
#cas [dimensionless ℓ : L, g : L/T^2, m : M] (t : T)
```

### Scope

An angle has the dimension `1`. With the amplitude $\theta$ in the list, the constant becomes a function:

```lean
#cas [dimensionless ℓ : L, g : L/T^2, m : M, θ : 1] (t : T)
```

---

Several products. This is the pressure drop in a rough pipe for each unit of its length, with the Reynolds number and the relative roughness:

```lean
#cas [dimensionless d : L, v : L/T, ρ : M/L^3, μ : M/(L*T), ε : L] (p : M/(L^2*T^2))
```

---

The products alone. The elementary charge $q$ and three other constants of nature give one number, the inverse of the fine-structure constant up to a factor $4\pi$:

```lean
#cas [dimensionless q : I*T, ε₀ : I^2*T^4/(M*L^3), ħ : M*L^2/T, c : L/T]
```

---

A velocity $x$ that can be negative:

```lean
#cas [dimensionless v x : L/T, m : M, x ∈ ℝ] (E : M*L^2/T^2)
```

### Applications

A law in the form that engineers use, with a drag coefficient that depends on the Reynolds number. The constants $1/2$ and $\pi/4$ are part of the goal:

```lean
theorem drag_coefficient (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ) :
    ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      F ρ v d μ = C (ρ * v * d / μ) * (ρ * v ^ 2 / 2) * (Real.pi * d ^ 2 / 4) := by
  cas

#print axioms drag_coefficient
```

---

A test with a model. A tenth of the size at ten times the speed in the same fluid has the same Reynolds number, and the same drag:

```lean
example (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ)
    (ρ v d μ : ℝ) (hρ : 0 < ρ) (hv : 0 < v) (hd : 0 < d) (hμ : 0 < μ) :
    F ρ (10 * v) (d / 10) μ = F ρ v d μ := by
  cas
```

### Properties and Relations

A function that satisfies `f (c * x) (c * y) = c ^ 2 * f x y` for positive `c` is a law with one base dimension. So the theorem also describes homogeneous functions:

```lean
#cas [dimensionless x y : L] (f : L^2)
```

---

[[eliminate]] finds relations between functions that you know. `dimensionless` knows only how the functions change with the units.

### Possible Issues

A force can’t be computed from a velocity and a length alone, because neither contains a mass. The theorem says that the only such law is $F = 0$:

```lean
#cas [dimensionless v : L/T, d : L] (F : M*L/T^2)
```

---

A sum isn’t a dimension:

```lean error
#cas [dimensionless x : L + T] (E : L^2)
```

---

A quantity of any sign can’t serve as a unit, so another one has to have its dimension:

```lean error
#cas [dimensionless x : L, y : T, y ∈ ℝ] (E : L)
```

### Neat Examples

In 1950 G. I. Taylor published an estimate of the energy of the first atomic bomb, from photographs that showed the radius of the blast at given times. This is the law he used, and the constant is close to $1$:

```lean
#cas [dimensionless E : M*L^2/T^2, ρ : M/L^3, t : T] (R : L)
```

---

Kepler’s third law, from Newton’s constant and the mass of the sun:

```lean
#cas [dimensionless G : L^3/(M*T^2), M : M, a : L] (T : T)
```
