+++
id = "schurStable"
kind = "mode"
title = "schurStable"
summary = "When every complex root of a polynomial, or every eigenvalue of a matrix, has absolute value less than 1: the exact condition on the parameters, with a theorem."
forms = ["CAS.Command.casSchurStableCommand"]
see_also = ["stable", "rsolve", "roots", "eigenvalues", "fixedPoints"]
tutorials = ["proving"]
+++

::: usage
`#cas [schurStable ‹z›] (‹p›)`
: decides when every complex root of the polynomial ‹p› in ‹z› has absolute value less than 1, and proves that the printed condition on the parameters is equivalent. An equation `‹p› = ‹q›` works the same way.
`#cas [schurStable ‹z›, ‹a› > 0, …] (‹p›)`
: assumes strict inequalities between the parameters.
`#cas [schurStable] ‹A›`
: decides when every complex eigenvalue of the square matrix ‹A› has absolute value less than 1.
:::

This is [[stable]] for systems that move in steps. A recurrence forgets its initial values exactly when the roots of its characteristic polynomial lie inside the unit circle, and the same condition decides whether a digital filter is stable, whether a time-stepping scheme damps its errors, and whether an autoregressive model in statistics is stationary. `schurStable` proves the exact condition on the coefficients.

The substitution $z = (1 + w)/(1 - w)$ carries the left half-plane to the unit disc, so the work is done by Routh’s table for the polynomial in $w$.

## Details and Options

- For an equation the theorem is `(∀ z : ℂ, p = q → ‖z‖ < 1) ↔ C`, for all real values of the parameters, and for a matrix `(∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) ↔ C`. When `C` always holds, the theorem is the left side alone. When it never holds, the theorem is `∃ z : ℂ, p = q ∧ 1 ≤ ‖z‖`.
- The input, the assumptions and the sign of the leading coefficient follow the rules of [[stable]].
- The conditions are the first column of Routh’s table for the polynomial in $w$. For the degrees 1 and 2 they are the usual ones, and for higher degrees they are equivalent to those of Jury’s table but can look different.
- There are no options. In a proof, [[cas]] proves the three forms of the theorem, and `‖z‖ < 1` for a local `z` with an equation or with `z ∈ spectrum ℂ A` among the hypotheses, when the hypotheses give the conditions.
- For the solutions themselves, `CAS.Polynomial.schurStable_iff_forall_tendsto` says that the roots lie in the disc exactly when every solution of the recurrence tends to $0$, and `CAS.Polynomial.forall_spectrum_norm_lt_one_iff_forall_tendsto` says the same about $x_{m+1} = Ax_m$.

## Examples

### Basic Examples

The stability triangle of a recurrence of order 2:

```lean
#cas [schurStable z] (z^2 + a*z + b = 0)
```

---

With numbers only, the answer is a yes or a no:

```lean
#cas [schurStable z] (z^2 = z/2 + 1/4)
```

### Scope

One root, known up to a parameter:

```lean
#cas [schurStable z] (z = a)
```

---

A cubic:

```lean
#cas [schurStable z] (z^3 + a*z^2 + b*z + c)
```

---

A triangular matrix. The entry above the diagonal doesn’t matter:

```lean
#cas [schurStable] !![1/2, a; 0, 1/3]
```

### Applications

The triangle in its usual form, as a theorem. The condition may be written in any form that `linarith`, `nlinarith` or `grind` identifies with the printed one:

```lean
theorem schurStable_triangle (a b : ℝ) :
    (∀ z : ℂ, z ^ 2 + a * z + b = 0 → ‖z‖ < 1) ↔ |a| < 1 + b ∧ b < 1 := by
  cas

#print axioms schurStable_triangle
```

---

The leapfrog scheme for $y' = -\lambda y$ with the step $h = q/\lambda$ gives $y_{n+1} = y_{n-1} - 2q\,y_n$, and it is unstable for every step:

```lean
#cas [schurStable z] (z^2 + 2*q*z - 1)
```

---

Every orbit $x_{m+1} = Ax_m$ of the triangular matrix above tends to $0$, whatever its last entry is:

```lean
open Filter Topology in
example (a : ℝ) (x : ℕ → Fin 2 → ℝ)
    (hx : ∀ m, x (m + 1) = (!![1 / 2, a; 0, 1 / 3] : Matrix _ _ ℝ).mulVec (x m)) :
    Tendsto x atTop (𝓝 0) :=
  (CAS.Polynomial.forall_spectrum_norm_lt_one_iff_forall_tendsto _).mp (by cas) x hx
```

### Properties and Relations

[[rsolve]] gives the solutions when the coefficients are numbers, and both of these bases are less than 1:

```lean
#cas [rsolve a n] (a (n + 2) = 5/6 * a (n + 1) - 1/6 * a n)
```

```lean
#cas [schurStable z] (z^2 = 5/6*z - 1/6)
```

### Possible Issues

A root on the unit circle isn’t stable. The solutions of $y_{n+1} = -y_n$ keep their absolute value:

```lean
#cas [schurStable z] (z + 1)
```

---

Only a square matrix has eigenvalues:

```lean error
#cas [schurStable] !![1/2, a, 0; 0, 1/3, 1]
```
