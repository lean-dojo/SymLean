+++
id = "stable"
kind = "mode"
title = "stable"
summary = "When every complex root of a polynomial, or every eigenvalue of a matrix, has negative real part: the exact condition on the parameters, with a theorem."
forms = ["CAS.Command.casStableCommand"]
see_also = ["schurStable", "roots", "eigenvalues", "dsolve", "reduce", "equilibria"]
tutorials = ["proving"]
+++

::: usage
`#cas [stable ‹s›] (‹p›)`
: decides when every complex root of the polynomial ‹p› in ‹s› has negative real part, and proves that the printed condition on the parameters is equivalent. An equation `‹p› = ‹q›` works the same way.
`#cas [stable ‹s›, ‹m› > 0, …] (‹p›)`
: assumes strict inequalities between the parameters.
`#cas [stable] ‹A›`
: decides when every complex eigenvalue of the square matrix ‹A› has negative real part.
:::

A linear system comes to rest exactly when the roots of its characteristic polynomial lie in the left half of the complex plane. It doesn’t matter whether the system is a circuit, a reaction near equilibrium, an aircraft or a population model, and it’s rarely the roots themselves that I want. I want to know which gains, rates or masses are allowed. `stable` answers that question without finding a root: it computes the first column of Routh’s table with your parameters in it, and the theorem says that the roots are in the left half-plane *exactly* when the printed inequalities hold.

For a matrix the characteristic polynomial comes first, from the Faddeev–LeVerrier recursion, and it is proved to be Mathlib’s `charpoly`. No determinant is expanded.

## Details and Options

- For an equation the theorem is `(∀ s : ℂ, p = q → s.re < 0) ↔ C`, for all real values of the parameters, and for a matrix `(∀ μ ∈ spectrum ℂ A, μ.re < 0) ↔ C`. When `C` always holds, the theorem is the left side alone. When it never holds, the theorem is `∃ s : ℂ, p = q ∧ 0 ≤ s.re`.
- The equation is polynomial in ‹s›. Its coefficients, and the entries of ‹A›, are polynomials with rational coefficients in the parameters and in any other real terms without ‹s›, such as $\cos\theta$ or $\pi$. A divisor has to be a number.
- An assumption is a strict inequality `a < b` or `a > b` between parameters. The table is divided by every factor that the assumptions make positive, so assumptions can shorten the answer.
- The sign of the leading coefficient has to be known. When the assumptions don’t give it, the theorem assumes that it is positive, and the report says so under `Conditions`.
- The printed conditions are equivalent to stability, but they aren’t always independent of each other. A condition that `positivity` proves is dropped, and of several rational bounds on one parameter the strongest stays.
- The kernel checks every row of the table as an identity between polynomials (`CAS.Polynomial.stabilityCertified`), and Routh’s criterion itself is proved for polynomials of every degree (`CAS.Polynomial.HurwitzStable.routh_step`).
- The input has degree at most 32 in all its variables together, before it is expanded. Below that the size of the table decides: the general polynomial of degree 6, with six parameters, fits the default limits, and that of degree 7 needs a larger `maxHeartbeats`.
- There are no options. In a proof, [[cas]] proves the three forms of the theorem, and `s.re < 0` for a local `s` with an equation or with `s ∈ spectrum ℂ A` among the hypotheses, when the hypotheses give the conditions.
- For the solutions themselves, `CAS.Polynomial.hurwitzStable_iff_forall_tendsto` says that a polynomial is stable exactly when every solution of its differential equation tends to $0$, and `CAS.Polynomial.forall_spectrum_re_neg_iff_forall_tendsto` says the same about $x' = Ax$.

## Examples

### Basic Examples

A feedback loop with gain $K$. It is stable for $0 < K < 6$ and for no other gain:

```lean
#cas [stable s] (s^3 + 2*s^2 + 3*s + K = 0)
```

---

A matrix with parameters, here a damped oscillator written as a system of two equations:

```lean
#cas [stable] !![0, 1; -k, -b]
```

### Scope

With numbers only, the answer is a yes or a no. One of these roots has a real part that is not negative:

```lean
#cas [stable s] (s^4 + s^3 + s^2 + s + 1)
```

---

The mass $m$ is the leading coefficient, and its sign becomes an assumption:

```lean
#cas [stable s] (m*s^2 + b*s + k = 0)
```

---

With the mass and the stiffness positive, only the damping is left to decide:

```lean
#cas [stable s, m > 0, k > 0] (m*s^2 + b*s + k = 0)
```

---

The general quartic:

```lean
#cas [stable s] (s^4 + a*s^3 + b*s^2 + c*s + d)
```

---

Coefficients can contain other functions of the parameters. The exponential is positive, so only the cosine is left:

```lean
#cas [stable s] (s^2 + cos t * s + exp t)
```

---

A ring of four identical stages with feedback gain $K$:

```lean
#cas [stable] !![-1, 1, 0, 0; 0, -1, 1, 0; 0, 0, -1, 1; -K, 0, 0, -1]
```

### Applications

The condition in a proof. The gain is in the stable range, so `cas` proves the bound for every root:

```lean
theorem stable_cubic (K : ℝ) (h₀ : 0 < K) (h₁ : K < 6) (s : ℂ)
    (hs : s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0) : s.re < 0 := by
  cas

#print axioms stable_cubic
```

---

Every solution of the damped oscillator, as a system $x' = Ax$, tends to $0$:

```lean
open Filter Topology in
example (k b : ℝ) (hk : 0 < k) (hb : 0 < b) (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, HasDerivAt x (!![0, 1; -k, -b].mulVec (x t)) t) : Tendsto x atTop (𝓝 0) :=
  (CAS.Polynomial.forall_spectrum_re_neg_iff_forall_tendsto _).mp (by cas) x hx
```

### Properties and Relations

[[dsolve]] gives the solutions when the coefficients are numbers. Here every one of them contains a decaying exponential:

```lean
#cas [dsolve y x] (y'' + 3 * y' + 2 * y = 0)
```

```lean
#cas [stable s] (s^2 + 3*s + 2)
```

### Possible Issues

A root on the imaginary axis isn’t stable. The solutions of $y'' + y = 0$ don’t grow, but they don’t tend to $0$ either:

```lean
#cas [stable s] (s^2 + 1)
```

---

A parameter in a denominator is refused. Multiplying by $K$ changes the inequalities when $K < 0$, so you choose the sign yourself, in an assumption:

```lean error
#cas [stable s] (s + 1/K)
```

```lean
#cas [stable s, K > 0] (K*s + 1)
```

---

A delay gives an equation with infinitely many roots, which is not a polynomial equation:

```lean error
#cas [stable s] (s^2 + exp (-s))
```

---

Without the conditions among the hypotheses, `cas` says what is missing:

```lean error
example (K : ℝ) (hK : 0 < K) : ∀ s : ℂ, s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0 → s.re < 0 := by
  cas
```

### Neat Examples

Eight identical stages in a ring allow a gain below about 1.88, which is $\sec^8(\pi/8)$. The conditions say this without a trigonometric function:

```lean
#cas [stable] !![-1, 1, 0, 0, 0, 0, 0, 0; 0, -1, 1, 0, 0, 0, 0, 0; 0, 0, -1, 1, 0, 0, 0, 0; 0, 0, 0, -1, 1, 0, 0, 0; 0, 0, 0, 0, -1, 1, 0, 0; 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 0, 0, 0, -1, 1; -K, 0, 0, 0, 0, 0, 0, -1]
```
