+++
id = "cas"
kind = "tactic"
title = "cas"
summary = "Proves the goal by computer algebra whose steps Lean’s kernel checks: identities, derivatives, integrals, limits and bounds."
forms = ["CAS.ExactTactic.tacticCas", "CAS.ExactTactic.casLemmas"]
see_also = ["cas-using", "cas-query", "cas-integrate-primitive", "cas_nf", "cega", "derive", "integrate", "limit", "sign", "round"]
tutorials = ["proving", "first-hour"]
+++

::: usage
`cas`
: proves the goal, or leaves it unchanged and says what each route tried.
`cas [‹l₁›, ‹l₂›]`
: the same, with ‹l₁› and ‹l₂› as local simp lemmas for the routes, such as a definition to unfold or an applied hypothesis.
:::

Inside a proof, `cas` is the main entry point. I wanted one tactic to try on a calculation without first deciding what kind of calculation it is. You state what you want, in Mathlib’s own terms, and write `cas`. It tries a fixed list of routes, from determinants and ideals to derivatives, integrals and bounds on a box, and every route ends in a proof that Lean checks against your goal. If no route works, the goal stays as it was and the message tells you what was tried. That is all a refusal means: it is not a proof that the goal is false. Some routes can say more. When the algebra route computes another value than the stated one, or the certified sign of two closed constants or the bounds of a series, a probability or a quantile contradict the goal, or a statement about a quadratic function fails at a point that `cas` finds, it proves the negation of the goal, says that the goal is false, with the statement it proved, and stops. A hypothesis might prove the goal, so a route does this only when the context holds nothing but local definitions, or when it proves that the statement for all values of the locals is false. Otherwise the route fails like any other and `cas` goes on.

`cas using h` passes a hypothesis such as `x ≠ 0` as evidence for the routes, and it has [[cas-using|its own page]]. So does [[cas-integrate-primitive|`cas [integrate primitive := F]`]], which checks a primitive that you supply.

## Details and Options

- `cas` closes the goal and proves no other statement. It does not change a goal it cannot close.
- Identities and relations: what Mathlib’s `field_simp`, `ring`, `norm_num`, `positivity`, `linarith` and `nlinarith` prove, and real identities that the checked symbolic normalizer proves, such as $\sin^2 x + \cos^2 x = 1$.
- Calculus: `deriv f x = e`, `HasDerivAt f e x`, `HasDerivWithinAt`, `DifferentiableAt`, `iteratedDeriv n f x = e` for a literal `n`, nested derivatives, and `Continuous`, `ContinuousOn`, `Differentiable`, `ContDiff`, `AnalyticAt` and their relatives over `ℝ`.
- Integrals: `(∫ x in a..b, f x) = v` and improper integrals such as `(∫ t in Set.Ioi 0, f t) = v`, also with their integrability, `IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = v`, by an analytic theorem, one integration by parts or a checked primitive. The function can also have several formulas, with `if`, `|u|`, `max` and `min`, or contain a natural number $n$, as in `∫ x in 0..π, x * sin (n * x)`, and then inequalities are goals too.
- Fourier series: the convergence `Tendsto (fun N ↦ A + ∑ n ∈ Finset.Icc 1 N, t n x) atTop (𝓝 (f x))` at the points `x ∈ Set.Icc p q` of an interval, for the functions of [[fourierSeries]], [[fourierSinSeries]] and [[fourierCosSeries]], and equations with their coefficients.
- The theorems that the `#cas` modes print: algebra, matrices and number theory, limits at a rational point and at `atTop` and `atBot`, the sign of a polynomial and counts of real roots.
- Recurrences: `a t = Y` and `∀ n, a n = Y n` for a sequence `a : ℕ → ℝ` whose linear recurrence and initial values are hypotheses, by the theorem of [[rsolve]].
- Finite sums: `∑ k ∈ I, f k = g` for an interval `I` of natural numbers with a variable upper bound, with binomial coefficients, factorials, powers and parameters in `f` and `g`, by the method of [[sum]].
- Series: `Summable f`, `HasSum f v`, equations and inequalities with `∑' k, f k`, and conjunctions of these, for the summands of [[nsum]], also for sums in order, `∑'[SummationFilter.conditional ℕ] k, f k`. The bounds of the sum are computed to as many digits as the goal needs. An equation needs a rational sum, and a false statement is refuted.
- Power series: `HasSum f v`, `Summable f` and equations with `∑' n, f n` for `f n = a n * x ^ n` or `a n / z ^ n` with parameters, where `a` is a sequence of [[generatingFunction]] or has a linear recurrence and first values among the hypotheses. The hypotheses must give the conditions for the convergence, such as `|x| < 1`.
- Stability: `∀ s : ℂ, L = R → s.re < 0` and `∀ μ ∈ spectrum ℂ A, μ.re < 0`, their equivalence with a condition on real parameters, the same with `‖s‖ < 1`, and the existence of a root outside the region, by the tests of [[stable]] and [[schurStable]].
- Equilibria and fixed points: `StableEquilibrium f a`, `UnstableEquilibrium f a`, `StableFixedPoint f a` and `UnstableFixedPoint f a` from `CAS.Dynamics`, and the negations of the stable ones, for `f = fun x : ℝ ↦ …` or `f = fun v : Fin n → ℝ ↦ ![…]`, by the method of [[equilibria]] and [[fixedPoints]]. Also the solutions of a system with parameters, `f = 0 ∧ g = 0 ↔ x = a ∧ y = b ∨ …`.
- Ideals and determinants: `f ∈ Ideal.span {g₁, …, gₘ}` and equalities of spans, with cofactors from a Gröbner basis, `f ∉ Ideal.span {g₁, …, gₘ}` in `MvPolynomial (Fin n) ℚ`, and goals with determinants of matrix literals.
- Elimination: an equation between real numbers that follows from equations between rational functions with further variables, and `(∀ t : ℝ, aeval ![f, g] P = 0) ↔ P ∈ Ideal.span S` for rational functions `f` and `g` of `t`, by the method of [[eliminate]].
- Expectations: equations and inequalities with `∫ ω, f (X ω) ∂P`, `Var[f; P]`, `cov[f, g; P]`, moments and moment generating functions, and `Integrable f P`. The laws are those of [[expectation]], with `P` a law or with hypotheses `HasLaw X μ P` and the independence that the function needs.
- Probabilities and quantiles: equations and inequalities with `μ.real s`, `P.real {ω | p (X ω)}` and `cdf μ x` for the events of [[probability]], and with the least number of [[quantile]], also as `IsLeast {y | p ≤ μ.real (Set.Iic y)} x`.
- Finite Markov chains, with a transition matrix `P` or a rate matrix `G` that is written out: `μ.real {ω | ∃ n, X n ω ∈ A} = p` and `∫⁻ ω, hittingTime A (X · ω) ∂μ = t` from `IsMarkovChain P X μ`, `q = ![…]` from `q ᵥ* P = q` or `q ᵥ* G = 0`, and the limits of `P ^ n` and `exp (t • G)`, by the methods of [[stationary]], [[hittingProbability]] and [[hittingTime]].
- Minima and maxima of quadratic functions: `m ≤ J ∧ (J = m ↔ x = s ∧ y = t)`, where `J` is a function of real variables, a mean of squares as in [[fit]], or the squared distance of [[leastSquares]], and `∀ B, ∃ x y, J < B` when there is no minimum. Also the theorems that [[minimize]] and [[maximize]] print for linear inequalities between the unknowns.
- Laws that hold in all units: from a hypothesis that a function changes with the units as its dimension says, `∃ g, ∀ ρ v …, 0 < ρ → … → F ρ v … = A * g p …` with a monomial `A` and dimensionless products `p`, equations between values of `F`, and the equivalence that [[dimensionless]] prints.
- Inequalities `a ≤ b` and `a < b` whose difference is quadratic in several variables, also under linear equations and inequalities between them, by the minimum of the difference, as in [[minimize]]. When the goal fails at the point where the minimum is attained, `cas` proves that, says that the goal is false, and stops.
- Matrix literals with rational entries: `A⁻¹ = B` over a commutative ring such as `ℚ`, `ℝ`, `ℂ`, `ℤ` or `ZMod n`, `Matrix.rank A = r` over a field of characteristic zero or `ZMod p`, and `Matrix.charpoly A = p` over `ℚ`. Also the LU factorizations of [[luDecomposition]] and [[pluDecomposition]], with the factors written out or quantified with `∃`.
- Laguerre, Jacobi and Gegenbauer polynomials: `Polynomial.eval x P = e` for one of `CAS.Analysis.SpecialFunctions.laguerre`, `jacobi` and `gegenbauer` at a numeral degree and rational parameters, in a field of characteristic zero, by the expansion that [[LaguerreL]], [[JacobiP]] and [[GegenbauerC]] print.
- Inequalities on real variables that hypotheses bound by rational numbers, such as `0 ≤ x` and `x ≤ 1`, by the box route of [[cega]].
- Closed constants: `a < b`, `a ≤ b`, `a > b`, `a ≥ b`, `a ≠ b` and `a = b` between closed real terms, not all rational, such as `Real.exp (Real.pi * Real.sqrt 163) < 640320 ^ 3 + 744`, by the sign and zero searches of [[sign]], and the rounding `Model.roundReal fmt mode x = Model.ofNatBits w` of a closed real term to an IEEE format of FloatLib, by the search of [[round]]. A sign that contradicts the goal ends the search with “this goal is false” when every local is a local definition.
- The routes run in a fixed order: determinants, the classical polynomials, ideals, the `#cas` theorems, derivatives, dimensional analysis, minima of quadratic functions, integrals, the checked evaluator, equilibria, Markov chains, definite sums, order relations between closed constants, expectations, probabilities, Fourier series, series, quantiles, recurrences, stability of polynomials, power series, arithmetic, equation hypotheses, the checked identity route, identities and roundings of closed constants, the box route, elementary rewrites, elimination, quadratic inequalities, systems with parameters, `norm_num`, and `grind` last. With the optional [Hex library](guide:hex), its route for irreducibility, determinants and primality comes first.
- A derivative or an integral whose function needs a condition, such as $x \ne 0$ for $\log x$, takes it from a hypothesis in the local context or from `cas using h`.
- `set_option cas.grindHeartbeats n` sets the budget of the `grind` and `norm_num` fallbacks in thousands of heartbeats, by default `20000`, and `0` turns them off.
- `set_option cas.maxDerivativeSteps n` caps the goals of a proof by the derivative rules, by default `512`.
- `set_option cas.constant.maxBits n` sets the largest working precision of the routes for closed constants, by default `2048` bits.
- `set_option trace.cas.fallback true` shows the whole diagnostics of the `grind` and `norm_num` fallbacks in the report of a failure.

## Examples

### Basic Examples

The Pythagorean identity:

```lean
example (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  cas
```

---

A derivative, stated with Mathlib’s `deriv`:

```lean
example (x : ℝ) : deriv Real.sin x = Real.cos x := by
  cas
```

---

A definite integral. `cas` finds an antiderivative and checks it:

```lean
example : (∫ x in (0 : ℝ)..1, x * Real.exp x) = 1 := by
  cas
```

### Scope

An identity that needs a hypothesis. Without `hx`, the statement is false in Lean at $x = \pm 1$:

```lean
example (x : ℝ) (hx : x ^ 2 - 1 ≠ 0) :
    (x ^ 4 - 1) / (x ^ 2 - 1) = x ^ 2 + 1 := by
  cas
```

---

Higher derivatives, nested ones included:

```lean
example (x : ℝ) :
    iteratedDeriv 3 (fun x ↦ Real.sin (2 * x)) x = -8 * Real.cos (2 * x) := by
  cas
```

```lean
example (x : ℝ) (hx : 0 < x) :
    deriv (fun x ↦ deriv Real.sqrt x) x = -1 / (4 * x * Real.sqrt x) := by
  cas
```

---

Smoothness and analyticity:

```lean
example : AnalyticAt ℝ (fun x ↦ Real.exp (Real.sin x) / (1 + x ^ 2)) 0 := by
  cas
```

```lean
example : ContinuousOn (fun x ↦ Real.log x / x) (Set.Ioi 0) := by
  cas
```

---

Integrals with symbolic limits, and over the whole line:

```lean
example (a b : ℝ) : (∫ t in a..b, Real.sin t) = Real.cos a - Real.cos b := by
  cas
```

```lean
example : ∫ x : ℝ, 1 / (1 + x ^ 2) = Real.pi := by
  cas
```

---

Limits, written with Mathlib’s filters:

```lean
open Filter Topology in
example : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  cas
```

```lean
open Filter Topology in
example : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
  cas
```

---

The sign of a polynomial, and how many real roots it has:

```lean
example : ∀ x : ℝ, x ^ 4 - 4 * x + 3 ≥ 0 := by
  cas
```

```lean
open Polynomial in
example : Fintype.card ((X ^ 5 - 4 * X + 2 : ℚ[X]).rootSet ℝ) = 3 := by
  cas
```

---

A bound on a box, from the hypotheses on `x` and `y`:

```lean
example (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 2 ≤ y) (hy' : y ≤ 3) :
    Real.exp (x * y) ≤ 21 := by
  cas
```

---

Order relations, identities and roundings of closed constants, by the searches of [[sign]] and [[round]]:

```lean
example : Real.exp Real.pi ≠ 23 := by
  cas
```

```lean
example : Real.sqrt (3 + 2 * Real.sqrt 2) - Real.sqrt (3 - 2 * Real.sqrt 2) = 2 := by
  cas
```

```lean
open FloatLib.Floats.Formats.BinaryInterchange in
example : Model.roundReal FloatFormat.binary64 .nearest Real.pi =
    Model.ofNatBits 0x400921FB54442D18 := by
  cas
```

---

Matrices and polynomials over $\mathbb{Q}$:

```lean
example : (!![(1 : ℚ), 2; 3, 4])⁻¹ = !![-2, 1; 3 / 2, -1 / 2] := by
  cas
```

The rank of a matrix depends on the field. Modulo 2, the rows of this one are equal:

```lean
example : Matrix.rank !![(1 : ZMod 2), 1; 1, 3] = 1 := by
  cas
```

```lean
open Polynomial in
example : gcd (X ^ 2 - 1 : ℚ[X]) (X ^ 2 - 2 * X + 1) = X - 1 := by
  cas
```

### Options

`cas [l₁, l₂]` hands lemmas to the routes. Here an applied hypothesis rewrites `f (x + 1)` first:

```lean
example (f : ℝ → ℝ) (x : ℝ) (hf : ∀ t, f t = t ^ 2) : f (x + 1) = x ^ 2 + 2 * x + 1 := by
  cas [hf (x + 1)]
```

---

A definition to unfold works the same way:

```lean
def shifted (t : ℝ) : ℝ := t ^ 2 + 2 * t

example (x : ℝ) : shifted (x - 1) = x ^ 2 - 1 := by
  cas [shifted]
```

### Applications

`cas` proves a bound that `linarith` then uses. Only the three standard axioms are used:

```lean
theorem exp_lt_four (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : Real.exp x < 4 := by
  have h : Real.exp x ≤ 3 := by cas
  linarith

#print axioms exp_lt_four
```

---

Nicomachus’s theorem, the sum of the first $n$ cubes:

```lean
example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  cas
```

### Properties and Relations

`#cas` prints a theorem, and `cas` proves the same statement in a proof:

```lean
#cas [derive x] (tan x)
```

```lean
example (x : ℝ) (h : Real.cos x ≠ 0) :
    HasDerivAt (fun x ↦ Real.tan x) (1 / Real.cos x ^ 2) x := by
  cas
```

---

[[cas-query|`cas?`]] runs the same routes and tells you the call to keep in your proof:

```lean
example (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : Real.exp x ≤ 3 := by
  cas?
```

### Possible Issues

A false statement is refused. The message lists what each route tried, and it does not prove that the goal is false:

```lean error
example (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 2 := by
  cas
```

---

A wrong value of a matrix, polynomial or number theory command is refuted. The message says that the goal is false and gives the statement `cas` proved:

```lean error
example : Matrix.rank !![(1 : ℚ), 2; 2, 4] = 2 := by
  cas
```

---

So is a false order relation between closed constants:

```lean error
example : 640320 ^ 3 + 744 < Real.exp (Real.pi * Real.sqrt 163) := by
  cas
```

---

A wrong derivative. `#cas [derive x] (x ^ 2)` prints the one that is right:

```lean error
example (x : ℝ) : deriv (fun x ↦ x ^ 2) x = 3 * x := by
  cas
```

---

`cas` has no modes. The words of `#cas`, such as `derive` and `integrate`, are not lemmas:

```lean error
example (x : ℝ) : deriv Real.sin x = Real.cos x := by
  cas [derive]
```

---

The box route needs rational bounds on every variable. For all real $x$, this one is Mathlib’s `Real.add_one_le_exp`:

```lean error
example (x : ℝ) : Real.exp x ≥ x + 1 := by
  cas
```

### Neat Examples

A power of 2 with a 27 digit exponent, modulo a prime:

```lean
example : (2 : ℕ) ^ 123456789123456789123456789 % 1000000007 = 612059118 := by
  cas
```

---

You can teach `cas` a derivative. Here is a function it cannot read, the integral of a Gaussian from 0 to $x$, with the fundamental theorem of calculus registered as a rule:

```lean
noncomputable def gaussInt (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

theorem hasDerivAt_gaussInt (x : ℝ) : HasDerivAt gaussInt (Real.exp (-x ^ 2)) x :=
  (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 x).hasDerivAt

attribute [cas_deriv] hasDerivAt_gaussInt
```

Now `cas` applies the rule together with the chain rule:

```lean
example (x : ℝ) : deriv (fun x ↦ gaussInt (x ^ 2)) x = 2 * x * Real.exp (-x ^ 4) := by
  cas
```

---

A product that telescopes:

```lean
example : ∀ n : ℕ, ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) / k = n + 1 := by
  cas
```
