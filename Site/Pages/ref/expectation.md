+++
id = "expectation"
kind = "mode"
title = "expectation"
summary = "The expectation of a function of random variables with known laws: moments, generating functions and mixed moments of independent variables, with the conditions on the parameters."
forms = ["CAS.Command.casExpectationCommand"]
see_also = ["variance", "covariance", "probability", "quantile", "integrate", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [expectation ‹X› ~ ‹law›] ‹f›`
: gives the expectation of ‹f›, a function of the random variable ‹X› with the given law.
`#cas [expectation ‹X› ~ ‹law₁›, ‹Y› ‹Z› ~ ‹law₂›, …] ‹f›`
: does the same for a function of several independent variables. Names in front of one `~` have the same law.
`#cas [expectation ‹X› ~ ‹law›, ‹r› > 0, …] ‹f›`
: takes assumptions on the parameters.
:::

The fourth moment of a normal variable is $m^4 + 6m^2v + 3v^2$. You can look it up, or you can integrate by parts four times, and either way it’s easy to get a coefficient wrong. `expectation` computes it for symbolic $m$ and $v$ and proves the formula for the measures of Mathlib, so you can use it in the next proof as it is.

A moment also doesn’t have to exist. The second moment of a Pareto variable is finite only when its exponent is greater than $2$. The conditions come with the answer, and for one variable the theorem includes that the function is integrable.

## Details and Options

- The laws are `Normal m v`, where $v$ is the *variance*, `Exponential r` and `Gamma a r` with the rate $r$, `ChiSquared k`, `Beta a b`, `Uniform a b`, `Pareto b r` on $[b, \infty)$, `Poisson r`, `Binomial n p`, `Bernoulli p`, `Geometric p`, which counts the failures before the first success, and `DiscreteUniform a b` on the integers from $a$ to $b$.
- A measure of Mathlib on `ℝ`, `ℕ` or `ℤ` is a law as well, such as `gaussianReal 0 1` or `Measure.dirac 3`.
- For one variable the report proves `∫ x, f x ∂μ = A` for the measure `μ` of Mathlib, the same for every random variable with this law, `HasLaw X μ P → ∫ ω, f (X ω) ∂P = A`, and that `f` is integrable. For several variables the theorem has a hypothesis `HasLaw` for each and `iIndepFun ![X, Y, …] P`.
- The function is a sum of products of natural powers of the variables and exponentials of linear forms in them. The coefficients can depend on the parameters.
- For `Exponential`, `Gamma`, `ChiSquared`, `Beta` and `Pareto` it can also have real powers `X^s`, such as `1/X` and `sqrt X`, and for `Beta` powers of `1 - X`. The answer then contains the gamma function when nothing cancels.
- Exponentials are not read for `Beta` and `Pareto`, and for `DiscreteUniform` the function is a polynomial.
- The conditions under which the law is defined and the formula holds are printed under `Conditions`. A condition that follows from your assumptions isn’t repeated.
- Division by zero gives $0$, as everywhere in Lean. This matters for a law that has the point $0$, such as `Bernoulli p`: there `1/X` is $0$ when $X = 0$.
- The degree in one variable is at most 40, and there are at most 200 terms.
- There are no options. You can add a law of your own: prove its moments in the form `CAS.Probability.HasMoments` and give the theorem the attribute `@[cas_law]`. The command and [[cas]] then use it.

## Examples

### Basic Examples

The fourth moment of a normal variable:

```lean
#cas [expectation X ~ Normal m v] X^4
```

---

Two independent variables:

```lean
#cas [expectation X ~ Normal m v, Y ~ Exponential r] X^2*Y
```

---

The moment generating function of the Poisson law:

```lean
#cas [expectation N ~ Poisson r] exp (t*N)
```

### Scope

The expectation of the reciprocal exists for a gamma variable when $a > 1$:

```lean
#cas [expectation X ~ Gamma a r] 1/X
```

---

A real power gives the gamma function:

```lean
#cas [expectation X ~ Exponential r] X^s
```

---

Here the values of the gamma function cancel:

```lean
#cas [expectation X ~ Beta a b] X/(1 - X)
```

---

A law on the natural numbers. The variable is read as a real number:

```lean
#cas [expectation N ~ Binomial n p] N^2
```

---

A measure of Mathlib:

```lean
#cas [expectation X ~ gaussianReal 0 1] X^6
```

### Applications

A log-normal price. The mean of $e^X$ is larger than $e^m$, by half the variance in the exponent:

```lean
#cas [expectation X ~ Normal m v] exp X
```

---

Dividing by $n - 1$ makes the sample variance unbiased. For two observations:

```lean
#cas [expectation X Y ~ Normal m v] ((X - (X + Y)/2)^2 + (Y - (X + Y)/2)^2)
```

---

The kinetic energy of an atom in a gas. Each component of its velocity is normal with the variance $kT/M$, and the answer is $\tfrac{3}{2}kT$:

```lean
#cas [expectation U V W ~ Normal 0 (k*T/M), k > 0, T > 0, M > 0] (M*(U^2 + V^2 + W^2)/2)
```

---

The same laws in a proof. The random variables live on any probability space, and their laws are hypotheses:

```lean
open MeasureTheory ProbabilityTheory in
theorem second_moment_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (h : iIndepFun X P) :
    ∫ ω, (X 0 ω + X 1 ω + X 2 ω) ^ 2 ∂P = 3 := by
  cas

#print axioms second_moment_sum
```

---

[[cas]] also proves that an expectation exists:

```lean
open MeasureTheory ProbabilityTheory in
example (r : ℝ) (hr : 0 < r) : Integrable (fun x ↦ x ^ 3 * Real.exp (-x)) (expMeasure r) := by
  cas
```

### Properties and Relations

[[variance]] and [[covariance]] use the same laws:

```lean
#cas [variance N ~ Poisson r] N
```

---

[[integrate]] takes a density that you write yourself, here that of the exponential law with the rate $1$:

```lean
#cas [integrate x 0 ∞] (x^3 * exp (-x))
```

### Possible Issues

The second moment of this law is infinite:

```lean error
#cas [expectation X ~ Pareto 1 2] X^2
```

---

The reciprocal of a normal variable isn’t integrable, and no theorem gives a formula:

```lean error
#cas [expectation X ~ Normal 0 1] 1/X
```

---

Other functions of the variable are refused, even where the expectation is known in closed form:

```lean error
#cas [expectation X ~ Normal 0 1] sin X
```

### Neat Examples

The square root of an arcsine-distributed variable:

```lean
#cas [expectation X ~ Beta (1/2) (1/2)] sqrt X
```
