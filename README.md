<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset=".github/assets/readme-heading-dark.png">
    <img src=".github/assets/readme-heading.png" alt="SymLean: A Verified Computer Algebra System in Lean" width="838">
  </picture>
</h1>

Computer algebra systems such as Mathematica, Maple and SymPy have long been part of how we do
mathematics. Whether we are deriving an equation, working out an integral or simplifying a
particularly unpleasant expression, it is often much easier to ask a computer to do the calculation.
But when formalizing mathematics in Lean, we still need to prove that the resulting expression is
correct. This can take considerably more effort than finding the answer itself. SymLean grew out of
our interest in making these two processes work together. We wanted something that feels like a
conventional computer algebra system but produces Lean theorems that we can use directly in our
proofs.

The library covers symbolic algebra, differentiation, integration, series expansions, limits,
equation solving, special functions and certified numerical computation. We can run a calculation
interactively with `#cas`, or inside an existing Lean proof with the `cas` and `cega` tactics. The
nice part is that the algorithms we use to find an answer don't have to be trusted. They can be
heuristic, and we can even delegate computations to external computer algebra systems.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="Site/Static/figures/architecture-dark.svg">
    <img src="Site/Static/figures/architecture-light.svg" width="100%" alt="SymLean's own search and, optionally, SymPy, SageMath, Maxima, Giac, Singular, PARI/GP, FLINT and Gappa through CASOracle and DSLean propose answers; SymLean builds certificates and proofs with Mathlib and FloatLib, and Lean's kernel checks the theorem, here x^4 - 1 = (x - 1)(x + 1)(x^2 + 1).">
  </picture>
</p>

Dashed arrows are proposals, which nobody has to trust. SymLean turns them into certificates and
proofs with Mathlib and FloatLib, and Lean's kernel checks the result.

[Documentation](https://lean-dojo.github.io/SymLean/docs/index.html) · [Getting
started](https://lean-dojo.github.io/SymLean/docs/tutorial/first-hour.html) · [Why
SymLean](https://lean-dojo.github.io/SymLean/docs/guide/why.html) · [Trust assumptions](TRUST.md)

## Installation

From a checkout of this repository, fetch the Mathlib cache and build SymLean:

```bash
lake exe cache get
lake build
```

Use the Lean version in [lean-toolchain](lean-toolchain) (`v4.37.0`, with Mathlib `v4.37.0`).
Dependency versions are pinned in [lake-manifest.json](lake-manifest.json).

In your own Lake project, add SymLean with `require`:

```lean4
require SymLean from git "https://github.com/lean-dojo/SymLean.git" @ "main"
```

Then run `lake update SymLean` and `lake exe cache get`, and start a file with `import CAS`. A library
that reads files into proofs with `include_str` or `json_data%` should add SymLean's facet
`SymLean.embeddedInputs` to its `needs`, so that Lake rebuilds a module when such a file changes (see
the [library guide](https://lean-dojo.github.io/SymLean/docs/guide/library.html#certificates)).

## An example

If you have used Mathematica, Maple or SymPy, `#cas` will feel familiar: you give it a mode and an
expression, and it answers. The difference is that every answer comes back as a theorem that Lean
has checked. Here is a short session, with the answers SymLean prints:

```lean4
import CAS

#cas [factor] (2*x^3 - 3*x^2 + 1)                 -- (x - 1)^2*(2*x + 1)
#cas [derive x] (x ^ 2 * sin x)                   -- x*(2*sin(x) + x*cos(x))
#cas [integrate x] (atan x)                       -- x*atan(x) - 1/2*log(1 + x^2)
#cas [integrate x in [0, 1]] (x * exp x)          -- 1
#cas [limit x → 0] (sin x / x)                    -- 1
#cas [series x 0 7] (sin x)                       -- x - 1/6*x^3 + 1/120*x^5 - 1/5040*x^7 + o(x^7)
#cas [sum k 1 n] (k^2)                            -- n*(n + 1)*(2*n + 1)/6
#cas [solve x] (x ^ 2 = 1)                        -- x = 1 ∨ x = -1
#cas [roots x] (x ^ 5 - x - 1 = 0)                -- 1.16730397826141868425, the only real root
#cas [dsolve y x] (y'' + 3*y' + 2*y = 0)          -- y(x) = c₁*exp(-x) + c₂*exp(-(2*x))
#cas [eigenvalues] !![2, 0, 0; 0, 3, 4; 0, 4, 9]  -- [1, 2, 11]
#cas (zeta 4)                                     -- pi^4/90
#cas [nintegrate x in [0, 1]] (exp (-x^2))        -- 0.746824 ± 10^-6
#cas [simplify] ((x ^ 4 - 1) / (x ^ 2 - 1))       -- x^2 + 1, when x^2 - 1 ≠ 0
```

Each line also prints the theorem behind its answer, with the conditions under which it holds:
the simplification needs $x^2 - 1 \neq 0$, the root is enclosed in an interval of width $10^{-20}$, and the
numerical integral comes with its error bound. Variables need no declaration.

In a proof, the tactics do the same work on your own goals:

```lean4
theorem integral_x_exp : ∫ x in (0 : ℝ)..1, x * Real.exp x = 1 := by
  cas

example (x : ℝ) (hx : x ≠ 0) : x / x = 1 := by
  cas

example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * (1 - x) ≤ 1 / 4 := by
  cega
```

`cas` proves the definite integral in Mathlib's own terms. The second goal needs `hx`, because
division in Lean is total: $x/0 = 0$, so at $x = 0$ the left side is $0/0 = 0$. Without `hx` the
tactic fails and names the missing hypothesis `x ≠ 0`. `cega` proves the bound $x(1 - x) \le 1/4$ on
$[0, 1]$. `cas?` and `cega?` suggest a tactic call to keep.

## What you can work with

Every mode has a page with examples in the
[documentation](https://lean-dojo.github.io/SymLean/docs/index.html).

### Algebra and polynomials

- **Simplifying.** `simplify` and `fullSimplify` rewrite an expression and prove that the result
  equals it under the conditions they print: cancelling $d$ adds $d \neq 0$. `together`, `cancel`
  and `apart` handle fractions.
  See the [algebra guide](https://lean-dojo.github.io/SymLean/docs/guide/algebra.html).
- **Expanding and factoring.** `expand`, `factor`, `collect` and `trigExpand` prove identities for
  all real values. `factor` finds rational roots and perfect powers, and doesn't claim that what's
  left is irreducible. With the optional `CASHex` library, Hex factors it completely over the
  rationals. See [`factor`](https://lean-dojo.github.io/SymLean/docs/ref/factor.html).
- **Polynomials.** Coefficients, degrees, division with remainder, gcds with their Bézout cofactors
  and interpolation, all about Mathlib's `ℚ[X]`.
  See the [polynomials guide](https://lean-dojo.github.io/SymLean/docs/guide/polynomials.html).
- **Gröbner bases.** `groebner` proves that its basis spans the same ideal and, by Buchberger's
  criterion, that it is a Gröbner basis. `member` decides ideal membership, with explicit
  cofactors or a proof that there are none.
  See [`groebner`](https://lean-dojo.github.io/SymLean/docs/ref/groebner.html).
- **Elimination.** `eliminate` turns a parametrization into an implicit equation, such as
  $x^3 + y^3 = 3xy$ for the folium of Descartes. For rational functions it proves that every
  polynomial relation follows from the printed ones. `express` writes a function as a polynomial in
  others, such as $x^3 + y^3$ in $x + y$ and $xy$, or proves for rational functions that it isn't
  one.
  See [`eliminate`](https://lean-dojo.github.io/SymLean/docs/ref/eliminate.html).

### Equations and linear algebra

- **Equations.** `solve` and `roots` prove that no real solution is missing, and irrational roots
  come in intervals that hold exactly one root each. `reduce` proves where a polynomial inequality
  holds, and `findRoot` encloses a root of any equation.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/equations.html).
- **Matrices.** `det`, `inverse`, `matrixRank`, `rowReduce`, `linearSolve` and `nullSpace`, each a
  theorem about Mathlib's definitions. `linearSolve` describes every solution.
  `luDecomposition` and `pluDecomposition` give `A = L U` and, with partial pivoting, `P A = L U`.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/linear-algebra.html).
- **Eigenvalues.** Exact eigenvalues with their multiplicities and a proof that there are no others,
  eigenvectors, characteristic polynomials, and `positiveDefinite` from an exact $L D L^T$
  factorization.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/linear-algebra.html#eigenvalues).
- **Stability.** `stable` gives the exact condition on the parameters of a polynomial or a matrix
  for every root or eigenvalue to have negative real part, and `schurStable` for absolute value less
  than $1$. For $s^3 + 2s^2 + 3s + K$ it proves $0 < K < 6$. Separate theorems prove that these are
  the conditions for every solution of the differential equation or the recurrence to tend to $0$.
  See [`stable`](https://lean-dojo.github.io/SymLean/docs/ref/stable.html).

### Calculus

- **Derivatives and extrema.** `derive` and `grad` prove `HasDerivAt` and `HasGradientAt`
  theorems, with the conditions they need as hypotheses. `minimize` and `maximize` find the extrema
  of a polynomial, with a theorem that no value beats them.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/calculus.html).
- **Integrals.** `integrate` finds an antiderivative, checks it by differentiation and proves the
  definite integral, also over infinite intervals. It doesn't factor a general denominator, so
  `1 / (x ^ 3 - 1)` is refused, unless the optional `CASHex` library factors it with Hex.
  See [`integrate`](https://lean-dojo.github.io/SymLean/docs/ref/integrate.html).
- **Expectations.** `expectation`, `variance` and `covariance` of functions of independent random
  variables, in the parameters of their laws, such as $E[X^4] = m^4 + 6m^2v + 3v^2$ for a normal
  variable. The conditions come with the formula, and `cas` proves the same for variables whose laws
  are hypotheses. See [`expectation`](https://lean-dojo.github.io/SymLean/docs/ref/expectation.html).
- **Probabilities and quantiles.** `probability` gives $P(|X| \ge 2)$ and other events for the same
  laws, exactly and with certified digits, also far in the tail, and `quantile` inverts the
  distribution function. `cas` uses both for bounds in a proof. See
  [`probability`](https://lean-dojo.github.io/SymLean/docs/ref/probability.html).
- **Markov chains.** For a finite chain with a transition matrix or a matrix of rates, also with
  parameters, `stationary` gives the stationary distributions and the limit of the powers,
  `hittingProbability` the probability to reach a set of states, and `hittingTime` the expected time
  until then. The theorems hold for every random process with these transition probabilities. See
  [`stationary`](https://lean-dojo.github.io/SymLean/docs/ref/stationary.html).
- **Equilibria.** `equilibria` finds all equilibria of a system of differential equations with
  parameters, when factoring and linear or quadratic steps solve it, and the conditions under which
  each one is stable or unstable. `fixedPoints` does the same for a map. The theorems are about the
  solutions and the iterates, by Lyapunov's indirect method. See
  [`equilibria`](https://lean-dojo.github.io/SymLean/docs/ref/equilibria.html).
- **Dimensional analysis.** `dimensionless` finds the dimensionless products of physical quantities
  and the most general law between them that holds in all units, by Buckingham's theorem for an
  arbitrary function, and `cas` uses it for scaling laws. See
  [`dimensionless`](https://lean-dojo.github.io/SymLean/docs/ref/dimensionless.html).
- **Least squares and quadratic minima.** `fit` finds the best values of the unknowns of a linear
  model for data points, for a function on an interval, or for random variables, `leastSquares` does
  it for a matrix, and `minimize` for any quadratic or linear function with parameters, under linear
  equations and inequalities. For a function with parameters or several unknowns the theorem gives
  all minimizers. See
  [`fit`](https://lean-dojo.github.io/SymLean/docs/ref/fit.html) and
  [`minimize`](https://lean-dojo.github.io/SymLean/docs/ref/minimize.html).
- **Series and limits.** Taylor and Laurent series with a little-o remainder, and limits at a point,
  from either side, or at $\pm\infty$, as Mathlib's `Tendsto`. See the
  [guide](https://lean-dojo.github.io/SymLean/docs/guide/series-limits.html).

### Sums, recurrences and number theory

- **Sums.** Closed forms of finite sums and products for every upper bound. Sums with binomial
  coefficients, factorials and parameters, such as $\sum_k \binom{n}{k}^2 = \binom{2n}{n}$, go to
  creative telescoping, which gives a recurrence when it finds no closed form. Infinite sums such as
  $\sum 1/k^2 = \pi^2/6$ come with a `HasSum` theorem.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/sums.html).
- **Digits of series.** `nsum` gives up to 500 digits of a series such as $\zeta(3) = \sum 1/k^3$, with
  rational functions, factorials, binomial coefficients and powers in its terms, and proves that it
  converges. In a proof, `cas` proves bounds for such series. See
  [`nsum`](https://lean-dojo.github.io/SymLean/docs/ref/nsum.html).
- **Generating functions and the Z-transform.** `generatingFunction` and `zTransform` find the sum of
  $\sum a_n x^n$ or $\sum a_n z^{-n}$ from a formula or a recurrence for $a_n$, and prove it on a disc,
  or outside one. `seriesCoefficient` and `inverseZTransform` go back from rational functions. See
  [`generatingFunction`](https://lean-dojo.github.io/SymLean/docs/ref/generatingFunction.html).
- **Recurrences.** `rsolve` solves linear recurrences with constant coefficients and proves that
  every solution has the printed form. In a proof, `cas` gets the closed form from the recurrence
  and the initial values in your hypotheses.
  See [`rsolve`](https://lean-dojo.github.io/SymLean/docs/ref/rsolve.html).
- **Number theory.** Divisors, totients, modular powers and inverses, the Chinese remainder theorem,
  Jacobi symbols, digits, continued fractions, binomials and Fibonacci numbers, each about Mathlib's
  definitions. `#cas` factors integers and tests primality only with the optional `CASHex` library.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/number-theory.html).

### Differential equations and special functions

- **Differential equations.** `dsolve` solves linear equations of order $n$ and proves that, among
  $n$ times differentiable functions, the printed family is exactly the set of solutions, or with
  initial values the only one. `ndsolve` proves that a solution exists and is unique, and encloses
  it. See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/differential-equations.html).
- **Fourier series.** `fourierSeries` gives the Fourier series of a function on an interval, also
  with jumps, corners and parameters, and proves at which points it converges to the function.
  `fourierSinSeries` and `fourierCosSeries` do the same on $[0, L]$.
- **Transforms.** Laplace and inverse Laplace transforms, Fourier transforms of Gaussians, and
  Fourier coefficients as exact functions of $n$.
- **Special functions.** Exact values of `gamma`, `zeta` and the Bernoulli numbers; the Chebyshev,
  Hermite, Legendre, Laguerre, Jacobi and Gegenbauer polynomials in monomials; and enclosures of
  `erf` and `BesselJ`.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/special-functions.html).

### Certified numerics

- **Digits and enclosures.** `N d` gives the first `d` digits of a real number with a theorem that
  each one is right, `enclose` bounds an expression on a box, and `nintegrate` gives an integral to
  6 places with a proved error.
  See the [numerics guide](https://lean-dojo.github.io/SymLean/docs/guide/numerics.html).
- **Errors from residuals.** `findRoot` finds a zero of an equation or of a system of $n$ equations
  in $n$ unknowns, and `linearSolve` with `digits` solves a linear system with entries such as
  $\sqrt 2$ or $\pi$. Both print decimals with a theorem that the exact solution is that close and is
  the only one there, or for a linear system the only one.
  See [`findRoot`](https://lean-dojo.github.io/SymLean/docs/ref/findRoot.html) and
  [`linearSolve`](https://lean-dojo.github.io/SymLean/docs/ref/linearSolve.html).
- **Signs and roundings of constants.** `sign` proves the sign of a closed constant built from
  rationals, $\pi$, $e$, roots, `exp`, `log` and real powers, such as
  $e^{\pi\sqrt{163}} < 640320^3 + 744$, and proves a zero from an algebraic certificate, such as
  $\sqrt{5 + 2\sqrt6} = \sqrt2 + \sqrt3$. A value it can't separate from $0$ or prove $0$ is
  refused, with the bound it hit. `round` gives the correctly rounded float of a closed constant in
  any IEEE binary format of FloatLib and its six directions, with a theorem about FloatLib's
  `Model.roundReal`. See [`sign`](https://lean-dojo.github.io/SymLean/docs/ref/sign.html) and
  [`round`](https://lean-dojo.github.io/SymLean/docs/ref/round.html).
- **The `cega` tactic.** In a proof, `cega` proves numerical bounds with a certificate that the
  kernel checks, such as `Real.exp 1 ≤ 2.72` or `∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2) ≤ 3 / 4`. It
  computes with exact rationals, or with IEEE floats through FloatLib if you ask.
  See [`cega`](https://lean-dojo.github.io/SymLean/docs/ref/cega.html).
- **Big certificates.** `CAS.Cert` checks a condition over tables and meshes of any size, in one
  module or spread over many.
  See the [guide](https://lean-dojo.github.io/SymLean/docs/guide/certificates.html#large).

### In a proof

- **`cas`.** State the goal in Mathlib's terms and write `cas`: identities, derivatives, integrals,
  limits, sums, determinants, root counts and bounds, and orders, equalities and roundings of closed
  constants. A condition it needs comes from your hypotheses, and a missing one is reported, never
  added. `cas?` and `cega?` tell you the call to keep. See the
  [tactics guide](https://lean-dojo.github.io/SymLean/docs/guide/tactics.html).

### Other systems and your own extensions

- **Other computer algebra systems.** With the optional `CASOracle`, SymPy, SageMath, Maxima, Giac,
  Singular, PARI/GP, FLINT and Gappa propose answers, and SymLean proves each one or refuses it.
  See the [oracle page](https://lean-dojo.github.io/SymLean/docs/ref/oracle.html).
- **Hex.** With the optional `CASHex` library (`lake -R -Khex=on build CASHex`), Hex's verified
  algorithms factor over the rationals, and their certificates prove irreducibility, determinants
  and primality in the kernel. `factorInteger`, `primeQ` and `moebiusMu` come from it, and so does
  `eulerPhi` beyond $n \le 100000$. Its annihilator provider factors the relations of the zero
  search over Hex's towers of number fields, which proves Cardano's
  $\sqrt[3]{\sqrt5 + 2} - \sqrt[3]{\sqrt5 - 2} = 1$; without `CASHex` that input is refused. See
  the [Hex guide](https://lean-dojo.github.io/SymLean/docs/guide/hex.html).
- **Your own functions.** `@[cas_deriv]` teaches `cas` a derivative and `@[cas_route]` adds a
  route. A registry only chooses which theorem to apply, so it adds no assumption. See the
  [library guide](https://lean-dojo.github.io/SymLean/docs/guide/library.html#extending).

## Why a verified computer algebra system?

Computer algebra systems sometimes give wrong answers. One reason is that an answer only holds under
a condition they don't print. Richard Fateman's review of Mathematica ([J. Symbolic Computation 13(5),
1992](https://doi.org/10.1016/S0747-7171%2810%2980011-2)) reports that `Integrate[1/x^2, {x, -1, 1}]`
gave $-2$, which is what $-1/x$ gives at the endpoints, across the pole at $0$. The integral diverges.
SymPy 1.14.0 gives $-1$ for `integrate(sqrt(2 - x)*sqrt(1/(2 - x)), (x, 0, 1))`, although the integrand
is $1$ on $[0, 1]$ ([sympy#29792](https://github.com/sympy/sympy/issues/29792)). In Sage 10.2 to 10.9 the
reduced echelon form of some sparse rational matrices was wrong
([sagemath/sage#42411](https://github.com/sagemath/sage/issues/42411), fixed in Sage 10.10).

SymLean gives none of these wrong answers. Interestingly, on Fateman's integral our own search
proposes $-2$ as well! The proof then needs $x \neq 0$ on all of $[-1, 1]$, so
`#cas [integrate x in [-1, 1]] (1 / x ^ 2)` refuses:

```text
error: `cas` did not prove the value -2 of the integral: it could not prove that the conditions of the primitive -(1/x) hold on the interval (x ≠ 0). The endpoint calculation needs a primitive valid throughout the interval.
```

On SymPy's integrand our search finds no antiderivative and says so. For the matrix from Sage's
report, SymLean returns row operations $E$ with a theorem that $EA = R$, with $E$ invertible and $R$ in
reduced echelon form, which determines $R$. [Why
SymLean](https://lean-dojo.github.io/SymLean/docs/guide/why.html) has more cases.

## Trust assumptions

A theorem from SymLean relies on:

- its statement: the one you wrote, or the one the `#cas` report prints;
- the Mathlib definitions it mentions, such as `Real.arctan`, and in a few answers SymLean's own short
  definitions, such as `CAS.erf`;
- Lean's kernel, with the three standard axioms `propext`, `Classical.choice` and `Quot.sound`;
- for a theorem proved from a file that `include_str` or `json_data%` reads, the content the file
  had when its module was built.

With the facet `SymLean.embeddedInputs` in a library's `needs`, Lake rebuilds such a module when the
file changes. It doesn't rebuild a module when only the compiled code of an imported tactic
changes, though, so a `#guard_msgs` that pins tactic output can show a stale message until that
module is rebuilt.

A report prints its statement through Lean's pretty printer, which writes a cast as `↑n` without its
target type, so two different statements can look the same. When that matters, I'd write the
statement as an `example` in your own file and prove it there. `set_option cas.suggest true` offers
that `example`, ready to paste.

One option, off by default, trusts more: with `cega.nativeCertificates`, `cega [fast]` and the
certificate commands check large finite certificates with compiled code, and `#print axioms` then
shows the native axioms involved. [TRUST.md](TRUST.md) lists everything a proof trusts with the reason
for each item, and the [trust tutorial](https://lean-dojo.github.io/SymLean/docs/tutorial/trust.html)
goes through both profiles.

Independent kernels (`lake check --paranoid`) accept the proofs we checked with them, the `cega`
examples of this repository and large certificates of BlowupZoo. For large certificates, use the
checkers of Lean v4.37.0-rc2 or later: the con-ron of v4.36.0 ran out of memory on one of them.
[TRUST.md](TRUST.md#checking-with-other-kernels) has the details.

## Limitations

- A refusal proves nothing. A search can miss an answer that exists, and SymLean does not compute
  everything Mathematica can.
- An answer is correct, but complete only when the theorem says so, as with `roots`. `findRoot`
  proves one root and its uniqueness near the printed value.
- A certified bound on a residual is not a bound on an error. It becomes one through a stability
  theorem. SymLean has that theorem for linear systems, approximate inverses, zeros of nonlinear
  systems and eigenvalues of Hermitian matrices, and `linearSolve` with `digits`, `findRoot` and
  `ndsolve` print the error they prove. For other problems, such as partial differential equations,
  your own proof supplies it.
- Every answer pays for a proof. Checking large finite tables in the kernel can be slow. The [certificate
  guide](https://lean-dojo.github.io/SymLean/docs/guide/certificates.html#large) explains how to split
  the work across modules or opt into compiled evaluation.

## Contributing

We'd love help with SymLean, and [CONTRIBUTING.md](CONTRIBUTING.md) says where to start. Please
follow Mathlib's conventions and keep every proof complete. `lake exe cache get` and then
`lake build` check every proof, the examples included, with warnings as errors. The [library
guide](https://lean-dojo.github.io/SymLean/docs/guide/library.html#checking) lists the test scripts,
`scripts/dups.sh` and the site build to run on a change.

## Related work

Letting an untrusted search propose and the prover check is an old idea: Harrison and Théry combined
HOL with Maple this way ([J. Automated Reasoning 21,
1998](https://doi.org/10.1023/A:1006023127567)). The closest project in Lean is
[Hex](https://github.com/leanprover/hex), the Lean FRO's really nice library of verified
computational algebra, which proves factorization, determinants and primality in Lean. With the
option `-Khex=on`, the optional `CASHex` library calls Hex for Berlekamp–Zassenhaus factoring,
Bareiss determinants, primality certificates and factoring over number fields, and we're in touch
with its developers. We build on earlier work in HOL Light, Isabelle, Rocq (formerly Coq) and Lean,
and [Why SymLean](https://lean-dojo.github.io/SymLean/docs/guide/why.html#precedent) cites it.

## Papers and algorithms we use

Here's what we use, and where it comes from :)

- **Hermite reduction**, for the rational part of `integrate`: Hermite, [Nouv. Ann. Math.
  1872](https://www.numdam.org/item/NAM_1872_2_11__145_0/); Bronstein, [2005](https://doi.org/10.1007/b138171).
- **Gosper's algorithm**, for hypergeometric sums in `sum`: Gosper,
  [PNAS 1978](https://doi.org/10.1073/pnas.75.1.40).
- **Creative telescoping**, for sums with binomial coefficients and parameters in `sum` and `cas`:
  Zeilberger, [J. Symbolic Comput. 1991](https://doi.org/10.1016/S0747-7171\(08\)80044-2).
- **Expansions in inverse factorials**, for the tails of series in `nsum`: Nörlund, *Vorlesungen über
  Differenzenrechnung* ([1924](https://doi.org/10.1007/978-3-642-50824-0)).
- **Generating functions**, for their equations from recurrences in `generatingFunction`: Flajolet and
  Sedgewick, *Analytic Combinatorics* ([2009](https://doi.org/10.1017/CBO9780511801655)).
- **C-finite recurrences**, for the general solution of `rsolve`: Stanley, *Enumerative
  Combinatorics* 1 ([2012](https://doi.org/10.1017/CBO9781139058520)).
- **Linear differential equations with constant coefficients**, for `dsolve`: Teschl, *Ordinary
  Differential Equations and Dynamical Systems* ([2012](https://doi.org/10.1090/gsm/140)).
- **Buchberger's algorithm**, for `groebner`, `eliminate` and polynomial systems in `solve`:
  Buchberger, [Aequationes Math. 1970](https://doi.org/10.1007/BF01844169) and, for the criteria that
  spare pairs, [EUROSAM 1979](https://doi.org/10.1007/3-540-09519-5_52).
- **Buckingham's theorem**, for `dimensionless`: Buckingham, [Physical Review 4,
  1914](https://doi.org/10.1103/PhysRev.4.345).
- **Elimination by Gröbner bases**, for `eliminate` and `express`: Cox, Little and O'Shea, *Ideals,
  Varieties, and Algorithms* ([2015](https://doi.org/10.1007/978-3-319-16721-3)).
- **Sturm sequences**, for counting and isolating real roots: Sturm, [Mém. Savans Étrangers
  1835](https://archive.org/details/mmoirespresent06scie); Basu, Pollack and Roy, [2006](https://doi.org/10.1007/3-540-33099-2).
- **Routh's criterion**, for `stable` and `schurStable`: Routh, [A Treatise on the Stability of a
  Given State of Motion, 1877](https://archive.org/details/treatiseonstabil00routuoft); Gantmacher,
  *The Theory of Matrices* 2, Chapter XV (1959).
- **The Faddeev–LeVerrier recursion**, for `characteristicPolynomial`, `stable` and
  `schurStable`: Hou, [SIAM Review 1998](https://doi.org/10.1137/S003614459732076X).
- **LU factorization**, for `luDecomposition` and `pluDecomposition`, and **$L D L^T$
  factorization**, the certificate of `positiveDefinite`: Golub and Van Loan, *Matrix
  Computations* ([2013](https://doi.org/10.56021/9781421407944)).
- **Interval arithmetic** with subdivision and the monotonicity test, for `cega`: Moore, Kearfott
  and Cloud ([2009](https://doi.org/10.1137/1.9780898717716)); Hansen, [Numer. Math. 1980](https://doi.org/10.1007/BF01396702).
- **The Krawczyk operator**, for enclosures of roots and of zeros of systems: Krawczyk, [Computing
  1969](https://doi.org/10.1007/BF02234767); Rump, [Acta Numerica 2010](https://doi.org/10.1017/S096249291000005X).
- **Taylor models**, for validated approximations of functions: Makino and Berz, [Int. J. Pure
  Appl. Math. 2003](https://zbmath.org/?q=an:1022.65051).
- **Ball arithmetic and Kronecker substitution**, which keep long computations cheap in the kernel:
  [van der Hoeven 2010](https://www.texmacs.org/joris/ball/ball-abs.html); Harvey, [J. Symb. Comput. 2009](https://doi.org/10.1016/j.jsc.2009.05.004).
- **Quadrature with Peano-kernel remainders**, Simpson's rule in `nintegrate` and Gauss rules in the
  library: [Gauss 1816](https://archive.org/details/bub_gb_J6S9H_VYVn4C); [Peano 1913](https://archive.org/details/rendiconti-lincei_1913-05-04_22_part-1).
  The Gauss rules for any weight on any interval, Laguerre, Hermite and Jacobi among them, follow
  Gautschi, [*Orthogonal Polynomials* (2004)](https://doi.org/10.1093/oso/9780198506720.001.0001).
- **Validated initial value problems**, for `ndsolve`: Nedialkov, Jackson and Corliss,
  [Appl. Math. Comput. 1999](https://doi.org/10.1016/S0096-3003(98)10083-8).
- **Root enclosures** start from Kerner's iteration, [Numer. Math. 1966](https://doi.org/10.1007/BF02162564),
  and Mahler's separation bound, [Michigan Math. J. 1964](https://doi.org/10.1307/mmj/1028999140).
- **Sums of squares with rational coefficients**, for the inequality certificates of the oracles:
  Parrilo, [2003](https://doi.org/10.1007/s10107-003-0387-5); Peyrl and Parrilo, [2008](https://doi.org/10.1016/j.tcs.2008.09.025).
- **Proof by reflection**, for the normalizers that the kernel runs: Boutin,
  [TACS 1997](https://doi.org/10.1007/BFb0014565).
- **Zero tests for constants**, for the zero search of `sign`, `round` and `cas`: Richardson,
  [J. Symb. Comput. 1997](https://doi.org/10.1006/jsco.1997.0157) and [Math. Comput. Sci.
  2007](https://doi.org/10.1007/s11786-007-0002-x). The constants are Chow's exp-log numbers,
  [Amer. Math. Monthly 1999](https://doi.org/10.1080/00029890.1999.12005066)
  ([arXiv math/9805045](https://arxiv.org/abs/math/9805045)). Van der Hoeven's witness conjectures
  ([Orsay preprint 2001-62](https://www.texmacs.org/joris/witness/witness-abs.html)) would bound
  the precision that a numerical zero test needs, and the search assumes none. Johansson's Calcium
  computes with such constants in C, [ISSAC 2021](https://doi.org/10.1145/3452143.3465513).
- **Ziv's loop**, for the correctly rounded floats of `round`: Ziv, [ACM TOMS
  1991](https://doi.org/10.1145/114697.116813), with the exact and midpoint cases of Lauter and
  Lefèvre, [IEEE Trans. Comput. 2009](https://doi.org/10.1109/TC.2008.202).
- **Factoring over number fields**, for the annihilator provider of `CASHex`: the number-field
  towers of [Hex v0.14.0](https://github.com/leanprover/hex/tree/v0.14.0), which factor by Trager's
  method, [SYMSAC 1976](https://doi.org/10.1145/800205.806338).

## Credits

SymLean is written at Caltech by Robert Joseph George, Changhe Yang, Peicong Song, Thomas Y. Hou and
Anima Anandkumar. Everything here is built on Mathlib (The mathlib Community, "The Lean Mathematical
Library", CPP 2020, <https://doi.org/10.1145/3372885.3373824>). The certified numerics use
[FloatLib](https://github.com/lean-dojo/FloatLib) by Robert Joseph George, Will Adkisson and Anima
Anandkumar. Many thanks to taterowney and the DSLean contributors for
[DSLean](https://github.com/taterowney/DSLean), which is under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The optional `CASOracle` requires our
port of DSLean to Lean 4.36, [Robertboy18/DSLean](https://github.com/Robertboy18/DSLean) at tag
`v4.36.0`, and [NOTICE](NOTICE) lists its changes. The optional `CASHex` uses
[Hex](https://github.com/leanprover/hex) by the Lean FRO and the Hex contributors, release v0.14.0,
which is under the Apache License 2.0. That release is for Lean 4.36, so `CASHex` does not build
with this version until Hex has a release for Lean 4.37.0.

## License

SymLean is released under the Apache License 2.0; see [LICENSE](LICENSE). The fonts of the website,
in `Site/Static/fonts` and `docs/static/fonts`, are under the SIL Open Font License 1.1, with their
license texts next to them, and [NOTICE](NOTICE) names them.
