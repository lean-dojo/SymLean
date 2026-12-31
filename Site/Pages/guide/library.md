+++
id = "library"
kind = "guide"
title = "The library"
summary = "The public imports, what an import costs, how the modules are organized, the registries that extend the tactics, and how to check a change."
related_guides = ["tactics", "certificates", "oracles"]
tutorials = ["trust"]
+++

Most of the time you want `import CAS`, which brings in the calculator and the tactics. A file that needs less can import just the module that owns what it uses. If a file only proves derivatives with `cas`, say, it needs no more than

```
import CAS.ExactTactic
```

In library code my rule is stricter: always import the narrowest module that defines what you use.

The tactics and commands give the same results in a file outside the module system as in a module. That takes some care since Mathlib v4.36.0, which hides the bodies of the operations of `ℝ`, of the integral, of `fderiv`, of `nhds` and of many other definitions from modules. A file outside the module system still loads them, and there Lean unfolds them where it used to stop: a comparison of two different real terms can run for seconds. So wherever SymLean compares two terms, tries a rule or closes a goal by reflexivity or by a hypothesis, it does so in stages (`CAS.Elaboration.DefEq`): on the syntax, then with reducible definitions unfolded, and only then by unfolding definitions, without the ones that no module can unfold. Lean records which definitions those are, so there is no list to maintain. The results are the same; the cost is not always. While SymLean holds those definitions folded, Lean keeps fewer of its caches, so a comparison that fails on deeply nested functions costs more outside the module system, and at about nine levels of nesting `cas` can run out of heartbeats where a module file gets its answer. A `module` file does not pay this.

`CAS.Irreducible` is a separate compatibility import, and nothing loads it for you. It marks 73 of those Mathlib definitions irreducible again for the whole file that imports it. SymLean does not need it. Import it only if proofs of your own, in a file outside the module system, relied on these definitions being irreducible, and keep in mind that it changes elaboration in every file downstream of the import.

## Public imports {#imports}

- `CAS.ExactTactic`: `cas` and `cas_nf`, with checked differentiation of `deriv`, `HasDerivAt` and `HasDerivWithinAt` statements and checked regularity of `DifferentiableAt`, `Differentiable` and `ContDiff` statements.
- `CAS.IntegrationTactic`: the integral route of `cas`, with primitive search, one integration-by-parts step and `cas [integrate primitive := F]`.
- `CAS.CEGA`: checked interval queries with rational or binary endpoints and the `cega` tactic.
- `CAS.Reporting`: the reporting tactics `cas?` and `cega?`.
- `CAS.Command.Simplification`, `CAS.Command.Solving`, `CAS.Command.Differential`, `CAS.Command.Integration` and `CAS.Command.CEGA`: the commands `#cas [simplify]`, `#cas [solve x]` and `#cas [reduce x]`, `#cas [derive]` and `#cas [grad]`, `#cas [integrate]`, and the box queries such as [[enclose]].
- `CAS.Command.Constant`: [[sign]] and [[round]]. `CAS.Tactic.Constant`: the routes of `cas` for order relations, identities and roundings of closed constants, with `cas` itself and the box route of `CAS.CEGA`, which proves the goals with a cast such as `((2 : ℕ) : ℝ) < π`.
- `CAS.Numerics.Tactic`: `cega [batch := n]`, which `import CAS` leaves out.
- `CAS.Cert.Reduce`, `CAS.Cert.Shard`, `CAS.Cert.Run` and `CAS.Cert.Leaves`: the [certificates of any size](guide:certificates#large), which `import CAS` leaves out as well. `CAS.Cert.Reduce` has the tactics `cert_cond`, `cert_scalar`, `cert_decide` and `cert_fields` and the command `cert_reduce`; `CAS.Cert.Shard`, which it imports, has `cert_eval`, `cert_shard`, `cert_aggregate`, `pinned_hex%` and `nat_tree%`; `CAS.Cert.Run` states a run over files, and `CAS.Cert.Leaves` lists the leaf conditions of a statement with `#cert_leaves`.

With `-Khex=on`, the optional library `CASHex` adds `CASHex.Algebra`, `CASHex.Factor`, `CASHex.LinearAlgebra`, `CASHex.NumberTheory` and `CASHex.Annihilator`, which the [Hex guide](guide:hex) describes. No module of `CAS` imports them.

The exact theorems, the numerical certificates and the polynomial algorithms have no umbrella module, and that’s deliberate. A file imports the modules of `ClosedForm`, `Exact`, `Continuum` or `Polynomial` that it uses, and nothing else.

`CAS.ExactTactic`, `CAS.IntegrationTactic` and `CAS.CEGA` import no differential operator beyond Mathlib’s. A package that defines its own Euclidean derivative operators registers a backend through `CAS.Tactic.DerivativeRegistry`, and importing the operator definitions alone doesn’t change what the tactics prove.

## What an import costs {#startup}

Most of the time of a short file goes into loading the library. On an x86-64 Linux server, with Lean v4.37.0, a file with `import CAS` and one trivial theorem takes 3.2 s of CPU time and 3.3 GiB of memory. Lean's own modules take 0.65 s of it, Mathlib and the packages it builds on 1.7 s, FloatLib 0.24 s and SymLean 0.29 s; starting and ending the process take the rest. In `tests/constants/measure.tsv`, measured when the server was busier, the file with only `import CAS` takes 3.3 s of wall time and the showcase rows of [[sign]] and [[round]] 3.1 to 6.5 s each, so loading is most of such a call too.

A file that starts with `module` loads only the public part of each module that it imports, and there `import CAS` takes 2.3 s and 2.2 GiB. The commands and tactics give the same answers in both kinds of file, and `tests/kinds` checks that they do. A narrower import from the list above costs less again: `import CAS.ExactTactic` takes 2.1 s, or 1.7 s in a module, and `import CAS.Command.Simplification` 2.0 s, or 1.5 s.

## How the library is organized {#layers}

The modules under `CAS` fall into layers, and the module documentation of each one states its contracts. These are the main layers:

- `Expr` and `Elaboration`: the checked expression language `Verified.Expr`, its real semantics, and the reflection of Lean terms into it.
- `ClosedForm` and `Exact`: exact normal forms, the side-conditioned rewrite passes, and the theorems that close exact goals.
- `Calculus` and `Integration`: symbolic derivatives with their analytic theorems, series, limits, linear ODEs, and the integration planner with its certificates.
- `Continuum`, `Certificate` and `CEGA`: interval evaluation over FloatLib, the certificate relations `EnclosedOn`, `BoundOn`, `ApproxOn` and `ResidualBound`, quadrature, and the `cega` frontend. The theory of Gaussian quadrature there works for any weight with integrable moments on an interval, finite or infinite: the rules exist for every number of nodes, have the classical error term $f^{(2n)}(\xi)/(2n)! \int p_n^2 w$, and converge for continuous integrands on a bounded interval. Gauss-Jacobi, Gauss-Laguerre and Gauss-Hermite come out as instances, with the weights of [DLMF §18.3](https://dlmf.nist.gov/18.3). The theory is the classical one of Szegő's [*Orthogonal Polynomials*](https://doi.org/10.1090/coll/023) and Gautschi's [*Orthogonal Polynomials: Computation and Approximation*](https://doi.org/10.1093/oso/9780198506720.001.0001).
- `Cert`: certificates of any size. A condition on tables and on the cells of a mesh is a term of one language with one soundness theorem, and its test is evaluated in one module, in many, on recomputed tables or by a run over files.
- `Numerics`: finite numerical certificates for large tables, JSON importers for exact data, and their kernel checks. Most of its modules, the packed rows, the binary64 words and the trigonometric tables among them, are kernels for certificate programs outside the library, and no command or tactic uses them. The grid balls are different: the tests of `Cert` compute on them.
- `Polynomial`: sparse polynomial arithmetic, gcds and division, and real-root certificates.
- `Constant`: the certificates of closed constants, the sign, zero, answer and rounding certificates with the theorems that read them, and the searches that find them outside the kernel.
- `Tactic` and `Command`: the tactic frontends and the `#cas` commands.
- `Examples`: compiled examples. Every `#cas` command there runs under `#guard_msgs`, which checks the whole report or the parts the file records, so a change in the checked text fails the build.

Four smaller layers support them. `Analysis` holds analytic facts, most of which a command, a tactic or a certificate uses: the error bounds from residuals of [Certificates](guide:certificates#residuals), splines with cubic Hermite interpolation, exact integrals of a polynomial times a logarithm, a discriminant bound for a mixed quadratic term, quadratic forms with the positive-definiteness certificate, and the spectrum of a rational matrix. Its part on special functions has the error function, values of the Bessel functions $J_n$, the Gamma function at half-integers, Bernoulli numbers and polynomials, the Legendre, Chebyshev and Hermite polynomials, bounds for logarithms, and exact quadrature rules for cosine series with multiple-angle bounds. `Domain` states the side condition `NonzeroOn` on a patch, together with the patch covers. `NumberTheory` has theorems on congruences, divisors, the Jacobi symbol and modular powers. `Route` pairs certificates with the planner steps that built them, and the steps there are diagnostic data, not evidence.

## Certificates and backends {#certificates}

Under the tactics, the lower-level interfaces expose `Verified.Expr` in typed certificate signatures. You use them to build reusable exact, residual, enclosure, approximation and quadrature certificates. The conclusions of these certificates are ordinary propositions, `Set.EqOn`, `ResidualBound`, `EnclosedOn`, `BoundOn` and `ApproxOn`, so a certificate’s conclusion can be used like any other theorem. The certificate structures live in focused modules under `CAS/Certificate`, again with no umbrella module. Ordinary Lean theorems restrict a certificate to a smaller domain or give it a weaker error budget, and [[cega-using|`cega using certificate`]] projects it.

The numerical engine is [FloatLib](https://github.com/lean-dojo/FloatLib). `RationalInterval`
extends FloatLib’s rational intervals with the invariant `lo ≤ hi`, and the adapters of
`CAS/Continuum/Interval` carry FloatLib’s containment theorems over to real enclosures.
When sums need controlled denominators, `dyadicHull` rounds the endpoints outward onto a
common grid, the lower endpoint down and the upper one up, the way (5.14) of
[Rump 2010](https://doi.org/10.1017/S096249291000005X) rounds an interval to floating-point
bounds. `RealIntervalBackend` turns interval membership into real enclosures and error budgets.
`CAS.Expr.FloatLib` translates an expression with `Expr.toFloatLib`, and `eval_toFloatLib`
preserves its real value when the coordinate tables agree.

Large certificates come with data files, and data files bring a problem. A certificate program outside the library reads its tables with `include_str`, as the JSON importers of `Numerics` expect. But Lake rebuilds a module when its source changes, not when such a file does, so after you edit a table the build could keep a theorem about the old one. To prevent that, the program’s library lists the facet `SymLean.embeddedInputs` that SymLean’s `lakefile.lean` defines, as SymLean’s own libraries do:

```
lean_lib Certificates where
  needs := #[`@/Certificates:SymLean.embeddedInputs]
```

With the facet listed, editing a data file rebuilds the modules of the library, meaning all the modules that Lake builds as part of it: those of its globs, their local imports and every module under the directory of a root. The facet finds the files by searching the text of each module for `include_str` followed by a string literal, over several lines and comments if need be, and it decodes the literal as Lean does. A text search only works if the text is what Lean reads, and the check of `CAS.IncludeStr`, which `CAS.Numerics.Json` imports publicly, makes sure of that. It accepts an `include_str` only when its keyword and its path, one string literal with only whitespace and comments before it, are the text of the module’s file at that place, which is where the search looks. It refuses any other form with a message that says what to write instead, for instance a path `"a" ++ ".json"`, Lean’s own `"dir" / "file"`, an `include_str` that a macro or notation produces, or one that code parses from a string and elaborates.

The facet also guards the check itself. It stops the build at a module of the library that

- contains `include_str`, if only in a comment, but does not load `CAS.IncludeStr` through its public imports (through any import, in a file outside the module system), so that every module that can expand its macros and notations loads the check as well;
- loads a module of the workspace whose text can produce `include_str` in another module, because it has `include_str` in a string, in a syntax quotation or in a command other than a declaration, but does not load `CAS.IncludeStr`;
- has or loads code that names the syntax kind or an elaborator of `include_str` (`includeStr`, `elabIncludeStr`, `checkIncludeStr`), as code that adds, replaces or removes such an elaborator does. `CAS.IncludeStr` itself is the exception.

Put together, this means that in a library that lists the facet, every file that Lean reads through `include_str` while it elaborates a module of the library is tracked, or the build stops. Three things stay outside. An elaborator or meta code that reads the file itself, with `IO.FS.readFile` say. Code that builds `include_str` at run time from pieces of text, so that neither `include_str` nor `includeStr` is in its text, or elaborates it under a file name and a file map that it sets up itself. And macros from outside the workspace, which means Lean’s own modules, none of which produces `include_str`.

The facet’s name carries the package’s because Lake keeps one facet table for the whole workspace, and a facet replaces any earlier one of the same name.

## Extending the tactics {#extending}

You extend the tactics through explicit registries, and adding an entry to one adds no assumption:

- `@[cas_deriv]` registers a `HasDerivAt` theorem for the derivative route of `cas`. Its premises must be proved at each use, and `cas.maxDerivativeSteps` bounds the goals that the rule search visits on the way to a proof. A definition of the current module with a registered rule stays folded, and the rule differentiates it.
- `@[cas_route name (priority := p) (goal := g)]` registers a route of `cas` and `cas?` that runs at priority `p` on goals that `g` accepts, and `CAS.ExactTactic.routeOrder` lists every route in the order `cas` tries them. `CAS.IntegrationTactic` registers the integral route, `CAS.CEGA` the box route, `CAS.Command.Ideal` the route for ideal equalities and memberships, `CAS.Command.EliminateGoals` the route for elimination, `CAS.Command.RSolveGoals` the route for closed forms of recurrences, `CAS.Command.DefiniteSumGoals` the route for definite sums with binomial coefficients, factorials and parameters, `CAS.Command.NSumGoals` the route for series, `CAS.Command.GeneratingFunctionGoals` the route for power series with parameters, `CAS.Command.ExpectationGoals` the route for expectations, `CAS.Command.ProbabilityGoals` the route for probabilities of events, `CAS.Command.QuantileGoals` the route for quantiles, `CAS.Command.MarkovGoals` the route for finite Markov chains, `CAS.Command.EquilibriaGoals` the routes for the stability of equilibria and fixed points and for the solutions of systems with parameters, `CAS.Command.DimensionlessGoals` the route for laws that hold in all units, `CAS.Command.QuadraticGoals` the routes for minima of quadratic functions and for quadratic inequalities, `CAS.Command.StabilityGoals` the route for the region of the roots of a polynomial or the eigenvalues of a matrix, `CAS.Command.ClassicalPolynomials` the route for the Laguerre, Jacobi and Gegenbauer polynomials, `CAS.Tactic.Constant` the routes for closed constants, and the commands the route that proves their statements as goals. Importing the registry alone installs none of them.
- `@[cas_route mode]` on a command backend gives the `#cas` mode `mode` a backend, which the mode tries before its own computation, or, for [[N]], when its own rounds don’t resolve the digits. `@[cas_route factor]`, `@[cas_route relation]` and `@[cas_route annihilator]` register untrusted providers: a factorizer over $\mathbb{Q}$ for the commands and the integration planner, relations between logarithms for the zero search of closed constants, and memberships for the same search. Each caller checks every proposal before it uses it. `CASHex` registers a factorizer and an annihilator, and `tests/docs/Providers.lean` registers a relation provider and two annihilators, one of them wrong, to test that the search drops a wrong proposal.
- `cega_carrier` registers a type of attempts with its projection to a certificate, which plain `cega` then tries.
- `CAS.Tactic.DerivativeRegistry` takes a backend for Euclidean derivative operators.

My rule here is to extend a registry only when the semantic theorem behind the new entry already exists. A registry chooses which theorem to apply. It never replaces one.

## Checking a change {#checking}

These are the standards I hold the library to, and I’d ask the same of any change. Follow Mathlib’s conventions and the layout of the nearest file: a docstring on every public declaration, a module docstring in every file, lines within 100 characters, and no `sorry`, `admit`, new axiom or direct `native_decide`. Reuse Mathlib’s lemmas and FloatLib’s interval arithmetic instead of writing local copies. Two rules matter more than the rest: a route may close a goal only with a proof of the original goal, and a refusal must restore the proof state.

Cite each idea you borrow and each program you use under `## References` in the module docstring. A paper or a book gets its authors, title, venue, year and link. A program gets its authors or project, title and link, or the paper its project asks users to cite, along with the version tested or the release or revision pinned. The program itself gets a year only where the project’s citation page or release record gives one for that version.

To check a change, build the changed module first and then everything:

```
lake build +CAS.Calculus.Series
lake build
bash tests/cega/run.sh
bash tests/cert/run.sh
bash tests/docs/run.sh
bash tests/floats/run.sh
bash tests/kinds/run.sh
bash tests/lake/run.sh
```

`lake build` applies the repository’s options, warnings as errors among them, and compiles the examples. The six test scripts cover what the library build can’t. `tests/cega` holds the native certificate tests, which run outside the library build because they turn native checking on. `tests/cert` holds the tests of the [certificates of any size](guide:certificates#large): the messages of refused statements, a certificate whose modules are written from a manifest and whose data are files, which the library doesn’t embed, the same certificate with compiled code, and the run over files. `tests/docs` holds the test of the documented tactic forms, which reads docstrings that a module of the library cannot see, the test of the compatibility import `CAS.Irreducible`, which needs a file outside the module system, and what must stay out of the library: the routes and the derivative backend that tests register, a table read from a data file with `include_str`, and literals large enough to get a compiled implementation. `tests/floats` holds the test of the [arithmetic of `cega`](guide:certificates#arithmetic) as a setting of a whole build: Lake builds a small package with exact rationals, then with binary64 floats from one flag of the command line and no change to a Lean file, a second package that sets the arithmetic in `lakefile.toml`, and one file with the option on the command line of `lean`. `tests/kinds` elaborates the same goals and commands twice, as a file outside the module system and as a module, and both must give the same answers: the modules of the library can’t show what a tactic does where every body is visible. And `tests/lake` holds the tests of `lakefile.lean`: the certificate profiles, the tracking of the files that modules embed, also in a copy of the tree, the paths that the build refuses to track, the time that the scan of a large module takes, and a dependent package with a module setup facet and a library facet of its own. After `lake build`, `bash scripts/dups.sh` runs the duplicate gate. It counts the duplicate definitions and theorems, the restatements of theorems outside SymLean, the unused declarations, the equivalence pairs, and the names of `scripts/downstream.names` that are no longer declarations, and it fails when a count is larger than in `scripts/dups.baseline`. For changes to `CASOracle`, run the tests on the [[oracle]] page. For changes to `CASHex`, `lake -R -Khex=on build CASHex` builds it with its examples, and `bash scripts/audit.sh CAS CASHex` checks its axioms. `tests/constants` holds no test: `measure.py` measures the kernel time, the wall time and the memory of `#cas [sign]` and `#cas [round]` on showcase inputs, and `measure.tsv` keeps the rows of one run.

This site is checked the same way, because an example nobody ran is one I wouldn’t trust. `bash Site/Tools/build.sh` compiles every cell of every page against the library, except the quoted ones, and the build fails when a cell that should run reports an error or a warning, when a cell that shows a failure doesn’t fail, when a cell’s output lacks the text its fence expects, when a quoted cell is not verbatim in the file it quotes, when a link or an anchor is broken, or when a form or a call of the command registry has no reference page.
