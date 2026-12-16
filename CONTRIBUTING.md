# Contributing to SymLean

I'm always happy to hear from people who want to contribute to SymLean :) New procedures,
certificates, numerical routines, examples, tests and clearer documentation are all welcome, and so
are reports of answers that look wrong. If you're unsure where an idea fits, open an issue before
putting a lot of work into it.

## What we're aiming for

SymLean is meant to feel like a conventional computer algebra system, except that every answer is a
Lean theorem that we can use directly in a proof. A few goals follow from that, and they're what I
look for in a contribution:

- **An answer is a theorem about Mathlib's definitions.** A derivative is a `HasDerivAt` statement,
  a definite integral is about Mathlib's interval integral and a limit is a `Filter.Tendsto`, so the
  result can go straight into an existing formalization.
- **The conditions come with the answer.** A computer algebra system can give a wrong answer
  by leaving out a condition. Division in Lean is
  total, so cancelling $x$ needs $x \neq 0$, and SymLean either puts that hypothesis into the
  theorem or refuses and names it.
- **The search doesn't need to be trusted.** The algorithm that finds an answer can be heuristic or
  numerical, or another system altogether: SymPy, SageMath and the other systems behind the optional
  `CASOracle` only propose answers. What has to be right is the proof, and Lean's kernel checks it.
- **Checking should be much easier than finding.** Finding an antiderivative can be quite difficult,
  while checking one comes down to differentiation and simplification. We use this asymmetry
  throughout, and a good certificate carries what the kernel needs to check an answer without
  redoing the search. A gcd, for instance, comes with its cofactors and a Bézout identity, so the
  kernel never reruns the Euclidean algorithm.
- **Numbers come with proved bounds.** `#cas [N d]` and `nintegrate` don't stop at a decimal
  approximation: they prove a bound on the quantity, and `cega` proves numerical bounds inside a
  proof. All three compute with FloatLib.
- **SymLean complements existing mathematical software rather than replacing it.** There are
  already decades of excellent work on symbolic computation, and we'd like to make more of it
  accessible from within formal mathematics.

A substantial part of a proof in analysis, differential equations or numerical analysis can consist
of calculations that we'd ordinarily hand to mathematical software. We've run into this ourselves
while formalizing partial differential equations: sometimes the mathematical argument is already
well understood, and the remaining difficulty is getting a long calculation through Lean. The same
goes for AI-assisted mathematics, where a model may propose a symbolic manipulation that still has
to be checked. Each new procedure or certificate turns a few more of these calculations into a
single command with a theorem at the end. So if there's one in your own work that SymLean can't do
yet, please send it over!

## Ways to contribute

- **Tell us what's wrong or missing.** Open an issue when an answer, a printed statement or a
  refusal looks wrong or unclear, or for a calculation you'd like SymLean to do. Give the `#cas`
  line or the goal as you'd state it with Mathlib, what Lean printed and what you expected. A
  theorem that says less than you'd expect is worth reporting too. Mistakes of other computer
  algebra systems are interesting as well, since SymLean should catch them, and
  [Why SymLean](https://lean-dojo.github.io/SymLean/docs/guide/why.html#cases) has some on record.
- **Write a procedure.** A new mode of `#cas`, a new route of `cas`, or a better search inside one
  that exists: an integration method, a summation algorithm, a way to solve a family of equations.
  The search can be as heuristic as you like, as long as it ends in a proof of the stated theorem or
  in a refusal. `@[cas_route name]` registers a route of `cas` or a backend of the `#cas` mode
  `name`, under `factor`, `relation` or `annihilator` a provider whose proposals the callers check,
  and `@[cas_deriv]` teaches `cas` the derivative of a function of your own (see
  [Extending the tactics](https://lean-dojo.github.io/SymLean/docs/guide/library.html#extending)).
- **Design a certificate.** Evidence that is much easier to check than to find: cofactors, a sum of
  squares, an enclosure, the tables of a mesh. Certificates conclude ordinary propositions such as
  `EnclosedOn f s lo hi`. `@[cega_carrier route projection]` registers a new kind of attempt for
  plain `cega`, and `CAS.Cert` is the framework for certificates of any size.
- **Build numerics on FloatLib.** [FloatLib](https://github.com/lean-dojo/FloatLib) is SymLean's
  numerical engine: `cega` and the interval evaluation of `CAS/Continuum` compute with it. A new
  numerical routine computes its enclosures with FloatLib as well, and new interval or
  floating-point arithmetic belongs in FloatLib itself, not in a second copy here.
- **Connect another system.** `CASOracle` lets SymPy, SageMath, Maxima, Giac, Singular, PARI/GP,
  FLINT and Gappa propose answers through [DSLean](https://github.com/taterowney/DSLean), in our
  port to Lean 4.36 ([NOTICE](NOTICE) lists its changes). Its files are ordinary Lean files rather
  than modules, like DSLean's, so no module of `CAS` can import them.
  A new task or a new system comes with its checker on the Lean side and a test against a program
  that answers wrongly.
- **Improve the examples, tests and documentation.** A calculation from your own work as an
  example, a refusal that deserves a test, a clearer docstring or error message, or a better page
  of the [documentation](https://lean-dojo.github.io/SymLean/docs/index.html).

## Getting started

If you haven't used SymLean yet,
[Getting started](https://lean-dojo.github.io/SymLean/docs/tutorial/first-hour.html) is the
quickest way in. Use the toolchain in [lean-toolchain](lean-toolchain) and the dependencies pinned
in [lake-manifest.json](lake-manifest.json), and from a checkout of the repository run:

```bash
lake exe cache get
lake build
```

In the default profile, `lake build` checks every proof in the kernel, compiles the examples, runs
Mathlib's standard linters and treats warnings as errors. While you work on one module, say `CAS.Calculus.Series`,
build that module first:

```bash
lake build +CAS.Calculus.Series
```

Some tests can't be part of the library build, for instance because they turn on native checking or
need a file outside the module system. They live in `tests/`, and you run them from the repository
root after `lake build`:

```bash
bash tests/cega/run.sh
bash tests/cert/run.sh
bash tests/docs/run.sh
bash tests/floats/run.sh
bash tests/kinds/run.sh
bash tests/lake/run.sh
```

`tests/constants` holds no test. `measure.py` measures the kernel time, the wall time and the
memory of `#cas [sign]` and `#cas [round]` on showcase inputs, and with `--hex` of Cardano's
identity through Hex, and `measure.tsv` keeps the rows of one run. The tests are the examples of
`CAS/Examples/Constant/` and `CASHex/Examples/Constant.lean`.

Then check the axioms and the duplicates:

```bash
bash scripts/audit.sh
bash scripts/dups.sh
```

For a change to `CASOracle`, `bash tests/oracle/run.sh` builds it with
`lake -R -Koracle=on build CASOracle`, then runs the oracle tests and the Python tests of `oracle/`.
It needs the external programs and `pytest`, set up as on the
[oracle page](https://lean-dojo.github.io/SymLean/docs/ref/oracle.html), and `lake -R build`
switches back afterwards.

For a change to `CASHex`, `lake -R -Khex=on build CASHex` fetches and builds Hex and compiles the
examples of `CASHex/Examples.lean` and `CASHex/Examples/`, and `bash scripts/audit.sh CAS CASHex`
checks the axioms. `lake -R build` switches back afterwards. With Lean 4.37.0 this build fails
until Hex has a release for that version (the comment on Hex in `lakefile.lean` says where).

For a change to the documentation, run `bash Site/Tools/build.sh`. It compiles the unquoted Lean
cells against the library, checks quoted cells verbatim against their source files, and checks the
links and anchors. It needs Python 3.11 or later with `latex2mathml` and writes the site to
`_out/site`. For a change to `Site/Tools/`, `python3 -m unittest discover -s tests/site -v` tests
the page compiler as well. The
[library guide](https://lean-dojo.github.io/SymLean/docs/guide/library.html#checking) says what
each test covers.

## Layout

| Folder | Contents |
| --- | --- |
| `CAS/` | The library `CAS`: the checked expression language, the procedures and their theorems, the certificates, the tactics, the `#cas` commands, and the compiled examples of `CAS/Examples/` |
| `CASOracle/` | The optional library that asks other computer algebra systems through DSLean |
| `CASHex/` | The optional library that calls Hex's verified algorithms, built with `-Khex=on` |
| `oracle/` | The Python and Singular programs that the oracles run, with their tests |
| `tests/` | The tests outside the library build, and in `tests/constants` a measurement of `sign` and `round` |
| `scripts/` | The axiom audit, the duplicate gate, and `CertStubs.lean`, which writes the modules of a large certificate from a manifest |
| `Site/` | The documentation: its pages in `Site/Pages/` and their build in `Site/Tools/` |
| `docs/` | The generated website, so edit `Site/Pages/` instead |

`CAS.lean` is the module behind `import CAS`, and `lakefile.lean` sets up the certificate profiles,
the optional oracle and Hex libraries and the facet `SymLean.embeddedInputs`. The modules of `CAS/` fall into
layers, from the expression language `CAS.Verified.Expr` up to the tactics and commands, and the
[library guide](https://lean-dojo.github.io/SymLean/docs/guide/library.html#layers) describes each
one.

## Conventions

These are the standards I hold the library to, and I'd ask the same of any change.

- **Mathlib's conventions.** Follow them and the layout of the nearest file, with lines within 100
  characters. Every file under `CAS/` is a module, and the tactics and commands must give the same
  answers in an ordinary file, which `tests/kinds` checks.
- **Complete proofs, checked by the kernel.** No `sorry`, `admit`, new axiom or direct
  `native_decide`. In the default build, every theorem depends on at most `propext`,
  `Classical.choice` and `Quot.sound`, and `bash scripts/audit.sh` checks the axioms of the whole
  library. The kernel checks certificates by default. Compiled checking, as in `cega [fast]`, stays behind
  `cega.nativeCertificates`, which is off by default, and its axioms show up in `#print axioms`.
- **What a proof trusts is in [TRUST.md](TRUST.md).** It lists each item with the reason for it. A
  change that adds to the list, such as an `implemented_by`, a `@[csimp]` lemma or a definition of
  ours that appears in printed statements, adds its entry in the same pull request.
- **Proofs of the original goal, and clean refusals.** Two rules matter more than the rest: a route
  may close a goal only with a proof of the original goal, and a refusal must restore the proof
  state. Its message names what was missing and, where there is one, the call or setting to try.
  We'd rather have a call stop than hang, so calls run within budgets, and the message names the
  budget a call hit.
- **Reuse, and no duplicates.** Reuse Mathlib's lemmas and FloatLib's interval arithmetic instead of
  writing local copies. Where [Hex](https://github.com/leanprover/hex) has a verified algorithm,
  such as Berlekamp–Zassenhaus factoring, Bareiss determinants or primality certificates, we'd
  rather use it than write a second one. `bash scripts/dups.sh` counts duplicate definitions and
  theorems, restatements of theorems from outside SymLean, unused declarations and equivalence
  pairs, and it fails when a count grows past [`scripts/dups.baseline`](scripts/dups.baseline). It
  also reports a declaration that a project built on SymLean uses
  ([`scripts/downstream.names`](scripts/downstream.names)) and that no longer exists.
- **General procedures.** Extend the procedure that covers a family instead of adding a route for
  one example. My rule here is to extend a registry only when the semantic theorem behind the new
  entry already exists. A registry chooses which theorem to apply. It never replaces one.
- **Narrow imports.** Library code imports the narrowest module that defines what it uses. The
  exact theorems, the numerical certificates and the polynomial algorithms have no umbrella module,
  and that's deliberate.
- **Docstrings and references.** Every module has a module docstring, and every public declaration a
  docstring that says what it proves and under which conditions. Cite each idea you borrow and each
  program you use under `## References` in the module docstring. A paper or a book gets its
  authors, title, venue, year and link. A program gets its authors or project, title and link, or
  the paper its project asks users to cite, along with the version tested or the release or revision
  pinned. The program itself gets a year only where the project's citation page or release record
  gives one for that version.
- **Examples that run.** The examples in `CAS/Examples/` are part of the build, with each `#cas`
  report pinned by `#guard_msgs` and each refusal checked. A new form or function of `#cas`, or a
  new form of a tactic, gets its reference page in `Site/Pages/ref/`. The site build fails if a
  registered form or call has no page. The page goes from the simplest example up to the ones that
  fail, with the messages Lean really prints, since the failures show what a mode promises as
  clearly as the successes do.

## By hand or with an agent

Every change goes through the passes below, whether you wrote it by hand or with an AI agent. The
pull request lists each pass with what was checked and its result. With an agent, run every pass,
and have a person read the statements, the messages and the text before the pull request is opened.

1. **Statement.** Read the theorem behind each new answer as a mathematician would. It speaks about
   Mathlib's definitions, has every condition it needs as a hypothesis and none that it doesn't, and
   claims completeness (all the roots, the general solution) only where that is proved. What can't
   be checked, such as the irreducibility of a factor, stays a hint outside the theorem. When casts
   matter, read the statement as an `example` (`set_option cas.suggest true` writes one), since the
   printed report doesn't show a cast's target type.
2. **Soundness and trust.** `lake build` and `bash scripts/audit.sh` pass, certificates are checked
   by the kernel in the default profile, and anything new that a proof trusts is in TRUST.md.
3. **Wrong answers.** Try inputs on which the naive answer is wrong or a condition fails, such as
   Fateman's integral of $1/x^2$ over $[-1, 1]$. The call should refuse, leave the goal as it was
   and say why. An oracle task is also tested against a program that answers wrongly, as in
   `tests/oracle/drivers/`.
4. **Generality and reuse.** The procedure covers the whole family that its proof allows. It builds
   on Mathlib, FloatLib and the existing procedures before adding anything new, and
   `bash scripts/dups.sh` passes.
5. **Cost.** A call runs within its budgets, and when it hits one, its message names it. A
   certificate gives the kernel what it needs to check quickly, and a large one is split across
   modules as the
   [certificate guide](https://lean-dojo.github.io/SymLean/docs/guide/certificates.html#large)
   explains.
6. **Examples and documentation.** The new reports are pinned in `CAS/Examples/`, the docstrings and
   pages say what the code does now, and `bash Site/Tools/build.sh` passes.
7. **Independent review.** Someone other than the author reads the statements, the refusals and the
   text. For work made with an agent, also have a second, independent model look for errors. Say in
   the pull request what was reviewed and what wasn't.
8. **Credits and license.** Every source is cited under `## References`, with the version of any
   program tested. Code written by others comes in only with their permission, under their license
   and with credit.

## Pull requests

Keep a pull request to one procedure or one fix, with a description that a mathematician can read:
what the new answers prove, an example, and the outcome of each pass. If an AI agent helped, say so
and say how.

SymLean is released under the Apache License 2.0 ([LICENSE](LICENSE)), and contributions are
accepted under the same license.
