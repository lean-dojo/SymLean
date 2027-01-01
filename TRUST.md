# What a SymLean proof trusts

The default SymLean build checks its theorems in Lean's kernel. After a build, run
`bash scripts/audit.sh` to check the axioms that the library depends on and to list its compiler
hooks. Pass `--inventory` to get the report without the check, or `CASOracle` or `CASHex` to audit
that optional library once you've built it. The audit reads the constants as they are stored, so it
doesn't show by itself that the kernel checked them. `lake build` checks each declaration of SymLean
in the kernel as it adds it, unless an option such as `debug.skipKernelTC` turns that off, and
SymLean only ever sets that option to `false` (`CAS/Tactic/ProofCarrier.lean`, and
`CASHex/Algebra.lean` for the Hex route).

## Always

- Lean 4.37.0's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`. The audit fails
  on any other axiom, with one exception: `lcProof` in the unsafe implementation
  `CAS.Numerics.natCompactImpl` itself.
- Mathlib v4.37.0. The statements use its definitions (`Real.arctan`, the interval and Bochner
  integrals, `IntegrableOn`, `HasSum`, `tsum`), so they mean what those definitions mean.
- The SymLean definitions that appear in printed statements, which you have to read to know what an
  answer states: `CAS.erf` (the definition of Mathlib pull request #34053),
  `CAS.Analysis.SpecialFunctions.legendre`, the Laguerre, Jacobi and Gegenbauer polynomials
  `laguerre`, `jacobi` and `gegenbauer` of the same namespace (Mathlib has none of them; they follow
  DLMF Chapter 18 and are proved to agree with `legendre` and Mathlib's Chebyshev polynomials at the
  classical parameters), `CAS.AlgRoot.real` and `CAS.AlgRoot.complex`
  (`Classical.epsilon` choices, meaningful under `real_spec` and `complex_spec`), `coeffEval`
  (Horner evaluation at a real point), `polyC` (Mathlib's `Polynomial.ofCoeffList` mapped to `ℂ`),
  the relations `EnclosedOn`, `BoundOn`, `ApproxOn` and `ResidualBound` of
  `CAS/Certificate/Relations.lean`, `CAS.Exact.exprFn` with
  `CAS.Verified.Expr` and its evaluation, and the rational boxes.
- The SymLean definitions in the statements about dynamics, Markov chains and Fourier series, which
  Mathlib doesn't have in this form:
  - `CAS.Dynamics.StableEquilibrium` and `UnstableEquilibrium` for `x' = f x`. Stable means that
    solutions from starts near the point exist for all `t ≥ 0` and tend to it with an exponential
    rate, so it is more than Lyapunov stability. Unstable means that there is a ball which every
    solution from suitable starts, as near to the point as one likes, leaves if it exists for long
    enough. `StableFixedPoint` and `UnstableFixedPoint` say the same about the iterates of a map.
  - `CAS.Probability.Markov.IsMarkovChain P X μ`: the variables `X n` are measurable, and the
    probability of a path is the one of its first `n` steps times the entry of `P` for the last one.
    `exists_isMarkovChain` proves that there is such a process for every transition matrix and
    every first state.
  - `CAS.Probability.Markov.hittingTime A x`: Mathlib's `hittingAfter x A 0`, with values in `ℕ∞`
    and not in `WithTop ℕ`, so that the statements can take its expected value.
  - `CAS.Fourier.cosCoeff`, `sinCoeff`, `halfCosCoeff` and `halfSinCoeff`: the integrals over
    `[p, q]` and `[0, L]` with the factors `2 / (q - p)` and `2 / L`.
- The special functions of FloatLib that the values of probabilities and quantiles contain:
  `ndtr` and `ndtri`, the distribution function of the standard normal law and its inverse, the
  regularized incomplete gamma functions `igamma` and `igammac`, and the regularized incomplete beta
  function `betainc`. They are real functions with the names of Cephes and SciPy, and theorems of
  SymLean connect them to the measures of Mathlib.
- `Model.roundReal` and `Model.ofNatBits` of FloatLib 4.6.0 (fdbbf09), which the theorems of
  `#cas [round]` and the rounding goals of `cas` state: the rounding of a real number in a format
  and a direction, with `zeroSign := false`, and the float of a storage word, which reads the word
  modulo the width of the format. The report's hexadecimal word, its exact value `m · 2^k` and its
  decimal are read off the proved word outside the kernel and are checked by nothing; only the
  theorem is. A `#cas [sign]` report prints its enclosure and the size of its certificate the
  same way: the kernel checked the certificate, not the printed text.
- The refutations of bare `cas`. A route that computes another value than the stated one or
  evaluates a clause of an LU factorization to false, bounds that contradict the goal, or a point
  where it fails, makes `cas` fail with "this goal is false" and the statement it proved, such as
  the rank of the matrix. It does so only when the kernel has accepted a proof of the negation of
  the goal for all values of the locals, `¬ ∀ x …, goal`, or of `¬ goal` when every local is a
  local definition, since another local, such as a hypothesis, may prove the goal. Otherwise the
  route fails and `cas` goes on. `cas` keeps no declaration of that proof, so the claim is a
  message and not a theorem; `#cas [sign]` of the difference of two constants states it as one.
- Embedded inputs. A theorem proved from `include_str` or `json_data%` is about the file's content
  when the module was built, and the `SymLean.embeddedInputs` facet makes Lake rebuild when the file
  changes, within the exclusions documented in `CAS/IncludeStr.lean`. `pinned_hex%` also compares
  the length and the SHA-256 digest of its text with the numbers written in the module, using
  compiled code while the module is elaborated. That comparison names the text and proves nothing.
  `pinned_hex%` reads the lines of the text with `hexEntry?`, the same function a run uses to read
  its files, and refuses a text with a line that isn't in the format. The literals it stores are
  data that the kernel reads.
- Lake's rebuild rule. A module-system importer isn't rebuilt when only the compiled code of an
  imported tactic changes, so a `#guard_msgs` that pins tactic output can replay a stale message
  until that module is rebuilt.

## Checking with other kernels

A SymLean proof is an ordinary Lean proof, so the independent checkers that `lake check --paranoid`
runs can check it like any other. We checked nanoda and con-ron on the `cega` examples of this
repository (each accepts about 45,000 declarations in under a minute) and on a large certificate of
BlowupZoo (one row of a node test that Lean's kernel checks in 9 s: nanoda took 4 minutes,
con-ron 9).

Two things make large certificates slow there, neither of them in SymLean:

- `leanexport`, which writes a proof out for those checkers, prints every number in decimal with
  `Nat.repr`. In Lean v4.36.0 that takes time quadratic in the length of the number
  ([lean4#5771](https://github.com/leanprover/lean4/issues/5771)): a literal of 400,000 digits takes
  45 s, so a certificate with thousands of them takes hours to export. Lean's own kernel doesn't use
  the export.
- The independent checkers are kept small and simple, which is what makes them a good second
  opinion, and they are slower than Lean's kernel on long computations over large numbers. For
  instance, nanoda uses the pure-Rust `num-bigint`, where Lean's kernel uses GMP.

The versions that come with Lean v4.37.0-rc2 are much better at the second. On a `cega` product
certificate of BlowupZoo with numbers of about two million bits, which Lean's kernel checks in
0.43 s, the con-ron of Lean v4.36.0 ran out of memory past 48 GB, and the con-ron of v4.37.0-rc2
took 3 s and 233 MB. Its nanoda also no longer overflows its stack on some equalities of rational
numbers that the older one evaluated one step at a time. So for large certificates, use the
checkers of v4.37.0-rc2 or later. Once Lean's `Nat.repr` is fast, the export won't be slow either.

## Only in the fast profile

- `set_option cega.nativeCertificates true` or `lake build -R -Kcertificates=fast` lets
  `cega [fast]` and `cega [fast, batch := n]` (`CAS.Numerics.Tactic`) check finite certificates with
  compiled code, through Lean's `nativeEqTrue`. That runs the compiled test and adds an axiom
  stating its result, so the proof trusts Lean's compiler and runtime, and the theorem shows this
  in its axioms (`…._native.cegaFast.ax_*`, `tests/cega/Readme.lean`). It's off by default.
- Under the same option, `cert_eval` evaluates the tests of the certificate framework with compiled
  code, and so do `cert_shard`, `cert_cond`, `cert_scalar`, `cert_decide` and `cert_reduce`. Each
  loop that compiled code evaluates adds one such axiom (`tests/cert/Native.lean`). A statement
  that the kernel has already proved within the same proof may be reused, and then adds none. The
  build runs compiled code in Lean's interpreter, since the library isn't compiled to machine code.
- A native test that reads a literal of `2 ^ 4096` or more, such as a block of a table that
  `pinned_hex%` stores, reads it through SymLean's unsafe `CAS.Numerics.natCompactImpl`, which
  takes the value from the definition of the literal in the environment. The axiom of such a test
  therefore also trusts that function (`tests/cert/run.sh` builds one certificate of this kind in
  both profiles). The kernel reads the definition itself.

## The arithmetic of `cega`, which no statement mentions

- `cega [use_floats]`, `(arith := F)`, `set_option cega.arithmetic` and `weak.cega.arithmetic` in
  the Lean options of a lakefile choose how a box query computes its enclosure: with exact rational
  endpoints, the default, or with endpoints in the IEEE binary format `F` of FloatLib. Either way,
  the accepted goal is about real numbers, and Lean's kernel checks both proofs with the three
  standard axioms (`CAS/Examples/CEGA/Floats.lean`). `CAS.CEGA.holds_of_refutes` proves a bound at
  every point of the box when the FloatLib refutation succeeds, and
  `CAS.Verified.Expr.eval_toFloatLib` relates the two expression languages. That the query
  `CAS.CEGA.Check.enclose?` encloses the expression is `CAS.CEGA.Check.bounds_of_evalZero?`, from
  FloatLib's `Interval.Expr.containsReal_evalZero?`. In the binary endpoint backend, FloatLib
  computes in exact rationals and rounds each result outward to finite numbers of `F`
  (`Backend.ofRounding_sound`), so no machine floating-point operation needs to be trusted.
- The build option sets a default that individual calls can override. Successful calls in either
  arithmetic prove the original goal. A float call that can't prove its goal tries the wider
  formats of `cega.floatEscalation`, and then fails with the format and the reason, rather than
  switching to exact endpoints (`tests/floats/run.sh`); only `cega.floatFallback`, off by default,
  switches, and a call proved in another arithmetic than its own says so in an info message. The
  float query's face reductions and centered forms are the exact planner's certificates
  (`CAS.CEGA.Check.plan?`), so they add no trusted item.

## Compiled code in the two profiles

- Eight declarations with an `implemented_by` attribute, each naming an unsafe definition as its
  compiled implementation. `CAS.Numerics.evalNatTerm`, `evalRowFun`, `evalString` and `natCompact`
  evaluate terms while Lean elaborates, or keep large literals out of the generated C (in the fast
  profile, `natCompact` does reach a theorem, through the native tests that read large literals).
  `CAS.Tactic.RouteRegistry.evalCloser`, `evalCommandBackend` and `evalGoalPredicate` run
  registered routes, and `evalProvider` runs the registered factor, relation and annihilator
  providers. A wrong result makes a tactic fail or skip a route, or stores other data than the
  term or the file gave. The kernel still checks any proof, which is then a proof about the data
  that were stored. That these are the data of a file is established by the importer as it runs,
  not by a theorem.
- `natCompact` gives compiled code the value of a compact literal, of `2 ^ 4096` or more, from a
  string of its digits, which it reads once per process and keeps with its value. That the string
  and the literal in the definition are the same number is not checked, so `#eval` and
  `native_decide`, which the library does not use, trust `mkCompactNatLiteral` for it. Native
  certificate checks read the definition itself (`withLiteralEnv`), and the kernel never runs this
  code.
- Six `@[csimp]` lemmas, one per constant: `fin_cases_eq_direct`, `fin_cons_eq_direct`,
  `vecCons_eq_vecConsLookup`, `translatedLogPanelInterval_eq_shared`, `factorRow_eq_factorRowFast`
  and `twoStageRow_eq_fast`. They are kernel-proved equations that only compiled code uses, so they
  matter only in the fast profile, in `#eval` and in a run over files.
- Constructor indices `T.ctorIdx`, each implemented by the unsafe definition `T.ctorIdx._impl` that
  Lean 4.37 generates for an inductive type with several constructors and that reads the
  constructor's tag. Compiled code and `#eval` trust this tag read, which no theorem relates to
  `T.ctorIdx`, while the kernel uses the logical definition. `scripts/audit.sh` checks the name,
  the type and the body of each pair.
- Opaque and partial constants, from `partial def`s and their compiled copies. The kernel never
  unfolds them, so no proof depends on their code, and a theorem that mentions one knows nothing
  about its value beyond its type. `scripts/audit.sh` counts both kinds.

## A run over files, which no build contains

- `CAS.Cert.Run.Ok m family` says that the shard size is positive and there are byte strings on
  which every shard passes. In a shard's window, listed parts have the lengths and SHA-256 digests
  in `m`, and unlisted parts are empty. Parts outside all windows are unconstrained.
  No module proves it for a manifest of files. A theorem that uses a run takes it as a hypothesis in
  its statement, as `MeshSpec.cells_of_run` does. Its axioms are the three standard ones, and they
  say nothing about whether the run happened. `CAS/Examples/Cert/Mesh.lean` proves the proposition
  in the kernel for seven byte strings, so it can hold.
- Whoever asserts `Run.Ok m family` after running `CAS.Cert.Run.main m family` over all shards
  trusts:
  - the code of `Run.exec` and `Run.main`: no theorem is about them, and the fact that they return
    success only when every comparison and every test of `Run.ok_of_windows` passed comes from
    reading their code;
  - the program that evaluated them and `Run.shardOk`: Lean's compiler to its intermediate code and
    the interpreter of `lake env lean --run`, with the runtime and its big-number arithmetic, or a C
    compiler and linker as well for a program compiled to machine code;
  - that the `.olean` files on `LEAN_PATH` come from the sources in which the theorem was checked;
  - that the bytes which `IO.FS.readBinFile` returned are the files;
  - that the files did not change while the run lasted. A part that lies in the windows of two
    processes is read by both, and `Run.ok_of_windows` needs the same bytes in both. Using matching
    digests instead of stable files to establish that equality assumes no collision on those reads;
  - the comparison of the digests. `Run.Pin.ok` compares the hex encoding of `Sha256.hash` with the
    manifest. With `--no-digest` the runner still checks file lengths and runs the shard tests, but
    the person asserting `Run.Ok` must compare the digests, for example with `sha256sum`. That adds
    two assumptions: that the files did not change in between, and that `Sha256.hash` is the
    function that program computes, which seven test vectors compare and nothing proves;
  - the script that started the processes, for the facts that every shard is in the range of some
    process and that every process returned 0;
  - that `RunMain.lean`, the program that `scripts/CertStubs.lean` writes, passes the manifest and
    the family that the theorem names;
  - the machine, for a long run that nothing repeats.
- It does not trust:
  - any property of the family of tests, such as which entries it reads: a shard reads through a
    lookup that has no entry outside its window, and `Run.Ok.exists_texts` is proved for every
    family;
  - `scripts/CertStubs.lean` and `scripts/cert_synthetic.py`, which only write text that Lean checks
    or that the items above cover;
  - the collision resistance of SHA-256 in the Lean proof. The digests name the files of a run for
    a reader who repeats it. `Run.Ok.exists_texts` and `MeshSpec.cells_of_run` keep them in their conclusions,
    which are about byte strings with the lengths and digests of the manifest, and no proof draws
    anything from them. Collision resistance only enters outside Lean, when a reader identifies
    those byte strings with the files they hold.
- The theorems of the examples that conclude `Nonempty (CellCert n)` only show the pattern, since
  tables of zeros already inhabit that type. The statements with content are `MeshSpec.cell_bound`
  for given tables, `MeshSpec.cells_of_run` for the files of a run, and `Seed.cubic_le` for a family
  of functions.

## Searches, which are trusted for nothing

- The optional `CASOracle` searches (SymPy, SageMath, FLINT, Maxima, PARI/GP, Giac, Singular and
  Gappa, through the Lean 4.36 port of DSLean) propose answers, which become theorems through
  kernel-checked proofs.
- These programs are trusted for no answer. As processes, they run like any program a user
  installs: with the user's rights, in the working directory and with the environment of the Lean
  process. One side effect in the working directory is known: Giac creates or empties three files
  in `doc/local/` there if that directory exists, unless `XCAS_ROOT` names another place. SageMath
  and Maxima also keep caches, in the directories that `DOT_SAGE` and `MAXIMA_USERDIR` name, by
  default under the home directory.
- The searches of Hex v0.14.0 in the optional `CASHex` propose factors and certificates, which the
  kernel checks. They run inside the Lean process: the packages that Hex precompiles (HexArith,
  HexModArith, HexPolyFp, HexHensel and HexLLL, with the packages they import) as compiled code that
  Lake loads, together with the C library `hexlllffi` of HexLLL, and the others in Lean's
  interpreter, among them HexBerlekampZassenhaus and the
  factorizations over number fields of the annihilator provider (`CASHex.Annihilator`). The zero
  search checks each membership that the provider proposes and the sign of its multiplier, so the
  provider is not trusted. The Hex route of bare `cas` accepts no proof that uses an axiom beyond
  `propext`, `Classical.choice` and `Quot.sound` that the goal does not already use, and
  `bash scripts/audit.sh CAS CASHex` checks the axioms of the constants of `CASHex`, its examples
  included.
- FloatLib 4.6.0 (fdbbf09): its executable arithmetic can run in compiled searches and `#eval`, and
  the enclosure theorems are kernel-checked.

## Documentation

- The website compiles each ordinary `lean` example of its pages against the built library and shows
  the messages Lean printed. An oracle example is quoted instead: its text must appear verbatim in a
  file of `tests/oracle/`, and the page shows the output that `#guard_msgs` pins there. The site
  build doesn't run it. `bash tests/oracle/run.sh` runs those files, `Oracles.lean` with the real
  programs, and fails when a message differs from its pin. A Hex example is quoted the same way from
  `CASHex/Examples.lean` or `CASHex/Examples/`, which `lake -R -Khex=on build CASHex` compiles. A few other cells are
  quoted from files that `lake build` or `tests/floats/run.sh` compiles.
