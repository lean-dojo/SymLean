/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.Limits
public import CAS.Command.FullSimplify
public import CAS.Command.SpecialFunctions
public meta import CAS.Calculus.Limits
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Taylor series and limits: `#cas [series x a n]`, `#cas [limit x → a]`

`#cas [series x a n] f` prints the Taylor polynomial of degree `n` of `f` at the rational point
`a` with exact rational coefficients, as Mathematica's `Series[f, {x, a, n}]` does, and proves

`(fun x ↦ f x - ∑ k ≤ n, c_k (x - a) ^ k) =o[𝓝 a] fun x ↦ (x - a) ^ n`.

`#cas [limit x → a] f` computes `lim_{x → a} f x`: for a quotient `g / h` whose denominator
vanishes at `a` it proves `Tendsto (fun x ↦ g x / h x) (𝓝[≠] a) (𝓝 L)`, and otherwise
`Tendsto f (𝓝 a) (𝓝 (f a))`. The point is a closed calculator expression with a rational value,
such as `1/10000`. `CAS/Command/Laurent.lean` and `CAS/Command/Limits.lean` add rules for the
same syntax, for Laurent series and poles, which fall back to the rules here. One-sided limits and
limits at infinity have their own forms, in `CAS/Command/Limits.lean` and
`CAS/Command/AsymptoticLimits.lean`.

## Implementation notes

The coefficients come from `jet?` of `CAS/Calculus/Jets.lean`, arithmetic with truncated power
series, which requires every elementary function to sit at a point with a rational value, such as
`sin 0` or `log 1`. The kernel evaluates `jet?` again (`jetCheck`), and `series_of_jet` turns the
check into the little-o statement. An expansion proves that the function is analytic at `a`, so
there is no question of the domain, and a point as close to a singularity as `1/10000` for `sqrt x`
is accepted. When `jet?` has no answer, `obstacle` names the innermost subexpression without an
expansion and the reason. The center is a rational literal such as `1/2`, `-3` or `-1/2`, or a
closed calculator expression with a rational value in parentheses.

For a quotient we expand `h` to find the order `m` to which it vanishes at `a`, and take the
quotient of the terms of order `m` (`leadingTerms`). The kernel evaluates both expansions again in
the hypotheses of `leading_of_jet`, and `tendsto_div_of_leading` proves the limit from the two
leading terms, the form of L'Hôpital's rule that the series give. Otherwise
`tendsto_of_validIteratesOn` gives continuity at a point of validity, which the CEGA domain checker
certifies on the interval `[a, a]` (`CertifiedEvalRegistry.validIteratesOn?` of
`CAS/Continuum/IntervalEval/Validity.lean`). `Digits.cleanProof` restates each theorem in ordinary
notation.
-/

public meta section

namespace CAS.Command.Series

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Command.SpecialFunctions
open CAS.Verified.Expr

/-- Simplification lemmas that restate univariate evaluation in ordinary notation. -/
def seriesCleanLemmas : List Name :=
  ratCastLemmas ++ [``euclideanSingle_eq_const,
    ``Finset.sum_range_succ, ``Finset.sum_range_zero, ``List.getD_cons_zero,
    ``List.getD_cons_succ, ``zero_add, ``zero_mul, ``mul_one, ``pow_zero, ``pow_one,
    ``sub_zero, ``Rat.cast_ofNat, ``Nat.cast_ofNat, ``Matrix.cons_val_zero,
    ``Matrix.cons_val_fin_one, ``one_mul, ``add_zero, ``div_one]

/-- Whether `expr` has the exact value `0` at `a`, as a denominator at a pole or at a removable
singularity. -/
def vanishesAt (expr : Verified.Expr (Fin 1)) (a : ℚ) : Bool :=
  exactValue? (fun _ ↦ a) expr == some 0

/-- The innermost subexpression without a Taylor expansion with rational coefficients at `a`, and
the reason. -/
partial def obstacle (a : ℚ) (n : Nat) (expr : Verified.Expr (Fin 1)) :
    Verified.Expr (Fin 1) × String := Id.run do
  let children := match expr with
    | .add f g | .sub f g | .mul f g | .div f g | .rpow f g => [f, g]
    | .neg f | .pow f _ | .sin f | .cos f | .atan f | .asin f | .acos f | .exp f | .log f
    | .sqrt f => [f]
    | _ => []
  for child in children do
    if (jet? a n child).isNone then return obstacle a n child
  -- The value of the first argument, on which the expansion of a function depends.
  let value := match children with
    | f :: _ => toString (((jet? a n f).getD []).headD 0)
    | [] => "0"
  let argument (needed : Nat) := s!"its argument must be {needed} at {a}, and is {value}"
  return (expr, match expr with
    | .pi | .e => "it is not a rational number"
    | .div .. => s!"its denominator vanishes at {a}"
    | .sin _ | .cos _ | .exp _ | .atan _ | .asin _ => argument 0
    | .log _ => argument 1
    | .rpow .. => s!"the base must be 1 at {a}, and is {value}"
    | .sqrt _ => if value == "0" then s!"its argument vanishes at {a}" else
        s!"its argument must be the square of a positive rational number at {a}, and is {value}"
    | _ => "its values are not rational numbers")

/-- The Taylor coefficients of `expr` at `a` through order `n` (`jet?`), or the error of `operation`
that names the subexpression without an expansion. -/
def expansion (operation : String) (names : List Name) (expr : Verified.Expr (Fin 1)) (a : ℚ)
    (n : Nat) : MetaM (List ℚ) := do
  if let some coefficients := jet? a n expr then return coefficients
  let (part, reason) := obstacle a n expr
  throwError "{operation}: no Taylor expansion of {(FullSimplify.Form.ofExpr names part).render} \
    with rational coefficients at {a}: {reason}"

/-- `partialProof` applied to the kernel check of its first hypothesis, a decidable statement
such as `jetCheck … = true`. -/
def withCheck (operation : String) (partialProof : Lean.Expr) : MetaM Lean.Expr := do
  let .forallE _ check _ _ ← whnfR (← inferType partialProof)
    | throwError "{operation}: unexpected certificate theorem shape"
  return mkApp partialProof (← CAS.Tactic.KernelReadBack.decideByKernel operation check)

/-- The Taylor expansion `series_of_jet` of `quoted` at `a` through order `n` with the coefficients
`cs`, which the kernel computes again. -/
def seriesProof (operation : String) (quoted : Lean.Expr) (n : Nat) (a : ℚ) (cs : List ℚ) :
    MetaM Lean.Expr := do
  withCheck operation (← mkAppM ``series_of_jet
    #[quoted, toExpr n, ← quoteRat a, ← quoteRats cs])

/-- Validity at the rational point `a`, from the CEGA domain checker evaluated by the kernel on the
interval `[a, a]`, as `ValidIteratesOn 1`. -/
def validityAt (quoted : Lean.Expr) (a : ℚ) : MetaM (Option Lean.Expr) := do
  let n := 1
  let aTerm ← quoteRat a
  let precision ← Term.TermElabM.run' do
    let precision ← Term.elabTerm (← `(({} : CAS.Continuum.RationalInterval.Precision))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars precision
  let registry ← mkAppM ``CAS.Continuum.RationalInterval.CertifiedEvalRegistry.rationalIcc
    #[aTerm, aTerm, ← mkAppM ``le_refl #[aTerm], precision]
  let query ← mkAppM ``CAS.Continuum.RationalInterval.CertifiedEvalRegistry.validIteratesOn?
    #[registry, quoted, toExpr n]
  let result ← try
      CAS.Tactic.KernelReadBack.kernelWhnf query "domain checking"
    catch _ => return none
  unless result.isAppOfArity ``Option.some 2 do
    return none
  let onInterval ← mkAppM ``CAS.CertificateRoute.cert #[result.getAppArgs[1]!]
  let point ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some aTerm]
  let motive ← withLocalDeclD `s (← mkAppM ``Set #[mkConst ``Real]) fun s ↦ do
    mkLambdaFVars #[s] (← mkAppM ``Verified.Expr.ValidIteratesOn #[quoted, toExpr n, s])
  return some (← mkEqMP (← mkCongrArg motive (← mkAppM ``Set.Icc_self #[point])) onInterval)

/-- `validityAt`, or the error of `operation` that the domain checker did not certify the
`part` of the input (`"expression"`, `"function"`) at `a`. -/
def requireValidityAt (operation part : String) (quoted : Lean.Expr) (a : ℚ) :
    MetaM Lean.Expr := do
  if let some proof ← validityAt quoted a then return proof
  throwError "{operation}: the domain checker did not certify that the {part} is defined at {a}"

/-- The center of `#cas [series x a n]`: a rational literal (`"-"? num (" / " num)?`), or a
term of maximal precedence, such as an expression in parentheses, read by `parseRational`. -/
def parseCentre (centre : Syntax) : CommandElabM ℚ := do
  let inner := centre[0]
  unless inner.getKind == groupKind do
    return ← parseRational "series" inner
  -- The numerals of a literal are read by `parseRational` too, with its size guard. Both are
  -- below the bound, and so are the numerator and the denominator of their quotient.
  let numerator ← parseRational "series" inner[1]
  let denominator ← if inner[2].isNone then pure (1 : ℚ) else parseRational "series" inner[2][1]
  if denominator = 0 then
    throwErrorAt centre "series: expected a rational number"
  let magnitude := numerator / denominator
  return if inner[0].isNone then magnitude else -magnitude

/-- Parse a one-variable expression in the named coordinate. -/
def parseUnivariate (coordinate : TSyntax `ident) (input : Syntax) :
    CommandElabM (ReifiedExpr × Verified.Expr (Fin 1)) := do
  let reified ← parseExact input [coordinate.getId]
  match reified with
  | ⟨[_], expression, _⟩ => return (reified, expression)
  | _ => throwErrorAt input "expected an expression in {coordinate.getId} alone"

/-- `∑ c_k b ^ k` in increasing powers of `b`, as Mathematica prints series. -/
def ascendingForm (b : FullSimplify.Form) (cs : List ℚ) : FullSimplify.Form := Id.run do
  let term (c : ℚ) (k : Nat) : FullSimplify.Form :=
    let power : FullSimplify.Form := if k = 1 then b else .pow b k
    if k = 0 then .num c else if c = 1 then power else .mul (.num c) power
  let terms := (cs.zipIdx.filter (·.1 != 0))
  match terms with
  | [] => return .num 0
  | (c, k) :: rest =>
      let mut total : FullSimplify.Form :=
        if c < 0 && k > 0 then .neg (term (-c) k) else term c k
      for (c, k) in rest do
        total := if c < 0 then .sub total (term (-c) k) else .add total (term c k)
      return total

/-- Run `#cas [series x a n] f`. -/
def logSeries (ref : Syntax) (coordinate : TSyntax `ident) (centre : Syntax) (n : Nat)
    (input : Syntax) : CommandElabM Unit := do
  if n > 12 then throwErrorAt ref "series accepts orders up to 12"
  let a ← parseCentre centre
  let (reified, expr) ← parseUnivariate coordinate input
  let coefficients ← withRef input <| liftTermElabM <| expansion "series" reified.names expr a n
  let proof ← liftTermElabM do
    Digits.cleanProof (← seriesProof "series" (← quoteVerifiedExpr expr) n a coefficients)
      seriesCleanLemmas [``Verified.Expr.univariateEval]
  let report ← liftTermElabM do
    evidenceReportMessage #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof
      "Taylor expansion with a little-o remainder" proof]
  -- `x + 1/2` rather than `x - -1/2` at a negative center.
  let shifted :=
    if a < 0 then s!"{coordinate.getId} + {-a}" else s!"{coordinate.getId} - {a}"
  let base : FullSimplify.Form :=
    if a = 0 then .var coordinate.getId
    else if a < 0 then .add (.var coordinate.getId) (.num (-a))
    else .sub (.var coordinate.getId) (.num a)
  let polynomial := ascendingForm base coefficients
  let remainder := if a = 0 then s!"o({coordinate.getId}^{n})" else s!"o(({shifted})^{n})"
  logReport ref {
    domain := s!"{coordinate.getId} → {a}"
    input := reified.render
    inputType := "scalar ℝ"
    output := s!"{polynomial.render} + {remainder}"
    outputType := "Taylor polynomial with exact coefficients"
  } #[
    computationNode "Checked coefficients" #[
      m!"Coefficients of ({shifted})^0, …, ^{n}: {coefficients}"],
    report]

/-- The leading terms `c (x - a) ^ k` and `d (x - a) ^ m` of the numerator and the denominator of
a quotient at a zero `a` of the denominator: a pole of order `m - k` when `k < m`, and otherwise
the finite limit `c / d` from the terms of order `m`, where `c = 0` when the numerator vanishes
to a higher order. -/
inductive LeadingTerms where
  | pole (k m : Nat) (c d : ℚ)
  | finite (m : Nat) (c d : ℚ)

/-- The order at which `den` vanishes at `a`, at most `12`. -/
def vanishingOrder (operation : String) (names : List Name) (den : Verified.Expr (Fin 1)) (a : ℚ) :
    MetaM Nat := do
  let some m := (← expansion operation names den a 12).findIdx? (· != 0)
    | throwError "{operation}: the denominator vanishes at {a} to an order above 12"
  return m

/-- The leading terms of `num / den` at a zero `a` of `den`, from the Taylor expansions at `a`. The
denominator vanishes to order at most `12`. -/
def leadingTerms (operation : String) (names : List Name) (num den : Verified.Expr (Fin 1))
    (a : ℚ) : MetaM LeadingTerms := do
  let m ← vanishingOrder operation names den a
  let d := (← expansion operation names den a m).getD m 0
  let numerator ← expansion operation names num a m
  let k := (numerator.findIdx? (· != 0)).getD m
  let c := numerator.getD k 0
  return if k < m then .pole k m c d else .finite m c d

/-- The leading term `c (x - a) ^ m` of `quoted` at `a` (`leading_of_jet`), with the expansion
computed by the kernel. -/
def leadingProof (operation : String) (quoted : Lean.Expr) (m : Nat) (a c : ℚ) :
    MetaM Lean.Expr := do
  withCheck operation (← mkAppM ``leading_of_jet
    #[quoted, toExpr m, ← quoteRat a, ← quoteRat c])

/-- The limit `c / d` of `num / den` along the filter `l`, from the leading terms of order `m` at
`a` and a proof `hl` of `l ≤ 𝓝[≠] a` (`tendsto_div_of_leading`). -/
def finiteQuotient (operation : String) (num den : Verified.Expr (Fin 1)) (m : Nat) (a c d : ℚ)
    (hl : Lean.Expr) : MetaM Lean.Expr := do
  withCheck operation (← mkAppM ``tendsto_div_of_leading
    #[← leadingProof operation (← quoteVerifiedExpr num) m a c,
      ← leadingProof operation (← quoteVerifiedExpr den) m a d, hl, ← quoteRat (c / d)])

/-- `𝓝[≠] a ≤ 𝓝[≠] a`, the filter of a limit from both sides. -/
def bothSides (a : ℚ) : MetaM Lean.Expr := do
  let point ← ratCast a
  let punctured ← mkAppM ``nhdsWithin
    #[point, ← mkAppM ``Compl.compl #[← mkAppOptM ``Singleton.singleton
      #[none, some (← mkAppM ``Set #[mkConst ``Real]), none, some point]]]
  mkAppM ``le_refl #[punctured]

/-- Run `#cas [limit x → a] f`. -/
def logLimit (ref : Syntax) (coordinate : TSyntax `ident) (aStx : Syntax) (input : Syntax) :
    CommandElabM Unit := do
  let a ← parseRational "limit" aStx
  let (reified, expr) ← parseUnivariate coordinate input
  let quotient? : Option (Verified.Expr (Fin 1) × Verified.Expr (Fin 1)) :=
    match expr with
    | .div num den => if vanishesAt den a then some (num, den) else none
    | _ => none
  match quotient? with
  | some (num, den) =>
      let leading ← withRef input <| liftTermElabM <| leadingTerms "limit" reified.names num den a
      -- The rule for poles, in `CAS/Command/Limits.lean`, runs before this one.
      let .finite m c d := leading
        | throwErrorAt input "limit: the quotient has a pole at {a}"
      let proof ← liftTermElabM do
        Digits.cleanProof (← finiteQuotient "limit" num den m a c d (← bothSides a))
          seriesCleanLemmas [``Verified.Expr.univariateEval]
      let report ← liftTermElabM do
        evidenceReportMessage
          #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof
            s!"Limit from the leading terms of order {m}" proof]
      logReport ref {
        domain := s!"{coordinate.getId} → {a}, {coordinate.getId} ≠ {a}"
        input := reified.render
        inputType := "scalar ℝ"
        output := toString (c / d)
        outputType := "exact limit"
      } #[computationNode "Leading terms" #[
          m!"Numerator {c} (x - a)^{m}, denominator {d} (x - a)^{m} (not proof)"], report]
  | none =>
      let proof ← liftTermElabM do
        let quoted ← quoteVerifiedExpr expr
        let some validity ← validityAt quoted a
          | throwError "limit: the domain checker did not certify that the expression is \
              defined at {a}; for a quotient whose denominator vanishes at {a}, write it as a \
              single quotient"
        let theoremProof ← mkAppM ``tendsto_of_validIteratesOn #[quoted, ← quoteRat a, validity]
        Digits.cleanProof theoremProof seriesCleanLemmas [``Verified.Expr.univariateEval]
      let report ← liftTermElabM do
        evidenceReportMessage
          #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof
            "Continuity at a point of validity" proof]
      let value := match exactValue? (fun _ ↦ a) expr with
        | some q => toString q
        | none =>
            let closed := expr.mapVars fun _ ↦ (.rat a.num a.den : Verified.Expr (Fin 1))
            (FullSimplify.Form.ofExpr reified.names closed).render
      logReport ref {
        domain := s!"{coordinate.getId} → {a}"
        input := reified.render
        inputType := "scalar ℝ"
        output := value
        outputType := "limit, the value at the point"
      } #[report]

end CAS.Command.Series

namespace CAS.Command

open Lean Elab Command

/-- The center of `#cas [series x a n]`: a rational literal such as `1/2`, `-3` or `1/10000`, or a
closed calculator expression with a rational value in parentheses. -/
syntax casSeriesCentre := ("-"? num (" / " num)?) <|> term:max

/-- `#cas [series x a n] e` computes the Taylor polynomial of `e` of degree `n` at the rational
point `a`, with exact coefficients and a little-o remainder, or the Laurent series when `e` is a
quotient whose denominator vanishes at `a`.

## Theorem
For the printed coefficients `c k`, the report proves
`(fun x ↦ e - ∑ k ∈ Finset.range (n + 1), c k * (x - a) ^ k) =o[𝓝 a] fun x ↦ (x - a) ^ n`
(`CAS.Verified.Expr.series_of_jet`). For a quotient `g / h` whose denominator vanishes at `a`
to order `m`, the sum runs over the integer powers from `-m` to `n` and the remainder holds on
`𝓝[≠] a` (`CAS.Verified.Expr.laurent_of_isLittleO`).

## Conditions and limits
The order `n` is at most 12, and so is the order `m` of a pole. `e` uses the functions of
`#cas [derive x]` and no other variable.
The center `a` is a rational literal such as `1/2`, `-1/2` or `1/10000`, or a closed calculator
expression in parentheses with a rational value, built from integers, fractions and decimals by
`+`, `-`, `*`, `/` and powers with integer literal exponents, such as `(1/2 - 1/3)`. A named
definition or a function value such as `(sqrt 4)` is refused, even when its value is rational. The
coefficients come from arithmetic with truncated power series over `ℚ`, so every function must sit
at a point where its value is rational: `sin`, `cos`, `exp`, `atan` and `asin` at `0`, `log` at `1`,
square roots at squares of positive rationals, and real powers `f ^ g` where the base `f` is `1`.
(`acos` has the exact value `0` at `1`, but no derivative there, so it is not expanded at `1`.) An
expansion proves that `e` is analytic at `a`, so a center as close to a singularity as `1/10000`
for `sqrt x` is accepted.

## Options
None.

## Examples
```lean
#cas [series x 0 7] (sin x)
```
```output
Output (Taylor polynomial with exact coefficients): x - 1/6*x^3 + 1/120*x^5 - 1/5040*x^7 + o(x^7)
```
```lean
#cas [series x 0 3] (1 / sin x)
```
```output
Output (Laurent series with a pole of order 1): 1/x + 1/6*x + 7/360*x^3 + o(x^3)
```
```lean
#cas [series x 1 4] (log x)
```
```output
Output (Taylor polynomial with exact coefficients): x - 1 - 1/2*(x - 1)^2 + 1/3*(x - 1)^3
- 1/4*(x - 1)^4 + o((x - 1)^4)
```
```lean
#cas [series x 1/10000 2] (sqrt x)
```
```output
Output (Taylor polynomial with exact coefficients): 1/100 + 50*(x - 1/10000)
- 125000*(x - 1/10000)^2 + o((x - 1/10000)^2)
```

## In a proof
```lean
open Filter Topology in
theorem series_sin_remainder
    (h : (fun x : ℝ ↦ Real.sin x - (x - 1 / 6 * x ^ 3)) =o[𝓝 0] fun x ↦ x ^ 3) :
    Tendsto (fun x : ℝ ↦ (Real.sin x - (x - 1 / 6 * x ^ 3)) / x ^ 3) (𝓝 0) (𝓝 0) :=
  h.tendsto_div_nhds_zero
```
The tactic `cas` does not prove the little-o statement, so a proof takes the printed theorem as a
hypothesis.

## See also
Mathematica `Series`, SymPy `series`. The modes `limit` and `derive`.

## Possible issues
```lean
#cas [series x 0 3] (abs x)
```
```output
series: no Taylor expansion of |x| with rational coefficients at 0: its argument vanishes at 0
```
`abs` has no derivative at `0`; expand at a point where `e` is smooth.
```lean
#cas [series x 0 3] (log x)
```
```output
series: no Taylor expansion of log(x) with rational coefficients at 0: its argument must be 1 at 0,
and is 0
```
`log` is expanded at `1`: `#cas [series x 1 3] (log x)`.
```lean
#cas [series x 0 13] (sin x)
```
```output
series accepts orders up to 12
```
Ask for an order of at most 12.
-/
syntax (name := casSeriesCommand)
  "#cas" "[" &"series" ident casSeriesCentre num "]" term : command

/-- `#cas [limit x → a] e` computes the limit of `e` as `x` tends to the rational number `a` and
proves it.

## Theorem
When `e` is valid at `a`, the report proves `Tendsto (fun x ↦ e) (𝓝 a) (𝓝 L)`, where `L` is the
value at `a`. For a quotient `g / h` whose denominator vanishes at `a`, it proves
`Tendsto (fun x ↦ g / h) (𝓝[≠] a) (𝓝 L)` from the first terms of the Taylor expansions of `g` and
`h` at `a` (`CAS.Verified.Expr.tendsto_div_of_leading`). At a pole of even order it proves
`Tendsto (fun x ↦ g / h) (𝓝[≠] a) atTop` (or `atBot`), and at a pole of odd order the two
one-sided infinite limits. The forms `x → ∞`, `x → -∞`, `x → a from above` and
`x → a from below` prove the same with the filters `atTop`, `atBot`, `𝓝[>] a` and `𝓝[<] a`.

## Conditions and limits
`a` is a closed calculator expression with a rational value, built from integers, fractions and
decimals by `+`, `-`, `*`, `/` and powers with integer literal exponents, such as `1/10000`, `-1/2`
or `0.25`. A named definition or a function value such as `sqrt 4` is refused, even when its value
is rational. `e` uses the functions of `#cas [derive x]`. Where `e` has a value at `a`, the domain
checker certifies that it is defined there. For a quotient whose denominator vanishes at `a`, to
order at most 12, the numerator and the denominator need Taylor expansions at `a` with rational
coefficients, on the terms of `#cas [series x a n]`: `sin`, `cos`, `exp`, `atan` and `asin` at `0`,
`log` at `1`, square roots at squares of positive rationals.

## Options
None.

## Examples
```lean
#cas [limit x → 0] (sin x / x)
```
```output
Output (exact limit): 1
```
```lean
#cas [limit x → ∞] ((x^2 + 1) / (2*x^2 - 3))
```
```output
Output (exact limit from the terms of order 0): 1/2
```
```lean
#cas [limit x → 0 from above] (1 / x)
```
```output
Output (infinite limit at a pole of order 1): ∞
```
```lean
#cas [limit x → 1/10000] (sqrt x)
```
```output
Output (limit, the value at the point): 1/100
```

## In a proof
```lean
open Filter Topology in
theorem limit_sinc : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  cas
```

## See also
Mathematica `Limit`, SymPy `limit`. The modes `series`, `derive` and `sum k a ∞`, and the tactic
`cas`, which proves limits with the filters `𝓝 a`, `𝓝[≠] a`, `𝓝[>] a`, `𝓝[<] a`, `atTop` and
`atBot`.

## Possible issues
```lean
#cas [limit x → π] (sin x)
```
```output
limit: expected a rational number
```
The point must be a rational number or `∞`, `-∞`.
```lean
#cas [limit x → 0] (sin (1 / x))
```
```output
limit: the domain checker did not certify that the expression is defined at 0; for a quotient
whose denominator vanishes at 0, write it as a single quotient
```
Write a quotient as a single fraction `g / h`. Here `sin (1 / x)` has no limit at `0`.
-/
syntax (name := casLimitCommand) "#cas" "[" &"limit" ident " → " term "]" term : command

elab_rules : command
  | `(#cas [series $x:ident $a:casSeriesCentre $n:num] $expr:term) =>
      Series.logSeries expr x a n.getNat expr
  | `(#cas [limit $x:ident → $a:term] $expr:term) =>
      Series.logLimit expr x a expr

end CAS.Command
