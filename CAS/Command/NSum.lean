/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteSum
public import CAS.Command.Digits
public import CAS.Command.Headline
public import CAS.Command.SeriesReader
public meta import CAS.Command.DefiniteSum
public meta import CAS.Command.Digits
public meta import CAS.Command.Headline
public meta import CAS.Command.SeriesReader

/-!
# Digits of series: `#cas [nsum k a ∞]`

`#cas [nsum k a ∞] f` gives decimal digits of `∑ f(k)` over `k ≥ a` for summands that are built
from rational numbers, `k`, factorials, binomial coefficients and powers `b ^ k`, as Mathematica's
`NSum` does. The theorem states the convergence of the series and that every printed digit is
right. The tail of the series is enclosed by the certificate of `CAS.ClosedForm.SeriesCertificate`.
-/

public meta section

namespace CAS.Command.NSum

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Tactic.Explanation CAS.Continuum
open CAS.Elaboration

/-- The value of a series. -/
inductive Value where
  /-- The exact value. -/
  | exact (value : ℚ)
  /-- The digits, or an enclosure by decimals. -/
  | digits (outcome : Digits.Outcome)

/-- The largest number of digits for which the search is started. -/
def maxDigits : ℕ := 500

/-- Find the first `digits` digits of a series. -/
def findDigits (series : Series) (digits : ℕ) :
    MetaM (ClosedForm.SeriesCertificate × Value) := do
  let needed := digits * 10 / 3 + 10
  let mut bits := needed
  for round in [0:6] do
    checkSystem "nsum"
    let C ← series.certificate bits
    let (center, radius) := C.enclosure
    if radius = 0 then return (C, .exact center)
    let I : RationalInterval := if h : center - radius ≤ center + radius then ⟨⟨_, _⟩, h⟩
      else .const center
    if let some outcome := Digits.resolve? digits I then return (C, .digits outcome)
    -- The digits of a small value start late.
    let size := if I.lo ≤ 0 && 0 ≤ I.hi then 2 * bits else
      needed + (max 0 (-(log2 center))).toUInt64.toNat
    if round = 5 then
      return (C, .digits (Digits.enclosureOutcome digits I))
    bits := max size (bits + 20 * (round + 1))
  throwError "internal error"

/-- Elaborate a proof that contains powers with large exponents. -/
private def elaborate (proof : TSyntax `term) : TermElabM Lean.Expr :=
  withOptions (Lean.exponentiation.threshold.set · 10000) do
    let result ← Term.withoutErrToSorry <| Term.elabTerm proof none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars result

/-- Rewrite the rational bounds in a proof of `Summable f ∧ lo < S ∧ S < hi` as those of an outcome,
with powers of ten or, for `literal`, with numerals as denominators. -/
def decimalBounds (proof : Lean.Expr) (outcome : Digits.Outcome) (literal := false) :
    MetaM Lean.Expr := do
  let bounds ← mkAppM ``And.right #[proof]
  mkAppM ``And.intro #[← mkAppM ``And.left #[proof], ← outcome.bounds.prove
    (← mkAppM ``And.left #[bounds]) (← mkAppM ``And.right #[bounds]) literal]

/-- Write `v` in a proof of `HasSum f v`, a term with the value `value`, as a fraction of
integers. -/
def fractionValue (proof : Lean.Expr) (value : ℚ) : TermElabM Lean.Expr := do
  let type ← instantiateMVars (← inferType proof)
  let (``HasSum, arguments) := type.getAppFnArgs | throwError "internal error"
  let old := arguments[5]!
  let numerator ← `($(quote value.num.natAbs))
  let numerator ← if value.num < 0 then `(-$numerator) else pure numerator
  let new ← if value.den = 1 then pure numerator else `($numerator / $(quote value.den))
  let same ← elaborate (← `((by norm_num : $(← Term.exprToSyntax old) = ($new : ℝ))))
  let motive ← withLocalDeclD `v (← inferType old) fun v ↦
    mkLambdaFVars #[v] (mkAppN type.getAppFn (arguments.set! 5 v))
  let some (_, _, new) := (← instantiateMVars (← inferType same)).eq? | throwError "internal error"
  mkExpectedTypeHint (← mkEqNDRec motive proof same) (motive.beta #[new])

/-- Run `#cas [nsum k a ∞] f`, or `#cas [sum k a ∞] f` when `digits?` is absent: then the sum has
to be a rational number that is found exactly. -/
def logSeries (ref : Syntax) (digits? : Option ℕ) (k : TSyntax `ident) (aStx : Syntax)
    (input : TSyntax `term) : CommandElabM Unit := do
  let mode := if digits?.isSome then "nsum" else "sum"
  let digits := digits?.getD 10
  if maxDigits < digits then
    throwErrorAt input "nsum: at most {maxDigits} digits"
  let some first := (LinearAlgebra.unparen aStx).isNatLit?
    | throwErrorAt aStx "{mode}: the lower bound is a numeral"
  let name := k.getId.eraseMacroScopes
  checkVariable k mode name
  for x in ← DefiniteSum.variableNames input do
    unless x = name do
      throwErrorAt input "{mode}: the summand contains the variable {renderName x}, and only \
        {renderName name} is allowed"
  let (statement, summary, details) ← liftTermElabM do
    let summand ← withLocalDeclD name (mkConst ``Nat) fun x ↦ do
      mkLambdaFVars #[x] (← DefiniteSum.realTerm mode [(name, x)] input)
    let located {α : Type} (action : MetaM α) : MetaM α :=
      try action catch error => throwErrorAt input "{mode}: {error.toMessageData}"
    let series ← located (readSeries first summand)
    let (C, value) ← located (findDigits series digits)
    if let (none, .digits _) := (digits?, value) then
      throwErrorAt input "sum: the search finds no rational number for the sum; \
        `#cas [nsum {renderName name} {first} ∞]` gives its digits"
    let (absolute, proof) ← located <| match value with
      | .exact _ => series.exactValue C
      | .digits outcome =>
          let B := outcome.bounds
          series.bounds C (B.value B.lo) (B.value B.hi)
    let proof ← match value with
      | .exact value => fractionValue proof value
      | .digits outcome => decimalBounds proof outcome
    let statement ← instantiateMVars (← inferType proof)
    let output := match value with
      | .exact value => toString value
      | .digits outcome => Digits.renderOutcome outcome
    let outputType := match value with
      | .exact _ => if digits?.isSome then "exact sum of the series" else "sum of the series"
      | .digits (.enclosure ..) => "certified decimal enclosure"
      | .digits _ => s!"first {digits} significant digits, truncated"
    let label := if absolute then "Sum of the absolutely convergent series"
      else "Limit of the partial sums of the series"
    let report ← evidenceReportMessage #[{
      label, proposition := statement, proof
      theoremName? := some ``CAS.ClosedForm.SeriesCertificate.exists_hasSum }]
    let summary : ReportSummary := {
      domain := s!"{renderName name} ∈ ℕ, {renderName name} ≥ {first}"
      input := surfaceText input, inputType := "summand", output, outputType }
    let terms := C.cut - first
    return (statement, summary, #[
      computationNode "Certified summation" #[
        m!"First terms, added exactly: {terms}",
        m!"Terms of the expansion of the tail: \
          {", ".intercalate (C.groups.map fun G ↦ toString G.tail.coeffs.length)}"],
      report])
  logReport ref summary details
  offerExample (some statement)

end CAS.Command.NSum

namespace CAS.Command

open Lean Elab Command

/-- `#cas [nsum k a ∞] f` gives the first 10 digits of the series `∑ f(k)` over the natural numbers
`k ≥ a`, and `#cas (digits := d) [nsum k a ∞] f` the first `d` digits, for `d ≤ 500`. The summand is
built from rational numbers, `k`, factorials, binomial coefficients and powers `b ^ k` by sums,
products and quotients by polynomials and by such products. The theorem states that the series
converges absolutely, and bounds of its sum `∑' k, f (k + a)` that prove every digit. For a series
that converges only in its order, such as `∑ (-1) ^ k / k`, it states the same for the limit of the
partial sums, `∑'[SummationFilter.conditional ℕ] k, f (k + a)`. A sum that is found exactly is given
as a rational number, with `HasSum`. The tactic `cas` proves these statements. -/
syntax (name := casNSumCommand)
  "#cas" optConfig "[" &"nsum" ident term:max "∞" "]" term : command

elab_rules : command
  | `(#cas $cfg:optConfig [nsum $k:ident $a:term ∞] $f:term) => do
      NSum.logSeries f (some (← parseDigitsOption "nsum" cfg 10)) k a f

end CAS.Command
