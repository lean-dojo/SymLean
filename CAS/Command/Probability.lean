/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Expectation
public import CAS.Command.ProbabilityDigits
public meta import CAS.Command.Expectation
public meta import CAS.Command.ProbabilityDigits

/-!
# Probabilities of events

`#cas [probability X ~ Normal 0 1] |X| ≥ 2` gives the probability of an event of a random variable
with a known law, exactly and with certified digits.

## Main definitions

* `elabEvent`: the event as a predicate on the values of the law.
* `answer`: the probability with its statements.
* `Question.log`: a command about one random variable.
* `logProbability`: the command.
-/

public meta section

namespace CAS.Command.Probability

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Command.Expectation

/-! ## The input -/

/-- The comparisons of an event, as they are written. -/
inductive EventSyntax where
  /-- A comparison `a ∼ b`. -/
  | relation (name : Name) (a b : TSyntax `term)
  /-- `p ∧ q` or `p ∨ q`. -/
  | connective (name : Name) (p q : EventSyntax)
  /-- `¬ p`. -/
  | not (p : EventSyntax)
  deriving Inhabited

/-- Read an event, or another condition that is built from comparisons. The message for other input
is `message`. -/
partial def readEventSyntax {m : Type → Type} [Monad m] [MonadError m] (message : MessageData)
    (stx : TSyntax `term) : m EventSyntax := do
  let read := readEventSyntax message
  match stx with
  | `(($inner:term)) => read inner
  | `($a ∧ $b) => return .connective ``And (← read a) (← read b)
  | `($a ∨ $b) => return .connective ``Or (← read a) (← read b)
  | `(¬ $a) => return .not (← read a)
  | `($a < $b) => return .relation ``LT.lt a b
  | `($a > $b) => return .relation ``GT.gt a b
  | `($a ≤ $b) => return .relation ``LE.le a b
  | `($a ≥ $b) => return .relation ``GE.ge a b
  | `($a = $b) => return .relation ``Eq a b
  | `($a ≠ $b) => return .relation ``Ne a b
  | _ => throwErrorAt stx message

/-- The sides of the comparisons, without absolute values around them. -/
partial def EventSyntax.sides : EventSyntax → Array (TSyntax `term)
  | .relation _ a b => #[a, b].map inside
  | .connective _ p q => p.sides ++ q.sides
  | .not p => p.sides
where
  /-- The term in an absolute value. -/
  inside (a : TSyntax `term) : TSyntax `term :=
    match a with
    | `(|$inner|) => inner
    | _ => a

/-- Elaborate an event, with the sides of the comparisons by `side`. -/
partial def EventSyntax.elaborate (side : TSyntax `term → TermElabM Lean.Expr) :
    EventSyntax → TermElabM Lean.Expr
  | .relation name a b => do mkAppM name #[← elabSide a, ← elabSide b]
  | .connective name p q => do mkAppM name #[← p.elaborate side, ← q.elaborate side]
  | .not p => do return mkNot (← p.elaborate side)
where
  /-- A side, or its absolute value. -/
  elabSide (a : TSyntax `term) : TermElabM Lean.Expr :=
    match a with
    | `(|$inner|) => do mkAppM ``abs #[← side inner]
    | _ => side a

/-- Whether a natural number may be subtracted or an absolute value is taken, so that the event is
about integers. -/
private def needsIntegers (event : TSyntax `term) : Bool :=
  (event.raw.find? fun stx ↦ match stx with
    | `($_ - $_) | `(-$_) | `(|$_|) => true
    | _ => false).isSome

/-- An event as a predicate on the values of the law. The variables of `values` are the parameters,
and `random` is the name of the random variable. -/
def elabEvent (space : Space) (parameters : Parameters) (random : Name) (event : EventSyntax)
    (integers : Bool) : TermElabM Lean.Expr :=
  withLocalDeclD random space.type fun x ↦ do
    let side : TSyntax `term → TermElabM Lean.Expr := match space with
      | .real => realTermOver parameters
      | .integer => typedTerm (some (mkConst ``Int))
      | .natural => typedTerm (some (mkConst (if integers then ``Int else ``Nat)))
    mkLambdaFVars #[x] (← event.elaborate side)

/-! ## The answer -/

/-- A law on `ℕ` or `ℤ` for its image on the real numbers. -/
def ownLaw (law : Lean.Expr) : Lean.Expr :=
  match law.getAppFnArgs with
  | (``MeasureTheory.Measure.map, #[_, _, _, _, _, base]) => base
  | _ => law

/-- The longest rational number that is printed without its digits. -/
def maxFraction : ℕ := 24

/-- The answer of a command about a law. -/
structure Answer where
  /-- The value, when it has a closed form. -/
  value? : Option Lean.Expr
  /-- The digits, for a value without parameters. -/
  digits? : Option String
  /-- The statements: the label, the proposition, the proof and the theorem behind it. -/
  statements : Array (String × Lean.Expr × Lean.Expr × Name)
  deriving Inhabited

/-- Digits of a value with the statements that prove them. -/
abbrev DigitsAnswer := String × Array (String × Lean.Expr × Lean.Expr × Name)

/-- The digits of the left side of `equation`, whose right side is `value`. The result is `none`
when no digits are found or proved. -/
def certifiedDigits? (value : Lean.Expr) (digits : ℕ) (equation : Lean.Expr) (theoremName : Name) :
    MetaM (Option DigitsAnswer) := optionalDigits do
  let some enclosed ← Enclosed.read? value | return none
  let some (bits, outcome) ← findDigits enclosed digits | return none
  let (proposition, proof) ← proveDigits enclosed bits outcome equation
  return some (Digits.renderOutcome outcome,
    #[("Certified digits", proposition, proof, theoremName)])

/-- Add the digits, if there are any, to an exact answer. -/
def Answer.withDigits (exact : Answer) (found? : Option DigitsAnswer) : Answer :=
  match found? with
  | some (text, further) => { exact with
      digits? := some text, statements := exact.statements ++ further }
  | none => exact

/-- The probability of an event under a law, for the law and for a random variable. -/
def answer (unmet : Unmet) (law event : Lean.Expr) (random : Name) (digits : ℕ) :
    MetaM Answer := do
  let result ← probability unmet law event
  let forms ← result.forms unmet
  unless (← unmet.get).isEmpty do throwError "conditions are missing"
  let (value, same) := forms.closed
  let equationFor (result : Result) : MetaM (Lean.Expr × Lean.Expr) := do
    let proposition ← mkEq result.left value
    return (proposition, ← mkExpectedTypeHint (← mkEqTrans result.proof same) proposition)
  let (first, firstProof) ← equationFor result
  let mut statements := #[("Probability", first, firstProof, result.theoremName)]
  let (second, secondProof) ← withRandoms #[random] #[law] fun binders source ↦ do
    let .independent measure randoms _ _ proofs := source | throwError "internal error"
    let (proposition, proof) ← equationFor (← result.comp randoms[0]! measure proofs[0]!)
    return (← mkForallFVars binders proposition, ← mkLambdaFVars binders proof)
  statements := statements.push
    ("Probability for a random variable with this law", second, secondProof, result.theoremName)
  -- The digits.
  let rational := (← rational? value).isSome
  if rational && (← renderTerm value).length ≤ maxFraction then
    return { value? := some value, digits? := none, statements }
  let isSpecial := (value.find? fun e ↦
    e.isConstOf ``CAS.erf || specialFunctions.any e.isConstOf).isSome
  let (term, equal) := if isSpecial then forms.special else forms.closed
  let theoremName := if isSpecial then ``CAS.Probability.TailFunction.bounds_of_isWithin
    else ``CAS.Continuum.DigitsEval.eval_sound
  let exact : Answer := { value? := some value, digits? := none, statements }
  exact.withDigits <$> certifiedDigits? term digits (← mkEqTrans result.proof equal) theoremName

/-- A command about one random variable: how the input is read and answered. -/
structure Question where
  /-- The name of the mode. -/
  command : String
  /-- An example of the input. -/
  sample : String
  /-- The terms of the input that may contain parameters. -/
  sides : Array (TSyntax `term)
  /-- What a parameter that occurs only in the input is, from what the values of the law are. -/
  kind : ArgumentKind → ArgumentKind
  /-- Elaborate the input over the parameters, with the name of the random variable. -/
  elaborate : Space → Parameters → Name → TermElabM Lean.Expr
  /-- Answer the question about the law and the elaborated input. -/
  answer : Unmet → (law input : Lean.Expr) → (random : Name) → MetaM Answer

/-- Run a command about one random variable. -/
def Question.log (question : Question) (ref : Syntax)
    (declarations : Array Expectation.Declaration) (assumptions : Array (TSyntax `term))
    (input : TSyntax `term) : CommandElabM Unit := do
  let command := question.command
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "{command}: {message}"
  let #[declaration] := declarations
    | fail ref m!"the input is about one random variable, given with its law, as in \
        #cas [{command} X ~ Normal 0 1] {question.sample}"
  let #[random] ← declaredNames command declarations
    | fail ref m!"the input is about one random variable"
  let mut parameters ← lawParameters command #[random] declarations
  let kind : ArgumentKind ← match declaration.law with
    | .named form _ => pure form.values
    | .term law => liftTermElabM do
        let (_, values) ← elabLaw command #[] declaration
        try match ← spaceOf (ownLaw values[0]!) with
          | .real => pure .real
          | .natural => pure .natural
          | .integer => pure .integer
        catch error => throwErrorAt law "{command}: {error.toMessageData}"
  let space : Space := match kind with
    | .natural => .natural
    | .integer => .integer
    | _ => .real
  let conditions := (← assumptions.mapM (readAssumption command)).flatten
  for side in question.sides do
    for name in ← namesOf side do
      unless name == random || parameters.any (·.1 == name) do
        parameters := parameters.push (name, question.kind kind)
  for side in conditions.flatMap fun (_, a, b) ↦ #[a, b] do
    for name in ← namesOf side do
      if name == random then
        fail side m!"an assumption is about the parameters, not about {renderName name}"
      unless parameters.any (·.1 == name) do parameters := parameters.push (name, .real)
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let locals := parameters.map fun (name, kind) ↦
      (name, fun _ ↦ (pure kind.type : TermElabM Lean.Expr))
    withLocalDeclsD locals fun parameterVariables ↦ do
      let given ← conditions.mapM fun (relation, a, b) ↦ do
        return (`h, ← mkAppM relation #[← realTermOver parameters a, ← realTermOver parameters b])
      let elaborated ← try question.elaborate space parameters random
        catch error => throwErrorAt input "{command}: {error.toMessageData}"
      let readings ← declarations.mapM (elabLaw command parameters)
      withLocalDeclsDND given fun facts ↦ do
        let action (unmet : Unmet) : MetaM Answer := do
          let laws ← lawsOf unmet declarations readings
          question.answer unmet (ownLaw laws[0]!) elaborated random
        let finish (conditions : Array Lean.Expr) (answer : Answer) :
            MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
          let binders := parameterVariables ++ facts ++ conditions
          let steps : Array UncheckedExplanationStep ← answer.statements.mapM
            fun (label, proposition, proof, theoremName) ↦ do
              let proposition ← mkForallFVars binders proposition
              return { label, proposition, theoremName? := some theoremName
                       proof := ← mkExpectedTypeHint (← mkLambdaFVars binders proof) proposition }
          let report ← withLargeNumerals (evidenceReportMessage steps)
          let conditions ← (facts ++ conditions).mapM fun h ↦ do renderProp (← inferType h)
          let summary : ReportSummary := {
            domain := domainText parameters
            input := surfaceText (LinearAlgebra.unparen input)
            inputType := ", ".intercalate (declarationTexts declarations).toList
            output := ← match answer.value? with
              | some value => renderTerm value
              | none => pure (answer.digits?.getD "")
            outputType := command
            furtherResults := if answer.value?.isNone then #[]
              else (answer.digits?.map ("Digits", ·)).toArray
            conditions? := if conditions.isEmpty then none
              else some (", ".intercalate conditions.toList) }
          let statement ← mkForallFVars binders answer.statements[0]!.2.1
          return (statement, summary, #[report])
        try withConditions action finish
        catch error => throwErrorAt input "{command}: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

/-- Run `#cas [probability X ~ law] event`. -/
def logProbability (ref : Syntax) (digits : ℕ) (declarations : Array Expectation.Declaration)
    (assumptions : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  if maxDigits < digits then throwErrorAt ref "probability: at most {maxDigits} digits"
  let event ← readEventSyntax m!"probability: an event is built from comparisons, such as X ≥ 2 \
    or |X - 1| < 3, with ∧, ∨ and ¬" input
  let question : Question := {
    command := "probability", sample := "X > 1", sides := event.sides, kind := id
    elaborate := fun space parameters random ↦
      elabEvent space parameters random event (needsIntegers input)
    answer := fun unmet law event random ↦ answer unmet law event random digits }
  question.log ref declarations assumptions input

end CAS.Command.Probability

namespace CAS.Command

open Lean Elab Command

/-- `#cas [probability X ~ law] event` gives the probability of an event of a random variable `X`
with the given law, exactly and, without parameters, with certified digits. The event is built from
comparisons such as `X ≥ 2` and `|X - m| < 3` with `∧`, `∨` and `¬`. Assumptions on the parameters,
such as `t ≥ 0`, are further parts, as in `#cas [probability X ~ Exponential r, t ≥ 0] X > t`.

## Laws
Those of `#cas [expectation X ~ law] f`: `Normal m v` with the variance `v`, `Exponential r` and
`Gamma a r` with the rate `r`, `ChiSquared k`, `Beta a b`, `Uniform a b`, `Pareto b r`, `Poisson r`,
`Binomial n p`, `Bernoulli p`, `Geometric p`, `DiscreteUniform a b`, and a term of the type
`Measure ℝ`, `Measure ℕ` or `Measure ℤ`. A theorem `CAS.Probability.HasTail μ x b c`, for
`P(X < x) = b` and `P(X ≥ x) = c`, or `CAS.Probability.HasMass μ {x} v` with the attribute
`cas_law` adds a law, without any code.

## Theorem
The report proves `μ.real {x | p x} = A` for the measure `μ` of Mathlib, the same for every random
variable with this law, `HasLaw X μ P → P.real {ω | p (X ω)} = A`, and bounds `lo ≤ A` and `A < hi`
for the printed digits. The event is written as a union of intervals, and the probabilities of the
intervals come from the tails of the law.

## Conditions and limits
A comparison is linear in the variable, or it compares a square, an exponential or an absolute value
of a linear form with a constant. The coefficients may depend on the parameters. The order of the
ends of the intervals must be known, and an order that does not follow from the assumptions is
printed under `Conditions`, with the conditions under which the law is defined. For laws on `ℕ` and
`ℤ` the parameters of the event are integers, and squares and exponentials are not read.

The value is written with `erf` for the normal law, with `exp` for `Gamma` with a small integer `a`
and for `Poisson` with small numbers, and as a rational number for `Beta` and `Binomial` with small
integers. Otherwise it has the regularized incomplete gamma functions `igamma` and `igammac` or the
incomplete beta function `betainc` of `FloatLib.Numerics`. The digits are left out for large
parameters: over 2000 for `igamma` and `igammac`, and for `betainc` over 10000 when they are
integers and over 1000 otherwise.

## Options
`(digits := d)` gives `d` significant digits, 10 by default and at most 100.

## Examples
```lean
#cas [probability X ~ Normal 0 1] |X| ≥ 1.96
```
```output
Output (probability): 1 - erf(49*sqrt(2)/50)
Digits: 0.04999579029
```
```lean
#cas [probability X ~ Exponential r, t ≥ 0] X > t
```
```output
Output (probability): exp(-(r*t))
Conditions: 0 ≤ t, 0 < r
```
```lean
#cas [probability N ~ Binomial 100 (1/2)] N ≥ 60
```
```output
Output (probability): betainc(60, 41, 1/2)
Digits: 0.02844396682
```

## In a proof
```lean
open MeasureTheory ProbabilityTheory in
theorem probability_rare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 4) P) : P.real {ω | |X ω - 1| ≥ 10} < 1 / 10 ^ 6 := by
  cas
```
`cas` proves equations and inequalities that contain probabilities `μ.real s`, for a law or for a
random variable with a hypothesis `HasLaw X μ P`, and values `cdf μ x` of the distribution function.

## See also
Mathematica `Probability`, `CDF` and `SurvivalFunction`, SymPy `P`. The mode `quantile` for the
inverse question, and `expectation` for moments.

## Possible issues
```lean
#cas [probability X ~ Normal 0 1] sin X > 0
```
```output
is not linear in the variable, and besides only squares, exponentials and absolute values are read
```
```lean
#cas [probability X ~ Pareto 0 1] X > 3
```
```output
probability: the formula needs 0 < 0, which is false here
```
The law is not defined for the parameter `0`.
-/
syntax (name := casProbabilityCommand)
  "#cas" optConfig "[" &"probability" casRandomPart,+ "]" term : command

elab_rules : command
  | `(#cas $cfg:optConfig [probability $parts,*] $input:term) => do
      let (declarations, assumptions) ← readParts "probability" parts.getElems
      Probability.logProbability (← getRef) (← parseDigitsOption "probability" cfg 10)
        declarations assumptions input

end CAS.Command
