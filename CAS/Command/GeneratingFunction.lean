/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteSum
public import CAS.Command.GeneratingFunctionDifferential
public import CAS.Command.Headline
public meta import CAS.Command.DefiniteSum
public meta import CAS.Command.GeneratingFunctionDifferential
public meta import CAS.Command.Headline

/-!
# Generating functions: `#cas [generatingFunction x n]`

`#cas [generatingFunction x n] a` gives the generating function `f(x) = ∑ a(n) x ^ n` of a sequence,
as Mathematica's `GeneratingFunction` does, and proves
`∀ x, conditions → HasSum (fun n ↦ a n * x ^ n) (f x)`. The input is one of these:

* a sum of products of polynomials, factorials, binomial coefficients and powers, with parameters
  (`solve`);
* a sum of terms `c * n ^ k * r ^ n * w (n * u + v)`, where `w` is `cos`, `sin`, `cosh`, `sinh`,
  `exp` or `fibonacci` (`solveRecurrent`);
* a linear recurrence `left = right` for a sequence, with first values among the assumptions. The
  coefficients are constant (`solveRecurrent`) or linear in the index (`solveDifferential`).
-/

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Tactic.Explanation

/-- The sequence of an input: a term in the index, or a recurrence `left = right` for the sequence
`name` with first values. -/
inductive Input where
  /-- A term. -/
  | term (a : TSyntax `term)
  /-- A recurrence. -/
  | recurrence (name : Name) (left right : TSyntax `term) (initial : Array (ℕ × TSyntax `term))

/-- The name of the sequence in a recurrence: a call `a k` whose argument contains the index. -/
private partial def sequenceName? (n : Name) (stx : Syntax) : Option Name :=
  match stx with
  | `($a:ident ($k)) =>
      if (k.raw.find? fun s ↦ s.isIdent && s.getId.eraseMacroScopes == n).isSome &&
          !([`factorial, `fibonacci, `cos, `sin, `exp, `cosh, `sinh].contains
            a.getId.eraseMacroScopes)
      then some a.getId.eraseMacroScopes else none
  | `($a:ident $k:ident) => if k.getId.eraseMacroScopes == n then some a.getId.eraseMacroScopes
      else none
  | _ => stx.getArgs.findSome? (sequenceName? n)

/-- Read an input and take the initial values out of the assumptions. -/
def readInput (mode : String) (n : Name) (assumptions : Array (TSyntax `term))
    (input : TSyntax `term) : CommandElabM (Input × Array (TSyntax `term)) := do
  let `($left = $right) := LinearAlgebra.unparen input | return (.term input, assumptions)
  let some name := sequenceName? n left <|> sequenceName? n right
    | throwErrorAt input "{mode}: a recurrence is an equation for a sequence, such as \
        a ({renderName n} + 1) = 2 * a {renderName n}"
  checkVariable input mode name
  let mut initial := #[]
  let mut others := #[]
  for assumption in assumptions do
    match LinearAlgebra.unparen assumption with
    | `($f:ident $k:num = $value) =>
        unless f.getId.eraseMacroScopes == name do
          throwErrorAt assumption "{mode}: {f} is not the sequence of the recurrence"
        if initial.any (·.1 = k.getNat) then
          throwErrorAt assumption "{mode}: two initial values with the index {k}"
        initial := initial.push (k.getNat, value)
    | _ => others := others.push assumption
  return (.recurrence name left right initial, others)

/-- Run `action` with the sequence `ℕ → ℝ` of an input, the solution for a point, the further local
variables and the hypotheses. -/
def Input.run {α : Type} [Inhabited α] (input : Input) (mode : String) (n : Name)
    (known : DefiniteSum.Locals)
    (action : (sequence : Lean.Expr) → (solve : Lean.Expr → MetaM Solution) →
      (locals hypotheses : Array Lean.Expr) → TermElabM α) : TermElabM α := do
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  match input with
  | .term a => do
      let sequence ← withLocalDeclD n nat fun i ↦ do
        mkLambdaFVars #[i] (← DefiniteSum.realTerm mode ((n, i) :: known) a)
      action sequence (solveTerm sequence) #[] #[]
  | .recurrence name left right initial => do
      withLocalDeclD name (← mkArrow nat real) fun a ↦ do
        let equation ← withLocalDeclD n nat fun i ↦ do
          let locals := (n, i) :: (name, a) :: known
          mkForallFVars #[i] (← mkEq (← DefiniteSum.realTerm mode locals left)
            (← DefiniteSum.realTerm mode locals right))
        let values ← initial.mapM fun (k, value) ↦ do
          return (k, ← DefiniteSum.realTerm mode known value)
        let equations ← values.mapM fun (k, value) ↦ mkEq (.app a (mkNatLit k)) value
        withLocalDeclsDND ((#[equation] ++ equations).map (`h, ·)) fun hypotheses ↦ do
          let given := (values.zip (hypotheses.extract 1)).map fun ((k, value), h) ↦ (k, value, h)
          let some h := hypotheses[0]? | throwError "internal error"
          let solve (x : Lean.Expr) : MetaM Solution := do
            if ← hasConstantCoefficients a h then
              solveRecurrent a x (some (a, recurrenceRule a h given))
            else solveDifferential a h x given
          action a solve #[a] hypotheses

/-- Refuse a difference of natural numbers in a sequence that is negative for some index, such as
`n - 1` in `2 ^ (n - 1)`. In Lean it is `0` there. -/
private def refuseTruncated (sequence : Lean.Expr) : MetaM Unit :=
  lambdaTelescope sequence fun _ body ↦ Meta.forEachExpr body fun e ↦ do
    let (``HSub.hSub, #[.const ``Nat [], _, _, _, a, b]) := e.getAppFnArgs | return
    if (← Stability.prove? (← mkAppM ``LE.le #[b, a]) (← `(tactic| omega))).isNone then
      throwError "the difference {← renderTerm e} may be negative, and Lean takes 0 for it then"

/-- Run a command for a sequence in `n` with the parameter assumptions `assumptions`, where `solve`
gives the solution at a point `x` from the sequence and its generating function. -/
def logTransform (mode output label : String) (ref : Syntax) (x n : Ident)
    (assumptions : Array (TSyntax `term)) (stx : TSyntax `term)
    (solve : (sequence : Lean.Expr) → (Lean.Expr → MetaM Solution) → Lean.Expr → MetaM Solution) :
    CommandElabM Unit := do
  let #[xName, nName] ← declareVariables mode #[x, n] | throwError "internal error: two names"
  let (input, assumptions) ← readInput mode nName assumptions stx
  let (inputs, sequences) := match input with
    | .term a => ([a], [])
    | .recurrence name left right initial => (left :: right :: initial.toList.map (·.2), [name])
  let declarations ← DefiniteSum.readDeclarations mode [nName] assumptions inputs sequences
  if declarations.names.contains xName then
    throwErrorAt stx "{mode}: the sequence contains {renderName xName}, the variable of the \
      {output}"
  let (statement, summary, details) ← liftTermElabM <|
    declarations.run mode fun known locals hypotheses ↦ do
      input.run mode nName known fun sequence generating locals' hypotheses' ↦ do
      withLocalDeclD xName (mkConst ``Real) fun x ↦ do
        let solution ← try refuseTruncated sequence; solve sequence generating x catch error =>
          throwErrorAt stx "{mode}: {error.toMessageData}"
        let given ← hypotheses.mapM fun h ↦ inferType h
        let conditions? ← DefiniteSum.conditionsText? mode given solution.conditions
        let all := locals ++ hypotheses ++ locals' ++ hypotheses' ++ #[x]
        let proof ← mkLambdaFVars all solution.proof
        let statement ← mkForallFVars all (← inferType solution.proof)
        let proof ← mkExpectedTypeHint proof statement
        let initial ← (hypotheses'.extract 1).toList.mapM fun h ↦ do renderProp (← inferType h)
        let summary : ReportSummary := {
          domain := s!"{renderName nName} ∈ ℕ, {renderName xName} ∈ ℝ"
          input := ", ".intercalate (surfaceText stx :: initial)
          inputType := if locals'.isEmpty then "sequence" else "recurrence"
          output := ← renderTerm solution.value
          outputType := output
          conditions? }
        -- The main theorem of the proof.
        let theoremName? := usedTheorem? solution.proof
          [``CAS.GeneratingFunction.hasSum_rational_of_mul,
            ``CAS.GeneratingFunction.Solves.hasSum, ``CAS.GeneratingFunction.hasSum_combination,
            ``CAS.GeneratingFunction.hasSum_getD]
        let report ← evidenceReportMessage #[{
          label, proposition := statement, proof, theoremName? }]
        return (statement, summary, #[report])
  logReport ref summary details
  offerExample (some statement)

/-- Run `#cas [generatingFunction x n, h, …] a`. -/
def logGeneratingFunction (ref : Syntax) (x n : Ident) (assumptions : Array (TSyntax `term))
    (stx : TSyntax `term) : CommandElabM Unit :=
  logTransform "generatingFunction" "generating function" "Sum of the power series" ref x n
    assumptions stx fun _ solve x ↦ solve x

end CAS.Command.GeneratingFunction

namespace CAS.Command

open Lean Elab Command

/-- `#cas [generatingFunction x n] a` gives the generating function `f(x) = ∑ a(n) x ^ n` of a
sequence and proves `HasSum (fun n ↦ a n * x ^ n) (f x)` for every real `x` that satisfies the
printed conditions. The sequence is a sum of products of polynomials, factorials, binomial
coefficients and powers in `n`, or of polynomials, powers `r ^ n` and one of `cos`, `sin`, `cosh`,
`sinh`, `exp` and `fibonacci` of a linear form in `n`. It may also be given by a linear recurrence
with coefficients that are constant or linear in `n`, and first values, as in
`#cas [generatingFunction x n, a 0 = 0, a 1 = 1] (a (n + 2) = a (n + 1) + a n)`. Assumptions on the
parameters follow the variables, as in `#cas [generatingFunction x n, r > 0] (r ^ n)`. -/
syntax (name := casGeneratingFunctionCommand)
  "#cas" "[" &"generatingFunction" ident ident ("," term)* "]" term : command

elab_rules : command
  | `(#cas [generatingFunction $x:ident $n:ident $[, $h:term]*] $a:term) =>
      GeneratingFunction.logGeneratingFunction a x n h a

end CAS.Command
