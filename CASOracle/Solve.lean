/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

import CAS
import CASOracle.Domain
import CASOracle.Integrate

/-!
# Exact solutions proposed by an oracle, checked by substitution

`#cas [solve x, y, oracle := o] (eq₁ ∧ eq₂ ∧ …)` asks the oracle for the real solutions of a
system of equations in the checked expression language. Each solution `(a, b, …)`, a tuple of
closed expressions (rationals, radicals, `π`, …), becomes one theorem: every equation holds at
the point, which lies in the domain of the equations: no denominator vanishes there, every `√` has
a nonnegative argument, every `log` a positive one, and so on (`CASOracle.domain`). Nothing says
that these are all the solutions, and an empty list proves nothing; an equation that holds
everywhere, for which an oracle may return an empty list, is reported as an identity.

The oracles with a `solve` task are `sympy`, `sage` and `giac`.

## Implementation notes

We substitute `x := a, y := b, …` at once into every original equation, and we add the conditions
of the domain because Lean's `x / 0 = 0` and `√x = 0` for `x < 0` could otherwise make a pole, or a
complex solution of the oracle, a real solution. Each conjunct is proved by the first of
`norm_num`, `cas`, `ring_nf; norm_num` and `field_simp; ring_nf` that closes it (`proveConjunct`).
A solution whose substitution or conditions cannot be proved is refused and listed with the hints,
with the first part that failed.
-/

namespace CASOracle.Solve

open Lean Elab Command Meta Term
open CAS CAS.Command CAS.Command.InfoView
open CASOracle.Accept CASOracle.Wire CASOracle.Integrate

/-- The equations of a conjunction `e₁ ∧ e₂ ∧ …`, each `lhs = rhs`. -/
partial def equations (stx : Syntax) : CommandElabM (Array (Term × Term)) := do
  let stx := SpecialFunctions.unparen stx
  match stx with
  | `($a ∧ $b) => return (← equations a) ++ (← equations b)
  | `($l = $r) => return #[(l, r)]
  | _ => throwErrorAt stx "solve: write the system as `lhs = rhs ∧ …`"

/-- The most solutions that an oracle's answer may hold. -/
def maxPoints : Nat := 50

/-- The points that `oracle` proposes as the real solutions of the system `equations = 0` in the
`n` unknowns `v0`, `v1`, …, each `equations` entry being the oracle's text of an expression that
vanishes: at most `maxPoints` points, each the texts of its values (nothing is checked here).
The Python backends print one record `solution a ; b ; …` per point. Giac prints the value of
its `solve`, a list of points that are lists of values, which is split here; a text that is not
such a list, or is longer than `Translate.listLimit`, is refused. -/
def proposePoints (oracle : Oracle) (n : Nat) (equations : List String) :
    CoreM (Array (List String)) := do
  let names := wireNames n
  match oracle with
  | .giac =>
      let system := ",".intercalate (equations.map (s!"({·})=0"))
      let found ← askProgram oracle "solve" ["solutions"]
        (Script.giac "solutions" s!"solve([{system}],[{",".intercalate names}])")
      let answer ← payload oracle found "solutions"
      if answer.length > Translate.listLimit then
        fail oracle (.failed s!"the answer has over {Translate.listLimit} characters")
      let some points := Translate.listItems? answer
        | fail oracle (.failed s!"the answer is not a list of solutions: \
            {Translate.excerpt answer}")
      if points.length > maxPoints then
        fail oracle (.failed s!"the answer has {points.length} solutions, over {maxPoints}")
      points.toArray.mapM fun point ↦ do
        let some values := Translate.listItems? point
          | fail oracle (.failed s!"the solution {Translate.excerpt point} is not a list of \
              values")
        return values
  | .sympy | .sage | .pari | .flint | .maxima | .singular | .gappa =>
      let found ← askPython oracle "solve" ["solution"]
        s!"[{", ".intercalate (equations.map (pyRead · names))}], {pyVariables names}"
        (allowEmpty := true)
      return (← payloads oracle found "solution" maxPoints).map Translate.row

/-- `#cas [solve x, y, oracle := o] (system)`. -/
syntax (name := casSolveOracleCommand)
  "#cas" "[" &"solve" (atomic(ident ", "))+ &"oracle" " := " ident "]" term : command

/-- Prove `statement` with the first closer that works. -/
def proveConjunct (statement : Term) : TermElabM (Option (Lean.Expr × Lean.Expr)) := do
  for closer in [← `(tactic| norm_num), ← `(tactic| cas), ← `(tactic| (ring_nf; norm_num)),
      ← `(tactic| (field_simp; ring_nf))] do
    if let some result ← tryProve "solve" statement (← `(by $closer:tactic)) then
      return some result
  return none

/-- Whether every equation of `system` is proved for all real values of the unknowns `xs`. -/
def isIdentity {n : Nat} (xs : Array Ident)
    (system : Array (Verified.Expr (Fin n) × Verified.Expr (Fin n))) : TermElabM Bool :=
  system.allM fun (l, r) ↦ do
    let var (i : Fin n) : Term := xs[i.val]!
    let statement ← `(∀ $xs* : ℝ, $(← liftMacroM <| toTerm var l) = $(← liftMacroM <| toTerm var r))
    return (← tryProve "solve" statement (← `(by intro $xs*; first | rfl | cas))).isSome

/-- Elaborates `#cas [solve x, y, oracle := o] (system)`: the oracle's solutions, checked in Lean
before they are reported. -/
@[command_elab casSolveOracleCommand]
def elabSolve : CommandElab := fun stx ↦ do
  let `(#cas [solve $[$xs:ident, ]* oracle := $o:ident] $input:term) := stx
    | throwUnsupportedSyntax
  let oracle ← liftCoreM (oracleOf o)
  let names := xs.toList.map (·.getId)
  let n := names.length
  let parseSide (side : Term) : CommandElabM (Verified.Expr (Fin n)) := do
    let reified ← parseExact side names
    if h : reified.names.length = n then return h ▸ reified.expr
    throwErrorAt side "solve: unexpected variables"
  let system ← (← equations input).mapM fun (l, r) ↦ do return (← parseSide l, ← parseSide r)
  if system.size > 20 then throwErrorAt input "solve: at most 20 equations"
  let solutions ← liftTermElabM do
    let equations ← system.mapM fun (l, r) ↦
      Translate.request oracle "solve" wireName (Verified.Expr.sub l r)
    -- One closed expression per variable at each point.
    (← proposePoints oracle n equations.toList).mapM fun values ↦ do
      unless values.length = n do
        throwError "the oracle's solution {Translate.excerpt (" ; ".intercalate values)} does \
          not have {n} values"
      values.toArray.mapM (Translate.readAnswer oracle (fun i : Fin 0 ↦ i.elim0))
  if solutions.isEmpty then
    if ← liftTermElabM (isIdentity xs system) then
      throwErrorAt input "solve: the equations hold for all real values of \
        {", ".intercalate (names.map toString)}, so there is no list of solutions"
    throwErrorAt input "solve: {oracle.name} reports no real solution (which proves nothing)"
  let conditions := domain (system.flatMap fun (l, r) ↦ #[l, r])
  withAuditedEvidence "solve" do
    let mut steps := #[]
    let mut shown := #[]
    let mut refused := #[]
    for point in solutions do
      let pointTerms ← point.mapM fun v ↦ liftMacroM <| toTerm Fin.elim0 v
      let var (i : Fin n) : Term := pointTerms[i.val]!
      let rendered := ", ".intercalate <| (List.finRange n).map fun i ↦
        s!"{names.getD i.val `x} = {(FullSimplify.Form.ofExpr [] point[i.val]!).tidy.render}"
      -- Each part of the theorem at this point, with what is reported when it has no proof.
      let equations ← system.mapM fun (l, r) ↦ do
        return (← `($(← liftMacroM <| toTerm var l) = $(← liftMacroM <| toTerm var r)),
          "the substitution could not be proved")
      let conditions ← conditions.mapM fun c ↦ do
        let shown := (FullSimplify.Form.ofExpr names c.expr).tidy.render
        return (← liftMacroM do c.statement (← toTerm var c.expr),
          s!"outside the domain of the equations, or not proved to lie in it: {c.text shown}")
      let mut conjuncts : Array (Lean.Expr × Lean.Expr) := #[]
      let mut failure? : Option String := none
      for (statement, reason) in equations ++ conditions do
        match ← liftTermElabM (proveConjunct statement) with
        | some conjunct => conjuncts := conjuncts.push conjunct
        | none => failure? := some reason; break
      if let some reason := failure? then
        refused := refused.push (rendered, reason)
        continue
      let some (lastP, lastQ) := conjuncts.back? | continue
      let (proposition, proof) ← liftTermElabM <| conjuncts.pop.foldrM (init := (lastP, lastQ))
        fun (p, q) (accP, accQ) ↦ do
          return (mkAnd p accP, ← mkAppM ``And.intro #[q, accQ])
      steps := steps.push (s!"The equations hold at {rendered}", proposition, proof)
      shown := shown.push s!"({rendered})"
    if steps.isEmpty then
      throwErrorAt input "solve: no solution proposed by {oracle.name} could be checked \
        (refused: {(refused.map (·.1)).toList})\
        {"".intercalate (refused.toList.map fun (point, reason) ↦ s!"\n{point}: {reason}")}"
    let report ← liftTermElabM <| evidence steps
    logReport input {
      domain := s!"{", ".intercalate (names.map toString)} ∈ ℝ"
      input := surfaceText input.raw
      inputType := if system.size = 1 then "equation" else s!"{system.size} equations"
      output := " ∨ ".intercalate shown.toList
      outputType := "solutions checked by substitution; completeness not checked"
    } #[hintsNode oracle (#[m!"the solutions that {oracle.name} returned; there may be others"] ++
        refused.map fun (point, reason) ↦ m!"{point}: refused, {reason}"), report]

end CASOracle.Solve
