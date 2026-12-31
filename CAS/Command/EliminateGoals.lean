/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Eliminate
public import CAS.Tactic.Syntax
public meta import CAS.Command.Eliminate
public meta import CAS.Tactic.RouteRegistry

/-!
# Elimination in a proof

Bare `cas` proves the theorems of `#cas [eliminate t]`:

* `∀ P : MvPolynomial (Fin m) ℚ, (∀ t … : ℝ, conditions → aeval ![f, g, …] P = 0) ↔ P ∈ I` for
  rational functions `f`, `g`, … and `I = Ideal.span S`, or `P = 0` in place of `P ∈ I`;
* an equation `a = b` between real numbers, or a conjunction of equations, that follows from
  equations between rational functions with further variables.

The route `route` is registered under `eliminate`.

## Implementation notes

The equations and the conditions `a ≠ b` come from the context. A variable of the equations that the
target does not mention is eliminated. The conditions that a division needs are closed by
`assumption` or `positivity`, and the target follows from the relations between the other variables
by `linarith` or `grind`. When `S` or the conditions differ from those of the command, `cas` proves
that the ideals are equal, and that the conditions imply each other.
-/

public meta section

namespace CAS.Command.EliminateGoals

open Lean Elab Tactic Meta
open CAS.Command.Eliminate CAS.Command.IdealCertificate

/-- The functions of `∀ t … : ℝ, conditions → aeval ![f, g, …] P = 0`. -/
structure Relations where
  /-- The parameters. -/
  parameters : Array Expr
  /-- The two sides of the conditions `a ≠ b`. -/
  conditions : Array (Expr × Expr)
  /-- The functions. -/
  functions : Array Expr
  /-- The polynomial `P`. -/
  polynomial : Expr

/-- Read the left side of the first theorem and pass its functions to `k`. -/
private def withRelations? {α : Type} (side : Expr) (k : Relations → MetaM (Option α)) :
    MetaM (Option α) :=
  forallTelescope side fun xs body ↦ do
    let some (_, value, zero) := body.eq? | return none
    unless zero.nat? == some 0 do return none
    let (``DFunLike.coe, arguments) := value.getAppFnArgs | return none
    let some polynomial := arguments.back? | return none
    if polynomial.hasAnyFVar (xs.contains <| mkFVar ·) then return none
    let some evaluation := arguments[arguments.size - 2]? | return none
    let (``MvPolynomial.aeval, parts) := evaluation.getAppFnArgs | return none
    let some functions := parts.back?.bind Tactic.RealExpression.vectorEntries? | return none
    let mut parameters := #[]
    let mut conditions := #[]
    for x in xs do
      let type ← instantiateMVars (← inferType x)
      if type.isConstOf ``Real then parameters := parameters.push x
      else match type.ne? with
        | some (real, a, b) =>
            unless real.isConstOf ``Real do return none
            conditions := conditions.push (a, b)
        | none => return none
    k { parameters, conditions, functions := functions.toArray, polynomial }

/-- The equations of a conjunction of equations between real numbers. -/
private partial def equations? (p : Expr) : Option (List Expr) :=
  let p := p.consumeMData
  match p.and? with
  | some (a, b) => return (← equations? a) ++ (← equations? b)
  | none => match p.eq? with
    | some (.const ``Real [], _, _) => some [p]
    | _ => none

/-- The variables of real numbers in an expression. -/
def realVariables (e : Expr) : MetaM (Array Expr) :=
  ((collectFVars {} e).fvarIds.map mkFVar).filterM fun x ↦
    return (← whnfR (← inferType x)).isConstOf ``Real

/-- The goal predicate of `route`. -/
partial def isEliminateGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    let body := body.consumeMData
    if let some (side, _) := body.iff? then
      return (← withRelations? side fun _ ↦ return some ()).isSome
    let some targets := equations? body | return false
    let mut kept := #[]
    for e in targets do kept := kept ++ (← realVariables e)
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let type ← instantiateMVars decl.type
      let some (.const ``Real [], _, _) := type.eq? | continue
      if (← realVariables type).any (!kept.contains ·) then return true
    return false

/-- Prove `goal` from the context with `tactic`, or return `none`. -/
private def prove? (goal : Expr) (tactic : TSyntax `tactic) : MetaM (Option Expr) :=
  observing? (proveFrom #[] goal tactic)

/-- A proof of the first theorem for a polynomial `P`. -/
def relationsProof (target : Expr) : MetaM Expr := do
  let some (side, ideal) := target.iff? | throwError "expected an equivalence"
  let proof? ← withRelations? side fun relations ↦ do
    let names := relations.functions.mapIdx fun i _ ↦
      (Name.mkSimple s!"x{i}", fun _ ↦ (pure (mkConst ``Real) : MetaM Expr))
    withLocalDeclsD names fun kept ↦ do
      let problem ← Problem.of relations.parameters kept (kept.zip relations.functions)
        relations.conditions
      let some functions := problem.functions? | return none
      let (system, factors) := problem.system
      let checked ← check system (problem.count + 1) kept.size
      let (statement, proof) ← allRelations (← Writer.of (mkConst ``Real)) problem system factors
        checked functions
      return some (← instantiateForall statement #[relations.polynomial],
        mkApp proof relations.polynomial)
  let some (statement, proof) := proof?
    | throwError "expected rational functions of the parameters"
  if ← withReducible (isDefEq statement target) then return proof
  let some (side', ideal') := statement.iff?
    | throwError "internal error"
  let some first ← prove? (mkIff side side') (← `(tactic|
      (constructor <;> intro h <;> intros <;> apply h <;> first | assumption | positivity)))
    | throwError "the conditions of the statement are not those of{indentExpr side'}"
  let some last ← prove? (mkIff ideal' ideal) (← `(tactic| first
      | exact Iff.rfl
      | (refine iff_of_eq (congrArg (fun I ↦ _ ∈ I) ?_); cas)))
    | throwError "the relations are those of{indentExpr ideal'}\nand the statement has\
        {indentExpr ideal}"
  mkAppM ``Iff.trans #[first, ← mkAppM ``Iff.trans #[proof, last]]

/-- A proof of an equation, or of a conjunction of equations, from the relations between its
variables. -/
def consequenceProof (target : Expr) : MetaM Expr := do
  let some targets := equations? target | throwError "expected equations between real numbers"
  let mut mentioned := #[]
  for e in targets do mentioned := mentioned ++ (← realVariables e)
  let mut equations := #[]
  let mut proofs := #[]
  let mut conditions := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let readable (a b : Expr) : MetaM Bool :=
      return (← observing? (Problem.of (← realVariables type) #[] #[(a, b)] #[])).isSome
    if let some (.const ``Real [], a, b) := type.eq? then
      if ← readable a b then
        equations := equations.push (a, b)
        proofs := proofs.push decl.toExpr
    else if let some (.const ``Real [], a, b) := type.ne? then
      if ← readable a b then conditions := conditions.push (a, b)
  let mut variables' := #[]
  for (a, b) in equations ++ conditions do
    for x in (← realVariables a) ++ (← realVariables b) do
      unless variables'.contains x do variables' := variables'.push x
  let (kept, eliminated) := variables'.partition mentioned.contains
  if eliminated.isEmpty then throwError "the target mentions every variable of the hypotheses"
  let problem ← Problem.of eliminated kept equations conditions
  let problem := { problem with functions? := none }
  let (system, factors) := problem.system
  let count := problem.count + if system.factors?.isSome then 1 else 0
  let checked ← check system count kept.size
  if checked.relations.isEmpty then
    throwError "the hypotheses give no equation without the variables that the target leaves out"
  let real ← Writer.of (mkConst ``Real)
  let (statement, proof) ← consequences real problem system factors checked
  let mut arguments := eliminated ++ kept
  for condition in problem.reader.conditions do
    let some proof ← prove? condition (← `(tactic| first | assumption | positivity))
      | throwError "the hypotheses do not give{indentExpr condition}"
    arguments := arguments.push proof
  arguments := arguments ++ proofs
  let relations ← mkExpectedTypeHint (mkAppN proof arguments)
    (← instantiateForall statement arguments)
  if checked.isUnit then return ← mkAppOptM ``False.elim #[some target, some relations]
  let some rest ← observing? (proveFrom #[relations] target (← `(tactic|
      (rename_i h; first
        | exact h
        | ((try casesm* _ ∧ _) <;> (try constructorm* _ ∧ _) <;>
            first | linarith | grind)))))
    | throwError "the hypotheses give{indentExpr (← inferType relations)}\nfor the variables of \
        the target, and the target does not follow by linear arithmetic or `grind`"
  return rest

/-- The route of bare `cas` for elimination, registered under `eliminate`. -/
@[cas_route eliminate (priority := 650) (goal := isEliminateGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let proof ← try
        match target.iff? with
        | some _ => relationsProof target
        | none => consequenceProof target
      catch error => throwError "cas eliminate route: {error.toMessageData}"
    goal.assign (← mkExpectedTypeHint proof target)
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Polynomial.IntegerPoint.Certificate.comap_ideal }

end CAS.Command.EliminateGoals
