/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Equilibria
public meta import CAS.Command.Equilibria

/-!
# Equilibria in a proof

Bare `cas` proves these statements, where the right sides and the points are written out:

* `StableEquilibrium f a`, `UnstableEquilibrium f a`, `StableFixedPoint f a` and
  `UnstableFixedPoint f a`, and `¬ StableEquilibrium f a` and `¬ StableFixedPoint f a`, for
  `f = fun x : ℝ ↦ …` or `f = fun v : Fin n → ℝ ↦ ![…]`, when the linear part at `a` decides them
  and the hypotheses give the condition on the parameters;
* `f = 0 ∧ g = 0 ↔ x = a ∧ y = b ∨ …`, the solutions of a system with parameters.

The routes are registered under `equilibria` and `parameterSystem`.
-/

public meta section

namespace CAS.Command.Equilibria.Goals

open Lean Elab Tactic Meta
open CAS.Elaboration
open CAS.Dynamics
open CAS.Command.Expectation (Unmet prove? signTactic)
open CAS.Tactic.Explanation
open CAS.Tactic.RealExpression (finLiteral vectorEntries?)

/-- Run a search under the hypotheses of the goal. A condition that they do not give is an error,
which names it. -/
private def withHypotheses {α : Type} (search : Unmet → MetaM α) : MetaM α := do
  let unmet ← IO.mkRef #[]
  let result ← try Sum.inl <$> search unmet catch error => pure (.inr error)
  if let some condition := (← unmet.get)[0]? then
    throwError "the hypotheses do not give {← renderProp condition}"
  match result with
  | .inl value => return value
  | .inr error => throw error

/-- The kind of a statement about a point: whether it is about a map, and whether it says that the
point is stable. -/
private def pointStatement? (target : Expr) : Option (Bool × Bool) :=
  match target.getAppFn.constName? with
  | some ``StableEquilibrium => some (false, true)
  | some ``UnstableEquilibrium => some (false, false)
  | some ``StableFixedPoint => some (true, true)
  | some ``UnstableFixedPoint => some (true, false)
  | _ => none

/-- Prove a statement about the stability of a point. -/
private def pointProof (target : Expr) : MetaM Expr := do
  let some (map, stable) := pointStatement? target | throwError "internal error: a statement"
  let arguments := target.getAppArgs
  let (f, a) := (arguments[arguments.size - 2]!, arguments.back!)
  let .lam _ type _ _ ← whnfR f | throwError "the function has to be written out, as fun x ↦ …"
  let one := type.isConstOf ``Real
  let point ← if one then pure #[a]
    else
      let some entries := vectorEntries? a | throwError "the point has to be written as ![…]"
      pure entries.toArray
  let n := point.size
  withLocalDeclsD ((Array.range n).map fun i ↦
      (Name.mkSimple s!"x{i}", fun _ ↦ return mkConst ``Real)) fun unknowns ↦ do
    let functions ← if one then pure #[f.beta unknowns]
      else withLocalDeclD `v type fun v ↦ do
        let some entries := vectorEntries? (f.beta #[v])
          | throwError "the right sides have to be written as ![…]"
        entries.toArray.mapM fun e ↦ do
          let e ← Meta.transform (← Core.betaReduce e) (pre := fun e ↦ do
            if e.isApp && e.appFn! == v then
              if let some i ← getFinValue? e.appArg! then return .done unknowns[i.2.val]!
            return .continue)
          if e.containsFVar v.fvarId! then
            throwError "the coordinates have to be written as v 0, v 1 and so on"
          return e
    let result ← withHypotheses (Linearization.classify · map unknowns functions point)
    let word := if stable then "stable" else "unstable"
    let some verdict := if stable then result.stable? else result.unstable?
      | throwError "the linear part does not show that the point is {word}"
    if verdict.condition.isConstOf ``True then
      return verdict.proof.beta #[mkConst ``True.intro]
    let split ← `(tactic| first
      | $(← signTactic):tactic
      | (refine And.intro ?_ ?_ <;> first | linarith | nlinarith)
      | (left; first | linarith | nlinarith)
      | (right; first | linarith | nlinarith)
      | (casesm* _ ∨ _ <;> first
          | linarith | (left; linarith) | (right; linarith) | (right; left; linarith)
          | (right; right; linarith)))
    let some h ← Quadratic.proveWithin? verdict.condition split
      | throwError "the point is {word} when {← renderProp verdict.condition}, and the hypotheses \
          do not give this"
    return verdict.proof.beta #[h]

/-- The equations of a conjunction with real sides. -/
private def realEquations? (proposition : Expr) : Option (Array (Expr × Expr)) :=
  (ParameterSystem.conjunctsOf proposition).toArray.mapM fun e ↦ do
    let (type, a, b) ← e.eq?
    guard (type.isConstOf ``Real)
    return (a, b)

/-- The variables that the right side of `… ↔ x = a ∧ y = b ∨ …` determines. -/
private def determined (solutions : Expr) : Array Expr := Id.run do
  let mut found := #[]
  for part in ParameterSystem.disjunctsOf solutions do
    for equation in ParameterSystem.conjunctsOf part do
      if let some (_, x, _) := equation.eq? then
        if x.isFVar && !found.contains x then found := found.push x
  return found

/-- A proof that one description of the solutions implies another one: each part of the first one
is a part of the second one, up to identities in the values. -/
private def implies (first second : Expr) : MetaM Expr := do
  let parts := ParameterSystem.disjunctsOf second
  let one (h p : Expr) : MetaM Expr := do
    let given ← Quadratic.parts h (ParameterSystem.conjunctsOf p).length
    for (part, k) in parts.zipIdx do
      let proofs? ← (ParameterSystem.conjunctsOf part).mapM fun goal ↦
        conjunct? given goal
      if let some proofs := proofs?.mapM id then
        return ← Quadratic.disjunctionProof parts k (← mkAndIntroN proofs)
    throwError "the solution {← renderProp p} is not one of those in the goal"
  let rec cases (h : Expr) : List Expr → MetaM Expr
    | [] => mkAppOptM ``False.elim #[second, h]
    | [p] => one h p
    | p :: rest => do
        let q := Quadratic.disjunction rest
        let left ← withLocalDeclD `h p fun h ↦ do mkLambdaFVars #[h] (← one h p)
        let right ← withLocalDeclD `h q fun h ↦ do mkLambdaFVars #[h] (← cases h rest)
        mkAppM ``Or.elim #[h, left, right]
  withLocalDeclD `h first fun h ↦ do
    mkLambdaFVars #[h] (← cases h (ParameterSystem.disjunctsOf first))
where
  /-- A part of a solution from the parts of another one. -/
  conjunct? (given : List Expr) (goal : Expr) : MetaM (Option Expr) := do
    let saved ← saveState
    if let some (_, x, e) := goal.eq? then
      for h in given do
        let some (_, y, e') := (← inferType h).eq? | continue
        unless x == y do continue
        if e == e' then return some h
        try
          let ignored ← IO.mkRef #[]
          return some (← mkEqTrans h (← ParameterSystem.withField ignored #[e', e] fun field ↦ do
            mkAppM ``eq_of_sub_eq_zero
              #[← field.vanishes ignored (← mkAppM ``HSub.hSub #[e', e])]))
        catch _ => saved.restore
    for h in given do
      if (← inferType h) == goal then return some h
    prove? goal (← signTactic) given.toArray

/-- Prove an equivalence between a system and a description of its solutions. -/
private def systemProof (target : Expr) : MetaM Expr := do
  let some (system, solutions) := target.iff? | throwError "internal error: a statement"
  let some equations := realEquations? system | throwError "internal error: a statement"
  let unknowns ← if solutions.isConstOf ``False then
      equations.foldlM (init := #[]) fun found (a, b) ↦ do
        let free := (collectFVars (collectFVars {} a) b).fvarIds
        return free.foldl (init := found) fun found x ↦
          if found.contains (.fvar x) then found else found.push (.fvar x)
    else pure (determined solutions)
  let solution ← withHypotheses (ParameterSystem.solve · unknowns equations)
  if solution.condition == solutions then return solution.proof
  mkAppM ``Iff.trans #[solution.proof, ← mkAppM ``Iff.intro
    #[← implies solution.condition solutions, ← implies solutions solution.condition]]

/-- Prove a statement about the stability of a point. -/
private partial def stabilityProof (target : Expr) : MetaM Expr := do
  let target := target.consumeMData
  if target.isForall then
    return ← forallTelescope target fun binders body ↦ do
      mkLambdaFVars binders (← stabilityProof body)
  let some body := target.not? | return ← pointProof target
  let some (map, _) := pointStatement? body | throwError "internal error: a statement"
  let arguments := body.getAppArgs.extract (body.getAppNumArgs - 2)
  let unstable ← mkAppM (if map then ``UnstableFixedPoint else ``UnstableEquilibrium) arguments
  mkAppM (if map then ``UnstableFixedPoint.not_stable else ``UnstableEquilibrium.not_stable)
    #[← pointProof unstable]

/-- The goal predicate of `route`: a statement that a point is stable or unstable. -/
def isStabilityGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let body := target.consumeMData.getForallBody
  return (pointStatement? body).isSome || (body.not?.bind pointStatement?).any (·.2)

/-- The goal predicate of `systemRoute`: an equivalence between equations and the values of
variables. -/
def isSystemGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let some (system, solutions) := target.consumeMData.iff? | return false
  return (realEquations? system).isSome && !(determined solutions).isEmpty &&
    (ParameterSystem.disjunctsOf solutions).all fun part ↦
      (ParameterSystem.conjunctsOf part).any fun e ↦ e.eq?.any (·.2.1.isFVar)

/-- Close the goal by the proof that `prove` finds. -/
private def closeBy (name : String) (theoremName : Name) (prove : Expr → MetaM Expr) :
    TacticM CAS.Tactic.RouteRegistry.Result := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  try goal.assign (← mkExpectedTypeHint (← prove target) target)
  catch error => throwError "cas {name} route: {error.toMessageData}"
  replaceMainGoal []
  return { replay := ← `(tactic| cas), finalAttribution? := some theoremName }

/-- The route of bare `cas` for the stability of equilibria and fixed points, registered under
`equilibria`. -/
@[cas_route equilibria (priority := 1256) (goal := isStabilityGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦
  closeBy "equilibria" ``StableEquilibrium.of_linearPart stabilityProof

/-- The route of bare `cas` for the solutions of a system with parameters, registered under
`parameterSystem`. It runs after the routes for systems with numbers. -/
@[cas_route parameterSystem (priority := 640) (goal := isSystemGoal)]
def systemRoute : Tactic.RouteRegistry.Closer := fun _ ↦
  closeBy "parameter system" ``ParameterSystem.eq_of_linear systemProof

end CAS.Command.Equilibria.Goals
