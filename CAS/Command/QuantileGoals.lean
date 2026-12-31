/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ProbabilityGoals
public import CAS.Command.Quantile
public meta import CAS.Command.ProbabilityGoals
public meta import CAS.Command.Quantile

/-!
# Quantiles in a proof

Bare `cas` proves that a number is the quantile of a law, `IsLeast {y | p ≤ μ.real (Set.Iic y)} x`,
and equations and inequalities with the quantile `sInf {y | p ≤ μ.real (Set.Iic y)}` of a law on
`ℝ`. The set may also be `{y | p ≤ P.real {ω | X ω ≤ y}}` for a random variable `X` whose law is a
hypothesis `HasLaw X μ P`. The laws are those of `#cas [quantile X ~ law]`. The route `route` is
registered under `quantile`.

## Implementation notes

An inequality without parameters is decided by the digits of the quantile, and everything else by
its closed form.
-/

public meta section

namespace CAS.Command.QuantileGoals

open Lean Elab Tactic Meta
open CAS.Command.EnclosedRelation
open CAS.Command.Expectation
open CAS.Command.ExpectationGoals (lawOf? withoutConditions closeValues)
open CAS.Command.ProbabilityGoals (proveByValues)

/-- The numbers whose distribution function reaches a level. -/
structure Levels where
  /-- The law. -/
  law : Expr
  /-- The level. -/
  level : Expr
  /-- The set in the form of `Quantile.levels`. -/
  set : Expr
  /-- The proof that the set in the goal is `set`. -/
  same : Expr
  deriving Inhabited

/-- Read `{y | p ≤ μ.real (Set.Iic y)}` or `{y | p ≤ P.real {ω | X ω ≤ y}}`. -/
def Levels.read? (s : Expr) : MetaM (Option Levels) := do
  let (``Set.ofPred, #[type, p]) := s.consumeMData.getAppFnArgs | return none
  withLocalDeclD `y type fun y ↦ do
    let (level, probability) ← match (p.beta #[y]).consumeMData.getAppFnArgs with
      | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) => pure (a, b)
      | _ => return none
    let (``MeasureTheory.Measure.real, #[_, _, measure, event]) := probability.getAppFnArgs
      | return none
    if y.occurs level || y.occurs measure then return none
    let found (law same : Expr) : MetaM (Option Levels) := do
      let space ← try Probability.spaceOf law catch _ => return none
      let set ← Quantile.levels law level space
      return some { law, level, set, same := ← mkExpectedTypeHint same (← mkEq s set) }
    if ← withReducibleAndInstances <| isDefEq event (← mkAppM ``Set.Iic #[y]) then
      return ← found measure (← mkEqRefl s)
    let (``Set.ofPred, #[_, inner]) := event.consumeMData.getAppFnArgs | return none
    let random? ← lambdaTelescope inner fun ωs body ↦ do
      let #[ω] := ωs | return none
      let value ← match body.consumeMData.getAppFnArgs with
        | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) =>
            if b == y then pure a else return none
        | _ => return none
      let random := (← mkLambdaFVars #[ω] value).eta
      return if y.occurs random then none else some random
    let some random := random? | return none
    let some (law, proof) ← lawOf? measure random | return none
    found law (← mkAppM ``Probability.levels_of_hasLaw #[proof, level])

/-- The set in the terms `sInf s` of a goal, without free variables of binders. -/
private def infima (e : Expr) : Array Expr :=
  subterms e fun e ↦ !e.hasLooseBVars && e.isAppOfArity ``InfSet.sInf 3 &&
    e.appFn!.appFn!.appArg!.isConstOf ``Real

/-- The goal predicate of `route`. -/
def isQuantileGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    if let (``IsLeast, #[_, _, s, _]) := body.getAppFnArgs then
      return (← Levels.read? s).isSome
    let found := infima body
    if found.isEmpty then return false
    found.allM fun e ↦ return (← Levels.read? e.appArg!).isSome

/-- Move a statement about the set of the law to the set of the goal. -/
private def transport (levels : Levels) (statement : Expr → MetaM Expr) (proof : Expr) :
    MetaM Expr := do
  let motive ← withLocalDeclD `s (← inferType levels.set) fun s ↦ do
    mkLambdaFVars #[s] (← statement s)
  let some (_, left, _) := (← inferType levels.same).eq? | throwError "internal error"
  mkExpectedTypeHint (← mkEqMPR (← mkCongrArg motive levels.same) proof) (motive.beta #[left])

/-- The closed form or the integer for the levels. -/
private def leastOf (levels : Levels) : MetaM Quantile.Least := do
  let some least ← withoutConditions (Quantile.least? · levels.law levels.level)
    | throwError "no closed form of the quantile is known for the law\
        {indentD (← lawText levels.law)}"
  return least

/-- Prove `IsLeast s x`. -/
private def proveLeast (levels : Levels) (x : Expr) : MetaM Expr := do
  let least ← leastOf levels
  let same ← mkFreshExprSyntheticOpaqueMVar (← mkEq least.value x)
  try closeValues same.mvarId!
  catch _ => throwError "the quantile is{indentExpr least.value}\nand it does not follow from the \
    hypotheses by algebra that this is{indentExpr x}"
  let motive ← withLocalDeclD `x (← inferType x) fun x ↦ do
    mkLambdaFVars #[x] (← mkAppM ``IsLeast #[levels.set, x])
  let proof ← mkEqMP (← mkCongrArg motive (← instantiateMVars same))
    (← mkExpectedTypeHint least.proof (motive.beta #[least.value]))
  transport levels (fun s ↦ mkAppM ``IsLeast #[s, x]) proof

/-- The value of `sInf s`, or its bounds with `digits` digits. -/
private def boundsOf (term : Expr) (levels : Levels) (digits : ℕ) : MetaM Known := do
  let statements ← match ← Quantile.searchReal levels.law levels.level digits with
    | .digits _ statements => pure statements
    | .exact least =>
      let equation ← transport levels (proof := ← mkAppM ``IsLeast.csInf_eq #[least.proof])
        fun s ↦ do mkEq (← mkAppM ``InfSet.sInf #[s]) least.value
      return { term, facts := #[equation], exact := true }
  let some (_, type, proof, _) := statements[0]? | throwError "internal error: digits"
  let infimum ← mkAppM ``InfSet.sInf #[levels.set]
  let proof ← transport levels (proof := proof) fun s ↦ do
    let value ← mkAppM ``InfSet.sInf #[s]
    return (← kabstract type infimum).instantiate1 value
  return { term, facts := #[← mkAppM ``And.left #[proof], ← mkAppM ``And.right #[proof]]
           exact := false }

/-- The route of bare `cas` for quantiles, registered under `quantile`. -/
@[cas_route quantile (priority := 1250) (goal := isQuantileGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let (_, goal) ← (← getMainGoal).introNP
    (← instantiateMVars (← (← getMainGoal).getType)).getNumHeadForalls
  replaceMainGoal [goal]
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let read (s : Expr) : MetaM Levels := do
      let some levels ← Levels.read? s | throwError "internal error: a quantile"
      return levels
    try
      if let (``IsLeast, #[_, _, s, x]) := target.getAppFnArgs then
        closeMainGoal `cas (← mkExpectedTypeHint (← proveLeast (← read s) x) target)
      else
        let quantiles ← (infima target).mapM fun e ↦ return (e, ← read e.appArg!)
        let isNumber (levels : Levels) : Bool := !levels.law.hasFVar && !levels.level.hasFVar
        runWithDigits "quantile" target [10, 40, 100] fun digits ↦ do
          let known ← quantiles.filterMapM fun (term, levels) ↦ do
            if isNumber levels then return some (← boundsOf term levels digits) else return none
          settle known target digits "quantiles" fun goal ↦ do
            let used := quantiles.filter fun (term, _) ↦ (goal.find? (· == term)).isSome
            let enclosed := used.all (isNumber ·.2)
            if enclosed && !goal.isAppOf ``Eq then return none
            let proof? ← try
                let values ← used.mapM fun (term, levels) ↦ do
                  let least ← leastOf levels
                  let equation ← mkAppM ``IsLeast.csInf_eq #[least.proof]
                  return (term, ← transport levels (proof := equation) fun s ↦ do
                    mkEq (← mkAppM ``InfSet.sInf #[s]) least.value)
                some <$> (proveByValues values "quantiles" goal : MetaM _)
              catch error => if enclosed then pure none else throw error
            return proof?.map .proof
    catch error =>
      if Tactic.CommandShapes.isRefutation error then throw error
      throwError "cas quantile route: {error.toMessageData}"
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``CAS.Probability.HasQuantile }

end CAS.Command.QuantileGoals
