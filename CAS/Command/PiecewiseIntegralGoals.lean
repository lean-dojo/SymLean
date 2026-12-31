/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.PiecewiseIntegral
public import CAS.Command.ProbabilityGoals
public import CAS.IntegrationTactic
public meta import CAS.Command.PiecewiseIntegral
public meta import CAS.Command.ProbabilityGoals
public meta import CAS.IntegrationTactic

/-!
# Integrals of functions with several formulas in a proof

Bare `cas` proves equations and inequalities with integrals `∫ x in a..b, f x`, where `f` is built
with `if`, absolute values, `max` or `min` from functions that have an antiderivative, or where a
natural number `n` occurs in `f`, as in the integrals of the functions `x * sin (n * x)`. The route
`route` is registered under `integral` and runs before the general one of `CAS.IntegrationTactic`,
which it calls when it fails.

## Main definitions

* `withRealFacts`: hypotheses about natural numbers as statements about real numbers.
* `closeEquation`: proves an equation between values that can contain `(-1) ^ n`.
* `integralValue`: the value of an integral over an interval.
-/

public meta section

namespace CAS.Command.Piecewise

open Lean Elab Tactic Meta
open CAS.Elaboration
open CAS.Elaboration.RealExpression (realNatCast realNumeral)
open CAS.Command.Expectation
open CAS.Command.ExpectationGoals (withoutConditions)
open CAS.Command.ProbabilityGoals (proveByValues)

/-- Run `k` with the hypotheses `a ≠ b`, `a < b` and `a ≤ b` about natural numbers also for these as
real numbers. `k` receives a function that removes the new hypotheses from a proof. -/
def withRealFacts {α : Type} [Inhabited α] (k : (Expr → MetaM Expr) → MetaM α) : MetaM α := do
  let mut facts := #[]
  for h in ← getLocalHyps do
    let type ← instantiateMVars (← inferType h)
    let (relation, arguments) := match type.not?.bind (·.eq?) with
      | some (type, a, b) => (``Ne, #[type, a, b])
      | none => type.getAppFnArgs
    unless [``Ne, ``LT.lt, ``LE.le].contains relation do continue
    unless arguments[0]?.any (·.isConstOf ``Nat) do continue
    let real (n : Expr) : MetaM Expr := match n.nat? with
      | some n => realNumeral n
      | none => realNatCast n
    let statement ← mkAppM relation #[← real arguments[arguments.size - 2]!, ← real arguments.back!]
    if let some proof ← prove? statement (← `(tactic| (rename_i h'; exact_mod_cast h'))) #[h] then
      facts := facts.push (statement, proof)
  withLocalDeclsDND (facts.map fun (statement, _) ↦ (`h, statement)) fun hypotheses ↦ do
    k fun e ↦ return (← instantiateMVars e).replaceFVars hypotheses (facts.map (·.2))

/-- Prove an equation `a = b` between values of integrals, which can contain `(-1) ^ n`. -/
def closeEquation (unmet : Unmet) (a b : Expr) : MetaM Expr := do
  if ← withReducible <| isDefEq a b then return ← mkEqRefl a
  let difference ← mkAppM ``HSub.hSub #[a, b]
  -- The powers `(-1) ^ (n + 1)`.
  let mut theorems : SimpTheorems := {}
  for rule in [``pow_succ, ``pow_add, ``pow_zero, ``one_mul] do
    theorems ← theorems.addConst rule
  let context ← Simp.mkContext {} (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let expanded := (← simp difference context).1
  let (known, hknown) ← DefiniteIntegral.valuesAt unmet expanded.expr
  let (value, hvalue) ← withoutSigns unmet known #[mkConst ``Real.pi]
  unless value.nat? == some 0 do throwError "the difference of{indentExpr a}\nand{indentExpr b}\n\
    is{indentExpr value}"
  mkAppM ``eq_of_sub_eq_zero
    #[← mkEqTrans (← expanded.getProof) (← mkEqTrans hknown hvalue)]

/-- Prove `goal` with the values of the terms that occur in it. -/
def closeByValues (values : Array (Expr × Expr)) (goal : Expr) : MetaM Expr := do
  if let some (_, a, b) := goal.eq? then
    let equations ← values.mapM fun (term, proof) ↦ do
      let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq?
        | throwError "internal error: a value"
      return (term, value, proof)
    let (left, hleft) ← replaceTerms equations a
    let (right, hright) ← replaceTerms equations b
    let saved ← saveState
    try
      let proof ← withoutConditions (closeEquation · left right)
      return ← mkEqTrans hleft (← mkEqTrans proof (← mkEqSymm hright))
    catch error =>
      saved.restore
      try return ← proveByValues values "integrals" goal
      catch _ => throw error
  proveByValues values "integrals" goal

/-- The value of `∫ x in a..b, f x`, with the proof of the equation. -/
partial def integralValue (unmet : Unmet) (e : Expr) : MetaM (Expr × Expr) := do
  let #[_, _, _, function, a, b, measure] := e.getAppArgs | throwError "internal error: an integral"
  unless ← withReducibleAndInstances <|
      isDefEq measure (← mkAppOptM ``MeasureTheory.volume #[mkConst ``Real, none]) do
    throwError "the integral is not over the Lebesgue measure"
  if ← withReducible <| isDefEq a b then
    return (← realNumeral 0, ← mkAppOptM ``intervalIntegral.integral_same #[none, none, none, a,
      function, measure])
  let order ← mkAppM ``LT.lt #[a, b]
  let interval ← try DefiniteIntegral.Interval.of unmet a b catch error =>
    unless (← unmet.get).isEmpty do throw error
    -- The ends are in the other order.
    let swapped := mkAppN e.getAppFn #[mkConst ``Real, e.getAppArgs[1]!, e.getAppArgs[2]!, function,
      b, a, measure]
    let (value, proof) ← integralValue unmet swapped
    let symm ← mkAppOptM ``intervalIntegral.integral_symm
      #[none, none, none, function, measure, b, a]
    let negative ← withLocalDeclD `y (mkConst ``Real) fun y ↦ do
      mkLambdaFVars #[y] (← mkAppM ``Neg.neg #[y])
    return (negative.beta #[value], ← mkEqTrans symm (← mkCongrArg negative proof))
  let some ordered ← prove? order (← `(tactic| (have := Real.pi_pos; linarith)))
    | let some ordered ← require? unmet order | throwError "conditions are missing"
      return ← overPieces interval ordered function
  overPieces interval ordered function
where
  /-- The integral over the pieces of the function. -/
  overPieces (interval : DefiniteIntegral.Interval) (ordered function : Expr) :
      MetaM (Expr × Expr) := do
    let var := if function.isLambda then function.bindingName! else `x
    let pieces ← withLocalDeclD var (mkConst ``Real) fun x ↦
      piecesOf unmet interval.lower interval.upper ordered x (function.beta #[x])
    let (value, proof) ← integralOf unmet var pieces function fun _ y ↦ return y
    let equation ← mkAppM ``DefiniteIntegral.eq_of_hasExpectation #[interval.ordered, proof]
    return (value, ← mkExpectedTypeHint equation (← mkEq e value))

/-- The integrals over intervals in a term. -/
private def integralsOf (e : Expr) : Array Expr :=
  subterms e fun e ↦ !e.hasLooseBVars && e.isAppOfArity ``intervalIntegral 7

/-- Whether an integrand has several formulas or contains a natural number. -/
private def needsPieces (integral : Expr) : Bool :=
  let function := integral.getAppArgs[3]!
  (function.find? fun e ↦
    e.isAppOfArity ``ite 5 || e.isAppOf ``abs || e.isAppOf ``Max.max || e.isAppOf ``Min.min ||
      (e.isAppOfArity ``Nat.cast 3 && e.appArg!.nat?.isNone)).isSome

/-- The goal predicate of `route`: a relation between real numbers with integrals, one of which has
several formulas or a natural number. -/
def isPiecewiseIntegralGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let real := match target.consumeMData.getAppFnArgs with
    | (``Eq, #[type, _, _]) | (``Ne, #[type, _, _]) | (``LT.lt, #[type, _, _, _])
    | (``LE.le, #[type, _, _, _]) => type.isConstOf ``Real
    | _ => false
  unless real do return false
  return (integralsOf target).any fun e ↦ e.getAppArgs[0]!.isConstOf ``Real && needsPieces e

/-- The route of bare `cas` for integrals of functions with several formulas or with a natural
number, registered under `integral`. When it fails, the general route is tried, and its own message
is reported. -/
@[cas_route integral (priority := 1050) (goal := isPiecewiseIntegralGoal)]
def route : Tactic.RouteRegistry.Closer := fun side? ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let saved ← Tactic.saveState
  try
    let proof ← withRealFacts fun close ↦ do
      let values ← (integralsOf target).mapM fun e ↦ do
        let (_, proof) ← withoutConditions (integralValue · e)
        return (e, proof)
      close (← closeByValues values target)
    goal.assign (← mkExpectedTypeHint proof target)
    replaceMainGoal []
    return {
      replay := ← `(tactic| cas)
      finalAttribution? := some ``DefiniteIntegral.eq_of_hasExpectation }
  catch error =>
    saved.restore
    try ExactTactic.integralRoute side?
    catch _ =>
      saved.restore
      Tactic.RouteRegistry.throwFinal m!"cas integral route: {error.toMessageData}"

end CAS.Command.Piecewise
