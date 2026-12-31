/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.SeriesCoefficient
public import CAS.Tactic.Syntax
public meta import CAS.Command.SeriesCoefficient
public meta import CAS.Tactic.RouteRegistry

/-!
# Power series in a proof

Bare `cas` proves `HasSum f v`, `Summable f` and equations with `∑' n : ℕ, f n` for real series with
parameters, where the summand is `a n * x ^ n` or `a n / z ^ n` for a sequence `a` of
`#cas [generatingFunction x n]`, or itself such a sequence, as in `∑' n, x ^ n / n !`. A sequence
`a : ℕ → ℝ` may be given by hypotheses, a linear recurrence and first values, and finitely many
values of a sequence may be given by cases, as in `if n = 0 then 0 else 2 ^ n`. The route `route`
is registered under `generatingFunction`. It runs after the route for series without parameters.

## Implementation notes

A summand without a power of the form above is taken as a sequence, and its generating function is
evaluated at `1`. The conditions of the generating function must follow from the hypotheses.
-/

@[expose] public section

namespace CAS.GeneratingFunction

/-- A series from the generating function of its terms at `1`. -/
theorem hasSum_of_one {a : ℕ → ℝ} {v : ℝ} (h : HasSum (fun n ↦ a n * 1 ^ n) v) : HasSum a v := by
  simpa only [one_pow, mul_one] using h

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunctionGoals

open Lean Elab Tactic Meta
open CAS.Command.GeneratingFunction
open CAS.Elaboration.RealExpression (realNumeral)

/-- The series `∑' n, f n` over the natural numbers in an expression. -/
def series? (e : Expr) : Option Expr :=
  e.find? fun e ↦ match e.getAppFnArgs with
    | (``tsum, #[.const ``Real [], .const ``Nat [], _, _, f, L]) =>
        !f.hasLooseBVars && L.isAppOf ``SummationFilter.unconditional
    | _ => false

/-- The summand and the value of a statement about one series. -/
def statement? (e : Expr) : Option (Expr × Option Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Summable, #[.const ``Real [], .const ``Nat [], _, _, f, L]) =>
      if L.isAppOf ``SummationFilter.unconditional then some (f, none) else none
  | (``HasSum, #[.const ``Real [], .const ``Nat [], _, _, f, v, L]) =>
      if L.isAppOf ``SummationFilter.unconditional then some (f, some v) else none
  | _ => none

/-- The goal predicate of `route`, after the bound variables are introduced. -/
partial def isGeneratingFunctionGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let target := target.consumeMData
  if target.isForall then return ← isGeneratingFunctionGoal target.bindingBody!
  return (statement? target).isSome || (target.isAppOfArity ``Eq 3 && (series? target).isSome)

/-- The recurrence and the first values of the sequence `a` among the hypotheses. -/
private def recurrenceOf? (a : Expr) :
    MetaM (Option (Expr × Array (ℕ × Expr × Expr))) := do
  let mut recurrence? := none
  let mut initial := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← instantiateMVars declaration.type
    if !type.containsFVar a.fvarId! then continue
    let h := declaration.toExpr
    match type with
    | .forallE _ (.const ``Nat []) body _ =>
        if body.isAppOfArity ``Eq 3 && recurrence?.isNone then recurrence? := some h
    | _ =>
        if let some (_, .app f k, value) := type.eq? then
          if let some k := k.nat? then
            if f == a then initial := initial.push (k, value, h)
  return recurrence?.map (·, initial)

/-- The generating function of a sequence, which may contain a sequence with a recurrence among the
hypotheses. -/
private def solutionAt (sequence x : Expr) : MetaM Solution := do
  for declaration in ← getLCtx do
    unless sequence.containsFVar declaration.fvarId do continue
    let .forallE _ (.const ``Nat []) (.const ``Real []) _ := declaration.type | continue
    let a := declaration.toExpr
    let some (h, initial) ← recurrenceOf? a
      | throwError "the hypotheses do not contain a recurrence for {a}"
    if ← hasConstantCoefficients a h then
      return ← solveRecurrent sequence x (some (a, recurrenceRule a h initial))
    unless sequence.eta == a do
      throwError "the coefficients of the recurrence for {a} depend on the index, and then the \
        summand is {a} n times a power"
    return ← solveDifferential a h x initial
  solveTerm sequence x

/-- The tactic for the conditions of a generating function. -/
private def conditionTactic : MetaM (TSyntax `tactic) :=
  `(tactic| first
    | assumption
    | positivity
    | linarith
    | (norm_num; done)
    | (norm_num at *; first | assumption | linarith)
    | (simp only [mul_one, abs_lt] at *; constructor <;> linarith)
    | (simp only [mul_one, abs_lt] at *; constructor <;> nlinarith)
    | nlinarith)

/-- The value of a series with the proof of `HasSum f v` and the divisors in the value. -/
private structure Known where
  /-- The value. -/
  value : Expr
  /-- The proof of `HasSum f v`. -/
  proof : Expr
  /-- Terms with proofs that they are not zero. -/
  divisors : Array (Expr × Expr)

/-- The sum of a series. -/
private def evaluate (f : Expr) : MetaM Known := do
  let nat := mkConst ``Nat
  let f := if f.isLambda then f else .lam `n nat (.app f (.bvar 0)) .default
  -- The sequence, the point and whether the powers divide.
  let (sequence, point, divides, whole) ← withLocalDeclD f.bindingName! nat fun n ↦ do
    let body := f.beta #[n]
    let power? (e : Expr) : Option Expr := match e.getAppFnArgs with
      | (``HPow.hPow, #[_, _, _, _, y, k]) =>
          if k == n && !y.containsFVar n.fvarId! then some y else none
      | _ => none
    match body.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, p]) =>
        if let some y := power? p then return (← mkLambdaFVars #[n] a, y, false, false)
    | (``HDiv.hDiv, #[_, _, _, _, a, p]) =>
        if let some y := power? p then
          if y.nat?.isNone then return (← mkLambdaFVars #[n] a, y, true, false)
    | _ => pure ()
    return (f, ← realNumeral 1, false, true)
  withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    let solve := (← Coefficients.of sequence).solve f.bindingName! solutionAt
    let solution ← if divides then atReciprocal sequence x solve else solve x
    let place (e : Expr) : Expr := e.replaceFVar x point
    let arguments ← solution.conditions.mapM fun condition ↦ do
      let condition := place condition
      let some proof ← Expectation.prove? condition (← conditionTactic)
        | throwError "the hypotheses do not give {← renderProp condition}"
      return proof
    let value := place solution.value
    let proof := (place solution.proof).beta arguments
    let proof ← if whole then do
        let series ← withLocalDeclD `n nat fun n ↦ do
          mkLambdaFVars #[n] (← mkAppM ``HMul.hMul #[f.beta #[n],
            ← mkAppM ``HPow.hPow #[point, n]])
        mkAppOptM ``CAS.GeneratingFunction.hasSum_of_one
          #[f, value, ← mkExpectedTypeHint proof (← mkHasSum series value)]
      else pure proof
    return {
      value, proof := ← mkExpectedTypeHint proof (← mkHasSum f value)
      divisors := solution.divisors.map fun (d, h) ↦ (place d, (place h).beta arguments) }

/-- Prove an equation between the value of a series and another number. -/
private def proveEqual (divisors : Array (Expr × Expr)) (left right : Expr) : MetaM Expr := do
  if let some proof ← RationalIdentity.prove left right (productNonzero? divisors) then
    return proof
  let goal ← mkEq left right
  let some proof ← Expectation.prove? goal (← `(tactic| first
      | ring1
      | (norm_num; done)
      | (norm_num; ring1)
      | (field_simp; ring1)
      | (norm_num; field_simp; ring1))) (divisors.map (·.2))
    | throwError "the sum of the series is {← renderTerm left}, and the equation\
        {indentExpr goal}\nis not proved"
  return proof

/-- Prove a statement about a series. -/
private partial def close (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  if let some (f, value?) := statement? target then
    let known ← evaluate f
    match value? with
    | none => goal.assign (← mkExpectedTypeHint (← mkAppM ``HasSum.summable #[known.proof]) target)
    | some value =>
        let equal ← proveEqual known.divisors known.value value
        goal.assign (← mkExpectedTypeHint
          (← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq #[known.proof, equal]) target)
    return
  let mut current := goal
  let mut divisors := #[]
  for _ in [0:8] do
    let target ← instantiateMVars (← current.getType)
    let some series := series? target | break
    let known ← evaluate series.getAppArgs[4]!
    divisors := divisors ++ known.divisors
    let equation ← mkExpectedTypeHint (← mkAppM ``HasSum.tsum_eq #[known.proof])
      (← mkEq series known.value)
    let rewritten ← current.rewrite target equation
    current ← current.replaceTargetEq rewritten.eNew rewritten.eqProof
  let target ← instantiateMVars (← current.getType)
  let some (_, left, right) := target.eq? | throwError "internal error"
  current.assign (← proveEqual divisors left right)

/-- The route of bare `cas` for power series, registered under `generatingFunction`. -/
@[cas_route generatingFunction (priority := 1245) (goal := isGeneratingFunctionGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  try close goal
  catch error => throwError "cas generatingFunction route: {error.toMessageData}"
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``CAS.GeneratingFunction.hasSum_of_represents }

end CAS.Command.GeneratingFunctionGoals
