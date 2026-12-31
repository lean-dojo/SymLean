/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.EnclosedRelation
public import CAS.Command.ExpectationGoals
public import CAS.Command.Probability
public import Mathlib.Probability.CDF
public meta import CAS.Command.EnclosedRelation
public meta import CAS.Command.ExpectationGoals
public meta import CAS.Command.Probability

/-!
# Probabilities in a proof

Bare `cas` proves equations and inequalities that contain probabilities `μ.real s` of events under a
law with registered tails, probabilities `P.real {ω | p (X ω)}` for a random variable whose law is
a hypothesis `HasLaw X μ P`, and values `cdf μ x`. The events are those of
`#cas [probability X ~ law]`, written as `{x | p x}` or with intervals, unions, intersections and
complements. The route `route` is registered under `probability`.

## Implementation notes

An equation is proved after the probabilities are replaced by their values. In an inequality without
parameters they are enclosed between rational numbers, with more digits until these decide it
(`CAS.Command.EnclosedRelation`).
-/

public meta section

namespace CAS.Command.ProbabilityGoals

open Lean Elab Tactic Meta
open CAS.Command.EnclosedRelation
open CAS.Command.Expectation
open CAS.Command.ExpectationGoals (lawOf? withoutConditions closeValues)
open CAS.Command.Probability (Enclosed Forms Result hasTails ownLaw)

/-! ## Probabilities in a goal -/

/-- The measure and the set of `μ.real s` or `cdf μ x`. -/
private def quantity? (e : Expr) : MetaM (Option (Expr × Expr)) :=
  match e.getAppFnArgs with
  | (``MeasureTheory.Measure.real, #[_, _, μ, s]) => return some (μ, s)
  | (``DFunLike.coe, #[_, _, _, _, f, x]) =>
      match f.getAppFnArgs with
      | (``ProbabilityTheory.cdf, #[μ]) => return some (μ, ← mkAppM ``Set.Iic #[x])
      | _ => return none
  | _ => return none

/-- The probabilities in a goal, without free variables of binders. -/
private def quantities (e : Expr) : MetaM (Array Expr) := do
  let candidates := subterms e fun e ↦ !e.hasLooseBVars &&
    (e.isAppOfArity ``MeasureTheory.Measure.real 4 || e.isAppOfArity ``DFunLike.coe 6)
  candidates.filterM fun e ↦ return (← quantity? e).isSome

/-- Whether a measure is a law with registered tails, or a law of two values. -/
private def isLaw (measure : Expr) : MetaM Bool := do
  if measure.isAppOf ``ProbabilityTheory.bernoulliMeasure then return true
  try hasTails measure catch _ => return false

/-- Whether some hypothesis gives the law of a random variable for the measure. -/
private def hasRandom (measure : Expr) : MetaM Bool := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let (``ProbabilityTheory.HasLaw, arguments) := decl.type.getForallBody.getAppFnArgs then
      if arguments.back?.any fun P ↦ P == measure || P.isBVar then return true
  return false

/-- Whether a proposition is a relation between real numbers, or a conjunction of such. -/
private partial def isRelation (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``And, #[p, q]) => isRelation p && isRelation q
  | (``Eq, #[type, _, _]) | (``Ne, #[type, _, _]) => type.isConstOf ``Real
  | (``LT.lt, #[type, _, _, _]) | (``LE.le, #[type, _, _, _])
  | (``GT.gt, #[type, _, _, _]) | (``GE.ge, #[type, _, _, _]) => type.isConstOf ``Real
  | _ => false

/-- The goal predicate of `route`. -/
def isProbabilityGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    unless isRelation body do return false
    let found ← quantities body
    if found.isEmpty then return false
    found.allM fun e ↦ do
      let some (measure, _) ← quantity? e | return false
      isLaw measure <||> hasRandom measure

/-! ## Values -/

/-- The rules that write a membership as a proposition about the element. -/
private def membershipRules : Array Name := #[``Set.mem_ofPred_eq, ``Set.mem_Iio, ``Set.mem_Iic,
  ``Set.mem_Ioi, ``Set.mem_Ici, ``Set.mem_Ioo, ``Set.mem_Ioc, ``Set.mem_Ico, ``Set.mem_Icc,
  ``Set.mem_inter_iff, ``Set.mem_union, ``Set.mem_compl_iff, ``Set.mem_sdiff,
  ``Set.mem_singleton_iff, ``Set.mem_insert_iff, ``Set.mem_preimage, ``Set.mem_univ,
  ``Set.mem_empty_iff_false, ``Pi.add_apply, ``Pi.sub_apply, ``Pi.mul_apply, ``Pi.neg_apply,
  ``Function.comp_apply]

/-- The event of a set, `fun x ↦ p x`, and the proof of `s = {x | p x}`. -/
private def eventOf (s : Expr) : MetaM (Expr × Expr) := do
  let some space := (← whnfR (← inferType s)).getAppArgs[0]? | throwError "expected a set"
  let mut theorems : SimpTheorems := {}
  for rule in membershipRules do theorems ← theorems.addConst rule
  let context ← Simp.mkContext {} (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  withLocalDeclD `x space fun x ↦ do
    let member ← mkAppM ``Membership.mem #[s, x]
    let result := (← simp member context).1
    let event ← mkLambdaFVars #[x] result.expr
    let set ← Probability.eventSet event
    let same ← mkExpectedTypeHint (← mkAppM ``iff_of_eq #[← result.getProof])
      (← mkAppM ``Iff #[member, ← mkAppM ``Membership.mem #[set, x]])
    return (event, ← mkAppM ``Set.ext #[← mkLambdaFVars #[x] same])

/-- A probability with its value. -/
structure Value where
  /-- The probability as it is written in the goal. -/
  term : Expr
  /-- The value of the closed form, with the proof of `term = value`. -/
  closed : Expr × Expr
  /-- The value without parameters as a sum that can be enclosed, with the proof of
  `term = value`. -/
  enclosed? : Option (Enclosed × Expr)
  deriving Inhabited

/-- The event `p (X ω)` for a random variable `X` with a law in the hypotheses, as an event for its
law: the variable, the law, the proof of `HasLaw`, and the event. -/
private def randomEvent (measure event : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  lambdaTelescope event fun ωs body ↦ do
    let ω := ωs[0]!
    let candidates := subterms body fun e ↦ match e with
      | .app f a => a == ω && !ω.occurs f
      | _ => false
    for point in candidates do
      let random := point.appFn!
      let some (law, proof) ← lawOf? measure random | continue
      let some space := (← whnfR (← inferType law)).getAppArgs[0]? | continue
      let event? ← withLocalDeclD `x space fun x ↦ do
        let body := body.replace fun e ↦ if e == point then some x else none
        if ω.occurs body then return none
        return some (← mkLambdaFVars #[x] body)
      if let some event := event? then return (random, law, proof, event)
    throwError "no hypothesis gives the law of a random variable X such that{indentExpr body}\nis \
      an event about X"

/-- The value of a probability in the goal. -/
def valueOf (term : Expr) : MetaM Value := do
  let some (measure, set) ← quantity? term | throwError "internal error: a probability"
  let (event, same) ← eventOf set
  let (result, forms) ← withoutConditions fun unmet ↦ do
    if ← isLaw measure then
      let result ← Probability.probability unmet measure event
      return (result, ← result.forms unmet)
    let (random, law, proof, event) ← randomEvent measure event
    let result ← Probability.probability unmet law event
    let forms ← result.forms unmet
    return (← result.comp random measure proof, forms)
  -- `term = μ.real s = μ.real {x | p x} = value`
  let first ← if term.isAppOf ``MeasureTheory.Measure.real then mkEqRefl term
    else do
      let probabilityType ← mkAppM ``MeasureTheory.IsProbabilityMeasure #[measure]
      let some _ ← synthInstance? probabilityType
        | throwError "no instance says that{indentExpr measure}\nis a probability measure"
      let some x := term.getAppArgs.back? | throwError "internal error: a distribution function"
      mkAppM ``ProbabilityTheory.cdf_eq_real #[measure, x]
  let motive ← withLocalDeclD `s (← inferType set) fun s ↦ do
    mkLambdaFVars #[s] (← mkAppM ``MeasureTheory.Measure.real #[measure, s])
  let start ← mkEqTrans first (← mkExpectedTypeHint
    (← mkEqTrans (← mkCongrArg motive same) result.proof)
    (← mkEq (motive.beta #[set]) result.value))
  let equation (form : Expr × Expr) : MetaM Expr := do
    mkExpectedTypeHint (← mkEqTrans start form.2) (← mkEq term form.1)
  let enclosed? ← match ← Enclosed.read? forms.special.1 with
    | some enclosed => pure (some (enclosed, ← equation forms.special))
    | none => pure none
  return { term, closed := (forms.closed.1, ← equation forms.closed), enclosed? }

/-- Bounds of a probability with `digits` digits, or its rational value. -/
def Value.known? (value : Value) (digits : ℕ) : MetaM (Option Known) := do
  if (← Expectation.rational? value.closed.1).isSome then
    return some { term := value.term, facts := #[value.closed.2], exact := true }
  let some (enclosed, equation) := value.enclosed? | return none
  let bits := digits * 10 / 3 + 6
  let .ok I := enclosed.at bits | return none
  let (lo, hi) := (← Stability.rationalTerm I.lo, ← Stability.rationalTerm I.hi)
  let statement (e : Expr) : MetaM Expr := do
    mkAppM ``And #[← mkAppM ``LE.le #[lo, e], ← mkAppM ``LE.le #[e, hi]]
  let proof ← enclosed.prove bits statement (← `(tactic| (constructor <;> linarith)))
  let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do mkLambdaFVars #[x] (← statement x)
  let proof ← mkExpectedTypeHint (← mkEqMPR (← mkCongrArg motive equation) proof)
    (← statement value.term)
  return some { term := value.term, exact := false
                facts := #[← mkAppM ``And.left #[proof], ← mkAppM ``And.right #[proof]] }

/-- Prove a relation after terms are replaced by their values: `values` has the terms and the proofs
of `term = value`, and `what` names the terms in the message. -/
def proveByValues (values : Array (Expr × Expr)) (what : String) (goal : Expr) : MetaM Expr := do
  let whole ← mkFreshExprSyntheticOpaqueMVar goal
  let mut current := whole.mvarId!
  let further := (← Probability.errorFunctionEquations (← IO.mkRef #[]) goal).map
    fun (a, _, equation) ↦ (a, equation)
  for (a, equation) in values ++ further do
    let target ← instantiateMVars (← current.getType)
    unless (target.find? (· == a)).isSome do continue
    let rewritten ← current.rewrite target equation
    current ← current.replaceTargetEq rewritten.eNew rewritten.eqProof
  let target ← instantiateMVars (← current.getType)
  try closeValues current
  catch _ =>
    if let some proof ← prove? target (← `(tactic| first | bound | cas)) then
      current.assign proof
      return ← instantiateMVars whole
    throwError "the values of the {what} give\
      {indentExpr target}\nwhich does not follow from the hypotheses by algebra"
  instantiateMVars whole

/-- The numbers of digits that the route tries. -/
def precisions : List ℕ := [12, 40, 120, 360]

/-- The route of bare `cas` for probabilities, registered under `probability`. -/
@[cas_route probability (priority := 1250) (goal := isProbabilityGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let (_, goal) ← (← getMainGoal).introNP
    (← instantiateMVars (← (← getMainGoal).getType)).getNumHeadForalls
  replaceMainGoal [goal]
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    try
      let values ← (← quantities target).mapM fun e ↦ (valueOf e : MetaM _)
      runWithDigits "probability" target precisions fun digits ↦ do
        let known ← values.filterMapM fun value ↦ (value.known? digits : MetaM _)
        settle known target digits "probabilities" fun goal ↦ do
          let used := values.filter fun value ↦ (goal.find? (· == value.term)).isSome
          let enclosed := used.all fun value ↦ known.any (·.term == value.term)
          if enclosed && !goal.isAppOf ``Eq then return none
          let proof? ← try
              let values := used.map fun value ↦ (value.term, value.closed.2)
              some <$> (proveByValues values "probabilities" goal : MetaM _)
            catch error => if enclosed then pure none else throw error
          return proof?.map .proof
    catch error =>
      if Tactic.CommandShapes.isRefutation error then throw error
      throwError "cas probability route: {error.toMessageData}"
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``CAS.Probability.HasTail }

end CAS.Command.ProbabilityGoals
