/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Expectation
public import CAS.Tactic.Syntax
public import Mathlib.Probability.Moments.Basic
public meta import CAS.Command.Expectation
public meta import CAS.Tactic.RouteRegistry

/-!
# Expectations in a proof

Bare `cas` proves equations and inequalities between real numbers that contain expectations
`∫ ω, f ω ∂P`, `Var[f; P]`, `cov[f, g; P]`, `moment X k P`, `centralMoment X k P`, `mgf X P t` and
`cgf X P t`, and it proves `Integrable f P`. The measure `P` is a law with registered moments, or
the measure of a probability space with random variables whose laws are hypotheses
`HasLaw X μ P`. The route `route` is registered under `expectation`.

## Implementation notes

The quantities of the goal are replaced by their values, the inner ones first, and what remains is
an equation or an inequality between rational functions and exponentials. For several random
variables in one function the hypotheses must contain their independence: `IndepFun X Y P`, or
`iIndepFun F P` for a family `F` that has the variables as members. The conditions of the formulas
must follow from the hypotheses.
-/

public meta section

namespace CAS.Command.ExpectationGoals

open Lean Elab Tactic Meta
open CAS.Command.Expectation

/-! ## Quantities in a goal -/

/-- The measure and the functions of `∫ ω, f ω ∂P`, `Var[f; P]` or `cov[f, g; P]`. -/
private def quantity? (e : Expr) : Option (Expr × Array Expr) :=
  match e.getAppFnArgs with
  | (``MeasureTheory.integral, #[_, space, _, _, _, μ, f]) =>
      if space.isConstOf ``Real then some (μ, #[f]) else none
  | (``ProbabilityTheory.variance, #[_, _, f, μ]) => some (μ, #[f])
  | (``ProbabilityTheory.covariance, #[_, _, f, g, μ]) => some (μ, #[f, g])
  | _ => none

/-- Unfold the moments and the generating functions to expectations. -/
private def unfoldMoments (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e ↦ do
    let names := #[``ProbabilityTheory.moment, ``ProbabilityTheory.centralMoment,
      ``ProbabilityTheory.mgf, ``ProbabilityTheory.cgf]
    unless names.any e.isAppOf do return .continue
    match ← delta? e names.contains with
    | some e => return .visit e.headBeta
    | none => return .continue)

/-- The first quantity of a term without variables of the binders around it and without a further
quantity inside. -/
private partial def innermost? (e : Expr) : Option Expr :=
  let children : List Expr := match e with
    | .app f a => [f, a]
    | .lam _ t b _ | .forallE _ t b _ => [t, b]
    | .letE _ t v b _ => [t, v, b]
    | .mdata _ e | .proj _ _ e => [e]
    | _ => []
  match children.findSome? innermost? with
  | some e => some e
  | none => if (quantity? e).isSome && !e.hasLooseBVars then some e else none

/-- The hypotheses `HasLaw X μ P` for the measure `P` that apply to the function `X`: the law and
the proof. -/
def lawOf? (measure random : Expr) : MetaM (Option (Expr × Expr)) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let found ← withNewMCtxDepth do
      let (arguments, _, conclusion) ← forallMetaTelescope (← instantiateMVars decl.type)
      let (``ProbabilityTheory.HasLaw, #[_, _, _, _, X, law, P]) := conclusion.getAppFnArgs
        | return none
      unless ← withReducible (isDefEq P measure <&&> isDefEq X.eta random.eta) do return none
      let proof ← instantiateMVars (mkAppN decl.toExpr arguments)
      if proof.hasExprMVar then return none
      return some (← instantiateMVars law, proof)
    if found.isSome then return found
  return none

/-- Whether expectations under a measure can be found: it is a law with registered moments, or some
hypothesis gives a law of a random variable. -/
private def isReadable (measure : Expr) : MetaM Bool := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let conclusion := decl.type.getForallBody
    if let (``ProbabilityTheory.HasLaw, arguments) := conclusion.getAppFnArgs then
      if arguments.back? == some measure then return true
      if arguments.back?.any (·.isBVar) then return true
  try isKnownLaw (← realLaw measure) catch _ => return false

/-- The goal predicate of `route`. -/
def isExpectationGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    let body := body.consumeMData
    if let (``MeasureTheory.Integrable, arguments) := body.getAppFnArgs then
      let some measure := arguments.back? | return false
      return ← isReadable measure
    let relation := match body.getAppFnArgs with
      | (``Eq, #[type, _, _]) | (``Ne, #[type, _, _]) => type.isConstOf ``Real
      | (``LT.lt, #[type, _, _, _]) | (``LE.le, #[type, _, _, _]) => type.isConstOf ``Real
      | _ => false
    unless relation do return false
    let names := #[``MeasureTheory.integral, ``ProbabilityTheory.variance,
      ``ProbabilityTheory.covariance, ``ProbabilityTheory.moment,
      ``ProbabilityTheory.centralMoment, ``ProbabilityTheory.mgf, ``ProbabilityTheory.cgf]
    unless (body.find? fun e ↦ names.any e.isConstOf).isSome do return false
    let some quantity := innermost? (← unfoldMoments body) | return false
    let some (measure, _) := quantity? quantity | return false
    isReadable measure

/-! ## Random variables -/

/-- The rules that evaluate a function at a point. -/
private def pointRules : Array Name := #[``Pi.pow_apply, ``Pi.add_apply, ``Pi.sub_apply,
  ``Pi.mul_apply, ``Pi.div_apply, ``Pi.neg_apply, ``Pi.inv_apply, ``Pi.smul_apply, ``Pi.one_apply,
  ``Pi.zero_apply, ``smul_eq_mul, ``Function.comp_apply, ``id_eq, ``Finset.sum_apply,
  ``Finset.prod_apply, ``Fin.sum_univ_succ, ``Fin.sum_univ_zero, ``Fin.prod_univ_succ,
  ``Fin.prod_univ_zero, ``Fin.succ_zero_eq_one, ``Fin.succ_one_eq_two, ``add_zero, ``mul_one,
  ``Nat.cast_add, ``Nat.cast_mul, ``Nat.cast_pow, ``Nat.cast_ofNat, ``Nat.cast_one]

/-- A function written with its value at a point, and a proof that it is equal to the given one. -/
private def pointwise (f : Expr) : MetaM (Expr × Expr) := do
  let .forallE _ space _ _ ← whnf (← inferType f) | throwError "expected a function"
  let mut theorems : SimpTheorems := {}
  for rule in pointRules do theorems ← theorems.addConst rule
  let context ← Simp.mkContext {} (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  withLocalDeclD `ω space fun ω ↦ do
    let result := (← simp (f.beta #[ω]) context (simprocs := #[← Simp.getSimprocs])).1
    let f' ← mkLambdaFVars #[ω] result.expr
    let proof ← mkFunExt (← mkLambdaFVars #[ω] (← result.getProof))
    return (f', ← mkExpectedTypeHint proof (← mkEq f f'))

/-- A random variable that occurs in functions, with its law on the real numbers. -/
private structure Random where
  /-- The variable, a function on the probability space. -/
  function : Expr
  /-- The law. -/
  law : Expr
  /-- The proof of `HasLaw`. -/
  proof : Expr
  deriving Inhabited

/-- The random variables in the value of a function at `ω`: the subterms `X ω`, or `(X ω : ℝ)` for a
variable in `ℕ` or `ℤ`, where a hypothesis gives the law of `X`. -/
private partial def randomsOf (measure ω : Expr) (e : Expr) (found : Array Random) :
    MetaM (Array Random) := do
  let e := e.consumeMData
  unless ω.occurs e do return found
  let point := match e.getAppFnArgs with
    | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) => (a, true)
    | _ => (e, false)
  if let (.app f x, isCast) := point then
    if x == ω && !ω.occurs f then
      if let some (law, proof) ← lawOf? measure f then
        let function ← mkLambdaFVars #[ω] e
        if found.any (·.function == function) then return found
        unless isCast do return found.push { function, law, proof }
        let law' ← realLaw law
        let some space := (← whnfR (← inferType law)).getAppArgs[0]? | return found
        let cast ← withLocalDeclD `k space fun k ↦ do
          mkLambdaFVars #[k] (e.replace fun a ↦ if a == .app f x then some k else none)
        let measurable ← mkAppM ``measurable_of_countable #[cast]
        let first ← mkAppM ``ProbabilityTheory.hasLaw_map
          #[← mkAppOptM ``Measurable.aemeasurable
            #[none, none, none, none, none, some law, some measurable]]
        let proof ← mkExpectedTypeHint (← mkAppM ``ProbabilityTheory.HasLaw.comp #[first, proof])
          (← mkAppM ``ProbabilityTheory.HasLaw #[function, law', measure])
        return found.push { function, law := law', proof }
  match e with
  | .app f a => randomsOf measure ω a (← randomsOf measure ω f found)
  | _ => return found

/-- The conjuncts of a statement with their proofs. -/
partial def conjuncts (statement proof : Expr) : MetaM (Array (Expr × Expr)) := do
  let (``And, #[p, q]) := statement.getAppFnArgs | return #[(statement, proof)]
  return (← conjuncts p (← mkAppM ``And.left #[proof])) ++
    (← conjuncts q (← mkAppM ``And.right #[proof]))

/-- Run a search whose conditions must follow from the hypotheses. -/
def withoutConditions {α : Type} (action : Unmet → MetaM α) : MetaM α := do
  let unmet ← IO.mkRef #[]
  let result ← try Sum.inl <$> action unmet catch error => pure (Sum.inr error)
  let missing ← unmet.get
  unless missing.isEmpty do
    let conditions ← missing.mapM fun c ↦ do CAS.Command.renderProp (← tidyCondition c)
    throwError "the hypotheses do not give {", ".intercalate conditions.toList.eraseDups}"
  match result with
  | .inl value => return value
  | .inr error => throw error

/-- A proof of `iIndepFun ![X, Y, …] P` from the hypotheses. -/
private def independence (measure : Expr) (randoms : Array Random) : MetaM Expr := do
  let total : MetaM Expr := do
    let X := randoms[0]!
    return (← (← withoutConditions (totalMass · (.identity X.law))).comp X.function X.proof).proof
  let functions := randoms.map (·.function.eta)
  let family ← Tactic.RealExpression.vectorLiteral (← inferType functions[0]!) functions
  let goal ← mkAppM ``ProbabilityTheory.iIndepFun #[family, measure]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    match type.getAppFnArgs with
    | (``ProbabilityTheory.IndepFun, arguments) =>
        unless arguments.back? == some measure && randoms.size = 2 do continue
        let pairs := #[decl.toExpr, ← mkAppM ``ProbabilityTheory.IndepFun.symm #[decl.toExpr]]
        for proof in pairs do
          let wanted ← mkAppM ``ProbabilityTheory.IndepFun
            #[functions[0]!, functions[1]!, measure]
          if ← withReducible <| isDefEq (← inferType proof) wanted then
            return ← mkAppM ``Probability.iIndepFun_pair #[← total, proof]
    | (``ProbabilityTheory.iIndepFun, arguments) =>
        unless arguments.back? == some measure do continue
        if ← withReducible <| isDefEq type goal then return decl.toExpr
        let some F := arguments[arguments.size - 2]? | continue
        let .forallE _ index _ _ ← whnf (← inferType F) | continue
        -- The members of the family that are the variables.
        let entries := (Tactic.RealExpression.vectorEntries? F).getD []
        let members ← functions.mapM fun X ↦ do
          if let .app F' i := X then
            if ← withReducible <| isDefEq F F' then return some i
          for (entry, i) in entries.zipIdx do
            if ← withReducible <| isDefEq entry.eta X then return some (← mkNumeral index i)
          return none
        let some members := members.mapM id | continue
        let indices ← Tactic.RealExpression.vectorLiteral index members
        let injective ← mkAppM ``Function.Injective #[indices]
        let some hinjective ← prove? injective (← `(tactic| first
            | decide
            | (intro i j; fin_cases i <;> fin_cases j <;> simp_all))) | continue
        let proof ← mkAppM ``ProbabilityTheory.iIndepFun.precomp #[hinjective, decl.toExpr]
        let some F := (← inferType proof).getAppArgs[(← inferType proof).getAppNumArgs - 2]?
          | continue
        let some equation ← prove? (← mkEq F family)
          (← `(tactic| (funext i; fin_cases i <;> rfl))) | continue
        let motive ← withLocalDeclD `F (← inferType family) fun F ↦ do
          mkLambdaFVars #[F] (← mkAppM ``ProbabilityTheory.iIndepFun #[F, measure])
        return ← mkEqMP (← mkCongrArg motive equation) proof
    | _ => continue
  let names ← functions.mapM fun X ↦ return m!"{X}"
  throwError "the function depends on {MessageData.joinSep names.toList ", "}, and no hypothesis \
    says that they are independent"

/-! ## Values -/

/-- Functions on a probability space as functions of real random variables: the source of the
variables, the functions of their values, and a map from the solutions to those for the measure. -/
private structure Reading where
  /-- The random variables. -/
  source : Source
  /-- The functions. -/
  functions : Array (Array Expr → MetaM Expr)
  /-- Transport a solution to the probability space. -/
  transport : Solution → MetaM Solution

/-- Read functions, given with their values at a point, under a measure. -/
private def readFunctions (measure : Expr) (functions : Array Expr) : MetaM Reading := do
  let space := functions[0]!.bindingDomain!
  withLocalDeclD `ω space fun ω ↦ do
    let bodies := functions.map (·.beta #[ω])
    let abstractOver (points : Array Expr) : MetaM (Array (Array Expr → MetaM Expr)) := do
      let real := mkConst ``Real
      withLocalDeclsD (points.map fun _ ↦ (`x, fun _ ↦ pure real)) fun xs ↦
        bodies.mapM fun body ↦ do
          let body := body.replace fun a ↦ (points.idxOf? a).bind (xs[·]?)
          if ω.occurs body then
            throwError "the function{indentExpr body}\nhas a part that is not a function of \
              random variables with known laws"
          let function ← mkLambdaFVars xs body
          return fun values ↦ return function.beta values
    if ← (try isKnownLaw (← realLaw measure) catch _ => return false) then
      if space.isConstOf ``Real then
        return { source := .identity measure, functions := ← abstractOver #[ω], transport := pure }
      let law ← realLaw measure
      let some cast := law.getAppArgs[4]? | throwError "internal error: expected an image measure"
      let measurable ← mkAppM ``measurable_of_countable #[cast]
      let hasLaw ← mkAppM ``ProbabilityTheory.hasLaw_map
        #[← mkAppOptM ``Measurable.aemeasurable
          #[none, none, none, none, none, some measure, some measurable]]
      return {
        source := .identity law
        functions := ← abstractOver #[(mkApp cast ω).headBeta]
        transport := (·.comp cast hasLaw) }
    let mut randoms := #[]
    for body in bodies do randoms ← randomsOf measure ω body randoms
    -- A constant is a function of any random variable.
    if randoms.isEmpty then
      for decl in ← getLCtx do
        if let (``ProbabilityTheory.HasLaw, #[_, _, _, _, X, _, P]) := decl.type.getAppFnArgs then
          if P == measure && randoms.isEmpty then
            randoms ← randomsOf measure ω (mkApp X ω) randoms
    let functions ← abstractOver (randoms.map (·.function.beta #[ω]))
    match randoms with
    | #[] => throwError "no hypothesis gives the law of a random variable in{indentExpr bodies[0]!}"
    | #[X] =>
        return { source := .identity X.law, functions, transport := (·.comp X.function X.proof) }
    | _ =>
        let independence ← independence measure randoms
        return {
          source := .independent measure (randoms.map (·.function.eta)) independence
            (randoms.map (·.law)) (randoms.map (·.proof))
          functions, transport := pure }

/-- The value of a quantity: a term, and the proof that the quantity is equal to it. -/
def valueOf (e : Expr) : MetaM (Expr × Expr) := do
  let some (measure, functions) := quantity? e | throwError "internal error: a quantity"
  let forms ← functions.mapM pointwise
  let reading ← readFunctions measure (forms.map (·.1))
  let f := reading.functions[0]!
  let (quantity, left) ← match e.getAppFnArgs.1, reading.functions[1]? with
    | ``MeasureTheory.integral, _ =>
        pure (Quantity.expectation f, ← mkAppM ``MeasureTheory.integral #[measure, forms[0]!.1])
    | ``ProbabilityTheory.variance, _ =>
        pure (.variance f, ← mkAppM ``ProbabilityTheory.variance #[forms[0]!.1, measure])
    | _, some g => pure (.covariance f g,
        ← mkAppM ``ProbabilityTheory.covariance #[forms[0]!.1, forms[1]!.1, measure])
    | _, none => throwError "internal error: a covariance"
  let value ← withoutConditions fun unmet ↦ do
    let solutions ← quantity.solutions unmet reading.source
    let simplified ← quantity.simplify unmet solutions
    quantity.valueOf (← solutions.mapM reading.transport) simplified
  -- The quantity of the functions as they are written.
  let mut proof ← mkEqRefl e
  let mut current := e
  for f in functions, (f', equation) in forms do
    let arguments := current.getAppArgs
    let some i := arguments.findIdx? (· == f) | throwError "internal error: a function"
    let next := mkAppN current.getAppFn (arguments.set! i f')
    let motive ← withLocalDeclD `f (← inferType f) fun x ↦
      mkLambdaFVars #[x] (mkAppN current.getAppFn (arguments.set! i x))
    proof ← mkEqTrans proof
      (← mkExpectedTypeHint (← mkCongrArg motive equation) (← mkEq current next))
    current := next
  let last ← mkExpectedTypeHint value.proof (← mkEq left value.value)
  return (value.value, ← mkEqTrans proof last)

/-- A proof of `Integrable f P`. -/
def integrableProof (target : Expr) : MetaM Expr := do
  let (``MeasureTheory.Integrable, arguments) := target.getAppFnArgs
    | throwError "expected Integrable f P"
  let some measure := arguments.back? | throwError "expected Integrable f P"
  let some f := arguments[arguments.size - 2]? | throwError "expected Integrable f P"
  let (f', equation) ← pointwise f
  let reading ← readFunctions measure #[f']
  let solution ← withoutConditions fun unmet ↦ do
    reading.transport (← solve unmet reading.source reading.functions[0]!)
  let proof ← mkExpectedTypeHint
    (← mkAppM ``Probability.HasExpectation.integrable #[solution.proof])
    (← mkAppM ``MeasureTheory.Integrable #[f', measure])
  let motive ← withLocalDeclD `f (← inferType f) fun x ↦ do
    mkLambdaFVars #[x] (← mkAppM ``MeasureTheory.Integrable #[x, measure])
  mkEqMPR (← mkCongrArg motive equation) proof

/-- Close a goal without expectations. -/
def closeValues (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  if let some (_, a, b) := target.eq? then
    if ← withReducible <| isDefEq a b then
      goal.assign (← mkEqRefl a)
      return
    let saved ← saveState
    try
      let (value, proof) ← withoutConditions (simplifyValue · (← mkAppM ``HSub.hSub #[a, b]))
      if value.nat? = some 0 then
        goal.assign (← mkAppM ``eq_of_sub_eq_zero #[proof])
        return
    catch _ => pure ()
    saved.restore
  let some proof ← prove? target (← `(tactic| first
      | (norm_num; done)
      | positivity
      | linarith
      | (push_cast; ring1)
      | (field_simp; done)
      | (field_simp; ring1)
      | nlinarith))
    | throwError "the values of the expectations give{indentExpr target}\nwhich does not follow \
        from the hypotheses by algebra"
  goal.assign proof

/-- The route of bare `cas` for expectations, registered under `expectation`. -/
@[cas_route expectation (priority := 1250) (goal := isExpectationGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  goal.withContext do
    try
      let target ← instantiateMVars (← goal.getType)
      if target.isAppOf ``MeasureTheory.Integrable then
        goal.assign (← mkExpectedTypeHint (← integrableProof target) target)
      else
        let mut current ← goal.change (← unfoldMoments target)
        for _ in [0:64] do
          let target ← instantiateMVars (← current.getType)
          let some quantity := innermost? target | break
          let (_, proof) ← valueOf quantity
          let rewritten ← current.rewrite target proof
          current ← current.replaceTargetEq rewritten.eNew rewritten.eqProof
        closeValues current
    catch error => throwError "cas expectation route: {error.toMessageData}"
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Probability.HasExpectation.prod }

end CAS.Command.ExpectationGoals
