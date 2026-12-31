/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.EliminateGoals
public import CAS.Command.ExpectationGoals
public import CAS.Command.Fit
public import CAS.Command.LeastSquares
public import CAS.Tactic.Syntax
public meta import CAS.Command.EliminateGoals
public meta import CAS.Command.ExpectationGoals
public meta import CAS.Command.Fit
public meta import CAS.Command.LeastSquares
public meta import CAS.Tactic.RouteRegistry

/-!
# Minima of quadratic functions in a proof

Bare `cas` proves the theorems of `#cas [minimize x y]`, `#cas [fit a b, …]` and
`#cas [leastSquares]`:

* `m ≤ J ∧ (J = m ↔ x = s ∧ y = t)`, the equivalence alone, or the same with `J ≤ m`, for a
  quadratic function `J` of `x`, `y`, …, a mean of squares over a list, an interval or a law, or the
  square `(A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)`;
* `∀ B, ∃ x y, J < B` for a function that is unbounded below;
* the theorems for linear inequalities `C` between the unknowns:
  `(∀ x y, C → m ≤ J ∧ (J = m ↔ p)) ∧ ∃ x y, C ∧ J = m` with `p` in any order of its parts, each
  part alone, the theorem that an infimum is not attained, `∀ x y, C → False`, and conjunctions of
  these for several cases of the parameters;
* inequalities `a ≤ b` and `a < b` between functions whose difference is quadratic in several
  variables, under linear equations and inequalities between them.

The last one belongs to the route `quadratic`, the others to the route `extremum`.

## Implementation notes

The route finds the minimum again and compares it with the statement, so a wrong statement is
refused with the right values. When it is wrong at one of the points that were found, `cas` proves
its negation there (`counterexample?`) and says that the goal is false. In an inequality the
variables that occur in inequalities between the hypotheses can be parameters. The minimum of
`b - a` is then a function of them, and its sign has to follow from the hypotheses. When this
fails, the linear hypotheses are read as constraints, and `unknownSets` chooses the parameters.
-/

@[expose] public section

namespace CAS.Command.QuadraticGoals

open CAS.Analysis

/-- An inequality from the minimum of the difference. -/
theorem le_of_attainedWhen {a b m : ℝ} {p : Prop} (h : AttainedWhen (b - a) m p) (hm : 0 ≤ m) :
    a ≤ b :=
  sub_nonneg.mp (hm.trans h.1)

/-- A strict inequality from a positive minimum of the difference. -/
theorem lt_of_attainedWhen {a b m : ℝ} {p : Prop} (h : AttainedWhen (b - a) m p) (hm : 0 < m) :
    a < b :=
  sub_pos.mp (hm.trans_le h.1)

end CAS.Command.QuadraticGoals

end

public meta section

namespace CAS.Command.QuadraticGoals

open Lean Elab Tactic Meta
open CAS.Command.Expectation CAS.Command.Quadratic
open CAS.Command.EliminateGoals (realVariables)
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Tactic.CommandShapes (isRefutation refute)
open CAS.Tactic.RealExpression (matrixEntries? vectorEntries?)

/-- A proof of `¬ ∀ x …, target` over the locals `x …` of the context, from the values `point` for
some of them. The other real numbers are `0`. `fact` holds in the context and contradicts the
target at this point. -/
private def counterexample? (target fact : Expr) (point : Array (Expr × Expr)) :
    MetaM (Option Expr) := OptionT.run do
  let mut locals := #[]
  let mut values := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    guard !decl.isLet
    let type := (← instantiateMVars decl.type).replaceFVars locals values
    let value ← if let some (_, value) := point.find? (·.1 == decl.toExpr) then pure value
      else if ← isProp type then OptionT.mk (prove? type (← `(tactic| norm_num)))
      else if type.isConstOf ``Real then realNumeral 0
      else OptionT.mk (observing? (mkDefault type))
    guard !value.hasFVar
    locals := locals.push decl.toExpr
    values := values.push value
  let at' (e : Expr) : Expr := (e.replaceFVars locals values).headBeta
  let fact' := at' fact
  let contradiction ← mkArrow (at' target)
    (← mkArrow (at' (← instantiateMVars (← inferType fact))) (mkConst ``False))
  let contradiction ← OptionT.mk <| prove? contradiction (← `(tactic| (intro h h'; first
    | (norm_num at h; done)
    | (rw [h'.2.mpr (by norm_num)] at h; norm_num at h; done)
    | (rw [h.2.mpr (by norm_num)] at h'; norm_num at h'; done)
    | (rw [h.mpr (by norm_num)] at h'; norm_num at h'; done))))
  withLocalDeclD `h (← mkForallFVars locals target) fun h ↦ do
    mkLambdaFVars #[h] (mkApp2 contradiction (mkAppN h values) fact')

/-- Refuse a goal because of a proved `fact`. When it contradicts the goal at one of the `points`,
the goal is false, and `cas` tries no other route. -/
private def refuse {α : Type} (target fact : Expr) (points : List (Array (Expr × Expr)))
    (message : MessageData) : MetaM α := do
  let written := (← instantiateMVars (← inferType fact)).headBeta
  let written ← if written.isAppOf ``CAS.Analysis.AttainedWhen then
      pure ((← delta? written).getD written)
    else pure written
  let fact ← mkExpectedTypeHint fact written.headBeta
  for point in points do
    if let some negation ← counterexample? target fact point then
      refute "quadratic" target negation fact
  throwError message

/-- The value of a function that is a mean of squares, with the proof that it is equal to it. Any
other term is its own value. -/
private def evaluate (J : Expr) : MetaM (Expr × Expr) := do
  match J.getAppFnArgs with
  | (``MeasureTheory.integral, _) => ExpectationGoals.valueOf J
  | (``intervalIntegral, #[_, _, _, f, a, b, _]) =>
      let name := if let .lam name .. := f then name else `x
      let objective ← ExpectationGoals.withoutConditions fun unmet ↦
        Fit.integralOver unmet name a b fun values ↦ return f.beta values
      return (objective.value, objective.equation)
  | (``List.sum, #[_, _, _, list]) =>
      let (``List.map, #[_, _, f, points]) := list.getAppFnArgs | return (J, ← mkEqRefl J)
      let some (_, points) := points.listLit? | return (J, ← mkEqRefl J)
      let terms ← points.toArray.mapM fun point ↦
        Core.transform (f.beta #[point]) (post := fun e ↦ do
          match e.getAppFnArgs with
          | (``Prod.fst, #[_, _, p]) => return .done ((p.app4? ``Prod.mk).elim e (·.2.2.1))
          | (``Prod.snd, #[_, _, p]) => return .done ((p.app4? ``Prod.mk).elim e (·.2.2.2))
          | _ => return .done e)
      let objective ← Fit.sumOf J terms
      return (objective.value, objective.equation)
  | _ => return (J, ← mkEqRefl J)

/-- A proof of `a = b` for values that can contain functions of numbers. -/
private def equal? (a b : Expr) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq a b) then return some (← mkEqRefl a)
  let normal (e : Expr) : MetaM (Expr × Expr) := do
    let unmet ← IO.mkRef #[]
    let (value, proof) ← DefiniteIntegral.valuesAt unmet e
    let (value, proof') ← simplifyValue unmet value
    return (value, ← mkEqTrans proof proof')
  try
    let (a', ha) ← normal a
    let (b', hb) ← normal b
    let unmet ← IO.mkRef #[]
    let middle ← proveRational unmet a' b'
    return some (← mkEqTrans ha (← mkEqTrans middle (← mkEqSymm hb)))
  catch _ => prove? (← mkEq a b) (← `(tactic| cas))

/-- A statement about an extremum. -/
private structure Extremum where
  /-- The statement. -/
  statement : Expr
  /-- The function. -/
  function : Expr
  /-- Its minimum or maximum. -/
  value : Expr
  /-- The condition for the points where it is attained. -/
  condition : Expr
  /-- Whether it is a maximum, `none` when the statement is only the equivalence. -/
  maximum? : Option Bool

/-- Read `m ≤ J ∧ (J = m ↔ p)`, `J ≤ m ∧ (J = m ↔ p)` or `J = m ↔ p`. -/
private def extremum? (target : Expr) : Option Extremum := do
  let read (statement : Expr) : Option (Expr × Expr × Expr) := do
    let (equation, condition) ← statement.iff?
    let (type, function, value) ← equation.eq?
    guard (type.isConstOf ``Real)
    return (function, value, condition)
  match target.and? with
  | none =>
      let (function, value, condition) ← read target
      return { statement := target, function, value, condition, maximum? := none }
  | some (bound, statement) =>
      let (function, value, condition) ← read statement
      let (``LE.le, #[_, _, a, b]) := bound.getAppFnArgs | none
      if a == value && b == function then
        return { statement := target, function, value, condition, maximum? := some false }
      guard (a == function && b == value)
      return { statement := target, function, value, condition, maximum? := some true }

/-- The sides of `a ≤ b` or `a < b` between real numbers, and whether it is strict. -/
private def inequality? (target : Expr) : Option (Expr × Expr × Bool) :=
  match target.getAppFnArgs with
  | (``LE.le, #[type, _, a, b]) => if type.isConstOf ``Real then some (a, b, false) else none
  | (``GE.ge, #[type, _, a, b]) => if type.isConstOf ``Real then some (b, a, false) else none
  | (``LT.lt, #[type, _, a, b]) => if type.isConstOf ``Real then some (a, b, true) else none
  | (``GT.gt, #[type, _, a, b]) => if type.isConstOf ``Real then some (b, a, true) else none
  | _ => none

/-- The equations `x = s` of a conjunction. -/
private partial def equations? (condition : Expr) : Option (List (Expr × Expr)) :=
  match condition.and? with
  | some (p, q) => return (← equations? p) ++ (← equations? q)
  | none => do
      let (_, x, s) ← condition.eq?
      return [(x, s)]

/-- The equations of each part of a disjunction of conjunctions. -/
private partial def sets? (condition : Expr) : Option (List (List (Expr × Expr))) :=
  match condition.app2? ``Or with
  | some (p, q) => return (← sets? p) ++ (← sets? q)
  | none => if condition.isConstOf ``True then some [[]] else return [← equations? condition]

/-- The sides of an equation between real numbers. -/
private def realEquation? (target : Expr) : Option (Expr × Expr) := do
  let (real, a, b) ← target.eq?
  guard (real.isConstOf ``Real)
  return (a, b)

/-- The sides of an inequality between real numbers. -/
private def inequalitySides? (target : Expr) : Option (Expr × Expr) :=
  (inequality? target).map fun (a, b, _) ↦ (a, b)

/-- The hypotheses with the given kind of sides that mention one of the unknowns and are linear in
them. -/
private def linearHypotheses (sides? : Expr → Option (Expr × Expr)) (unknowns : Array Expr) :
    MetaM (Array Expr) := do
  let mut found := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let some (a, b) := sides? type | continue
    unless unknowns.any (·.occurs type) do continue
    if ← isLinearIn unknowns a <&&> isLinearIn unknowns b then found := found.push decl.toExpr
  return found

/-- The linear equations among the hypotheses that mention one of the unknowns. -/
private def constraintsOn : Array Expr → MetaM (Array Expr) := linearHypotheses realEquation?

/-- The linear inequalities among the hypotheses that mention one of the unknowns. -/
private def inequalitiesOn : Array Expr → MetaM (Array Expr) := linearHypotheses inequalitySides?

/-- A proof that a statement about an extremum follows from the one that was found, with the
values of the unknowns at the `points` of the one and of the other. -/
private def transfer (target : Extremum) (value proof : Expr) (condition : String)
    (points : List (Array (Expr × Expr))) (same? : MetaM (Option Expr)) : MetaM Expr := do
  let refuse (message : MessageData) : MetaM Expr :=
    refuse target.statement proof points message
  let some hvalue ← equal? value target.value
    | refuse m!"the \
        {if target.maximum? == some true then "maximum" else "minimum"} is {← renderTerm value}"
  let some hcondition ← same?
    | refuse m!"the value is attained exactly when {condition}"
  let motive ← withLocalDeclD `m (mkConst ``Real) fun m ↦
    withLocalDeclD `p (mkSort Level.zero) fun p ↦ do
      let bound ← mkAppM ``LE.le (if target.maximum? == some true then #[target.function, m]
        else #[m, target.function])
      mkLambdaFVars #[m, p] (mkAnd bound (mkIff (← mkEq target.function m) p))
  let equation ← mkAppM ``congrArg₂ #[motive, hvalue, ← mkAppM ``propext #[hcondition]]
  let whole ← mkEqMP equation proof
  if target.maximum?.isNone then mkAppM ``And.right #[whole] else return whole

/-- A proof that two conjunctions of equations are equivalent. -/
private def sameEquations? (found condition : Expr) (solution : Array (Expr × Expr)) :
    MetaM (Option Expr) := do
  let written := (equations? condition).getD []
  let matching := written.map (·.1) == (solution.map (·.1)).toList
  if matching then
    let mut proofs := []
    for (x, s) in solution, (_, t) in written do
      let some h ← equal? s t | return none
      let equality := mkApp2 (mkConst ``Eq [Level.one]) (mkConst ``Real) x
      proofs := proofs ++ [← mkAppM ``Iff.of_eq #[← mkCongrArg equality h]]
    let some last := proofs.getLast? | return none
    let proof ← proofs.dropLast.foldrM (init := last) fun p rest ↦ mkAppM ``and_congr #[p, rest]
    if ← isDefEq (← inferType proof) (mkIff found condition) then return some proof
  prove? (mkIff found condition) (← `(tactic|
    (constructor <;> (intro h; casesm* _ ∧ _; constructorm* _ ∧ _ <;>
      first | assumption | linarith))))

/-- A proof that two disjunctions of conjunctions of equations are equivalent. -/
private def sameSets? (found condition : Expr) (solutions : List (Array (Expr × Expr))) :
    MetaM (Option Expr) := do
  let rec pair (found condition : Expr) (solutions : List (Array (Expr × Expr))) :
      MetaM (Option Expr) := do
    match solutions, found.app2? ``Or, condition.app2? ``Or with
    | [solution], none, none => sameEquations? found condition solution
    | solution :: rest, some (p, q), some (p', q') => do
        let some first ← sameEquations? p p' solution | return none
        let some others ← pair q q' rest | return none
        mkAppM ``or_congr #[first, others]
    | _, _, _ => return none
  if let some proof ← pair found condition solutions then return some proof
  prove? (mkIff found condition) (← `(tactic|
    (constructor <;> (intro h; casesm* _ ∧ _, _ ∨ _ <;> subst_vars <;> first | trivial | simp))))

/-- A proof of a statement about the extremum of a function of real variables. The minimizers are
given by the equations of the sets `written`. -/
private def scalarProof (target : Extremum) (written : List (List (Expr × Expr))) :
    MetaM Expr := do
  let (J, equation) ← evaluate target.function
  let mut unknowns := #[]
  for (x, s) in written.flatten do
    unless x.isFVar do
      throwError "the condition has the equation {← renderProp (← mkEq x s)}, and it has to give \
        the values of variables, as in x = 1 ∧ y = 2"
    unless unknowns.contains x do unknowns := unknowns.push x
  -- The statement about the function as it is written, from the one about its value.
  let onWritten (maximize : Bool) (value found proof : Expr) : MetaM Expr := do
    let motive ← withLocalDeclD `J (mkConst ``Real) fun J ↦ do
      let bound ← mkAppM ``LE.le (if maximize then #[J, value] else #[value, J])
      mkLambdaFVars #[J] (mkAnd bound (mkIff (← mkEq J value) found))
    mkEqMPR (← mkCongrArg motive equation) proof
  let targetFor (maximize : Bool) : Extremum :=
    { target with maximum? := target.maximum?.map fun _ ↦ maximize }
  let points := written.map List.toArray
  let attempt (chosen : Array Expr) (inequalities : Array Expr) (maximize : Bool) :
      MetaM Expr := do
    let problem : Problem := {
      unknowns := chosen, objective := J, constraints := ← constraintsOn chosen, maximize }
    if inequalities.isEmpty then
      let .minimum value solution proof ← ExpectationGoals.withoutConditions (minimize · problem)
        | throwError "the function has no {problem.extremum}"
      let found := mkAndN (← solution.mapM fun (x, s) ↦ mkEq x s).toList
      let proof ← onWritten maximize value found proof
      transfer (targetFor maximize) value proof (← renderProp found) (solution :: points)
        (sameEquations? found target.condition solution)
    else
      match ← ExpectationGoals.withoutConditions (solveProgram · problem inequalities) with
      | .minimum value sets found proof _ =>
          let proof ← onWritten maximize value found (← mkExpectedTypeHint proof
            (← mkAppM ``And #[← mkAppM ``LE.le (if maximize then #[J, value] else #[value, J]),
              mkIff (← mkEq J value) found]))
          transfer (targetFor maximize) value proof (← renderProp found) (sets.toList ++ points)
            (sameSets? found target.condition sets.toList)
      | .infimum value .. => throwError "the function has no {problem.extremum}, and the bound \
          {← renderTerm value} is not attained"
      | .unbounded .. => throwError "the function has no {problem.extremum}"
      | .infeasible proof => mkAppOptM ``False.elim #[target.statement, proof]
  -- Without the inequalities, and then with them and with more of the variables as unknowns.
  let mut attempts := if written.length = 1 && !unknowns.isEmpty then #[(unknowns, #[])] else #[]
  let mut further := unknowns
  let mentioned ← realVariables J
  for more in [false, true] do
    if more then further := further ++ mentioned.filter (!further.contains ·)
    let inequalities ← inequalitiesOn further
    unless inequalities.isEmpty do attempts := attempts.push (further, inequalities)
  if attempts.isEmpty then throwError "the condition does not give the values of variables"
  let mut first? := none
  for (chosen, inequalities) in attempts do
    for maximize in (target.maximum?.map ([·])).getD [false, true] do
      let saved ← saveState
      try return ← attempt chosen inequalities maximize catch error =>
        if isRefutation error then throw error
        saved.restore
        -- The last error is about the problem with all hypotheses.
        first? := some error
  match first? with
  | some error => throw error
  | none => throwError "internal error: no attempt"

/-- A proof of a statement about the least squares solutions of a linear system. -/
private def vectorProof (target : Extremum) (x s : Expr) : MetaM Expr := do
  let read? : Option LeastSquares.System := do
    let (``dotProduct, arguments) := target.function.getAppFnArgs | none
    let (``HSub.hSub, #[_, _, _, _, product, vector]) := (← arguments.back?).getAppFnArgs | none
    let (``Matrix.mulVec, factors) := product.getAppFnArgs | none
    guard (factors.back? == some x)
    let matrix ← factors[factors.size - 2]?
    return { matrix, vector, rows := ← matrixEntries? matrix
             right := (← vectorEntries? vector).toArray }
  let some system := read?
    | throwError "for a vector the function has to be (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) with the \
        entries of A and b written out"
  let answer ← ExpectationGoals.withoutConditions (system.answer · x)
  let some found := answer.equation? | throwError "every vector attains the minimum"
  let some (_, _, literal) := found.eq? | throwError "internal error: an equation"
  let same? : MetaM (Option Expr) := do
    let (some entries, some written) := (vectorEntries? literal, vectorEntries? s) | return none
    unless entries.length = written.length do return none
    let mut proofs := []
    for a in entries, b in written do
      let some h ← equal? a b | return none
      proofs := proofs ++ [h]
    let empty ← mkEqRefl (← mkAppOptM ``Matrix.vecEmpty #[mkConst ``Real])
    let vector ← proofs.foldrM (init := empty) fun h rest ↦ do
      mkAppM ``congrArg₂ #[← withLocalDeclD `a (mkConst ``Real) fun a ↦ do
        let some (type, _, _) := (← instantiateMVars (← inferType rest)).eq? | throwError "vector"
        withLocalDeclD `v type fun v ↦ do
          mkLambdaFVars #[a, v] (← mkAppM ``Matrix.vecCons #[a, v]), h, rest]
    let equality := mkApp2 (mkConst ``Eq [Level.one]) (← inferType x) x
    return some (← mkAppM ``Iff.of_eq #[← mkCongrArg equality vector])
  transfer target answer.value answer.proof (← answer.output x) [#[(x, literal)], #[(x, s)]] same?

/-- Rewrite the value `m` in a proof of a statement `∃ x …, body m`. -/
private def withValue (unknowns : Array Expr) (body : Expr → MetaM Expr) (proof value m : Expr) :
    MetaM Expr := do
  let some equal ← equal? value m | throwError "the value is {← renderTerm value}"
  let motive ← withLocalDeclD `m (mkConst ``Real) fun m ↦ do
    let body ← body m
    mkLambdaFVars #[m] (← existsValues unknowns #[] body body).1
  mkEqMP (← mkCongrArg motive equal) proof

/-- A proof of `∃ x …, c ∧ … ∧ J < B` for all `B`, for a function that is unbounded below under the
constraints `c`, of `∃ x …, c ∧ … ∧ J < m + ε` for `0 < ε`, where `m` is the infimum, or of
`∃ x …, c ∧ … ∧ J = m`, where `m` is the minimum. -/
private partial def existenceProof (target : Expr) : MetaM Expr := do
  let rec read (e : Expr) (unknowns : Array Expr) : MetaM Expr := do
    if let (``Exists, #[_, predicate]) := e.getAppFnArgs then
      let .lam name type body _ := predicate | throwError "expected ∃ x y, J < B"
      return ← withLocalDeclD name type fun x ↦ read (body.instantiate1 x) (unknowns.push x)
    let mut equations := #[]
    let mut inequalities := #[]
    let mut body := e
    while body.isAppOfArity ``And 2 do
      let constraint := body.appFn!.appArg!
      if constraint.isEq then equations := equations.push constraint
      else inequalities := inequalities.push constraint
      body := body.appArg!
    let statements := (equations ++ inequalities).toList
    let named (constraints : Array Expr) := constraints.map fun c ↦ (`h, c)
    let solve {α : Type} [Inhabited α] (objective : Expr) (maximize : Bool)
        (k : Problem → Array Expr → MetaM α) : MetaM α :=
      withLocalDeclsDND (named equations) fun constraints ↦
        withLocalDeclsDND (named inequalities) fun inequalities ↦
          k { unknowns, objective, constraints, maximize } inequalities
    let program (problem : Problem) (inequalities : Array Expr) : MetaM ProgramResult :=
      ExpectationGoals.withoutConditions (solveProgram · problem inequalities)
    if let some (_, J, m) := body.eq? then
      let mut last? := none
      for maximize in [false, true] do
        let saved ← saveState
        try
          return ← solve J maximize fun problem inequalities ↦ do
            let .minimum value _ _ _ attained ← program problem inequalities
              | throwError "the function has no {problem.extremum}"
            let (_, _, proof) ← attained
            withValue unknowns (fun m ↦ return mkAndN (statements ++ [← mkEq J m]))
              proof value m
        catch error => saved.restore; last? := some error
      throw (last?.getD (.error .missing m!"no value"))
    let (``LT.lt, #[_, _, a, b]) := body.getAppFnArgs | throwError "expected ∃ x y, J < B"
    let isBound (B J : Expr) := B.isFVar && !unknowns.contains B && !B.occurs J
    if isBound b a || isBound a b then
      let maximize := !isBound b a
      let B := if maximize then a else b
      return ← solve (if maximize then b else a) maximize fun problem inequalities ↦ do
        if inequalities.isEmpty then
          match ← ExpectationGoals.withoutConditions (minimize · problem) with
          | .unbounded _ _ proof => return proof.beta #[B]
          | .minimum value .. =>
              throwError "the function has the {problem.extremum} {← renderTerm value}"
          | .infeasible _ => throwError "no values satisfy the constraints"
        else match ← program problem inequalities with
          | .unbounded _ _ _ proof => return proof.beta #[B]
          | .minimum value .. | .infimum value .. =>
              throwError "the function has the bound {← renderTerm value}"
          | .infeasible _ => throwError "no values satisfy the constraints"
    -- `J < m + ε`, or `m - ε < J`.
    let read? : Option (Expr × Expr × Expr × Bool) := match b.getAppFnArgs, a.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, m, e]), _ => if e.isFVar then some (a, m, e, false) else none
      | _, (``HSub.hSub, #[_, _, _, _, m, e]) => if e.isFVar then some (b, m, e, true) else none
      | _, _ => none
    let some (J, m, e, maximize) := read? | throwError "expected ∃ x y, J < B for all B"
    let some he ← findLocalDeclWithType? (← mkAppM ``LT.lt #[← realNumeral 0, e])
      | throwError "expected ε with 0 < ε"
    solve J maximize fun problem inequalities ↦ do
      let .infimum value _ approached ← program problem inequalities
        | throwError "the function has no infimum that is not attained"
      let (_, proof) ← approached
      withValue unknowns (fun m ↦ do
          let last ← if maximize then mkAppM ``LT.lt #[← mkAppM ``HSub.hSub #[m, e], J]
            else mkAppM ``LT.lt #[J, ← mkAppM ``HAdd.hAdd #[m, e]]
          return mkAndN (statements ++ [last]))
        (proof.beta #[e, mkFVar he]) value m
  let proof ← read target #[]
  mkExpectedTypeHint proof target

/-- A proof of `False` from linear inequalities among the hypotheses that contradict each other. -/
private def contradictionProof : MetaM Expr := do
  let mut unknowns := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if (inequality? type).isSome then
      unknowns := unknowns ++ (← realVariables type).filter (!unknowns.contains ·)
  let inequalities ← inequalitiesOn unknowns
  let problem : Problem :=
    { unknowns, objective := ← realNumeral 0, constraints := ← constraintsOn unknowns }
  let .infeasible proof ←
      ExpectationGoals.withoutConditions (solveProgram · problem inequalities)
    | throwError "the linear hypotheses do not contradict each other"
  return proof

/-- Whether a statement is one of those that the commands print. -/
private partial def isStatement (target : Expr) : MetaM Bool :=
  forallTelescope target.consumeMData fun binders body ↦ do
    let body := body.consumeMData
    if let some target := extremum? body then
      return (target.condition.app2? ``Or).isSome || target.condition.isConstOf ``True ||
        ((equations? target.condition).getD []).any (·.1.isFVar)
    if body.isConstOf ``False then
      return ← binders.anyM fun h ↦ return (inequality? (← instantiateMVars (← inferType h))).isSome
    if let some (p, q) := body.and? then
      return p.consumeMData.isForall && (← isStatement q)
    unless body.isAppOfArity ``Exists 2 do return false
    let mut body := body
    let mut constrained := false
    repeat
      if let (``Exists, #[type, .lam _ _ inner _]) := body.getAppFnArgs then
        unless type.isConstOf ``Real do return false
        body := inner
      else if let some (p, q) := body.and? then
        if (inequality? p).isSome then constrained := true
        body := q
      else break
    if body.isEq then return constrained
    let (``LT.lt, #[_, _, a, b]) := body.getAppFnArgs | return false
    return a.isFVar || b.isFVar || constrained

/-! ## Inequalities -/

/-- The goal predicate of `quadratic`: an inequality in two or more variables. -/
def isQuadraticGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  forallTelescope target.consumeMData fun _ body ↦ do
    let some (a, b, _) := inequality? body.consumeMData | return false
    return 1 < (← realVariables (← mkAppM ``Prod.mk #[a, b])).size

/-- The largest number of variables from which `unknownSets` chooses. -/
private def maxVariables : ℕ := 8

/-- The largest sets of the variables `names` in which the function has at most degree 2 and the
hypotheses about them are linear, and then the largest ones in which the function has at most
degree 2. The other variables are parameters. -/
private def unknownSets (function : Expr) (names : Array Expr) :
    MetaM (Array (Array Expr)) := do
  if maxVariables < names.size then return #[names]
  let mut terms := #[function]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if let some (a, b) := realEquation? type <|> inequalitySides? type then
      if names.any (·.occurs type) then terms := terms.push (← mkAppM ``HSub.hSub #[b, a])
  let (readings, atoms) ← readTerms #[] terms
  -- For each term the variables of its monomials, each variable as often as its degree.
  let mut monomials : Array (Array (Array ℕ)) := #[]
  for reading in readings do
    let r : Algebra.RatFun atoms.size ← overAtoms [] reading
    -- A variable of the denominator, or in an atom such as `√x`, cannot be an unknown.
    let degree (i : Fin atoms.size) (x : Expr) (k : ℕ) : ℕ :=
      if k = 0 then 0 else if atoms[i] == x then k else if x.occurs atoms[i] then 3 else 0
    let row (scale : ℕ) (m : Fin atoms.size → ℕ) : Array ℕ := names.map fun x ↦
      (List.finRange atoms.size).foldl (fun d i ↦ d + scale * degree i x (m i)) 0
    let above : List (Array ℕ) := r.num.map fun (_, m) ↦ row 1 m
    let below : List (Array ℕ) := r.den.map fun (_, m) ↦ row 3 m
    monomials := monomials.push (above ++ below).toArray
  let fits (bound : ℕ) (rows : Array (Array ℕ)) (set : List ℕ) : Bool :=
    rows.all fun row ↦ (set.map (row[·]!)).sum ≤ bound
  let subsets := (List.range names.size).sublists.mergeSort (fun a b ↦ b.length ≤ a.length)
  let mut chosen : Array (Array Expr) := #[]
  for linear in [true, false] do
    let mut largest : List (List ℕ) := []
    for set in subsets do
      if set.isEmpty || largest.any (fun other ↦ set.all other.contains) then continue
      if fits 2 monomials[0]! set && (!linear || monomials[1:].all (fits 1 · set)) then
        largest := largest ++ [set]
    for set in largest do
      let set := (set.map (names[·]!)).toArray
      unless chosen.contains set do chosen := chosen.push set
  return chosen

/-- A proof of `a ≤ b` or `a < b` under linear inequalities among the hypotheses. The variables
that the hypotheses connect with those of the sides are read too, and `unknownSets` chooses which of
them are unknowns. -/
private def constrainedProof (target a b : Expr) (strict : Bool) : MetaM Expr := do
  let difference ← mkAppM ``HSub.hSub #[b, a]
  let mut unknowns ← realVariables difference
  for _ in ← getLCtx do
    let connected ← (← inequalitiesOn unknowns).flatMapM fun h ↦ do
      realVariables (← instantiateMVars (← inferType h))
    let new := connected.filter (!unknowns.contains ·)
    if new.isEmpty then break
    unknowns := new.foldl (fun us x ↦ if us.contains x then us else us.push x) unknowns
  let zero ← realNumeral 0
  let sign (relation : Name) (value : Expr) : MetaM (Option Expr) := do
    let condition ← mkAppM relation #[zero, value]
    match ← prove? condition (← signTactic) with
    | some proof => return some proof
    | none => if value.hasFVar then return none else prove? condition (← `(tactic| cas))
  let attempt (unknowns : Array Expr) : MetaM Expr := do
    let inequalities ← inequalitiesOn unknowns
    if inequalities.isEmpty then throwError "there are no linear inequalities"
    let problem : Problem :=
      { unknowns, objective := difference, constraints := ← constraintsOn unknowns }
    match ← ExpectationGoals.withoutConditions (solveProgram · problem inequalities) with
    | .infeasible proof => mkAppOptM ``False.elim #[target, proof]
    | .infimum value proof _ =>
        let some hm ← sign ``LE.le value
          | throwError "the difference of the sides has the infimum {← renderTerm value}"
        let proof ← mkAppM ``lt_of_sub_pos #[← mkAppM ``lt_of_le_of_lt #[hm, proof]]
        if strict then return proof else mkAppM ``le_of_lt #[proof]
    | .minimum value _ _ proof attained =>
        let some hm ← sign (if strict then ``LT.lt else ``LE.le) value
          | let (point, _, _) ← attained
            let point := unknowns.zip point
            let texts ← point.mapM fun (x, s) ↦ do renderProp (← mkEq x s)
            refuse target proof [point] m!"the smallest difference of the sides is \
              {← renderTerm value}, where {", ".intercalate texts.toList}"
        mkAppM (if strict then ``lt_of_attainedWhen else ``le_of_attainedWhen) #[proof, hm]
    | .unbounded line _ _ proof =>
        let points ← [1, 10, 1000].mapM fun t : Int ↦ do
          let t ← Goals.realOfRat t
          return unknowns.zip (line.map (·.beta #[t]))
        let texts ← (unknowns.zip line).mapM fun (x, value) ↦
          lambdaTelescope value fun _ body ↦ do renderProp (← mkEq x body)
        refuse target proof points m!"the difference of the sides is unbounded below along \
          {", ".intercalate texts.toList} for t ≥ 0"
  let mut first? := none
  for chosen in ← unknownSets difference unknowns do
    let saved ← saveState
    try return ← attempt chosen catch error =>
      if isRefutation error then throw error
      saved.restore
      if first?.isNone then first? := some error
  match first? with
  | some error => throw error
  | none => throwError "the inequality has no variables"

/-- A proof of an inequality from the minimum of the difference of its sides. -/
private def inequalityProof (a b : Expr) (strict : Bool) : MetaM Expr := do
  let target ← mkAppM (if strict then ``LT.lt else ``LE.le) #[a, b]
  let difference ← mkAppM ``HSub.hSub #[b, a]
  let mentioned ← realVariables difference
  -- The variables without inequalities between the hypotheses come first.
  let mut bounded := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if (inequality? type).isSome || type.isAppOf ``Ne then
      bounded := bounded ++ (← realVariables type)
  let free := mentioned.filter (!bounded.contains ·)
  let zero ← realNumeral 0
  let attempt (unknowns : Array Expr) : MetaM Expr := do
    let constraints ← constraintsOn unknowns
    let problem : Problem := { unknowns, objective := difference, constraints }
    match ← ExpectationGoals.withoutConditions (minimize · problem) with
    | .unbounded line _ proof =>
        let point ← (unknowns.zip line).mapM fun (x, value) ↦
          lambdaTelescope value fun _ body ↦ do renderProp (← mkEq x body)
        let points ← [1, -1, 10, -10, 1000, -1000].mapM fun t : Int ↦ do
          let t ← Goals.realOfRat t
          return unknowns.zip (line.map (·.beta #[t]))
        refuse target proof points m!"the difference of the sides is unbounded below along \
          {", ".intercalate point.toList}"
    | .minimum value solution proof =>
        let relation := if strict then ``LT.lt else ``LE.le
        let sign (e : Expr) (tactic : TSyntax `tactic) := do
          prove? (← mkAppM relation #[zero, e]) tactic
        let sign? ← match ← sign value (← signTactic) with
          | some proof => pure (some proof)
          | none => if value.hasFVar then pure none else sign value (← `(tactic| cas))
        let some hm := sign?
          | let point ← solution.mapM fun (x, s) ↦ do renderProp (← mkEq x s)
            refuse target proof [solution] m!"the smallest difference of the sides is \
              {← renderTerm value}, where {", ".intercalate point.toList}"
        mkAppM (if strict then ``lt_of_attainedWhen else ``le_of_attainedWhen) #[proof, hm]
    | .infeasible proof => mkFalseElim target proof
  let mut candidates := #[]
  for unknowns in #[free, mentioned] ++ free.map (#[·]) do
    unless unknowns.isEmpty || candidates.contains unknowns do
      candidates := candidates.push unknowns
  let mut first? := none
  for unknowns in candidates do
    let saved ← saveState
    try return ← attempt unknowns catch error =>
      if isRefutation error then throw error
      saved.restore
      if first?.isNone then first? := some error
  let saved ← saveState
  try constrainedProof target a b strict catch error =>
    if isRefutation error then throw error
    saved.restore
    if (← inequalitiesOn mentioned).isEmpty then throw (first?.getD error) else throw error

/-! ## The routes -/

/-- A proof of a statement about an extremum. -/
private partial def statementProof (target : Expr) : MetaM Expr := do
  let target := (← instantiateMVars target).consumeMData
  if target.isForall then
    return ← forallTelescope target fun binders body ↦ do
      mkLambdaFVars binders (← statementProof body)
  if let some extremum := extremum? target then
    let some written := sets? extremum.condition
      | throwError "the condition has to be a conjunction of equations"
    if let [[(x, s)]] := written then
      unless (← whnfR (← inferType x)).isConstOf ``Real do
        return ← vectorProof extremum x s
    return ← scalarProof extremum written
  if target.isConstOf ``False then return ← contradictionProof
  if let some (a, b, strict) := inequality? target then return ← inequalityProof a b strict
  if let some (_, a, b) := target.eq? then
    let some proof ← equal? a b | throwError "the sides of {← renderProp target} are not equal"
    return proof
  if let some (p, q) := target.and? then
    return ← mkAppM ``And.intro #[← statementProof p, ← statementProof q]
  existenceProof target

/-- The goal predicate of `extremum`. -/
def isExtremumGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ isStatement target

/-- The route of bare `cas` for minima and maxima, registered under `extremum`. -/
@[cas_route extremum (priority := 1550) (goal := isExtremumGoal)]
def extremumRoute : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let proof ← try statementProof target
      catch error =>
        if isRefutation error then throw error
        throwError "cas extremum route: {error.toMessageData}"
    goal.assign (← mkExpectedTypeHint proof target)
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Analysis.AttainedWhen.square }

/-- The route of bare `cas` for quadratic inequalities in several variables, registered under
`quadratic`. -/
@[cas_route quadratic (priority := 650) (goal := isQuadraticGoal)]
def inequalityRoute : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let (_, goal) ← goal.introNP (← instantiateMVars (← goal.getType)).getNumHeadForalls
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (a, b, strict) := inequality? target | throwError "expected an inequality"
    let proof ← try inequalityProof a b strict
      catch error =>
        if isRefutation error then throw error
        throwError "cas quadratic route: {error.toMessageData}"
    goal.assign (← mkExpectedTypeHint proof target)
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Analysis.AttainedWhen.square }

end CAS.Command.QuadraticGoals
