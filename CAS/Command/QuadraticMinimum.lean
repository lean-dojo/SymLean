/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Expectation
public import CAS.Command.Minimize
public import CAS.Command.QuadraticProgram
public meta import CAS.Command.Expectation
public meta import CAS.Command.Minimize
public meta import CAS.Command.QuadraticProgram

/-!
# Minima and maxima of quadratic functions: `#cas [minimize x y]`

`#cas [minimize x y, x + y = 1, 0 ≤ x] q` gives the minimum of a quadratic or linear function of
several unknowns, with all minimizers, and `maximize` the maximum. The coefficients may contain
parameters, and linear equations and inequalities between the unknowns are constraints. When there
is no minimum, the theorem says why: the function is unbounded below, it comes arbitrarily close to
a value that it does not attain, or no values of the unknowns satisfy the constraints.

## Main definitions

* `Answer`, `Problem.answer`: the theorem about a problem with equations only, and its text.
* `ProgramAnswer`, `Problem.programAnswer`: the same with inequalities.
* `casesOf`: the cases for the parameters, each with its own answer.
* `logQuadratic`: the commands.
-/

public meta section

namespace CAS.Command.Quadratic

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation (Unmet prove? withConditions realTermOver namesOf readAssumption)

/-- The text of the result when the constraints contradict each other. -/
private def noPoint : String := "no values of the unknowns satisfy the constraints"

/-- The theorem about a problem with its text. -/
structure Answer where
  /-- The theorem, for all values of the unknowns that satisfy the constraints. With constraints and
  a minimum or maximum it also says that some values attain it. -/
  proposition : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr
  /-- The minimum or maximum, `none` when there is none. -/
  value? : Option Lean.Expr
  /-- The equations for the unknowns at the minimizers, or the points of the line on which the
  function is unbounded. -/
  equations : Array String
  /-- The values of the determined unknowns. -/
  solution : Array (Lean.Expr × Lean.Expr)
  /-- Whether some values of the unknowns satisfy the constraints. -/
  feasible : Bool := true
  deriving Inhabited

/-- The statement that `value` is the extremum of `J`, attained exactly when `condition` holds. -/
private def Problem.bound (problem : Problem) (J value condition : Lean.Expr) :
    MetaM Lean.Expr := do
  let bound ← mkAppM ``LE.le (if problem.maximize then #[J, value] else #[value, J])
  return mkAnd bound (mkIff (← mkEq J value) condition)

/-- The statement that some values of the unknowns satisfy the constraints and attain `value`, with
its proof. `solution` are the determined unknowns, the others are `0`, and `equal` proves
`J = value` from the unknowns, the constraints and, when `solution` is not empty, the equations of
`solution`. -/
private def Problem.attained (problem : Problem) (unmet : Unmet) (value : Lean.Expr)
    (solution : Array (Lean.Expr × Lean.Expr)) (equal : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let zeros ← problem.unknowns.mapM fun _ ↦ realNumeral 0
  let point := problem.unknowns.map fun x ↦
    (((solution.find? (·.1 == x)).map (·.2)).getD x).replaceFVars problem.unknowns zeros
  let sides ← problem.constraints.mapM sidesOf
  let at' (e : Lean.Expr) := e.replaceFVars problem.unknowns point
  let constraints ← withoutConstraints problem.unknowns <| sides.mapM fun (a, b) ↦
    proveEquation unmet (at' a) (at' b)
  let values ← solution.mapM fun (x, _) ↦ mkEqRefl (at' x)
  let equal := mkAppN equal (point ++ constraints)
  let last ← if values.isEmpty then pure equal
    else pure (mkApp equal (← mkAndIntroN values.toList))
  let equation ← mkEq problem.objective value
  existsValues problem.unknowns point
    (mkAndN ((← sides.mapM fun (a, b) ↦ mkEq a b).push equation).toList)
    (← mkAndIntroN (constraints.push last).toList)

/-- Solve a problem, and state the result. The theorem is about `written`, a term with a proof of
`written = problem.objective`, when it is given. -/
def Problem.answer (problem : Problem) (unmet : Unmet)
    (written? : Option (Lean.Expr × Lean.Expr) := none) : MetaM Answer := do
  match ← minimize unmet problem with
  | .minimum value solution proof =>
      let binders := problem.unknowns ++ problem.constraints
      let equations ← solution.mapM fun (x, s) ↦ mkEq x s
      let condition := mkAndN equations.toList
      let (J, proof) ← match written? with
        | none => pure (problem.objective, proof)
        | some (written, equation) => do
            let motive ← withLocalDeclD `J (mkConst ``Real) fun J ↦ do
              mkLambdaFVars #[J] (← problem.bound J value condition)
            pure (written, ← mkEqMPR (← mkCongrArg motive equation) proof)
      let equal ← mkEq J value
      let (statement, proof) ← if equations.isEmpty then
          pure (equal, ← mkAppM ``Iff.mpr #[← mkAppM ``And.right #[proof], mkConst ``True.intro])
        else pure (← problem.bound J value condition, proof)
      let proof ← mkExpectedTypeHint proof statement
      let mut proposition ← mkForallFVars binders statement
      let mut whole ← mkLambdaFVars binders proof
      -- Without constraints the equivalence gives a point where the value is attained.
      unless problem.constraints.isEmpty do
        let equal ← if equations.isEmpty then pure proof
          else mkAppM ``Iff.mpr #[← mkAppM ``And.right #[proof]]
        let (attained, attainedProof) ← problem.attained unmet value solution
          (← mkLambdaFVars binders equal)
        proposition := mkAnd proposition attained
        whole ← mkAppM ``And.intro #[whole, attainedProof]
      return { proposition, proof := whole, value? := some value
               equations := ← equations.mapM renderProp, solution }
  | .unbounded line proposition proof =>
      let equations ← (problem.unknowns.zip line).mapM fun (x, value) ↦ do
        lambdaTelescope value fun _ body ↦ do renderProp (← mkEq x body)
      return { proposition, proof, value? := none, equations, solution := #[] }
  | .infeasible proof =>
      let binders := problem.unknowns ++ problem.constraints
      return {
        proposition := ← mkForallFVars binders (mkConst ``False)
        proof := ← mkLambdaFVars binders proof
        value? := none, equations := #[], solution := #[], feasible := false }

/-- The points where a function has its minimum or maximum. -/
private def placeText (unknowns : ℕ) (sets : Array (Array String)) : String :=
  if sets.all (·.isEmpty) then "at every point"
  else (if sets.any (·.size < unknowns) then "where " else "at ") ++
    " or ".intercalate (sets.toList.map fun equations ↦ ", ".intercalate equations.toList)

/-- The text of the result of `minimize` or `maximize`. -/
def Problem.output (problem : Problem) (answer : Answer) : MetaM String := do
  unless answer.feasible do return noPoint
  let equations := ", ".intercalate answer.equations.toList
  let some value := answer.value?
    | return s!"no {problem.extremum}, unbounded {if problem.maximize then "above" else "below"} \
        along {equations}"
  let place := placeText problem.unknowns.size #[answer.equations]
  return s!"{if problem.maximize then "max" else "min"} = {← renderTerm value} {place}"

/-- The result for a problem with inequalities. -/
structure ProgramAnswer where
  /-- The theorem. -/
  proposition : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr
  /-- What is printed. -/
  output : String
  /-- The kind of the result. -/
  outputType : String
  /-- The conditions on the parameters that were found. -/
  conditions : Array Lean.Expr := #[]
  deriving Inhabited

/-- Solve a problem with inequalities, given by their proofs, and state the result: the minimum with
all minimizers and a point where it is attained, or that there is none. The regions `excluded` of
the parameters are left out, as in `solveProgram`. -/
def Problem.programAnswer (problem : Problem) (unmet : Unmet) (inequalities : Array Lean.Expr)
    (excluded : Array (Array Lean.Expr) := #[]) : MetaM ProgramAnswer := do
  let binders := problem.unknowns ++ problem.constraints ++ inequalities
  match ← solveProgram unmet problem inequalities excluded with
  | .minimum value sets condition proof attained =>
      let J := problem.objective
      let everywhere := condition.isConstOf ``True
      let (statement, proof) ← if everywhere then
          pure (← mkEq J value,
            ← mkAppM ``Iff.mpr #[← mkAppM ``And.right #[proof], mkConst ``True.intro])
        else pure (← problem.bound J value condition, proof)
      let proof ← mkLambdaFVars binders (← mkExpectedTypeHint proof statement)
      let (_, attained, attainedProof) ← attained
      let texts ← sets.mapM fun set ↦ set.mapM fun (x, s) ↦ do renderProp (← mkEq x s)
      return {
        proposition := mkAnd (← mkForallFVars binders statement) attained
        proof := ← mkAppM ``And.intro #[proof, attainedProof]
        output := s!"{if problem.maximize then "max" else "min"} = {← renderTerm value} \
          {placeText problem.unknowns.size texts}"
        outputType := s!"exact {problem.extremum}" }
  | .infimum value proof approached =>
      let bound ← mkAppM ``LT.lt
        (if problem.maximize then #[problem.objective, value] else #[value, problem.objective])
      let proof ← mkLambdaFVars binders (← mkExpectedTypeHint proof bound)
      let (approached, approachedProof) ← approached
      return {
        proposition := mkAnd (← mkForallFVars binders bound) approached
        proof := ← mkAppM ``And.intro #[proof, approachedProof]
        output :=
          s!"{if problem.maximize then "sup" else "inf"} = {← renderTerm value}, not attained"
        outputType := s!"no {problem.extremum}" }
  | .infeasible proof =>
      return {
        proposition := ← mkForallFVars binders (mkConst ``False)
        proof := ← mkLambdaFVars binders proof
        output := noPoint
        outputType := s!"no {problem.extremum}" }
  | .unbounded line half proposition proof =>
      let equations ← (problem.unknowns.zip line).mapM fun (x, value) ↦ do
        lambdaTelescope value fun _ body ↦ do renderProp (← mkEq x body)
      return {
        proposition, proof
        output := s!"no {problem.extremum}, unbounded \
          {if problem.maximize then "above" else "below"} along {", ".intercalate equations.toList}\
          {if half then " for t ≥ 0" else ""}"
        outputType := s!"no {problem.extremum}" }

/-- The main theorem that a proof of `Problem.answer` or `Problem.programAnswer` uses. A minimum of
a quadratic function comes from a completed square, or from the constraints and a constant. -/
def mainTheorem? (proof : Lean.Expr) : Option Name :=
  usedTheorem? proof [``Analysis.AttainedOnlyWhen.attainedWhen, ``Analysis.AttainedOnlyWhen.lt,
    ``Analysis.AttainedWhen.square, ``Analysis.AttainedWhen.substitute,
    ``Analysis.AttainedWhen.const, ``Analysis.exists_nonneg_lt_of_neg,
    ``Analysis.exists_nonneg_lt_of_slope_neg, ``Analysis.forall_exists_lt_of_neg,
    ``Analysis.forall_exists_lt_of_ne, ``Analysis.eq_of_sub_eq_mul, ``sub_pos_of_lt,
    ``sub_nonneg_of_le]

/-- Read an equation, or a conjunction of equations, as pairs of sides. -/
partial def readConstraints (stx : TSyntax `term) :
    Option (Array (TSyntax `term × TSyntax `term)) :=
  match stx with
  | `(($inner:term)) => readConstraints inner
  | `($a:term ∧ $b:term) => return (← readConstraints a) ++ (← readConstraints b)
  | `($a = $b) => return #[(a, b)]
  | _ => none

/-- The largest number of regions of the parameters that a report has. -/
private def maxCases : ℕ := 8

/-- The answers for the regions of the parameters. Each one is for values that are in none of the
regions before it. The second part is `false` when the search stopped before the samples were
exhausted. -/
private def casesOf (case : Array (Array Lean.Expr) → MetaM ProgramAnswer) (several : Bool) :
    MetaM (Array ProgramAnswer × Bool) := do
  let mut answers := #[← case #[]]
  unless several do return (answers, true)
  for _ in [1:maxCases] do
    let regions := answers.map (·.conditions)
    if regions.any (·.isEmpty) then return (answers, true)
    let saved ← saveState
    try answers := answers.push (← case regions)
    catch error =>
      saved.restore
      return (answers, match error with | .internal id => id == exhaustedId | _ => false)
  return (answers, answers.any (·.conditions.isEmpty))

/-- Whether the conditions of the cases cover all values of the parameters that satisfy the
assumptions, which are among the hypotheses. This is proved, by linear arithmetic, and nonlinear
conditions are often left undecided. -/
private def coverAll (cases : Array ProgramAnswer) : MetaM Bool := do
  let regions := cases.toList.map fun answer ↦ mkAndN answer.conditions.toList
  let goal := regions.foldr (fun p q ↦ mkOr p q) (mkConst ``False)
  let tactic ← `(tactic| (by_contra h
                          simp only [not_or, not_and_or, not_le, not_lt, not_false_eq_true,
                            and_true, ne_eq, not_not] at h
                          casesm* _ ∧ _, _ ∨ _ <;> first | contradiction | linarith | nlinarith))
  return (← prove? goal tactic).isSome

/-- Run `#cas [minimize x y, …] q` or `#cas [maximize x y, …] q`. -/
def logQuadratic (ref : Syntax) (maximize : Bool) (unknowns : Array (TSyntax `ident))
    (clauses : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let command := if maximize then "maximize" else "minimize"
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "{command}: {message}"
  let unknownNames ← declareVariables command unknowns
  -- The constraints on the unknowns, and the assumptions on the parameters.
  let mut constraints := #[]
  let mut inequalities := #[]
  let mut assumptions := #[]
  let mut parameters : Array Name := #[]
  let mut sides := #[]
  for part in clauses do
    match readConstraints part with
    | some equations =>
        for (a, b) in equations do
          if ((← namesOf a) ++ (← namesOf b)).any unknownNames.contains then
            constraints := constraints.push (a, b)
          else assumptions := assumptions.push (``Eq, a, b)
          sides := sides ++ #[a, b]
    | none =>
        let names ← part.raw.getArgs.foldlM (init := []) fun names a ↦ do
          try return names ++ (← namesOf ⟨a⟩) catch _ => return names
        let read ← readAssumption command part
        if let some name := names.find? unknownNames.contains then
          if read.any (·.1 == ``Ne) then
            fail part m!"a constraint on {renderName name} is an equation or an inequality, such \
              as x + y = 1 or 0 ≤ x"
          inequalities := inequalities ++ read
        else assumptions := assumptions ++ read
        sides := sides ++ read.flatMap fun (_, a, b) ↦ #[a, b]
  for side in sides.push input do
    for name in ← namesOf side do
      unless unknownNames.contains name || parameters.contains name do
        parameters := parameters.push name
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let term := realTermOver #[]
    let declare (names : Array Name) := names.map (·, fun _ ↦ (pure real : TermElabM Lean.Expr))
    withLocalDeclsD (declare parameters) fun parameterVariables ↦ do
    let facts ← assumptions.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    withLocalDeclsDND facts fun facts ↦ do
    withLocalDeclsD (declare unknownNames) fun points ↦ do
    let objective ← term input
    let equations ← constraints.mapM fun (a, b) ↦ do
      return (← mkFreshUserName `h, ← mkEq (← term a) (← term b))
    let bounds ← inequalities.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    let action (excluded : Array (Array Lean.Expr)) (unmet : Unmet) : MetaM ProgramAnswer :=
      withLocalDeclsDND equations fun constraints ↦ withLocalDeclsDND bounds fun bounds ↦ do
        let problem : Problem := { unknowns := points, objective, constraints, maximize }
        unless bounds.isEmpty do return ← problem.programAnswer unmet bounds excluded
        let answer ← problem.answer unmet
        return {
          proposition := answer.proposition, proof := answer.proof
          output := ← problem.output answer
          outputType :=
            s!"{if answer.value?.isSome then "exact" else "no"} {problem.extremum}" }
    -- The answer for one region of the parameters, for all values of them that satisfy `given`.
    let case (given : Array Lean.Expr) (excluded : Array (Array Lean.Expr)) :
        MetaM ProgramAnswer := do
      withLocalDeclsDND (← given.mapM fun c ↦ return (← mkFreshUserName `h, c)) fun given ↦
      withConditions (action excluded) fun conditions answer ↦ do
        let conditions := given ++ conditions
        let binders := parameterVariables ++ facts ++ conditions
        let proposition ← mkForallFVars binders answer.proposition
        return { answer with
          proposition
          proof := ← mkExpectedTypeHint (← mkLambdaFVars binders answer.proof) proposition
          conditions := ← conditions.mapM fun h ↦ do instantiateMVars (← inferType h) }
    let (cases, complete) ← try
        let (cases, complete) ← casesOf (case #[]) (!bounds.isEmpty)
        -- The constraints can need equations between the parameters. Where one of them fails, no
        -- values of the unknowns satisfy the constraints.
        let equations := (cases[0]?.map (·.conditions)).getD #[] |>.filter (·.isAppOf ``Eq)
        let failures ← (Array.range equations.size).mapM fun i ↦ do
          let some (_, a, b) := equations[i]!.eq? | throwError "internal error: an equation"
          case ((equations.extract 0 i).push (← mkAppM ``Ne #[a, b])) #[]
        pure (cases ++ failures, complete)
      catch error => throwErrorAt input "{command}: {error.toMessageData}"
    let some first := cases[0]? | throwErrorAt input "{command}: internal error: no answer"
    let conditionText (conditions : Array Lean.Expr) : MetaM String := do
      return ", ".intercalate (← conditions.mapM fun c ↦ do renderProp c).toList
    let assumptions ← facts.mapM fun h ↦ do instantiateMVars (← inferType h)
    let (output, conditions) ← if cases.size = 1 then
        pure (first.output, ← conditionText (assumptions ++ first.conditions))
      else do
        let texts ← cases.mapM fun answer ↦ do
          return s!"{answer.output} if {← conditionText answer.conditions}"
        pure ("; ".intercalate texts.toList, ← conditionText assumptions)
    let output := if complete && (cases.size = 1 || (← coverAll cases)) then output
      else output ++ "; the cases can leave out some values of the parameters"
    let single := if maximize then "Maximum" else "Minimum"
    -- Each case has its own theorem.
    let report ← evidenceReportMessage <| ← cases.mapM fun answer ↦ do
      let label ← if cases.size = 1 then pure single
        else pure s!"{single}, the case {← conditionText answer.conditions}"
      return { label, proposition := answer.proposition, proof := answer.proof
               theoremName? := mainTheorem? answer.proof }
    let statement := mkAndN (cases.map (·.proposition)).toList
    let constraints ← (equations ++ bounds).mapM fun (_, constraint) ↦ renderProp constraint
    let summary : ReportSummary := {
      domain := s!"{renderNames (unknownNames ++ parameters).toList} ∈ ℝ"
      input := surfaceText (LinearAlgebra.unparen input)
      inputType := if constraints.isEmpty then "quadratic function"
        else s!"quadratic function with {", ".intercalate constraints.toList}"
      output
      outputType := if cases.all (·.outputType == first.outputType) then first.outputType
        else s!"{single.toLower} by cases"
      conditions? := if conditions.isEmpty then none else some conditions }
    return (statement, summary, #[report])
  logReport ref summary details
  offerExample statement

end CAS.Command.Quadratic

namespace CAS.Command

open Lean Elab Command

/-- `#cas [minimize x y] q` gives the minimum of a quadratic function of several unknowns, with all
points where it is attained. Its coefficients may contain parameters. Linear equations and
inequalities between the unknowns, as in `#cas [minimize x y, x + y = 1, 0 ≤ x] (x^2 + y^2)`, are
constraints, and other relations, such as `0 < a`, are assumptions on the parameters. The function
can be linear, and it need not be convex.

## Theorem
For all values of the parameters that satisfy the assumptions and for all `x`, `y`, … that satisfy
the constraints the report proves `m ≤ q ∧ (q = m ↔ x = s ∧ y = t)`. With linear equations as
constraints it also proves that a point satisfies them with `q = m`. When the minimizers are not
unique, the equations give some of the unknowns in terms of the others. When the function has no
minimum, the report proves `∀ B, ∃ x y, q < B`, with the constraints in the conjunction. The
theorems come from completing squares, `CAS.Analysis.AttainedWhen.square`.

With inequalities between the unknowns the theorem is
`(∀ x y, C → m ≤ q ∧ (q = m ↔ p)) ∧ ∃ x y, C ∧ q = m`, where `C` are the constraints and `p` lists
the minimizers. When a strict inequality keeps the function from attaining its infimum, it is
`(∀ x y, C → m < q) ∧ ∀ ε, 0 < ε → ∃ x y, C ∧ q < m + ε`, and it is `∀ x y, C → False` when no point
satisfies the constraints. The proof uses the multipliers of the active constraints
(`CAS.Analysis.AttainedOnlyWhen.multiplier`), and where the function is not convex, a minimum on the
boundary (`CAS.Analysis.AttainedOnlyWhen.of_facets`). With parameters the report has one theorem for
each case.

## Conditions and limits
The function has at most degree 2 in the unknowns together. Its coefficients are rational functions
of the parameters and of numbers such as `pi` and `sqrt 2`. The conditions on the parameters under
which the minimum exists are found and printed under `Conditions`. They are sufficient for the
formula and need not be necessary. The constraints are linear in the unknowns, and `≠` between them
is not read. An equation that the constraints imply between the parameters, such as `a = b` for
`x = a, x = b`, is a case: where it fails, no point satisfies the constraints. With inequalities
the answer can have up to 8 cases for the parameters. The last line
says so when the cases are not shown to cover all values, for example when they leave out `p = q`.
The number of faces of a function that is not convex can grow exponentially with the number of
constraints, and the search stops after 400. An unknown cannot have the name of a constant, such as
`e`. For a polynomial of higher degree in one unknown, with rational coefficients, use
`#cas [minimize x]`.

## Options
None.

## Examples
```lean
#cas [minimize x y] (x^2 + x*y + y^2 - 3*x)
```
```output
Output (exact minimum): min = -3 at x = 2, y = -1
```
```lean
#cas [minimize x y, x + y = s] (x^2 + y^2)
```
```output
Output (exact minimum): min = s^2/2 at x = s/2, y = s/2
```
```lean
#cas [minimize x] (a*x^2 + b*x + c)
```
```output
Output (exact minimum): min = (4*a*c - b^2)/(4*a) at x = -(b/(2*a))
Conditions: 0 < a
```
```lean
#cas [minimize x y] (x*y)
```
```output
Output (no minimum): no minimum, unbounded below along x = t, y = -t
```
```lean
#cas [minimize x y, x + y ≥ 1, x ≥ 2/3] (x^2 + y^2)
```
```output
Output (exact minimum): min = 5/9 at x = 2/3, y = 1/3
```
```lean
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)
```
```output
Output (exact minimum): min = (2*a - l)*l/2 at x = a - l if l ≤ a; min = a^2/2 at x = 0 if a < l
```

## In a proof
```lean
theorem minimize_line (x y : ℝ) (h : x + y = 1) :
    1 / 2 ≤ x ^ 2 + y ^ 2 ∧ (x ^ 2 + y ^ 2 = 1 / 2 ↔ x = 1 / 2 ∧ y = 1 / 2) := by
  cas
```
`cas` also proves inequalities whose difference is quadratic in several variables, such as
`a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2`, also under linear hypotheses such as `1 ≤ x + y`.

## See also
Mathematica `Minimize`. The modes `maximize`, `fit` for sums of squares, and `leastSquares`.

## Possible issues
```lean
#cas [minimize x y] (x^4 + y^2)
```
```output
minimize: the function has the degree 4 in the unknowns, and only quadratic functions are read
```
```lean
#cas [minimize x y, x^2 + y^2 ≤ 1] (x + y)
```
```output
minimize: the constraint x^2 + y^2 ≤ 1 is not linear in the unknowns
```
```lean
#cas [minimize x y, x > 0, y ≥ 0] (x + y)
```
```output
Output (no minimum): inf = 0, not attained
```
-/
syntax (name := casMinimizeSeveralCommand) (priority := low)
  "#cas" "[" &"minimize" ident+ ("," term)* "]" term : command

/-- `#cas [maximize x y] q` gives the maximum of a quadratic function of several unknowns, with all
points where it is attained; it is `#cas [minimize x y]` for `-q`, with the inequalities reversed.

## Theorem
For all values of the parameters and of the unknowns that satisfy the assumptions and constraints
the report proves `q ≤ M ∧ (q = M ↔ x = s ∧ y = t)`, or `∀ B, ∃ x y, B < q` for a function without a
maximum. With constraints between the unknowns the theorems are those of `#cas [minimize x y]` with
the inequalities for `q` reversed.

## Conditions and limits
As for `#cas [minimize x y]`: the function has at most degree 2 in the unknowns, and constraints are
linear equations and inequalities between them.

## Options
None.

## Examples
```lean
#cas [maximize x y, x + y = s] (x*y)
```
```output
Output (exact maximum): max = s^2/4 at x = s/2, y = s/2
```
```lean
#cas [maximize x y, x + 2*y ≤ 14, 3*x - y ≥ 0, x - y ≤ 2, x ≥ 0, y ≥ 0] (3*x + 4*y)
```
```output
Output (exact maximum): max = 34 at x = 6, y = 4
```
```lean
#cas [maximize x y, p*x + q*y ≤ w, x ≥ 0, y ≥ 0, p > 0, q > 0, w > 0] (x*y)
```
```output
Output (exact maximum): max = w^2/(4*p*q) at x = w/(2*p), y = w/(2*q)
```

## In a proof
```lean
theorem maximize_product (x y : ℝ) (h : x + y = 1) :
    x * y ≤ 1 / 4 ∧ (x * y = 1 / 4 ↔ x = 1 / 2 ∧ y = 1 / 2) := by
  cas
```

## See also
Mathematica `Maximize`. The mode `minimize`.

## Possible issues
```lean
#cas [maximize x y] (x^2 - y^2)
```
```output
Output (no maximum): no maximum, unbounded above along x = t, y = 0
```
The report then proves that the function is unbounded above.
-/
syntax (name := casMaximizeSeveralCommand) (priority := low)
  "#cas" "[" &"maximize" ident+ ("," term)* "]" term : command

elab_rules : command
  | `(#cas [minimize $xs:ident* $[, $clauses:term]*] $input:term) => do
      Quadratic.logQuadratic (← getRef) false xs clauses input
  | `(#cas [maximize $xs:ident* $[, $clauses:term]*] $input:term) => do
      Quadratic.logQuadratic (← getRef) true xs clauses input

/-- Run `#cas [minimize x] q` for a function that is not a polynomial in `x` with rational
coefficients. With parameters it has to be quadratic. Without them any other function is left to the
command for polynomials, which refuses it. -/
private def quadraticIn (maximize : Bool) (x : TSyntax `ident) (input : TSyntax `term) :
    CommandElabM Unit := do
  let parameters := (← Expectation.namesOf input).any (· != x.getId.eraseMacroScopes)
  unless parameters do
    let polynomial ← try
        let (_, expression) ← Series.parseUnivariate x input
        pure (Verified.Expr.Alg.mvPolyOf? expression).isSome
      catch _ => pure true
    if polynomial then throwUnsupportedSyntax
  let state ← get
  try Quadratic.logQuadratic (← getRef) maximize #[x] #[] input
  catch error =>
    if parameters then throw error
    set state
    throwUnsupportedSyntax

elab_rules : command
  | `(#cas [minimize $x:ident] $input:term) => quadraticIn false x input
  | `(#cas [maximize $x:ident] $input:term) => quadraticIn true x input

end CAS.Command
