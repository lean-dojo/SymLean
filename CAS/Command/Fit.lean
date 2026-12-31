/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteIntegral
public import CAS.Command.QuadraticMinimum
public meta import CAS.Command.DefiniteIntegral
public meta import CAS.Command.QuadraticMinimum

/-!
# Least squares: `#cas [fit a b, …] (y ≈ a + b*x)`

`fit` finds the values of the unknowns `a, b, …` for which a model that is linear in them is as
close as possible to given values in the mean square. The mean is a sum over data points, the
integral over an interval, or the expectation under the law of random variables. The mean square of
the difference is a quadratic function of the unknowns, so `CAS.Command.Quadratic.minimize` gives
its minimum with all minimizers.

## Main definitions

* `Source`: what the mean is taken over.
* `Objective`, `Source.objective`: the mean square as a term, with its value.
* `logFit`: the command.
-/

public meta section

namespace CAS.Command.Fit

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation
open CAS.Command.Quadratic (Problem Answer)

/-- What the mean of a function of some variables is taken over. -/
inductive Source where
  /-- The sum over points, each with the values of the variables. -/
  | data (points : Array (Array Lean.Expr))
  /-- The expectation, for variables with these laws, independent when there are several. -/
  | laws (names : Array Name) (laws : Array Lean.Expr)
  /-- The integral over the interval between two endpoints. -/
  | interval (name : Name) (lower upper : Lean.Expr)

/-- The mean of a function, a term `written` with a proof of `written = value`. -/
structure Objective where
  /-- The mean as it is stated. -/
  written : Lean.Expr
  /-- Its value, a rational function of the unknowns and the parameters. -/
  value : Lean.Expr
  /-- The proof. -/
  equation : Lean.Expr

/-- The components of a point `(x, y, …)`. -/
private def components (point : Lean.Expr) : ℕ → MetaM (Array Lean.Expr)
  | 0 | 1 => return #[point]
  | count + 1 => do
      return #[← mkAppM ``Prod.fst #[point]]
        ++ (← components (← mkAppM ``Prod.snd #[point]) count)

/-- The sum of a list of real numbers `written` whose entries are definitionally equal to `terms`.
-/
def sumOf (written : Lean.Expr) (terms : Array Lean.Expr) : MetaM Objective := do
  let real := mkConst ``Real
  let value ← terms.foldrM (init := ← realNumeral 0) fun term rest ↦
    mkAppOptM ``HAdd.hAdd #[some real, some real, some real, none, some term, some rest]
  let reflexive ← mkExpectedTypeHint (← mkEqRefl value) (← mkEq written value)
  let evaluated ← DefiniteIntegral.specialValues value
  return { written, value := evaluated.expr
           equation := ← mkEqTrans reflexive (← evaluated.getProof) }

/-- The sum of a function over points. -/
private def sumOver (points : Array (Array Lean.Expr))
    (function : Array Lean.Expr → MetaM Lean.Expr) : MetaM Objective := do
  let count := (points[0]!).size
  let tuples ← points.mapM fun point ↦
    point.pop.foldrM (fun x rest ↦ mkAppM ``Prod.mk #[x, rest]) point.back!
  let type ← inferType tuples[0]!
  let summand ← withLocalDeclD `p type fun p ↦ do
    mkLambdaFVars #[p] (← function (← components p count))
  let written ← mkAppM ``List.sum #[← mkAppM ``List.map #[summand,
    ← mkListLit type tuples.toList]]
  sumOf written (← points.mapM function)

/-- Require the conditions under which the functions of a term are defined. Lean has values for them
elsewhere too, such as `1 / 0 = 0` and `log (-2) = log 2`. -/
private def requireDefined (unmet : Unmet) (term : Lean.Expr) : MetaM Unit := do
  let (zero, one) := (← realNumeral 0, ← realNumeral 1)
  let decisions ← IO.mkRef ({} : ExprMap Decision)
  let decisionOf (condition : Lean.Expr) : MetaM Decision := do
    if let some decision := (← decisions.get)[condition]? then return decision
    let decision ← decideCondition condition
    decisions.modify (·.insert condition decision)
    return decision
  let isProved (condition : Lean.Expr) : MetaM Bool :=
    return (← decisionOf condition) matches .proved _
  -- The power `a ^ b` is defined for `0 < a`, for `a = 0` and `0 ≤ b`, and for all other `a` when
  -- `b` is an integer.
  let power (e a b : Lean.Expr) : MetaM (Array Lean.Expr) := do
    let positive ← mkAppM ``LT.lt #[zero, a]
    if ← isProved positive then return #[]
    let nonnegative ← mkAppM ``LE.le #[← mkNumeral (← inferType b) 0, b]
    let exponent? ← rational? b
    if (← inferType b).isConstOf ``Int || exponent?.map (·.den) == some 1 then
      if ← isProved nonnegative then return #[]
      return #[← mkAppM ``Ne #[a, zero]]
    if ← isProved (← mkEq a zero) then return #[nonnegative]
    -- An exponent such as `p` can be an integer, also when the assumptions do not say so directly.
    if exponent?.isNone && (← decisionOf positive) matches .refuted then
      throwError "could not decide whether {← renderTerm e} is defined at a point of the data"
    if ← isProved nonnegative then return #[← mkAppM ``LE.le #[zero, a]]
    return #[positive]
  Meta.forEachExpr term fun e ↦ do
    let conditions ← match e.getAppFnArgs with
      | (``Real.log, #[a]) => pure #[← mkAppM ``LT.lt #[zero, a]]
      | (``Real.sqrt, #[a]) => pure #[← mkAppM ``LE.le #[zero, a]]
      | (``Real.tan, #[a]) => pure #[← mkAppM ``Ne #[← mkAppM ``Real.cos #[a], zero]]
      | (``Real.arcsin, #[a]) | (``Real.arccos, #[a]) =>
          pure #[← mkAppM ``LE.le #[← mkAppM ``Neg.neg #[one], a], ← mkAppM ``LE.le #[a, one]]
      | (``HDiv.hDiv, #[_, _, _, _, _, a]) | (``Inv.inv, #[_, _, a]) =>
          pure #[← mkAppM ``Ne #[a, zero]]
      | (``HPow.hPow, #[_, .const type [], _, _, a, b]) =>
          if type == ``Real || type == ``Int then power e a b else pure #[]
      | _ => pure #[]
    for condition in conditions do
      match ← decisionOf condition with
      | .proved _ => pure ()
      | .refuted => throwError "{← renderTerm e} is not defined at a point of the data"
      | .undecided => unmet.record condition

/-- The integral of a function over an interval. -/
def integralOver (unmet : Unmet) (name : Name) (lower upper : Lean.Expr)
    (function : Array Lean.Expr → MetaM Lean.Expr) : MetaM Objective := do
  let interval ← DefiniteIntegral.Interval.of unmet lower upper
  withLocalDeclD name (mkConst ``Real) fun x ↦ do
    let body ← function #[x]
    let (value, proof) ← DefiniteIntegral.definiteIntegral unmet interval x body
    let equation ← mkAppM ``DefiniteIntegral.eq_of_hasExpectation #[interval.ordered, proof]
    let some (_, written, _) := (← instantiateMVars (← inferType equation)).eq?
      | throwError "internal error: the value of an integral"
    return { written, value, equation }

/-- The mean of a function. `k` receives it with the hypotheses under which it is stated, which are
those about the random variables when there are several. -/
def Source.objective {α : Type} [Inhabited α] (source : Source) (unmet : Unmet)
    (function : Array Lean.Expr → MetaM Lean.Expr)
    (k : Array Lean.Expr → Objective → MetaM α) : MetaM α := do
  let expectation (source : Expectation.Source) (state : Solution → MetaM Solution) :
      MetaM Objective := do
    let quantity := Quantity.expectation function
    let solutions ← quantity.solutions unmet source
    let simplified ← quantity.simplify unmet solutions
    let value ← quantity.valueOf (← solutions.mapM state) simplified
    return { written := value.left, value := value.value, equation := value.proof }
  match source with
  | .data points =>
      for point in points do requireDefined unmet (← function point)
      k #[] (← sumOver points function)
  | .interval name lower upper => k #[] (← integralOver unmet name lower upper function)
  | .laws names measures =>
      if h : measures.size = 1 then
        return ← k #[] (← expectation (.identity measures[0]) (·.onOwnSpace measures[0]))
      withRandoms names measures fun binders source ↦ do k binders (← expectation source pure)

/-! ## The input -/

/-- What the variables are taken from, as it is written. -/
inductive SourceSyntax where
  /-- Points of a list, with the names of the components. -/
  | data (names : Array Name) (points : Array (Array (TSyntax `term)))
  /-- Random variables. -/
  | laws (declarations : Array Expectation.Declaration)
  /-- A variable of an interval. -/
  | interval (name : TSyntax `ident) (lower upper : TSyntax `term)

/-- The components of a tuple. -/
private partial def tuple (stx : TSyntax `term) : Array (TSyntax `term) :=
  match stx with
  | `(($first:term, $rest:term,*)) => #[first] ++ rest.getElems
  | `(($inner:term)) => tuple inner
  | _ => #[stx]

/-- Read `(x, y) ∈ [(0, 1), …]`. -/
def readData (pattern list : TSyntax `term) : CommandElabM SourceSyntax := do
  let names ← declareVariables "fit" <| ← (tuple pattern).mapM fun x ↦ do
    unless x.raw.isIdent do throwErrorAt x "fit: expected a name for a component of the points"
    return ⟨x.raw⟩
  let `([$points:term,*]) := (⟨LinearAlgebra.unparen list⟩ : TSyntax `term)
    | throwErrorAt list "fit: expected a list of points, such as [(0, 1), (1, 3)]"
  if points.getElems.isEmpty then throwErrorAt list "fit: the list of points is empty"
  let points ← points.getElems.mapM fun point ↦ do
    let values := tuple point
    unless values.size = names.size do
      throwErrorAt point "fit: expected a point with {names.size} components"
    return values
  return .data names points

/-- The parts of the brackets of `#cas [fit a b, …]`. -/
structure Input where
  /-- The unknowns. -/
  unknowns : Array (TSyntax `ident)
  /-- What the mean is taken over. -/
  source : SourceSyntax
  /-- The weight. -/
  weight? : Option (TSyntax `term) := none
  /-- The assumptions on the parameters. -/
  assumptions : Array (TSyntax `term) := #[]

/-- Run `#cas [fit a b, …] (y ≈ model)`. -/
def logFit (ref : Syntax) (input : Input) (body : TSyntax `term) : CommandElabM Unit := do
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "fit: {message}"
  let `($left ≈ $model) := (⟨LinearAlgebra.unparen body⟩ : TSyntax `term)
    | fail body m!"the input is a model for a value, such as y ≈ a + b*x"
  let unknowns ← declareVariables "fit" input.unknowns
  -- The variables and the parameters.
  let (variableNames, lawParameters, given) ← match input.source with
    | .data names points => pure (names, #[], points.flatten)
    | .laws declarations => do
        let names ← declaredNames "fit" declarations
        pure (names, ← lawParameters "fit" names declarations, #[])
    | .interval name lower upper =>
        pure (← declareVariables "fit" #[name], #[], #[lower, upper])
  for name in variableNames do
    if unknowns.contains name then
      fail ref m!"{renderName name} is an unknown and a variable"
  let conditions := (← input.assumptions.mapM (readAssumption "fit")).flatten
  let sides := conditions.flatMap fun (_, a, b) ↦ #[a, b]
  let mut parameters := lawParameters
  for side in given ++ sides ++ input.weight?.toArray ++ #[left, model] do
    for name in ← namesOf side do
      unless unknowns.contains name || variableNames.contains name
          || parameters.any (·.1 == name) do
        parameters := parameters.push (name, .real)
  for side in given ++ sides do
    for name in ← namesOf side do
      if unknowns.contains name || variableNames.contains name then
        fail side m!"{renderName name} cannot occur in the data or in an assumption"
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let term := realTermOver parameters
    let locals := parameters.map fun (name, kind) ↦
      (name, fun _ ↦ (pure kind.type : TermElabM Lean.Expr))
    withLocalDeclsD locals fun parameterVariables ↦ do
    let facts ← conditions.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    withLocalDeclsDND facts fun facts ↦ do
    withLocalDeclsD (unknowns.map (·, fun _ ↦ pure real)) fun points ↦ do
    -- The weighted square of the difference, a function of the variables.
    let (square, model') ← withLocalDeclsD (variableNames.map (·, fun _ ↦ pure real)) fun xs ↦ do
      let difference ← mkAppM ``HSub.hSub #[← term left, ← term model]
      unless ← Quadratic.isLinearIn points difference do
        throwErrorAt model "fit: the model is not linear in the unknown\
          {if points.size = 1 then "" else "s"} {renderNames unknowns.toList}"
      let square ← mkAppM ``HPow.hPow #[difference, mkNatLit 2]
      let square ← match input.weight? with
        | some weight => mkAppM ``HMul.hMul #[← term weight, square]
        | none => pure square
      return (← mkLambdaFVars xs square, ← mkLambdaFVars xs (← term model))
    let source : Unmet → MetaM Source ← match input.source with
      | .data _ values => do
          let values ← values.mapM fun point ↦ point.mapM fun x ↦ (term x : TermElabM _)
          pure fun _ ↦ return .data values
      | .laws declarations => do
          let readings ← declarations.mapM (elabLaw "fit" parameters)
          pure fun unmet ↦ return .laws variableNames (← lawsOf unmet declarations readings)
      | .interval _ lower upper => do
          let lower ← term lower
          let upper ← term upper
          pure fun _ ↦ return .interval variableNames[0]! lower upper
    let action (unmet : Unmet) : MetaM (Answer × Lean.Expr) := do
      (← source unmet).objective unmet (fun values ↦ return square.beta values)
        fun binders objective ↦ do
          let problem : Problem := { unknowns := points, objective := objective.value }
          let answer ← problem.answer unmet (some (objective.written, objective.equation))
          let some value := answer.value?
            | throwError "the weighted sum of squares is unbounded below, because a weight is \
                negative"
          return ({ answer with
            proposition := ← mkForallFVars binders answer.proposition
            proof := ← mkLambdaFVars binders answer.proof }, value)
    let finish (hypotheses : Array Lean.Expr) (result : Answer × Lean.Expr) :
        MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
      let (answer, value) := result
      let binders := parameterVariables ++ facts ++ hypotheses
      let proposition ← mkForallFVars binders answer.proposition
      let step : UncheckedExplanationStep := {
        label := "Least squares", proposition
        proof := ← mkExpectedTypeHint (← mkLambdaFVars binders answer.proof) proposition
        theoremName? := Quadratic.mainTheorem? answer.proof }
      let report ← evidenceReportMessage #[step]
      let conditions ← (facts ++ hypotheses).mapM fun h ↦ do renderProp (← inferType h)
      -- The model with the values of the unknowns.
      let fitted ← lambdaTelescope model' fun _ body ↦ do
        let body := body.replace fun e ↦ (answer.solution.find? (·.1 == e)).map (·.2)
        renderTerm (← withoutZeros body)
      let origin := match input.source with
        | .data _ values => s!"{values.size} points"
        | .laws declarations => ", ".intercalate (declarationTexts declarations).toList
        | .interval x lower upper =>
            s!"{surfaceText x} in [{surfaceText lower}, {surfaceText upper}]"
      let summary : ReportSummary := {
        domain := domainText (unknowns.map (·, .real) ++ parameters)
        input := surfaceText (LinearAlgebra.unparen body)
        inputType := origin
        output := if answer.equations.isEmpty then "every value of the unknowns"
          else ", ".intercalate answer.equations.toList
        outputType := "least squares"
        furtherResults := #[("Fit", s!"{surfaceText left} ≈ {fitted}"),
          (match input.source with
            | .data .. => "Sum of squares"
            | .laws .. => "Mean square"
            | .interval .. => "Integral of the square", ← renderTerm value)]
        conditions? := if conditions.isEmpty then none
          else some (", ".intercalate conditions.toList) }
      return (proposition, summary, #[report])
    try withConditions action finish
    catch error => throwErrorAt body "fit: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

end CAS.Command.Fit

namespace CAS.Command

open Lean Elab Command

/-- A part of the brackets of `#cas [fit a b, …]`. -/
declare_syntax_cat casFitPart (behavior := both)

/-- Independent random variables with the same law. -/
syntax (name := casFitLaw) atomic(ident+ " ~ ") term : casFitPart

/-- The weight of the square. -/
syntax (name := casFitWeight) atomic(&"weight" " := ") term : casFitPart

/-- The variable of an interval. -/
syntax (name := casFitInterval) atomic(ident " in " "[") term ", " term "]" : casFitPart

/-- Data points `(x, y) ∈ [(0, 1), …]`, or an assumption on the parameters. -/
syntax (name := casFitTerm) term : casFitPart

/-- `#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)` fits a model to data: it gives
the values of the unknowns `a`, `b` for which the sum of the squares of `y - (a + b*x)` over the
points is as small as possible, with this sum. The variables can also come from an interval, as in
`#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)`, where the square is integrated, or from independent
random variables with given laws, as in `#cas [fit a b, X ~ Normal 0 1] (X^2 ≈ a + b*X)`, where its
expectation is taken. The laws are those of `#cas [expectation]`.

## Theorem
For all values of the parameters and of the unknowns the report proves
`m ≤ S ∧ (S = m ↔ a = s ∧ b = t)`, where `S` is the sum
`(List.map (fun p ↦ (p.2 - (a + b * p.1)) ^ 2) [(0, 1), …]).sum`, the integral
`∫ x in 0..1, (exp x - (a + b * x)) ^ 2`, or the expectation `∫ ω, (Y ω - (a + b * X ω)) ^ 2 ∂P`.
When the data do not determine the unknowns, the equations give some of them in terms of the others.
The minimum is that of a quadratic function, `CAS.Analysis.AttainedWhen.square`.

## Conditions and limits
The model is linear in the unknowns, and any function of the variables otherwise. Data and
endpoints are exact numbers or contain parameters. The conditions on the parameters are printed
under `Conditions`. For an interval the products of the functions in the model need an
antiderivative that `#cas [integrate x]` finds, and for a law they are the functions that
`#cas [expectation]` reads.

## Options
A part `weight := w` of the brackets multiplies the square by a function `w` of the variables, as in
`#cas [fit a b, x in [-1, 1], weight := 1 - x^2] (x^3 ≈ a + b*x)`. The theorem is about
the weighted sum as it is. When a negative weight makes it unbounded below, the command says so.
Other parts, such as `0 < s`, are assumptions on the parameters.

## Examples
```lean
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)
```
```output
Output (least squares): a = 7/6, b = 3/2
Fit: y ≈ 7/6 + 3/2*x
Sum of squares: 1/6
```
```lean
#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)
```
```output
Output (least squares): a = 4*e - 10, b = 18 - 6*e
Fit: exp x ≈ 4*e - 10 + (18 - 6*e)*x
Integral of the square: 20*e - 7*exp(2)/2 - 57/2
```
```lean
#cas [fit a b, S ~ Normal m (s^2), N ~ Normal 0 (r^2), 0 < s, 0 < r] (S ≈ a + b*(S + N))
```
```output
Output (least squares): a = m*r^2/(s^2 + r^2), b = s^2/(s^2 + r^2)
Fit: S ≈ m*r^2/(s^2 + r^2) + s^2/(s^2 + r^2)*(S + N)
Mean square: s^2*r^2/(s^2 + r^2)
Conditions: 0 < s, 0 < r
```

## In a proof
```lean
theorem fit_square (a b : ℝ) :
    1 / 180 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
      (∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 180 ↔ a = -1 / 6 ∧ b = 1) := by
  cas
```

## See also
Mathematica `Fit` and `LeastSquares`, NumPy `polyfit`. The modes `leastSquares` for a linear
system, `minimize` for a quadratic function, `interpolatingPolynomial`, and `expectation`.

## Possible issues
```lean
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ exp (a*x))
```
```output
fit: the model is not linear in the unknown a
```
```lean
#cas [fit a, x in [0, 1]] (exp (x^2) ≈ a)
```
```output
fit: no antiderivative of exp(x^2)^2 was found
```
-/
syntax (name := casFitCommand)
  "#cas" "[" &"fit" ident+ ("," casFitPart)+ "]" term : command

elab_rules : command
  | `(#cas [fit $unknowns:ident* $[, $parts:casFitPart]*] $body:term) => do
      let mut declarations := #[]
      let mut sources := #[]
      let mut weight? := none
      let mut assumptions := #[]
      for part in parts do
        match part with
        | `(casFitPart| $randoms:ident* ~ $law:term) =>
            let read ← try Expectation.readLaw law
              catch error => throwErrorAt law "fit: {error.toMessageData}"
            declarations := declarations.push { randoms, law := read, written := law }
        | `(casFitPart| $x:ident in [$lower:term, $upper:term]) =>
            sources := sources.push (.interval x lower upper)
        | `(casFitPart| weight := $w:term) =>
            if weight?.isSome then throwErrorAt part "fit: there is a second weight"
            weight? := some w
        | `(casFitPart| $pattern:term ∈ $list:term) =>
            sources := sources.push (← Fit.readData pattern list)
        | `(casFitPart| $assumption:term) => assumptions := assumptions.push assumption
        | _ => throwUnsupportedSyntax
      unless declarations.isEmpty do sources := sources.push (.laws declarations)
      let #[source] := sources
        | throwError "fit: the variables come from one list of points, as in \
            (x, y) ∈ [(0, 1), (1, 3)], from an interval, as in x in [0, 1], or from laws, as in \
            X ~ Normal 0 1"
      Fit.logFit (← getRef) { unknowns, source, weight?, assumptions } body

end CAS.Command
