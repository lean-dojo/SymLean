/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ExpectationSolver
public import CAS.Command.Headline
public import CAS.Command.Ideal
public import CAS.Command.PolySystems
public meta import CAS.Command.ExpectationSolver
public meta import CAS.Command.Headline
public meta import CAS.Command.Ideal
public meta import CAS.Command.PolySystems

/-!
# Expectations, variances and covariances

`#cas [expectation X ~ Normal m v] f` gives the expectation of a function of random variables with
known laws, and the modes `variance` and `covariance` give the second moments about the means.

## Main definitions

* `LawForm`, `lawForms`: the names of the laws in the commands and their measures.
* `Quantity`, `Quantity.solve`: an expectation, a variance or a covariance, from the expectations
  that it needs.
* `logExpectation`: the commands.
-/

public meta section

namespace CAS.Command.Expectation

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression (realNumeral)

/-! ## Quantities -/

/-- A quantity of functions of the random variables. The functions take the values of the
variables. -/
inductive Quantity where
  /-- The expectation of a function. -/
  | expectation (f : Array Lean.Expr → MetaM Lean.Expr)
  /-- The variance of a function. -/
  | variance (f : Array Lean.Expr → MetaM Lean.Expr)
  /-- The covariance of two functions. -/
  | covariance (f g : Array Lean.Expr → MetaM Lean.Expr)

/-- The expectation of `1`, which is `1`, so that the measure is a probability measure. -/
def totalMass (unmet : Unmet) (source : Source) : MetaM Solution := do
  let solution ← solve unmet source fun _ ↦ realNumeral 1
  let (value, equation) ← simplifyValue unmet solution.value
  unless value.nat? == some 1 do throwError "the total mass of the law is not 1"
  let reflexive ← withLocalDeclD `ω solution.function.bindingDomain! fun ω ↦ do
    mkLambdaFVars #[ω] (← mkEqRefl (solution.function.beta #[ω]))
  return { solution with
    value
    proof := ← mkAppM ``Probability.HasExpectation.congr
      #[solution.proof, reflexive, ← mkEqSymm equation] }

/-- The expectations that a quantity needs. For a variance or a covariance the first one is that of
`1`, which shows that the measure is a probability measure. -/
def Quantity.solutions (quantity : Quantity) (unmet : Unmet) (source : Source) :
    MetaM (Array Solution) := do
  let square (f : Array Lean.Expr → MetaM Lean.Expr) (values : Array Lean.Expr) :
      MetaM Lean.Expr := do mkAppM ``HPow.hPow #[← f values, mkNatLit 2]
  match quantity with
  | .expectation f => return #[← solve unmet source f]
  | .variance f =>
      return #[← totalMass unmet source, ← solve unmet source f,
        ← solve unmet source (square f)]
  | .covariance f g =>
      return #[← totalMass unmet source, ← solve unmet source f, ← solve unmet source g,
        ← solve unmet source (square f), ← solve unmet source (square g),
        ← solve unmet source fun values ↦ do
          mkAppM ``HMul.hMul #[← f values, ← g values]]

/-- The equation between a quantity and its value in terms of the expectations of
`Quantity.solutions`. -/
def Quantity.equation (quantity : Quantity) (solutions : Array Solution) : MetaM Lean.Expr := do
  let proofs := solutions.map (·.proof)
  match quantity with
  | .expectation _ => mkAppM ``Probability.HasExpectation.integral_eq proofs
  | .variance _ => mkAppM ``Probability.HasExpectation.variance_eq proofs
  | .covariance .. => mkAppM ``Probability.HasExpectation.covariance_eq proofs

/-- The solution for a random variable `X`, from the one for its law and a proof of
`HasLaw X law P`. -/
def Solution.comp (solution : Solution) (random hasLaw : Lean.Expr) (point : Name := `ω) :
    MetaM Solution := do
  let .forallE _ space _ _ ← whnf (← inferType random) | throwError "expected a random variable"
  let function ← withLocalDeclD point space fun ω ↦ do
    mkLambdaFVars #[ω] (solution.function.beta #[(mkApp random ω).headBeta])
  let proof ← mkAppM ``Probability.HasExpectation.comp #[solution.proof, hasLaw]
  let some measure := (← whnfR (← inferType proof)).getAppArgs[2]?
    | throwError "internal error: expected an expectation"
  return { solution with
    function
    proof := ← mkExpectedTypeHint proof
      (← mkAppM ``Probability.HasExpectation #[measure, function, solution.value]) }

/-- A quantity `left` with its value and the proof of `left = value`. -/
structure Value where
  /-- The quantity, such as `∫ ω, f ω ∂P`. -/
  left : Lean.Expr
  /-- The value. -/
  value : Lean.Expr
  /-- The proof of `left = value`. -/
  proof : Lean.Expr

/-- The value of a quantity with the proof that `simplifyValue` gave for its raw value. -/
def Quantity.valueOf (quantity : Quantity) (solutions : Array Solution)
    (simplified : Lean.Expr × Lean.Expr) : MetaM Value := do
  let equation ← quantity.equation solutions
  let some measure := (← whnfR (← inferType solutions[0]!.proof)).getAppArgs[2]?
    | throwError "internal error: expected an expectation"
  let function (i : ℕ) : Lean.Expr := solutions[i]!.function.eta
  let left ← match quantity with
    | .expectation _ => mkAppM ``MeasureTheory.integral #[measure, solutions[0]!.function]
    | .variance _ => mkAppM ``ProbabilityTheory.variance #[function 1, measure]
    | .covariance .. => mkAppM ``ProbabilityTheory.covariance #[function 1, function 2, measure]
  return { left, value := simplified.1, proof := ← mkEqTrans equation simplified.2 }

/-- The value of a quantity from the expectations that it needs. -/
def Quantity.simplify (quantity : Quantity) (unmet : Unmet) (solutions : Array Solution) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let some (_, _, raw) := (← inferType (← quantity.equation solutions)).eq?
    | throwError "internal error: an equation"
  simplifyValue unmet raw

/-! ## Laws -/

/-- What an argument of a law ranges over. -/
inductive ArgumentKind where
  /-- A real number. -/
  | real
  /-- A real number `v` with `0 ≤ v`. -/
  | nonnegative
  /-- A probability, a real number `p` with `0 ≤ p` and `p ≤ 1`. -/
  | probability
  /-- A natural number. -/
  | natural
  /-- An integer. -/
  | integer
  deriving BEq

/-- The type of the elaborated argument, before its conditions. -/
def ArgumentKind.type : ArgumentKind → Lean.Expr
  | .natural => mkConst ``Nat
  | .integer => mkConst ``Int
  | _ => mkConst ``Real

/-- A law with a name in the commands. -/
structure LawForm where
  /-- The name. -/
  name : Name
  /-- The arguments with their kinds. -/
  arguments : Array (String × ArgumentKind)
  /-- The measure on the real numbers. -/
  measure : Array Lean.Expr → MetaM Lean.Expr
  /-- What the values are. -/
  values : ArgumentKind := .real

/-- How the law is written. -/
def LawForm.usage (form : LawForm) : String :=
  " ".intercalate (s!"{form.name}" :: (form.arguments.map (·.1)).toList)

/-- A law on the natural numbers or the integers as a law on the real numbers. -/
def realLaw (law : Lean.Expr) : MetaM Lean.Expr := do
  let some space := (← whnfR (← inferType law)).getAppArgs[0]? | throwError "expected a measure"
  if space.isConstOf ``Real then return law
  let cast ← withLocalDeclD `k space fun k ↦ do
    if space.isConstOf ``Nat then
      mkLambdaFVars #[k] (← mkAppOptM ``Nat.cast #[mkConst ``Real, none, k])
    else if space.isConstOf ``Int then
      mkLambdaFVars #[k] (← mkAppOptM ``Int.cast #[mkConst ``Real, none, k])
    else throwError "a law is a measure on ℝ, ℕ or ℤ, and this one is on {space}"
  mkAppM ``MeasureTheory.Measure.map #[cast.eta, law]

/-- The laws with a name. -/
def lawForms : Array LawForm := #[
  { name := `Normal, arguments := #[("m", .real), ("v", .nonnegative)]
    measure := mkAppM ``ProbabilityTheory.gaussianReal },
  { name := `Exponential, arguments := #[("r", .real)]
    measure := mkAppM ``ProbabilityTheory.expMeasure },
  { name := `Gamma, arguments := #[("a", .real), ("r", .real)]
    measure := mkAppM ``ProbabilityTheory.gammaMeasure },
  { name := `ChiSquared, arguments := #[("k", .real)]
    measure := fun arguments ↦ do
      let two ← realNumeral 2
      mkAppM ``ProbabilityTheory.gammaMeasure #[← mkAppM ``HDiv.hDiv #[arguments[0]!, two],
        ← mkAppM ``HDiv.hDiv #[← realNumeral 1, two]] },
  { name := `Beta, arguments := #[("a", .real), ("b", .real)]
    measure := mkAppM ``ProbabilityTheory.betaMeasure },
  { name := `Uniform, arguments := #[("a", .real), ("b", .real)]
    measure := fun arguments ↦ do
      mkAppM ``ProbabilityTheory.cond #[← mkAppOptM ``MeasureTheory.volume #[mkConst ``Real, none],
        ← mkAppM ``Set.Icc arguments] },
  { name := `Pareto, arguments := #[("b", .real), ("r", .real)]
    measure := mkAppM ``ProbabilityTheory.paretoMeasure },
  { name := `Poisson, arguments := #[("r", .nonnegative)]
    values := .natural
    measure := fun arguments ↦ do
      realLaw (← mkAppM ``ProbabilityTheory.poissonMeasure arguments) },
  { name := `Binomial, arguments := #[("n", .natural), ("p", .probability)]
    values := .natural
    measure := fun arguments ↦ do
      realLaw (← mkAppM ``ProbabilityTheory.binomial arguments) },
  { name := `Bernoulli, arguments := #[("p", .probability)]
    measure := fun arguments ↦ do
      mkAppM ``ProbabilityTheory.bernoulliMeasure
        #[← realNumeral 1, ← realNumeral 0, arguments[0]!] },
  { name := `Geometric, arguments := #[("p", .probability)]
    values := .natural
    measure := fun arguments ↦ do
      realLaw (← mkAppM ``ProbabilityTheory.geometricMeasure arguments) },
  { name := `DiscreteUniform, arguments := #[("a", .integer), ("b", .integer)]
    values := .integer
    measure := fun arguments ↦ do
      realLaw (← mkAppM ``ProbabilityTheory.uniformOn #[← mkAppM ``Set.Icc arguments]) }]

/-- The argument of a measure for the number `value`, with a proof of its conditions. The result is
`none` when a condition was recorded in `unmet`. -/
def ArgumentKind.toArgument (kind : ArgumentKind) (unmet : Unmet) (value : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let real := mkConst ``Real
  match kind with
  | .real | .natural | .integer => return some value
  | .nonnegative =>
      if let some k := value.nat? then return some (← mkNumeral (mkConst ``NNReal) k)
      let zero ← realNumeral 0
      let some proof ← require? unmet (← mkAppM ``LE.le #[zero, value]) | return none
      return some (← mkAppM ``NNReal.mk #[value, proof])
  | .probability =>
      let lower? ← require? unmet (← mkAppM ``LE.le #[← realNumeral 0, value])
      let upper? ← require? unmet (← mkAppM ``LE.le #[value, ← realNumeral 1])
      let (some lower, some upper) := (lower?, upper?) | return none
      let interval := mkConst ``unitInterval
      let predicate ← withLocalDeclD `x real fun x ↦ do
        mkLambdaFVars #[x] (← mkAppM ``Membership.mem #[interval, x])
      let proof ← mkExpectedTypeHint (← mkAppM ``And.intro #[lower, upper])
        (predicate.beta #[value])
      return some (← mkAppOptM ``Subtype.mk #[real, predicate, value, proof])

/-! ## The input -/

/-- The law of some variables as it is written. -/
inductive LawSyntax where
  /-- A law of `lawForms` with its arguments. -/
  | named (form : LawForm) (arguments : Array (TSyntax `term))
  /-- A measure of Mathlib. -/
  | term (law : TSyntax `term)

/-- Run `x` with the names of the laws of Mathlib in scope. -/
private def withProbabilityNames {α : Type} (x : TermElabM α) : TermElabM α :=
  let opened : List OpenDecl := [.simple `ProbabilityTheory [], .simple `MeasureTheory []]
  withTheReader Core.Context
    (fun context ↦ { context with openDecls := opened ++ context.openDecls }) x

/-- Read a law. -/
def readLaw (law : TSyntax `term) : CommandElabM LawSyntax := do
  let law : TSyntax `term := ⟨LinearAlgebra.unparen law⟩
  let (head, arguments) : TSyntax `term × Array (TSyntax `term) := match law with
    | `($head:term $arguments:term*) => (head, arguments)
    | _ => (law, #[])
  if head.raw.isIdent then
    if let some form := lawForms.find? (·.name == head.raw.getId.eraseMacroScopes) then
      unless arguments.size = form.arguments.size do
        throwErrorAt law "the law is written {form.usage}"
      return .named form arguments
  return .term law

/-- The variables of one part `X ~ law` with their law. -/
structure Declaration where
  /-- The names of the variables. -/
  randoms : Array (TSyntax `ident)
  /-- The law. -/
  law : LawSyntax
  /-- The law as it is written. -/
  written : TSyntax `term

/-- The names of the parameters with their types, in the order of the input. -/
abbrev Parameters := Array (Name × ArgumentKind)

/-- Elaborate a real term over the local variables of its names. A name of an integer or a natural
number stands for the real number. -/
def realTermOver (parameters : Parameters) (stx : TSyntax `term) : TermElabM Lean.Expr := do
  let reified ← parseWithLeading stx []
  let names : Array (TSyntax `term) ← reified.names.toArray.mapM fun name ↦ do
    let x := mkIdent name
    match parameters.find? (·.1 == name) with
    | some (_, .natural) => `((($x : ℕ) : ℝ))
    | some (_, .integer) => `((($x : ℤ) : ℝ))
    | _ => `($x)
  let value ← reified.inputTerm fun i ↦ names[i.val]!
  let value ← Term.withoutErrToSorry <| Term.elabTermEnsuringType value (some (mkConst ``Real))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- Elaborate a term of the type `type` in Lean's syntax. -/
def typedTerm (type? : Option Lean.Expr) (stx : TSyntax `term) : TermElabM Lean.Expr := do
  let value ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type?
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- An assumption on the parameters: the relation and its sides. -/
partial def readAssumption (command : String) (stx : TSyntax `term) :
    CommandElabM (Array (Name × TSyntax `term × TSyntax `term)) := do
  match stx with
  | `(($inner:term)) => readAssumption command inner
  | `($a ∧ $b) => return (← readAssumption command a) ++ (← readAssumption command b)
  | `($a < $b) => return #[(``LT.lt, a, b)]
  | `($a > $b) => return #[(``LT.lt, b, a)]
  | `($a ≤ $b) => return #[(``LE.le, a, b)]
  | `($a ≥ $b) => return #[(``LE.le, b, a)]
  | `($a ≠ $b) => return #[(``Ne, a, b)]
  | _ => throwErrorAt stx "{command}: an assumption on the parameters is an inequality, such \
      as r > 0"

/-! ## The commands -/

/-- A statement of the report with its proof. -/
private structure Statement where
  /-- What it says. -/
  label : String
  /-- The proposition. -/
  proposition : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr
  /-- The theorem behind it. -/
  theoremName : Name
  deriving Inhabited

/-- The result of the search under the final conditions. -/
private structure Outcome where
  /-- The value. -/
  value : Lean.Expr
  /-- The statements, over the parameters and the conditions. -/
  statements : Array Statement
  deriving Inhabited

/-- Introduce a probability space with random variables of the given laws, and independent when
there are several. -/
def withRandoms {α : Type} [Inhabited α] (names : Array Name) (laws : Array Lean.Expr)
    (k : (binders : Array Lean.Expr) → Source → MetaM α) : MetaM α := do
  let u := Level.param `u
  withLocalDecl `Ω .implicit (.sort (.succ u)) fun space ↦ do
  withLocalDecl `mΩ .instImplicit (← mkAppM ``MeasurableSpace #[space]) fun structure' ↦ do
  let measures ← mkAppOptM ``MeasureTheory.Measure #[space, structure']
  withLocalDecl `P .implicit measures fun measure ↦ do
  let types ← laws.mapM fun law ↦ do
    let some values := (← whnfR (← inferType law)).getAppArgs[0]? | throwError "expected a measure"
    mkArrow space values
  withLocalDecls ((names.zip types).map fun (name, type) ↦ (name, .implicit, fun _ ↦ pure type))
      fun randoms ↦ do
    let hypotheses ← (randoms.zip laws).mapM fun (X, law) ↦ do
      return (`h, ← mkAppM ``ProbabilityTheory.HasLaw #[X, law, measure])
    withLocalDeclsDND hypotheses fun proofs ↦ do
      let all := #[space, structure', measure] ++ randoms ++ proofs
      if randoms.size = 1 then
        k all (.independent measure randoms default laws proofs)
      else
        let vector ← Tactic.RealExpression.vectorLiteral types[0]! randoms
        let family ← mkAppM ``ProbabilityTheory.iIndepFun #[vector, measure]
        withLocalDeclD `hindep family fun independence ↦
          k (all.push independence) (.independent measure randoms independence laws proofs)

/-- The solution for a law on `ℕ` or `ℤ` as an integral there. -/
def Solution.onOwnSpace (solution : Solution) (law : Lean.Expr) : MetaM Solution := do
  let (``MeasureTheory.Measure.map, #[_, _, _, _, cast, base]) := law.getAppFnArgs
    | return solution
  let measurable ← mkAppM ``measurable_of_countable #[cast]
  let hasLaw ← mkAppM ``ProbabilityTheory.hasLaw_map #[← mkAppOptM ``Measurable.aemeasurable
    #[none, none, none, none, none, some base, some measurable]]
  solution.comp cast hasLaw `k

/-- Solve for one variable under its law, and state the result for the law and for a random variable
with this law. -/
private def solveOne (unmet : Unmet) (quantity : Quantity) (label : String) (name : Name)
    (law : Lean.Expr) : MetaM Outcome := do
  let solutions ← quantity.solutions unmet (.identity law)
  let simplified ← quantity.simplify unmet solutions
  let some theoremName := solutions.back!.theorems.back? <|> solutions[0]!.theorems[0]?
    | throwError "the function is constant"
  let statementOf (solutions : Array Solution) (label : String) (binders : Array Lean.Expr) :
      MetaM Statement := do
    let value ← quantity.valueOf solutions simplified
    let proposition ← mkEq value.left value.value
    return { label
             proposition := ← mkForallFVars binders proposition
             proof := ← mkLambdaFVars binders (← mkExpectedTypeHint value.proof proposition)
             theoremName }
  let own ← solutions.mapM (·.onOwnSpace law)
  let first ← statementOf own label #[]
  let second ← withRandoms #[name] #[law] fun binders source ↦ do
    let .independent _ randoms _ _ proofs := source | throwError "internal error"
    statementOf (← solutions.mapM (·.comp randoms[0]! proofs[0]!))
      s!"{label} of a random variable with this law" binders
  let mut statements := #[first, second]
  if let .expectation _ := quantity then
    let proof ← mkAppM ``Probability.HasExpectation.integrable #[own[0]!.proof]
    statements := statements.push {
      label := "The expectation exists", proposition := ← inferType proof, proof, theoremName }
  return { value := simplified.1, statements }

/-- Solve for independent variables with the given laws. -/
private def solveIndependent (unmet : Unmet) (quantity : Quantity) (label : String)
    (names : Array Name) (laws : Array Lean.Expr) : MetaM Outcome :=
  withRandoms names laws fun binders source ↦ do
    let solutions ← quantity.solutions unmet source
    let simplified ← quantity.simplify unmet solutions
    let value ← quantity.valueOf solutions simplified
    let proposition ← mkEq value.left value.value
    return {
      value := simplified.1
      statements := #[{
        label, proposition := ← mkForallFVars binders proposition
        proof := ← mkLambdaFVars binders (← mkExpectedTypeHint value.proof proposition)
        theoremName := ``Probability.HasExpectation.prod }] }

/-- The kinds of the commands. -/
inductive Mode where
  /-- `#cas [expectation …] f`. -/
  | expectation
  /-- `#cas [variance …] f`. -/
  | variance
  /-- `#cas [covariance …] (f, g)`. -/
  | covariance

/-- The name of a mode. -/
def Mode.name : Mode → String
  | .expectation => "expectation"
  | .variance => "variance"
  | .covariance => "covariance"

/-- The names of a term that the parser of `#cas` reads. -/
def namesOf (stx : TSyntax `term) : CommandElabM (List Name) :=
  return (← parseWithLeading stx []).names

/-- A term without the summands and factors `0` and the factors `1`, with signs before products. -/
def withoutZeros (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut theorems : SimpTheorems := {}
  for rule in [``zero_mul, ``mul_zero, ``zero_add, ``add_zero, ``one_mul, ``mul_one,
      ``neg_mul] do
    theorems ← theorems.addConst rule
  let context ← Simp.mkContext {} (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e context).1.expr

/-- The parameters with the sets over which they range. -/
def domainText (parameters : Parameters) : String :=
  let domains := #[(ArgumentKind.real, "ℝ"), (.natural, "ℕ"), (.integer, "ℤ")].filterMap
    fun (kind, set) ↦
      let names := (parameters.filter (·.2 == kind)).map (·.1)
      if names.isEmpty then none else some s!"{renderNames names.toList} ∈ {set}"
  if domains.isEmpty then "ℝ" else ", ".intercalate domains.toList

/-- The names of the random variables, each with one law. -/
def declaredNames (command : String) (declarations : Array Declaration) :
    CommandElabM (Array Name) := do
  let mut randoms : Array Name := #[]
  for declaration in declarations do
    for x in declaration.randoms do
      let name := x.getId.eraseMacroScopes
      checkVariable x command name
      if randoms.contains name then throwErrorAt x "{command}: {x} has two laws"
      randoms := randoms.push name
  return randoms

/-- The parameters of the laws. -/
def lawParameters (command : String) (randoms : Array Name) (declarations : Array Declaration) :
    CommandElabM Parameters := do
  let mut parameters : Parameters := #[]
  for declaration in declarations do
    if let .named form arguments := declaration.law then
      for (argument, (_, kind)) in arguments.zip form.arguments do
        for name in ← namesOf argument do
          if randoms.contains name then
            throwErrorAt argument
              "{command}: the law depends on the random variable {renderName name}"
          let kind := if kind == .natural || kind == .integer then kind else .real
          match parameters.find? (·.1 == name) with
          | some (_, old) =>
              if old != kind && kind != .real then
                if old == .real then
                  parameters := parameters.map fun p ↦ if p.1 == name then (name, kind) else p
                else
                  throwErrorAt argument
                    "{command}: {renderName name} is a natural number and an integer"
          | none => parameters := parameters.push (name, kind)
  return parameters

/-- A law with its elaborated arguments, or a measure. -/
abbrev LawReading := Option LawForm × Array Lean.Expr

/-- Elaborate the law of a declaration over the local variables of the parameters. -/
def elabLaw (command : String) (parameters : Parameters) (declaration : Declaration) :
    TermElabM LawReading := do
  match declaration.law with
  | .named form arguments =>
      let values ← (arguments.zip form.arguments).mapM fun (argument, _, kind) ↦
        if kind == .natural || kind == .integer then typedTerm (some kind.type) argument
        else realTermOver parameters argument
      return (some form, values)
  | .term law => do
      let measures ← mkAppOptM ``MeasureTheory.Measure #[mkConst ``Real, none]
      let known := ", ".intercalate (lawForms.map LawForm.usage).toList
      let value ← withProbabilityNames <| try typedTerm (some measures) law
        catch _ => try realLaw (← typedTerm none law)
          catch _ => throwErrorAt law "{command}: {law} is not a law. The laws are {known}, \
            and the measures of Mathlib on ℝ, ℕ and ℤ"
      return (none, #[value])

/-- The laws of all variables, under the conditions on their parameters. -/
def lawsOf (unmet : Unmet) (declarations : Array Declaration) (readings : Array LawReading) :
    MetaM (Array Lean.Expr) := do
  let mut found := #[]
  for (form, values) in readings, declaration in declarations do
    let law? ← match form with
      | none => pure values[0]?
      | some form => do
          let arguments ← (values.zip form.arguments).mapM fun (value, _, kind) ↦
            kind.toArgument unmet value
          match arguments.mapM id with
          | some arguments => some <$> form.measure arguments
          | none => pure none
    found := found ++ declaration.randoms.map fun _ ↦ law?
  let some laws := found.mapM id | throwError "conditions are missing"
  return laws

/-- The texts `X Y ~ law` of the declarations. -/
def declarationTexts (declarations : Array Declaration) : Array String :=
  declarations.map fun d ↦
    s!"{" ".intercalate (d.randoms.map (renderName ·.getId.eraseMacroScopes)).toList} ~ \
      {surfaceText d.written}"

/-- Run a command of this file. -/
def logExpectation (ref : Syntax) (mode : Mode) (declarations : Array Declaration)
    (assumptions : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let command := mode.name
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "{command}: {message}"
  if declarations.isEmpty then
    fail ref m!"a random variable is given with its law, as in #cas [{command} X ~ Normal 0 1]"
  let randoms ← declaredNames command declarations
  let functions ← match mode with
    | .covariance => match input with
        | `(($f:term, $g:term)) => pure #[f, g]
        | _ => fail input m!"the input is a pair (f, g) of functions"
    | _ => pure #[input]
  let mut parameters ← lawParameters command randoms declarations
  let conditions := (← assumptions.mapM (readAssumption command)).flatten
  for side in (conditions.flatMap fun (_, a, b) ↦ #[a, b]) ++ functions do
    for name in ← namesOf side do
      unless randoms.contains name || parameters.any (·.1 == name) do
        parameters := parameters.push (name, .real)
  for (_, a, b) in conditions do
    for side in [a, b] do
      if let some name := (← namesOf side).find? randoms.contains then
        fail side m!"an assumption is about the parameters, not about {renderName name}"
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let locals := parameters.map fun (name, kind) ↦
      (name, fun _ ↦ (pure kind.type : TermElabM Lean.Expr))
    withLocalDeclsD locals fun parameterVariables ↦ do
      let term := realTermOver parameters
      let given ← conditions.mapM fun (relation, a, b) ↦ do
        return (`h, ← mkAppM relation #[← term a, ← term b])
      let functions ← withLocalDeclsD (randoms.map (·, fun _ ↦ pure real)) fun values ↦
        functions.mapM fun f ↦ do mkLambdaFVars values (← term f)
      let function (i : ℕ) (values : Array Lean.Expr) : MetaM Lean.Expr :=
        return functions[i]!.beta values
      let quantity : Quantity := match mode with
        | .expectation => .expectation (function 0)
        | .variance => .variance (function 0)
        | .covariance => .covariance (function 0) (function 1)
      let readings ← declarations.mapM (elabLaw command parameters)
      withLocalDeclsDND given fun facts ↦ do
        let action (unmet : Unmet) : MetaM Outcome := do
          let laws ← lawsOf unmet declarations readings
          let label := match mode with
            | .expectation => "Expectation"
            | .variance => "Variance"
            | .covariance => "Covariance"
          if h : laws.size = 1 then solveOne unmet quantity label randoms[0]! laws[0]
          else solveIndependent unmet quantity label randoms laws
        let finish (conditions : Array Lean.Expr) (outcome : Outcome) :
            MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
          let binders := parameterVariables ++ facts ++ conditions
          let steps : Array UncheckedExplanationStep ← outcome.statements.mapM fun statement ↦ do
              let proposition ← mkForallFVars binders statement.proposition
              return { label := statement.label, proposition
                       proof := ← mkExpectedTypeHint
                         (← mkLambdaFVars binders statement.proof) proposition
                       theoremName? := some statement.theoremName }
          let report ← evidenceReportMessage steps
          let conditions ← (facts ++ conditions).mapM fun h ↦ do renderProp (← inferType h)
          let laws := declarationTexts declarations
          let summary : ReportSummary := {
            domain := domainText parameters
            input := surfaceText (LinearAlgebra.unparen input)
            inputType := ", ".intercalate laws.toList ++
              if randoms.size = 1 then "" else ", independent"
            output := ← renderTerm outcome.value
            outputType := command
            conditions? := if conditions.isEmpty then none
              else some (", ".intercalate conditions.toList) }
          let statement ← mkForallFVars binders outcome.statements[0]!.proposition
          return (statement, summary, #[report])
        try withConditions action finish
        catch error => throwErrorAt input "{command}: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

end CAS.Command.Expectation

namespace CAS.Command

open Lean Elab Command

/-- A part of the brackets of `#cas [expectation …]`: variables with their law, or an assumption. -/
declare_syntax_cat casRandomPart

/-- Independent variables with the same law. -/
syntax (name := casRandomLaw) atomic(ident+ " ~ ") term : casRandomPart

/-- An assumption on the parameters. -/
syntax (name := casRandomAssumption) term : casRandomPart

/-- `#cas [expectation X ~ law] f` gives the expectation of a function `f` of a random variable `X`
with the given law. Further variables with their laws follow, as in
`#cas [expectation X ~ Normal m v, Y ~ Exponential r] (X^2*Y)`, and they are independent. Several
names before one `~` are independent variables with the same law. Assumptions on the parameters,
such as `r > 0`, are further parts.

## Laws
`Normal m v` with the variance `v`, `Exponential r` and `Gamma a r` with the rate `r`,
`ChiSquared k`, `Beta a b`, `Uniform a b`, `Pareto b r` on `[b, ∞)`, `Poisson r`, `Binomial n p`,
`Bernoulli p`, `Geometric p` for the number of failures before the first success, and
`DiscreteUniform a b` on the integers from `a` to `b`. A term of the type `Measure ℝ`, `Measure ℕ`
or `Measure ℤ`, such as `gaussianReal 0 1`, is a law as well. A theorem with the attribute
`cas_law` adds a law, without any code.

## Theorem
For one variable the report proves `∫ x, f x ∂μ = A` for the measure `μ` of Mathlib, the same for
every random variable with this law, `HasLaw X μ P → ∫ ω, f (X ω) ∂P = A`, and that `f` is
integrable. For several variables it proves
`HasLaw X μ P → HasLaw Y ν P → … → iIndepFun ![X, Y, …] P → ∫ ω, f (X ω) (Y ω) … ∂P = A`. The
theorems about the laws are in `CAS.Probability`, and `CAS.Probability.HasExpectation.prod` is the
one for independent variables.

## Conditions and limits
The function is a sum of products of natural powers of the variables and exponentials of linear
forms in them, with coefficients that depend on the parameters. For `Exponential`, `Gamma`,
`ChiSquared`, `Beta` and `Pareto` it may also have powers `X ^ s` with real exponents, such as `1/X`
and `sqrt X`, and for `Beta` powers of `1 - X`. Exponentials are not read for `Beta` and `Pareto`,
and for `DiscreteUniform` the function is a polynomial. The degree in one variable is at most 40.
The conditions on the parameters under which the law is defined and the formula holds are printed
under `Conditions`; when they are false for the given numbers, the command says which one fails.

## Options
None.

## Examples
```lean
#cas [expectation X ~ Normal m v] X^4
```
```output
Output (expectation): m^4 + 6*v*m^2 + 3*v^2
Conditions: 0 ≤ v
```
```lean
#cas [expectation X ~ Gamma a r] 1/X
```
```output
Output (expectation): r/(a - 1)
Conditions: 0 < r, 1 < a
```
```lean
#cas [expectation X ~ Normal m v, Y ~ Exponential r] (X^2*Y)
```
```output
Output (expectation): (m^2 + v)/r
Conditions: 0 ≤ v, 0 < r
```

## In a proof
```lean
open MeasureTheory ProbabilityTheory in
theorem expectation_lognormal (m : ℝ) (v : NNReal) :
    ∫ x, Real.exp x ∂gaussianReal m v = Real.exp (m + v / 2) := by
  cas
```
`cas` proves equations and inequalities that contain expectations, variances, covariances, moments
and moment generating functions, for a law or for random variables with hypotheses `HasLaw X μ P`,
and it proves that a function is integrable.

## See also
Mathematica `Expectation`, SymPy `E`. The modes `variance` and `covariance`, and `integrate` for an
integral with a density of your own.

## Possible issues
```lean
#cas [expectation X ~ Pareto 1 2] X^2
```
```output
expectation: the formula needs 2 < 2, which is false here
```
The second moment of this law is infinite.
```lean
#cas [expectation X ~ Normal 0 1] sin X
```
```output
expectation: the function has the term sin(x), and only polynomials, powers x ^ s and exponentials
of linear forms in the variables are read
```
-/
syntax (name := casExpectationCommand)
  "#cas" "[" &"expectation" casRandomPart,+ "]" term : command

/-- `#cas [variance X ~ law] f` gives the variance of a function `f` of a random variable with the
given law, or of several independent variables, `#cas [variance X ~ law, Y ~ law', …] f`. The laws,
the functions and the assumptions are those of `#cas [expectation X ~ law] f`.

## Theorem
For one variable the report proves `Var[f; μ] = A` for the measure `μ` of Mathlib, and
`HasLaw X μ P → Var[fun ω ↦ f (X ω); P] = A`. For several variables it proves the second theorem
with all laws and the independence `iIndepFun ![X, Y, …] P` as hypotheses. The value is the
expectation of `f ^ 2` minus the square of that of `f`
(`CAS.Probability.HasExpectation.variance_eq`).

## Conditions and limits
Those of the mode `expectation`, for `f` and `f ^ 2`. The conditions make the second moment finite.

## Options
None.

## Examples
```lean
#cas [variance X ~ Binomial n p] X
```
```output
Output (variance): n*p*(1 - p)
Conditions: 0 ≤ p, p ≤ 1
```
```lean
#cas [variance X ~ Exponential r] sqrt X
```
```output
Output (variance): (4 - pi)/(4*r)
Conditions: 0 < r
```

## In a proof
```lean
open MeasureTheory ProbabilityTheory in
theorem variance_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (expMeasure r) P)
    (h : IndepFun X Y P) : Var[X + Y; P] = 2 + 1 / r ^ 2 := by
  cas
```

## See also
Mathematica `Variance`, SymPy `variance`. The modes `expectation` and `covariance`.

## Possible issues
```lean
#cas [variance X ~ Uniform 2 1] X
```
```output
variance: the formula needs 2 < 1, which is false here
```
-/
syntax (name := casVarianceCommand)
  "#cas" "[" &"variance" casRandomPart,+ "]" term : command

/-- `#cas [covariance X ~ law, …] (f, g)` gives the covariance of two functions of random variables
with the given laws. The variables are independent, so dependence comes from functions that share a
variable. The laws, the functions and the assumptions are those of `#cas [expectation X ~ law] f`.

## Theorem
For one variable the report proves `cov[f, g; μ] = A` for the measure `μ` of Mathlib, and
`HasLaw X μ P → cov[fun ω ↦ f (X ω), fun ω ↦ g (X ω); P] = A`. For several variables it proves the
second theorem with all laws and the independence `iIndepFun ![X, Y, …] P` as hypotheses. The value
is the expectation of `f * g` minus the product of those of `f` and `g`, for functions with finite
second moments (`CAS.Probability.HasExpectation.covariance_eq`).

## Conditions and limits
Those of the mode `expectation`, for `f * g`, `f ^ 2` and `g ^ 2`.

## Options
None.

## Examples
```lean
#cas [covariance X Y ~ Normal 0 1] (X + a*Y, X - Y)
```
```output
Output (covariance): 1 - a
```
```lean
#cas [covariance X ~ Uniform 0 1] (X, X^2)
```
```output
Output (covariance): 1/12
```

## In a proof
```lean
open MeasureTheory ProbabilityTheory in
theorem covariance_shared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 1 2) P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 3) P) (h : iIndepFun ![X, Y, Z] P) :
    cov[X + Y, X + Z; P] = 2 := by
  cas
```

## See also
Mathematica `Covariance`, SymPy `covariance`. The modes `expectation` and `variance`.

## Possible issues
```lean
#cas [covariance X ~ Normal 0 1] X^2
```
```output
covariance: the input is a pair (f, g) of functions
```
-/
syntax (name := casCovarianceCommand)
  "#cas" "[" &"covariance" casRandomPart,+ "]" term : command

/-- Read the parts of the brackets: the variables with their laws, and the assumptions. -/
def readParts (command : String) (parts : Array (TSyntax `casRandomPart)) :
    CommandElabM (Array Expectation.Declaration × Array (TSyntax `term)) := do
  let mut declarations := #[]
  let mut assumptions := #[]
  for part in parts do
    match part with
    | `(casRandomPart| $randoms:ident* ~ $law:term) =>
        let read ← try Expectation.readLaw law
          catch error => throwErrorAt law "{command}: {error.toMessageData}"
        declarations := declarations.push { randoms, law := read, written := law }
    | `(casRandomPart| $assumption:term) => assumptions := assumptions.push assumption
    | _ => throwUnsupportedSyntax
  return (declarations, assumptions)

/-- Run a command of this file. -/
private def runExpectation (mode : Expectation.Mode) (parts : Array (TSyntax `casRandomPart))
    (input : TSyntax `term) : CommandElabM Unit := do
  let (declarations, assumptions) ← readParts mode.name parts
  Expectation.logExpectation (← getRef) mode declarations assumptions input

elab_rules : command
  | `(#cas [expectation $parts,*] $input:term) => runExpectation .expectation parts.getElems input
  | `(#cas [variance $parts,*] $input:term) => runExpectation .variance parts.getElems input
  | `(#cas [covariance $parts,*] $input:term) => runExpectation .covariance parts.getElems input

end CAS.Command
