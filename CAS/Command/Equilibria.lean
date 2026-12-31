/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Linearization
public import CAS.Command.QuadraticMinimum
public meta import CAS.Command.Linearization
public meta import CAS.Command.QuadraticMinimum

/-!
# Equilibria: `#cas [equilibria x y]` and `#cas [fixedPoints x y]`

The commands read a system `x' = f ∧ y' = g`, whose right sides can contain parameters. It is a
system of differential equations, or a map, where `x'` is the next value of `x`. The commands find
all equilibria or fixed points (`CAS.Command.ParameterSystem`), and for each one the conditions on
the parameters under which it is stable or unstable (`CAS.Command.Linearization`).

## Main definitions

* `Equilibria.logEquilibria`: the command.
-/

public meta section

namespace CAS.Command.Equilibria

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Command.Expectation (Unmet withConditions realTermOver namesOf readAssumption)
open CAS.Command.Quadratic (readConstraints)
open CAS.Elaboration.RealExpression (realNumeral)

/-- The line for a point with neither a condition for stability nor one for instability. -/
private def undecided : String := "no condition found from the linear part"

/-- What the report says about one point. -/
private structure Point where
  /-- The point. -/
  text : String
  /-- The conditions under which the theorems about it hold. -/
  conditions : Array String
  /-- What is known about its stability. -/
  stability : String
  /-- The theorems. -/
  steps : Array UncheckedExplanationStep
  deriving Inhabited

/-- The theorem about all points of a system. -/
private structure AllPoints where
  /-- The theorem. -/
  proposition : Lean.Expr
  /-- Its proof. -/
  proof : Lean.Expr
  /-- The points. -/
  leaves : Array ParameterSystem.Leaf
  /-- The conditions of the theorem. -/
  conditions : Array String
  deriving Inhabited

/-- The text of a point, with the names of the unknowns that are arbitrary. -/
private def pointText (names : Array Name) (values : Array (Option Lean.Expr)) : MetaM String := do
  let entries ← (names.zip values).mapM fun (name, value?) ↦ match value? with
    | some value => renderTerm value
    | none => return renderName name
  let free := (names.zip values).filterMap fun (name, value?) ↦
    if value?.isNone then some (renderName name) else none
  let point := if let #[entry] := entries then entry else s!"({", ".intercalate entries.toList})"
  return if free.isEmpty then point else s!"{point} for every {", ".intercalate free.toList}"

/-- Find all points of a system, with the theorem. The array `binders` has the parameters and the
hypotheses about them, and `domain` the names and the types of the hypotheses about the unknowns. -/
private def allPoints (map : Bool) (names : Array Name)
    (binders unknowns functions : Array Lean.Expr) (domain : Array (Name × Lean.Expr)) :
    MetaM AllPoints := do
  let zero ← realNumeral 0
  let equations := (functions.zip unknowns).map fun (f, x) ↦ (f, if map then x else zero)
  let search (unmet : Unmet) := do
    try ParameterSystem.solve unmet unknowns equations
    catch error =>
      unless (← unmet.get).isEmpty do throw error
      let point := ", ".intercalate (names.map fun x ↦ s!"{renderName x} = 0").toList
      throwError "{error.toMessageData}. The command can decide the stability of a given point, \
        such as {point} in the brackets"
  withLocalDeclsDND domain fun domain ↦ do
  withConditions search fun more solution ↦ do
    let binders := binders ++ unknowns ++ domain ++ more
    let proposition ← mkForallFVars binders (← instantiateMVars (← inferType solution.proof))
    let conditions ← (domain ++ more).mapM fun h ↦ do renderProp (← inferType h)
    return { proposition, proof := ← mkLambdaFVars binders solution.proof
             leaves := solution.leaves, conditions }

/-- The strict form of a condition `a ≤ b`; other conditions stay. A square root of zero belongs to
an eigenvalue zero in general, where the linear part decides nothing. -/
private def strictForm (condition : Lean.Expr) : MetaM Lean.Expr := do
  match condition.le? with
  | some (_, a, b) => mkAppM ``LT.lt #[a, b]
  | none => return condition

/-- The stability of one point, with the theorems. The array `binders` has the parameters and the
hypotheses about them, and `text` names the point. -/
private def classifyPoint (map : Bool) (text : String)
    (binders unknowns functions : Array Lean.Expr)
    (values conditions : Array Lean.Expr) : MetaM Point := do
  let assumed := conditions.map fun c ↦ (`h, c)
  withLocalDeclsDND assumed fun assumed ↦ do
  -- The strict conditions can fail for all parameters, as for the root of `0`.
  if ← Stability.hypothesesContradict then
    return { text, conditions := #[], stability := undecided, steps := #[] }
  withConditions (Linearization.classify · map unknowns functions values) fun more result ↦ do
    let hypotheses := assumed ++ more
    let kind := if map then "fixed point" else "equilibrium"
    let mut parts := #[]
    let mut steps := #[]
    for (verdict?, word) in [(result.stable?, "stable"), (result.unstable?, "unstable")] do
      let some verdict := verdict? | continue
      let always := verdict.condition.isConstOf ``True
      let proof := if always then verdict.proof.beta #[mkConst ``True.intro] else verdict.proof
      let proof ← mkLambdaFVars (binders ++ hypotheses) proof
      let proposition ← instantiateMVars (← inferType proof)
      parts := parts.push <| ← if always then pure word
        else pure s!"{word} when {← renderProp verdict.condition}"
      steps := steps.push {
        label := s!"{(if word == "stable" then "Stable" else "Unstable")} {kind} {text}"
        proposition, proof
        theoremName? := some <| match map, word == "stable" with
          | false, true => ``Dynamics.StableEquilibrium.of_linearPart
          | false, false => ``Dynamics.UnstableEquilibrium.of_linearPart
          | true, true => ``Dynamics.StableFixedPoint.of_linearPart
          | true, false => ``Dynamics.UnstableFixedPoint.of_linearPart : UncheckedExplanationStep }
    let conditions ← hypotheses.mapM fun h ↦ do renderProp (← inferType h)
    let stability := if parts.isEmpty then undecided
      else ", ".intercalate parts.toList
    return { text, conditions, stability, steps }

/-- The stability of the points of a solution. An unknown that is arbitrary is a parameter of these
points, and the assumptions `domain` about it hold for them. -/
private def classifyLeaf (map : Bool) (names : Array Name)
    (binders unknowns functions domain : Array Lean.Expr) (leaf : ParameterSystem.Leaf) :
    MetaM Point := do
  let text ← pointText names leaf.values
  let entries := names.zip (unknowns.zip leaf.values)
  let free := entries.filterMap fun (name, x, value?) ↦
    if value?.isNone then some (name, x) else none
  withLocalDeclsDND (free.map fun (name, _) ↦ (name, mkConst ``Real)) fun arbitrary ↦ do
    let atPoint (e : Lean.Expr) := e.replaceFVars (free.map (·.2)) arbitrary
    let values := entries.map fun (_, x, value?) ↦ atPoint (value?.getD x)
    let assumed := (domain.filter (·.eq?.isNone)).map (·.replaceFVars unknowns values)
    let assumed := assumed.filter fun h ↦ arbitrary.any (·.occurs h)
    let conditions ← leaf.conditions.mapM fun c ↦ return atPoint (← strictForm c)
    classifyPoint map text (binders ++ arbitrary) unknowns functions values (conditions ++ assumed)

/-- Read the system as an array of right sides, in the order of the unknowns. -/
private def readSystem (command : String) (unknowns : Array Name) (input : TSyntax `term) :
    CommandElabM (Array (TSyntax `term)) := do
  let some equations := readConstraints input
    | throwErrorAt input "{command}: expected equations such as x' = x*(1 - y) ∧ y' = y*(x - 1)"
  let mut found : Array (Name × TSyntax `term) := #[]
  for (left, right) in equations do
    let name := left.raw.getId.eraseMacroScopes
    let some x := unknowns.find? fun x ↦ x.appendAfter "'" == name
      | throwErrorAt left "{command}: the left side of an equation is one of \
          {", ".intercalate (unknowns.map fun x ↦ renderName x ++ "'").toList}"
    if found.any (·.1 == x) then throwErrorAt left "{command}: {left} has two equations"
    found := found.push (x, right)
  unknowns.mapM fun x ↦ do
    let some (_, right) := found.find? (·.1 == x)
      | throwErrorAt input "{command}: there is no equation for {renderName x}'"
    return right

/-- Run `#cas [equilibria x y, …] system`, or `#cas [fixedPoints x y, …] system` when `map` is
true. -/
def logEquilibria (map : Bool) (ref : Syntax) (unknowns : Array (TSyntax `ident))
    (clauses : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let command := if map then "fixedPoints" else "equilibria"
  let names ← declareVariables command unknowns
  let functions ← readSystem command names input
  -- The assumptions, and the coordinates of a point.
  let mut assumptions : Array (Name × TSyntax `term × TSyntax `term) := #[]
  let mut given : Array (Name × TSyntax `term) := #[]
  let mut coordinates := #[]
  for clause in clauses do
    match readConstraints clause with
    | some equations =>
        for (a, b) in equations do
          let name := a.raw.getId.eraseMacroScopes
          if names.contains name && !(← namesOf b).any names.contains then
            if given.any (·.1 == name) then
              throwErrorAt clause "{command}: {renderName name} has two values"
            given := given.push (name, b)
            coordinates := coordinates.push (``Eq, a, b)
          else assumptions := assumptions.push (``Eq, a, b)
    | none => assumptions := assumptions ++ (← readAssumption command clause)
  -- Values for some of the unknowns are assumptions.
  if given.size < names.size then
    assumptions := assumptions ++ coordinates
    given := #[]
  let mut parameters : Array Name := #[]
  let sides := assumptions.flatMap fun (_, a, b) ↦ #[a, b]
  for term in functions ++ given.map (·.2) ++ sides do
    for name in ← namesOf term do
      unless names.contains name || parameters.contains name do parameters := parameters.push name
  let mut domain := #[]
  let mut facts := #[]
  for assumption in assumptions do
    let (_, a, b) := assumption
    if ((← namesOf a) ++ (← namesOf b)).any names.contains then domain := domain.push assumption
    else facts := facts.push assumption
  unless given.isEmpty || domain.isEmpty do
    throwErrorAt input "{command}: with a point there are no assumptions on the unknowns"
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let term := realTermOver #[]
    let declare (names : Array Name) := names.map (·, fun _ ↦ (pure real : TermElabM Lean.Expr))
    let relations (list : Array (Name × TSyntax `term × TSyntax `term)) : TermElabM _ :=
      list.mapM fun (relation, a, b) ↦ do
        return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    withLocalDeclsD (declare parameters) fun parameterVariables ↦ do
    withLocalDeclsDND (← relations facts) fun facts ↦ do
    withLocalDeclsD (declare names) fun points ↦ do
    try
      let functions ← functions.mapM term
      let binders := parameterVariables ++ facts
      let kind := if map then "fixed point" else "equilibrium"
      let kinds := if map then "fixed points" else "equilibria"
      let mut conditions ← facts.mapM fun h ↦ do renderProp (← inferType h)
      let mut steps : Array UncheckedExplanationStep := #[]
      let mut found : Array Point := #[]
      let mut texts := #[]
      if given.isEmpty then
        let domain ← relations domain
        let all ← allPoints map names binders points functions domain
        steps := steps.push {
          label := s!"All {kinds}", proposition := all.proposition, proof := all.proof
          theoremName? := some ``ParameterSystem.eq_of_linear }
        conditions := conditions ++ all.conditions
        for leaf in all.leaves do
          let text ← pointText names leaf.values
          let text ← if leaf.conditions.isEmpty then pure text
            else pure s!"{text} if {", ".intercalate (← leaf.conditions.mapM fun c ↦ do
                renderProp c).toList}"
          texts := texts.push text
          found := found.push
            (← classifyLeaf map names binders points functions (domain.map (·.2)) leaf)
      else
        let values ← names.mapM fun x ↦ do
          let some (_, value) := given.find? (·.1 == x) | throwError "internal error: a point"
          term value
        let point ← classifyPoint map (← pointText names (values.map some)) binders points
          functions values #[]
        texts := #[point.text]
        found := #[point]
      let further := found.map fun point ↦
        let conditions := if point.conditions.isEmpty then ""
          else s!" for {", ".intercalate point.conditions.toList}"
        (s!"Stability of {point.text}{conditions}", point.stability)
      steps := steps ++ found.flatMap (·.steps)
      let some first := steps[0]?
        | throwError "no condition for the stability or the instability of {texts[0]!} was found \
            from the eigenvalues of the matrix of the partial derivatives"
      let report ← evidenceReportMessage steps
      let summary : ReportSummary := {
        domain := s!"{renderNames (names ++ parameters).toList} ∈ ℝ"
        input := surfaceText (LinearAlgebra.unparen input)
        inputType := if map then "map" else "system of differential equations"
        output := if texts.isEmpty then "none"
          else (if texts.any (·.contains " if ") then "; " else ", ").intercalate texts.toList
        outputType := if texts.size = 1 then kind else kinds
        furtherResults := further
        conditions? := if conditions.isEmpty then none
          else some (", ".intercalate conditions.toList) }
      return (first.proposition, summary, #[report])
    catch error => throwErrorAt input "{command}: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

end CAS.Command.Equilibria

namespace CAS.Command

open Lean Elab Command

/-- `#cas [equilibria x y] (x' = f ∧ y' = g)` finds all equilibria of a system of differential
equations, the points where the right sides are zero, and says for each one whether it is stable.
The right sides contain the unknowns and parameters. Further parts of the brackets, as in
`[equilibria x, 0 < r]`, are assumptions on the parameters or on the unknowns, and an equation such
as `x + y = 1` leaves only the solutions that satisfy it. With
`[equilibria x y, x = a, y = b]` the command only decides the stability of the point `(a, b)`.

## Theorem
The report proves `f = 0 ∧ g = 0 ↔ x = a ∧ y = b ∨ …` with all solutions. For each point it proves
`CAS.Dynamics.StableEquilibrium`: from every start near the point there is a solution for all times
`t ≥ 0`, and every solution tends to the point with an exponential rate. Or it proves
`CAS.Dynamics.UnstableEquilibrium`: there is a ball around the point that solutions from starts
as near to it as one likes leave. The theorems are Lyapunov's indirect method,
`StableEquilibrium.of_linearPart` and `UnstableEquilibrium.of_linearPart`: all eigenvalues of the
matrix of the partial derivatives at the point have negative real part, or one of them has positive
real part. The conditions on the parameters are signs in the Routh table of the characteristic
polynomial.

## Conditions and limits
The condition for `stable` is exactly the one for the eigenvalues. The condition for `unstable` is
sufficient: when an entry of the Routh table is zero, only the signs of the coefficients are used,
and an eigenvalue beyond the axis can be missed. Then the report says that no condition was
found. When all eigenvalues lie in the closed region and one is on the boundary, the linear part
decides nothing. An unknown that is arbitrary in a solution is a parameter of these points, and the
stability conditions can contain it.

The search for all equilibria needs right sides that are rational functions of the unknowns. It uses
factors, equations that are linear in an unknown, and equations that are quadratic in a power of an
unknown, whose solutions have square roots. At a given point the right sides can also contain
`sin`, `cos`, `tan`, `exp`, `log`, `sqrt`, `arctan`, `sinh`, `cosh`, `tanh` and powers with constant
exponents. A condition that the assumptions don't give, such as a divisor that isn't zero, is
printed under `Conditions`.

## Options
None.

## Examples
Logistic growth:
```lean
#cas [equilibria x, 0 < r, 0 < K] (x' = r*x*(1 - x/K))
```
```output
Output (equilibria): 0, K
Stability of 0: unstable
Stability of K: stable
Conditions: 0 < r, 0 < K
```
An epidemic with births and deaths at the rate `m`. The disease stays when `m + g < b`:
```lean
#cas [equilibria x y, 0 < b, 0 < g, 0 < m] (x' = m - b*x*y - m*x ∧ y' = b*x*y - g*y - m*y)
```
```output
Output (equilibria): (1, 0), ((m + g)/b, m*(b - m - g)/((m + g)*b))
Stability of (1, 0): stable when b < m + g, unstable when m + g < b
Stability of ((m + g)/b, m*(b - m - g)/((m + g)*b)): stable when m + g < b, unstable when b < m + g
Conditions: 0 < b, 0 < g, 0 < m
```
A pendulum with friction, at its lowest point:
```lean
#cas [equilibria x y, x = 0, y = 0, 0 < d] (x' = y ∧ y' = -sin x - d*y)
```
```output
Output (equilibrium): (0, 0)
Stability of (0, 0): stable
Conditions: 0 < d
```

## In a proof
```lean
theorem pendulum_top (d : ℝ) :
    CAS.Dynamics.UnstableEquilibrium (fun v : Fin 2 → ℝ ↦ ![v 1, -Real.sin (v 0) - d * v 1])
      ![Real.pi, 0] := by
  cas
```

## See also
The mode `fixedPoints` for systems that move in steps, `stable` for the roots of a polynomial or
the eigenvalues of a matrix, `solve` for systems without parameters, and `ndsolve` for enclosures of
one solution. Mathematica `Solve` and `StableRegion`, sympy `nonlinsolve`.

## Possible issues
```lean
#cas [equilibria x y] (x' = y ∧ y' = -sin x - d*y)
```
```output
equilibria: the term sin(x) is not a polynomial in x
```
Give the point, as in `[equilibria x y, x = 0, y = 0]`.
-/
syntax (name := casEquilibriaCommand)
  "#cas" "[" &"equilibria" ident+ ("," term)* "]" term : command

/-- `#cas [fixedPoints x y] (x' = f ∧ y' = g)` finds all fixed points of a map. Here `x'` is the
next value of `x`, so the points are the solutions of `f = x ∧ g = y`, and the command says for each
one whether it is stable. The right sides contain the unknowns and parameters. Further parts of the
brackets, as in `[fixedPoints x, 0 < r]`, are assumptions on the parameters or on the unknowns. With
`[fixedPoints x y, x = a, y = b]` the command only decides the stability of the point `(a, b)`.

## Theorem
The report proves `f = x ∧ g = y ↔ x = a ∧ y = b ∨ …` with all solutions. For each point it proves
`CAS.Dynamics.StableFixedPoint`: the iterates of every point near it tend to it with a geometric
rate. Or it proves `CAS.Dynamics.UnstableFixedPoint`: there is a ball around the point that the
iterates of some points as near to it as one likes leave. The theorems are
`StableFixedPoint.of_linearPart` and `UnstableFixedPoint.of_linearPart`: all eigenvalues of the
matrix of the partial derivatives at the point have an absolute value less than `1`, or one of them
has a greater one. The conditions on the parameters are signs in the Routh table of the
characteristic polynomial after the change of variables that takes the unit disc to the left half
plane.

## Conditions and limits
The condition for `stable` is exactly the one for the eigenvalues. The condition for `unstable` is
sufficient: when an entry of the Routh table is zero, only the signs of the coefficients are used,
and an eigenvalue beyond the circle can be missed. Then the report says that no condition was
found. When all eigenvalues lie in the closed region and one is on the boundary, the linear part
decides nothing. An unknown that is arbitrary in a solution is a parameter of these points, and the
stability conditions can contain it. The right sides and the search are those of `equilibria`.
Points with a period greater than `1` are not in the answer. They are fixed points of the iterated
map, which has to be written out.

## Options
None.

## Examples
The logistic map:
```lean
#cas [fixedPoints x, 0 < r] (x' = r*x*(1 - x))
```
```output
Output (fixed points): 0, (r - 1)/r
Stability of 0: stable when r < 1, unstable when 1 < r
Stability of (r - 1)/r: stable when 1 < r ∧ r < 3, unstable when 3 < r ∨ r < 1
Conditions: 0 < r
```
Newton's method for `x ^ 2 = 2`:
```lean
#cas [fixedPoints x] (x' = x - (x^2 - 2)/(2*x))
```
```output
Output (fixed points): -sqrt(2), sqrt(2)
Stability of -sqrt(2): stable
Stability of sqrt(2): stable
Conditions: x ≠ 0
```

## In a proof
```lean
theorem logistic_map (r : ℝ) (h1 : 1 < r) (h3 : r < 3) :
    CAS.Dynamics.StableFixedPoint (fun x : ℝ ↦ r * x * (1 - x)) (1 - 1 / r) := by
  cas
```

## See also
The mode `equilibria` for differential equations, `schurStable` for the roots of a polynomial or the
eigenvalues of a matrix, and `rsolve` for linear recurrences.

## Possible issues
At `r = 1` the derivative at the fixed point is `1`, and the linear part doesn't decide:
```lean
#cas [fixedPoints x, x = 0] (x' = x*(1 - x))
```
```output
fixedPoints: no condition for the stability or the instability of 0 was found from the eigenvalues
of the matrix of the partial derivatives
```
-/
syntax (name := casFixedPointsCommand)
  "#cas" "[" &"fixedPoints" ident+ ("," term)* "]" term : command

elab_rules : command
  | `(#cas [equilibria $xs:ident* $[, $clauses:term]*] $input:term) => do
      Equilibria.logEquilibria false (← getRef) xs clauses input
  | `(#cas [fixedPoints $xs:ident* $[, $clauses:term]*] $input:term) => do
      Equilibria.logEquilibria true (← getRef) xs clauses input

end CAS.Command
