/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.FourierSeriesSolver
public import CAS.Command.Probability
public import CAS.Command.QuadraticMinimum
public meta import CAS.Command.FourierSeriesSolver
public meta import CAS.Command.Probability
public meta import CAS.Command.QuadraticMinimum

/-!
# Fourier series: `#cas [fourierSeries x n in [a, b]] f`

`#cas [fourierSeries x n in [a, b]] f` gives the Fourier series of a function on an interval, and
`fourierSinSeries` and `fourierCosSeries` its sine and cosine series on `[0, L]`. The function can
have several formulas, and it can contain parameters. The report says where the series is equal to
the function and which values it has at the other points.

## Main definitions

* `piecewiseTerm`: elaborates a function that is written with `if`, `|u|`, `max` and `min`.
* `logSeries`: the commands.
-/

public meta section

namespace CAS.Command.FourierSeries

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation

/-! ## Functions with several formulas -/

/-- Whether a term is written with `if`, an absolute value, `max` or `min`. -/
private def isPiecewise (stx : Syntax) : Bool :=
  match (⟨stx⟩ : TSyntax `term) with
  | `(if $_ then $_ else $_) | `(|$_|) | `(abs $_) | `(max $_ $_) | `(min $_ $_) => true
  | _ => false

/-- A term with names in the place of its largest parts that are piecewise, and these parts. -/
private def splitPiecewise (stx : TSyntax `term) :
    TSyntax `term × Array (Name × TSyntax `term) :=
  let replace : StateM (Array (Name × TSyntax `term)) Syntax := stx.raw.replaceM fun part ↦ do
    unless isPiecewise part do return none
    let name := Name.mkSimple s!"piece{(← get).size}"
    modify (·.push (name, ⟨part⟩))
    return some (mkIdent name)
  let (rest, parts) := replace.run #[]
  (⟨rest⟩, parts)

/-- The message for a condition that is not read. -/
private def conditionMessage : MessageData :=
  m!"a condition is built from comparisons, such as x < 0 or |x| ≤ 1, with ∧, ∨ and ¬"

/-- The names in a function of real numbers, which can be piecewise. -/
partial def piecewiseNames (stx : TSyntax `term) : CommandElabM (Array Name) := do
  let (rest, parts) := splitPiecewise stx
  let mut names := (← namesOf rest).toArray.filter fun name ↦ !parts.any (·.1 == name)
  for (_, part) in parts do
    let inside ← match part with
      | `(if $c then $a else $b) => do
          pure ((← Probability.readEventSyntax conditionMessage c).sides ++ #[a, b])
      | `(|$a|) | `(abs $a) => pure #[a]
      | `(max $a $b) | `(min $a $b) => pure #[a, b]
      | _ => pure #[]
    for term in inside do names := names ++ (← piecewiseNames term)
  return names

/-- Elaborate a function of real numbers over the local variables of its names. It is built from
terms that `#cas` reads with `if`, absolute values, `max` and `min`. -/
partial def piecewiseTerm (parameters : Parameters) (stx : TSyntax `term) :
    TermElabM Lean.Expr := do
  let real := mkConst ``Real
  let (rest, parts) := splitPiecewise stx
  let term := piecewiseTerm parameters
  let values ← parts.mapM fun (_, part) ↦ show TermElabM Lean.Expr from do
    match part with
    | `(if $c then $a else $b) => do
        let c ← (← Probability.readEventSyntax conditionMessage c).elaborate term
        let decision ← synthInstance (mkApp (mkConst ``Decidable) c)
        mkAppOptM ``ite #[real, c, decision, ← term a, ← term b]
    | `(|$a|) | `(abs $a) => do mkAppM ``abs #[← term a]
    | `(max $a $b) => do mkAppM ``Max.max #[← term a, ← term b]
    | `(min $a $b) => do mkAppM ``Min.min #[← term a, ← term b]
    | _ => throwUnsupportedSyntax
  if values.isEmpty then return ← realTermOver parameters rest
  withLocalDeclsD (parts.map fun (name, _) ↦ (name, fun _ ↦ pure real)) fun places ↦ do
    return (← realTermOver parameters rest).replaceFVars places values

/-! ## The text of a series -/

/-- The formula for the indices without values of their own. -/
private partial def generalFormula (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``ite 5 then generalFormula e.appArg! else e

/-- The text of `constant + ∑ (n ≥ 1) term n`, with the terms for the indices `exceptions`, which
have values of their own, in front. -/
private def seriesText (constant : Lean.Expr) (index : Name) (exceptions : Array ℕ)
    (term : Lean.Expr → Lean.Expr) : MetaM String := do
  let isZero (e : Lean.Expr) := e.nat? == some 0
  -- The parts with their signs.
  let mut parts := #[]
  let signed (e : Lean.Expr) := match e.getAppFnArgs with
    | (``Neg.neg, #[_, _, e]) => (true, e)
    | _ => (false, e)
  let text (range : String) (e : Lean.Expr) : MetaM (Bool × String) := do
    let (negative, e) := signed e
    let isSum := #[``HAdd.hAdd, ``HSub.hSub].any e.isAppOf
    let term ← renderTerm e
    return (negative, range ++ if isSum && (negative || range != "") then s!"({term})" else term)
  unless isZero constant do parts := parts.push (← text "" constant)
  let unmet ← IO.mkRef #[]
  for k in exceptions do
    let (value, _) ← simplifyValue unmet (term (mkNatLit k))
    unless isZero value do parts := parts.push (← text "" value)
  let general? ← withLocalDeclD index (mkConst ``Nat) fun n ↦ do
    let general ← withoutZeros <| (term n).replace fun e ↦
      if e.isAppOfArity ``ite 5 then some (generalFormula e) else none
    if isZero general then return none
    -- The first index, and the exceptions after it.
    let first := (List.range (exceptions.size + 1)).find? fun i ↦ !exceptions.contains (i + 1)
    let first := first.getD 0 + 1
    let range := s!"{renderName index} ≥ {first}" ::
      (exceptions.toList.filter (first < ·)).map fun k ↦ s!"{renderName index} ≠ {k}"
    return some (← text s!"∑ ({", ".intercalate range}) " general)
  parts := parts ++ general?.toArray
  match parts.toList with
  | [] => return "0"
  | (negative, first) :: rest =>
      return rest.foldl (init := (if negative then "-" else "") ++ first)
        fun text (negative, term) ↦ s!"{text} {if negative then "-" else "+"} {term}"

/-- Where the series is equal to the function. -/
private def Solution.domainText (solution : Solution) (problem : Problem) : MetaM String := do
  let relation (closed : Bool) := if closed then "≤" else "<"
  let inside := s!"{← renderTerm problem.lower} {relation solution.atLower} \
    {renderName problem.var} {relation solution.atUpper} {← renderTerm problem.upper}"
  let points := solution.exceptional.filter fun (c, _) ↦ c != problem.lower && c != problem.upper
  let different ← points.mapM fun (c, _) ↦ do
    return s!"{renderName problem.var} ≠ {← renderTerm c}"
  return ", ".intercalate (inside :: different.toList)

/-- A condition on the parameters, `C (n ≥ 1)` for `∀ n, 0 < n → C`. -/
private def conditionText (condition : Lean.Expr) : MetaM String := do
  if !condition.isForall then return ← renderProp condition
  forallTelescope condition fun binders body ↦ do
    return s!"{← renderProp body} ({← renderTerm binders[0]!} ≥ 1)"

/-! ## The commands -/

/-- The parts of `#cas [fourierSeries x n in [a, b], h…]`. -/
structure Input where
  /-- The name of the mode. -/
  command : String
  /-- The series. -/
  kind : Kind
  /-- The variable of the function. -/
  var : TSyntax `ident
  /-- The index of the series. -/
  index : TSyntax `ident
  /-- The ends of the interval. -/
  ends : TSyntax `term × TSyntax `term
  /-- The assumptions on the parameters. -/
  assumptions : Array (TSyntax `term)

/-- Run `#cas [fourierSeries x n in [a, b], h…] f`. -/
def logSeries (ref : Syntax) (input : Input) (body : TSyntax `term) : CommandElabM Unit := do
  let command := input.command
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "{command}: {message}"
  let #[x, n] ← declareVariables command #[input.var, input.index]
    | throwError "internal error: two names"
  let conditions := (← input.assumptions.mapM (readAssumption command)).flatten
  let outside := #[input.ends.1, input.ends.2] ++ conditions.flatMap fun (_, a, b) ↦ #[a, b]
  let mut parameters : Parameters := #[]
  for (term, inside) in (outside.map (·, false)).push (body, true) do
    let names ← try piecewiseNames term
      catch error => fail term error.toMessageData
    for name in names do
      if name == n then fail term m!"the index {renderName n} cannot occur in the input"
      if name == x then
        unless inside do
          fail term m!"{renderName x} cannot occur in the interval or in an assumption"
        continue
      unless parameters.any (·.1 == name) do parameters := parameters.push (name, .real)
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let locals := parameters.map fun (name, kind) ↦
      (name, fun _ ↦ (pure kind.type : TermElabM Lean.Expr))
    withLocalDeclsD locals fun parameterVariables ↦ do
    let facts ← conditions.mapM fun (relation, a, b) ↦ do
      return (`h, ← mkAppM relation #[← realTermOver parameters a, ← realTermOver parameters b])
    let lower ← realTermOver parameters input.ends.1
    let upper ← realTermOver parameters input.ends.2
    unless input.kind == .full || lower.nat? == some 0 do
      throwErrorAt input.ends.1 "{command}: the interval starts at 0, as in [0, L]"
    let function ← withLocalDeclD x real fun x ↦ do
      mkLambdaFVars #[x] (← try piecewiseTerm parameters body
        catch error => throwErrorAt body "{command}: {error.toMessageData}")
    withLocalDeclsDND facts fun facts ↦ do
    let problem : Problem := { kind := input.kind, lower, upper, function, var := x, index := n }
    let finish (hypotheses : Array Lean.Expr) (solution : Solution) :
        MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
      let binders := parameterVariables ++ facts ++ hypotheses
      let step (label : String) (theoremName : Name) (statement : Lean.Expr × Lean.Expr) :
          MetaM UncheckedExplanationStep := do
        let proposition ← mkForallFVars binders statement.1
        return { label, proposition, theoremName? := some theoremName
                 proof := ← mkExpectedTypeHint (← mkLambdaFVars binders statement.2) proposition }
      let mut steps := #[
        ← step "Convergence" (if input.kind == .full then ``Fourier.tendsto_partialSum
          else ``Fourier.tendsto_halfSum) solution.convergence,
        ← step "Coefficients" (match input.kind with
            | .full => ``cosCoeff_eq
            | .cosine => ``halfCosCoeff_eq
            | .sine => ``halfSinCoeff_eq) solution.values]
      let mut results := #[("Equal to f", ← solution.domainText problem)]
      -- The points where the series has another value, with equal values together.
      let mut groups : Array (String × Array String) := #[]
      for (c, value) in solution.exceptional do
        let (c, value) := (← renderTerm c, ← renderTerm value)
        match groups.findIdx? (·.1 == value) with
        | some i => groups := groups.modify i fun (value, points) ↦ (value, points.push c)
        | none => groups := groups.push (value, #[c])
      for (value, points) in groups do
        results := results.push
          (s!"Value at {renderName x} = {", ".intercalate points.toList}", value)
      if let some (squares, value, identity) := solution.parseval? then
        steps := steps.push (← step "Parseval's identity" (match input.kind with
          | .full => ``Fourier.hasSum_sq_coeff
          | .cosine => ``Fourier.hasSum_sq_halfCosCoeff
          | .sine => ``Fourier.hasSum_sq_halfSinCoeff) identity)
        let text ← seriesText (← realNumeral 0) n solution.exceptions fun n ↦ squares.beta #[n]
        results := results.push ("Sum of squares", s!"{text} = {← renderTerm value}")
      let report ← evidenceReportMessage steps
      let conditions ← (facts ++ hypotheses).mapM fun h ↦ do conditionText (← inferType h)
      let summary : ReportSummary := {
        domain := domainText parameters
        input := surfaceText (LinearAlgebra.unparen body)
        inputType := s!"{renderName x} in [{← renderTerm lower}, {← renderTerm upper}]"
        output := ← withLocalDeclD x real fun x ↦
          seriesText solution.constant n solution.exceptions fun n ↦ solution.term.beta #[n, x]
        outputType := match input.kind with
          | .full => "Fourier series"
          | .cosine => "cosine series"
          | .sine => "sine series"
        furtherResults := results
        conditions? := if conditions.isEmpty then none
          else some (", ".intercalate conditions.toList) }
      return (← mkForallFVars binders solution.convergence.1, summary, #[report])
    try withConditions (fun unmet ↦ solve unmet problem) finish
    catch error => throwErrorAt body "{command}: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

end CAS.Command.FourierSeries

namespace CAS.Command

open Lean Elab Command

/-- `#cas [fourierSeries x n in [a, b]] f` gives the Fourier series of `f` on the interval `[a, b]`,
the series `A + ∑ (aₙ cos (2 n π x / (b - a)) + bₙ sin (2 n π x / (b - a)))` over `n ≥ 1`, and
proves that it converges to `f`. The function can have jumps and corners, as in
`#cas [fourierSeries x n in [-pi, pi]] (if x < 0 then -1 else 1)`. The report says at which points
the series is equal to the function and which value it has at the others.

## Theorem
The report proves three theorems. The first is the convergence of the partial sums,
`∀ x ∈ Set.Icc a b, Tendsto (fun N ↦ A + ∑ n ∈ Finset.Icc 1 N, t n x) atTop (𝓝 (f x))`, where the
points at which the series has another value are left out, and the limits at those points. The
second gives the coefficients `CAS.Fourier.cosCoeff f a b n`, which is
`2 / (b - a) * ∫ x in a..b, f x * cos (2 * π * n * x / (b - a))`, and
`CAS.Fourier.sinCoeff f a b n`. The third is Parseval's identity, the sum of the squares of the
coefficients. It is left out when no antiderivative of the square of `f` is found.

## Conditions and limits
The function is built from polynomials, exponentials, sines and cosines, and from `if`, absolute
values, `max` and `min`; each product with a sine or cosine needs an antiderivative that the command
finds. The conditions in `if` compare terms that are linear in the variable, or a sine or cosine of
a linear term with `0`. At a jump the series has the mean of the two one-sided limits, and at both
ends of the interval the mean of the limits there. The convergence is the one at each point; the
command says nothing about uniform convergence. The conditions on the parameters are printed under
`Conditions`; `(n ≥ 1)` after one means that it holds for every such `n`. Assumptions such as
`0 < d` are further parts of the brackets.

## Options
None.

## Examples
```lean
#cas [fourierSeries x n in [-pi, pi]] x^2
```
```output
Output (Fourier series): pi^2/3 + ∑ (n ≥ 1) 4*(-1)^n/n^2*cos(n*x)
Equal to f: -pi ≤ x ≤ pi
Sum of squares: ∑ (n ≥ 1) 16/n^4 = 8*pi^4/45
```
```lean
#cas [fourierSeries x n in [-pi, pi]] (if x < 0 then -1 else 1)
```
```output
Output (Fourier series): ∑ (n ≥ 1) 2*(1 - (-1)^n)/(n*pi)*sin(n*x)
Equal to f: -pi < x < pi, x ≠ 0
Value at x = -pi, 0, pi: 0
Sum of squares: ∑ (n ≥ 1) 8*(1 - (-1)^n)/(n^2*pi^2) = 2
```
```lean
#cas [fourierSeries t k in [-T/2, T/2], 0 < d, d < T] (if |t| < d/2 then A else 0)
```
```output
Output (Fourier series): A*d/T + ∑ (k ≥ 1) 2*A*sin(k*pi*d/T)/(k*pi)*cos(2*k*pi*t/T)
Equal to f: -(T/2) ≤ t ≤ T/2, t ≠ -(d/2), t ≠ d/2
Value at t = -(d/2), d/2: A/2
Sum of squares: ∑ (k ≥ 1) 4*A^2*sin(k*pi*d/T)^2/(k^2*pi^2) = 2*(T - d)*A^2*d/T^2
Conditions: 0 < d, d < T
```

## In a proof
```lean
theorem fourierSeries_id (x : ℝ) (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 2 * (-1 : ℝ) ^ (n + 1) / n * Real.sin (n * x))
      Filter.atTop (nhds x) := by
  cas
```

## See also
Mathematica `FourierTrigSeries`, SymPy `fourier_series`. The modes `fourierSinSeries` and
`fourierCosSeries` on `[0, L]`, and `fourier` for the coefficients alone.

## Possible issues
```lean
#cas [fourierSeries x n in [0, 1]] (1/x)
```
```output
fourierSeries: no antiderivative of
```
```lean
#cas [fourierSeries x n in [1, 0]] x
```
```output
fourierSeries: the interval needs 1 < 0: the formula needs 1 < 0, which is false here
```
-/
syntax (name := casFourierSeriesCommand)
  "#cas" "[" &"fourierSeries" ident ident " in " "[" term ", " term "]" ("," term)* "]" term :
  command

elab_rules : command
  | `(#cas [fourierSeries $x:ident $n:ident in [$a, $b] $[, $assumptions:term]*] $body:term) => do
      FourierSeries.logSeries (← getRef) {
        command := "fourierSeries", kind := .full, var := x, index := n, ends := (a, b)
        assumptions } body

/-- `#cas [fourierCosSeries x n in [0, L]] f` gives the cosine series of `f` on the interval
`[0, L]`, the series `A + ∑ aₙ cos (n π x / L)` over `n ≥ 1`, and proves that it converges to `f`.
It is the Fourier series of the even continuation of `f` to `[-L, L]`. The function can have jumps
and corners, and it can contain parameters.

## Theorem
The report proves the convergence of the partial sums for every `x` in `[0, L]`, where the points at
which the series has another value than `f` are left out, and the limits at those points. It also
proves the coefficients `CAS.Fourier.halfCosCoeff f L n`, which is
`2 / L * ∫ x in 0..L, f x * cos (n * π * x / L)`, and Parseval's identity, the sum of their squares.
The last one is left out when no antiderivative of the square of `f` is found.

## Conditions and limits
The function is built from polynomials, exponentials, sines and cosines, and from `if`, absolute
values, `max` and `min`; each product with a sine or cosine needs an antiderivative that the command
finds. The conditions in `if` compare terms that are linear in the variable, or a sine or cosine of
a linear term with `0`. At a jump the series has the mean of the two one-sided limits. At `0` and
`L` it has the limits of `f` there. The conditions on the parameters are printed under `Conditions`;
`(n ≥ 1)` after one means that it holds for every such `n`. Assumptions such as `0 < d` are further
parts of the brackets.

## Options
None.

## Examples
```lean
#cas [fourierCosSeries x n in [0, L]] x
```
```output
Output (cosine series): L/2 + ∑ (n ≥ 1) 2*L*((-1)^n - 1)/(n^2*pi^2)*cos(n*pi*x/L)
Equal to f: 0 ≤ x ≤ L
Sum of squares: ∑ (n ≥ 1) 8*L^2*(1 - (-1)^n)/(n^4*pi^4) = L^2/6
Conditions: 0 < L
```
```lean
#cas [fourierCosSeries x n in [0, pi]] sin x
```
```output
Output (cosine series): 2/pi + ∑ (n ≥ 2) 2*((-1)^n + 1)/((1 - n)*(n + 1)*pi)*cos(n*x)
Equal to f: 0 ≤ x ≤ pi
```

## In a proof
```lean
theorem fourierCosSeries_id (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    Filter.Tendsto (fun N : ℕ ↦ Real.pi / 2 + ∑ n ∈ Finset.Icc 1 N,
      2 * ((-1 : ℝ) ^ n - 1) / (n ^ 2 * Real.pi) * Real.cos (n * x)) Filter.atTop (nhds x) := by
  cas
```

## See also
Mathematica `FourierCosSeries`. The modes `fourierSeries` on any interval, `fourierSinSeries`, and
`fourierCos` for the coefficients alone.

## Possible issues
```lean
#cas [fourierCosSeries x n in [1, 2]] x
```
```output
fourierCosSeries: the interval starts at 0, as in [0, L]
```
-/
syntax (name := casFourierCosSeriesCommand)
  "#cas" "[" &"fourierCosSeries" ident ident " in " "[" term ", " term "]" ("," term)* "]" term :
  command

elab_rules : command
  | `(#cas [fourierCosSeries $x:ident $n:ident in [$a, $b] $[, $assumptions:term]*]
      $body:term) => do
      FourierSeries.logSeries (← getRef) {
        command := "fourierCosSeries", kind := .cosine, var := x, index := n, ends := (a, b)
        assumptions } body

/-- `#cas [fourierSinSeries x n in [0, L]] f` gives the sine series of `f` on the interval `[0, L]`,
the series `∑ bₙ sin (n π x / L)` over `n ≥ 1`, and proves that it converges to `f`. It is the
Fourier series of the odd continuation of `f` to `[-L, L]`. The function can have jumps and corners,
and it can contain parameters.

## Theorem
The report proves the convergence of the partial sums for every `x` in `[0, L]`, where the points at
which the series has another value than `f` are left out, and the limits at those points. It also
proves the coefficients `CAS.Fourier.halfSinCoeff f L n`, which is
`2 / L * ∫ x in 0..L, f x * sin (n * π * x / L)`, and Parseval's identity, the sum of their squares.
The last one is left out when no antiderivative of the square of `f` is found.

## Conditions and limits
The function is built from polynomials, exponentials, sines and cosines, and from `if`, absolute
values, `max` and `min`; each product with a sine or cosine needs an antiderivative that the command
finds. The conditions in `if` compare terms that are linear in the variable, or a sine or cosine of
a linear term with `0`. At a jump the series has the mean of the two one-sided limits, and at `0`
and `L` it is `0`. The conditions on the parameters are printed under `Conditions`; `(n ≥ 1)` after
one means that it holds for every such `n`. Assumptions such as `0 < d` are further parts of the
brackets.

## Options
None.

## Examples
```lean
#cas [fourierSinSeries x n in [0, L]] (x*(L - x))
```
```output
Output (sine series): ∑ (n ≥ 1) 4*L^2*(1 - (-1)^n)/(n^3*pi^3)*sin(n*pi*x/L)
Equal to f: 0 ≤ x ≤ L
Sum of squares: ∑ (n ≥ 1) 32*L^4*(1 - (-1)^n)/(n^6*pi^6) = L^4/15
Conditions: 0 < L
```
```lean
#cas [fourierSinSeries x n in [0, pi]] cos x
```
```output
Output (sine series): ∑ (n ≥ 2) 2*n*((-1)^n + 1)/((n - 1)*(n + 1)*pi)*sin(n*x)
Equal to f: 0 < x < pi
Value at x = 0, pi: 0
```

## In a proof
```lean
theorem halfSinCoeff_one (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) :
    CAS.Fourier.halfSinCoeff (fun _ ↦ 1) L n = 2 * (1 - (-1) ^ n) / (n * Real.pi) := by
  cas
```

## See also
Mathematica `FourierSinSeries`. The modes `fourierSeries` on any interval, `fourierCosSeries`, and
`fourierSin` for the coefficients alone.

## Possible issues
```lean
#cas [fourierSinSeries x n in [1, 2]] x
```
```output
fourierSinSeries: the interval starts at 0, as in [0, L]
```
-/
syntax (name := casFourierSinSeriesCommand)
  "#cas" "[" &"fourierSinSeries" ident ident " in " "[" term ", " term "]" ("," term)* "]" term :
  command

elab_rules : command
  | `(#cas [fourierSinSeries $x:ident $n:ident in [$a, $b] $[, $assumptions:term]*]
      $body:term) => do
      FourierSeries.logSeries (← getRef) {
        command := "fourierSinSeries", kind := .sine, var := x, index := n, ends := (a, b)
        assumptions } body

end CAS.Command
