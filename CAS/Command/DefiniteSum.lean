/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteSumSolver
public import CAS.Command.SumGosper
public import CAS.Command.Headline
public import Mathlib.Data.Nat.Fib.Basic
public meta import CAS.Command.DefiniteSumSolver
public meta import CAS.Command.SumGosper
public meta import CAS.Command.Headline

/-!
# Definite sums with parameters, factorials and binomial coefficients

This module adds creative telescoping to `#cas [sum k a b] f`, for summands `f` that contain the
variable `n` of the upper bound, parameters, factorials or binomial coefficients, and for upper
bounds `u n + c`. The rule for the syntax defers to `CAS.Command.SumGosper` and to
`CAS.Command.Sum` for the other summands.

The variables `n` and `k` are natural numbers, and so are the parameters that occur in a
factorial, a binomial coefficient or an exponent. The other parameters are real numbers.
-/

public meta section

namespace CAS.Command.DefiniteSum

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Tactic.Explanation CAS.Command.Telescoping
open CAS.Elaboration

/-! ## Reading the input -/

/-- The arguments of `binomial n k` and `factorial n`. -/
private def factorialCall? (stx : Syntax) : Option (Name × Array (TSyntax `term)) :=
  match stx with
  | `($f:ident $arguments*) =>
      match f.getId.eraseMacroScopes, arguments.size with
      | `binomial, 2 => some (``Nat.choose, arguments)
      | `factorial, 1 => some (``Nat.factorial, arguments)
      | `fibonacci, 1 => some (``Nat.fib, arguments)
      | _, _ => none
  | _ => none

/-- The call `a k` of a sequence that `known` recognizes by its name. -/
private def sequenceCall? (known : Name → Bool) (stx : Syntax) : Option (Name × TSyntax `term) :=
  match stx with
  | `($a:ident $k) =>
      let name := a.getId.eraseMacroScopes
      if known name then some (name, k) else none
  | _ => none

/-- The names of the variables in a term. The names in `sequences` are not variables, and their
arguments are searched. -/
partial def variableNames (stx : Syntax) (sequences : List Name := []) :
    CommandElabM (List Name) := do
  let variableNames (stx : Syntax) := variableNames stx sequences
  if let some (_, k) := sequenceCall? sequences.contains stx then return ← variableNames k
  if let some (_, arguments) := factorialCall? stx then
    return ((← arguments.toList.mapM fun a ↦ variableNames a).flatten).eraseDups
  match stx with
  | `(($a)) | `(-$a) => variableNames a
  | `($a + $b) | `($a - $b) | `($a * $b) | `($a / $b) | `($a ^ $b) =>
      return ((← variableNames a) ++ (← variableNames b)).eraseDups
  | _ => return (← parseWithLeading stx []).names

/-- The names of the variables in the arguments of factorials and binomial coefficients and in
exponents, and whether there is a factorial or a binomial coefficient. -/
partial def naturalNames (stx : Syntax) : CommandElabM (List Name × Bool) := do
  if let some (_, arguments) := factorialCall? stx then
    return (← arguments.toList.flatMapM fun a ↦ variableNames a, true)
  match stx with
  | `($a ^ $b) => return ((← naturalNames a).1 ++ (← variableNames b), (← naturalNames a).2)
  | `(($a)) | `(-$a) => naturalNames a
  | `($a + $b) | `($a - $b) | `($a * $b) | `($a / $b) =>
      let (xs, p) ← naturalNames a
      let (ys, q) ← naturalNames b
      return (xs ++ ys, p || q)
  | _ => return ([], false)

/-- The form `u n + c` of an upper bound, with integers `u` and `c`. -/
private partial def linearForm? (n : Name) (stx : Syntax) : Option (ℤ × ℤ) := do
  match stx with
  | `(($a)) => linearForm? n a
  | `($a + $b) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      return (u + v, c + d)
  | `($a - $b) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      return (u - v, c - d)
  | `($a * $b) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      guard (u = 0 ∨ v = 0)
      return (u * d + v * c, c * d)
  | `($a:num) => return (0, a.getNat)
  | `($a:ident) => do
      guard (a.getId.eraseMacroScopes = n)
      return (1, 0)
  | _ => none

/-- The local variables of the input by their names. -/
abbrev Locals := List (Name × Lean.Expr)

/-- Elaborate an argument of a factorial or an exponent as a natural number, in the command mode
`mode`. -/
private partial def naturalTerm (mode : String) (locals : Locals) (stx : Syntax) :
    TermElabM Lean.Expr := do
  let binary (operation : Name) (a b : Syntax) : TermElabM Lean.Expr := do
    mkAppM operation #[← naturalTerm mode locals a, ← naturalTerm mode locals b]
  match stx with
  | `(($a)) => naturalTerm mode locals a
  | `($a + $b) => binary ``HAdd.hAdd a b
  | `($a - $b) => binary ``HSub.hSub a b
  | `($a * $b) => binary ``HMul.hMul a b
  | `($a:num) => return mkNatLit a.getNat
  | `($a:ident) => do
      let some x := locals.lookup a.getId.eraseMacroScopes
        | throwErrorAt stx "{mode}: {stx} is not a natural number"
      unless (← inferType x).isConstOf ``Nat do
        throwErrorAt stx "{mode}: {stx} is not a natural number"
      return x
  | _ => throwErrorAt stx "{mode}: the arguments of factorials and binomial coefficients and the \
      exponents are linear forms in natural numbers"

/-- Elaborate a summand as a real number, in the command mode `mode`. -/
partial def realTerm (mode : String) (locals : Locals) (stx : Syntax) : TermElabM Lean.Expr := do
  let binary (operation : Name) (a b : Syntax) : TermElabM Lean.Expr := do
    mkAppM operation #[← realTerm mode locals a, ← realTerm mode locals b]
  if let some (function, arguments) := factorialCall? stx then
    let arguments ← arguments.mapM fun a ↦ naturalTerm mode locals a
    return ← RealExpression.realNatCast (mkAppN (mkConst function) arguments)
  let sequence? := sequenceCall? (fun name ↦ (locals.lookup name).isSome) stx
  if let some (name, k) := sequence? then
    if let some a := locals.lookup name then
      if (← inferType a).isForall then return .app a (← naturalTerm mode locals k)
  match stx with
  | `(($a)) => realTerm mode locals a
  | `(-$a) => do mkAppM ``Neg.neg #[← realTerm mode locals a]
  | `($a + $b) => binary ``HAdd.hAdd a b
  | `($a - $b) => binary ``HSub.hSub a b
  | `($a * $b) => binary ``HMul.hMul a b
  | `($a / $b) => binary ``HDiv.hDiv a b
  | `($a ^ $b) => do
      let base ← realTerm mode locals a
      match LinearAlgebra.unparen b with
      | `(-$b) => mkAppM ``Inv.inv #[← mkAppM ``HPow.hPow #[base, ← naturalTerm mode locals b]]
      | _ => mkAppM ``HPow.hPow #[base, ← naturalTerm mode locals b]
  | `($a:num) => RealExpression.realNumeral a.getNat
  | _ => do
      if stx.isIdent then
        if let some x := locals.lookup stx.getId.eraseMacroScopes then
          if (← inferType x).isConstOf ``Nat then return ← RealExpression.realNatCast x
          return x
      let reified ← parseWithLeading stx []
      let coordinate (i : Fin reified.names.length) : TermElabM (TSyntax `term) := do
        let name := mkIdent (reified.names.get i)
        match locals.lookup name.getId with
        | some x => if (← inferType x).isConstOf ``Nat then `(($name : ℝ)) else return name
        | none => return name
      let names ← (List.finRange _).mapM coordinate
      let term ← reified.inputTerm fun i ↦ names[i.val]!
      let value ← Term.withoutErrToSorry <|
        Term.elabTermEnsuringType term (some (mkConst ``Real))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars value

/-! ## Parameters -/

/-- The relation of an assumption `a < b`, `a ≤ b` or `a ≠ b` and its sides. -/
partial def assumptionSides (mode : String) (stx : TSyntax `term) :
    CommandElabM (Name × TSyntax `term × TSyntax `term) := do
  match stx with
  | `(($inner:term)) => assumptionSides mode inner
  | `($a < $b) | `($b > $a) => return (``LT.lt, a, b)
  | `($a ≤ $b) | `($b ≥ $a) => return (``LE.le, a, b)
  | `($a ≠ $b) => return (``Ne, a, b)
  | _ => throwErrorAt stx "{mode}: an assumption on the parameters is an inequality, such as x > 0"

/-- The declarations of the parameters of an input, with the assumptions on them. -/
structure Declarations where
  /-- The parameters. -/
  names : List Name
  /-- The parameters that are natural numbers. -/
  naturals : List Name
  /-- The relations and the sides of the assumptions. -/
  assumptions : Array (Name × TSyntax `term × TSyntax `term)

/-- Read the parameters of `inputs` and the assumptions, where the names in `bound` are variables of
the command `mode` and the names in `sequences` are sequences. -/
def readDeclarations (mode : String) (bound : List Name) (assumptions : Array (TSyntax `term))
    (inputs : List (TSyntax `term)) (sequences : List Name := []) :
    CommandElabM Declarations := do
  let naturals ← inputs.flatMapM fun input ↦ return (← naturalNames input).1
  let names ← inputs.flatMapM fun input ↦ variableNames input sequences
  let names := (names.filter (!bound.contains ·)).eraseDups
  let natural? (assumption : TSyntax `term) : Option Ident := match assumption with
    | `($x:ident ∈ ℕ) => some x
    | _ => none
  let declared := assumptions.filterMap natural?
  for x in declared do
    unless names.contains x.getId.eraseMacroScopes do
      throwErrorAt x "{mode}: {x} is not a parameter of the input"
  let assumptions ← (assumptions.filter fun a ↦ (natural? a).isNone).mapM fun assumption ↦ do
    let (relation, a, b) ← assumptionSides mode assumption
    for name in (← variableNames a) ++ (← variableNames b) do
      unless names.contains name do
        throwErrorAt assumption "{mode}: an assumption is about the parameters of the input, and \
          {renderName name} is not one of them"
    return (relation, a, b)
  return {
    names, assumptions
    naturals := naturals ++ declared.toList.map (·.getId.eraseMacroScopes) }

/-- Run `action` with the parameters as local variables and the assumptions as hypotheses.
Assumptions are refused when the arithmetic check `Stability.hypothesesContradict` finds a
contradiction. It does not find every one. -/
def Declarations.run {α : Type} [Inhabited α] (declarations : Declarations) (mode : String)
    (action : Locals → Array Lean.Expr → Array Lean.Expr → TermElabM α) :
    TermElabM α := do
  let kinds := declarations.names.toArray.map fun name ↦
    (name, fun _ ↦ (pure (mkConst (if declarations.naturals.contains name then ``Nat else ``Real)) :
      TermElabM Lean.Expr))
  withLocalDeclsD kinds fun locals ↦ do
    let known := declarations.names.zip locals.toList
    let given ← declarations.assumptions.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h,
        ← mkAppM relation #[← realTerm mode known a, ← realTerm mode known b])
    withLocalDeclsDND given fun hypotheses ↦ do
      try Stability.refuseContradiction catch error => throwError "{mode}: {error.toMessageData}"
      action known locals hypotheses

/-- The text of the conditions of a report: the assumptions and the conditions `further` of the
result. They are refused when the arithmetic check finds a contradiction. -/
def conditionsText? (mode : String) (assumptions further : Array Lean.Expr) :
    MetaM (Option String) := do
  unless further.isEmpty do
    withLocalDeclsDND (further.map (`h, ·)) fun _ ↦ do
      try Stability.refuseContradiction catch error => throwError "{mode}: {error.toMessageData}"
  let conditions ← (assumptions ++ further).toList.mapM fun c ↦ renderProp c
  return if conditions.isEmpty then none else some (", ".intercalate conditions)

/-! ## The command -/

/-- The interval `a, …, u n + c` as a function of `n`, with the first number above it. The interval
is `Finset.range` when `c` is negative and `a = 0`, since `n - 1` is `0` for `n = 0`. -/
private def intervalTerm (first : ℕ) (slope : ℕ) (constant : ℤ) : MetaM (Lean.Expr × Lean.Expr) :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let form (c : ℤ) : MetaM Lean.Expr := do
      let product ← if slope = 1 then pure n else mkAppM ``HMul.hMul #[mkNatLit slope, n]
      if c = 0 then return product
      mkAppM (if c < 0 then ``HSub.hSub else ``HAdd.hAdd) #[product, mkNatLit c.natAbs]
    let (interval, above) ← if constant < 0 && first = 0 then do
        let above ← form (constant + 1)
        pure (← mkAppM ``Finset.range #[above], above)
      else do
        let last ← form constant
        pure (← mkAppM ``Finset.Icc #[mkNatLit first, last],
          ← mkAppM ``HAdd.hAdd #[last, mkNatLit 1])
    return (← mkLambdaFVars #[n] interval, ← mkLambdaFVars #[n] above)

/-- Run `#cas [sum k a b, h, …] f` for a sum that needs creative telescoping, with the assumptions
`h` on the parameters. -/
def logDefiniteSum (ref : Syntax) (k : TSyntax `ident) (aStx bStx : TSyntax `term)
    (assumptions : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let #[kName] ← declareVariables "sum" #[k] | throwError "internal error: one name"
  let `($_:num) := LinearAlgebra.unparen aStx | throwUnsupportedSyntax
  let some first := (LinearAlgebra.unparen aStx).isNatLit? | throwUnsupportedSyntax
  if bStx.raw.isNatLit?.isSome || bStx.raw.isOfKind ``Lean.Parser.Term.hole then
    if let some (assumption : TSyntax `term) := assumptions[0]? then
      throwErrorAt assumption "sum: assumptions on parameters need a variable as the upper bound"
    throwUnsupportedSyntax
  let bound ← try variableNames bStx catch _ => throwUnsupportedSyntax
  if bound.isEmpty then throwUnsupportedSyntax
  let [n] := bound
    | throwErrorAt bStx "sum: the upper bound is a linear form in one variable, such as 2*n + 1, \
        and here it contains {renderNames bound}"
  let (names, factorials) ← try
      pure (← variableNames input, (← naturalNames input).2)
    catch _ => throwUnsupportedSyntax
  let simple := LinearAlgebra.unparen bStx |>.isIdent
  if assumptions.isEmpty && simple && !factorials && names.all (· == kName) then
    throwUnsupportedSyntax
  if n == kName then throwErrorAt bStx "sum: the upper bound contains the summation variable"
  let some (slope, constant) := linearForm? n bStx
    | throwErrorAt bStx "sum: the upper bound is a linear form in one variable, such as 2*n + 1"
  unless 0 < slope do throwErrorAt bStx "sum: the upper bound increases with {renderName n}"
  let declarations ← readDeclarations "sum" [kName, n] assumptions [input]
  let (statement, summary, details) ← liftTermElabM <|
    declarations.run "sum" fun known locals hypotheses ↦ do
      let nat := mkConst ``Nat
      let real := mkConst ``Real
      let given ← hypotheses.mapM fun h ↦ inferType h
      let summand ← withLocalDeclD n nat fun x ↦ withLocalDeclD kName nat fun y ↦ do
        mkLambdaFVars #[x, y] (← realTerm "sum" ((n, x) :: (kName, y) :: known) input)
      let (interval, above) ← intervalTerm first slope.toNat constant
      let problem : Problem := {
        interval, above, first, slope := slope.toNat, offset := constant + 1 - first, summand,
        name := n }
      let result ← try solve problem catch error =>
        throwErrorAt input "sum: {error.toMessageData}"
      let render (value : Lean.Expr) : MetaM String :=
        withLocalDeclD n nat fun x ↦ renderTerm (value.beta #[x])
      let validFrom (start : ℕ) : String := closedFormRange (renderName n) (start + 1)
      let summary : ReportSummary := {
        domain := s!"{renderName kName} ∈ [{first}, {surfaceText (LinearAlgebra.unparen bStx)}]"
        input := surfaceText input
        inputType := "hypergeometric summand"
        output := "", outputType := "" }
      let (summary, label, theoremName, statement, proof) ← match result with
        | .closedForm value conditions start statement proof => do
            pure ({ summary with
              output := (← render value) ++ validFrom start
              outputType := "closed form"
              conditions? := ← conditionsText? "sum" given conditions },
              "Closed form for every upper bound, from creative telescoping",
              ``CAS.ClosedForm.Telescoper.rangeSum_eq, statement, proof)
        | .recurrence equation start statement proof => do
            -- A name for the sum that is not a name in the input.
            let mut sum := `S
            while sum == n || declarations.names.contains sum do sum := sum.appendAfter "'"
            let output ← withLocalDeclD sum (← mkArrow nat real) fun S ↦
              withLocalDeclD n nat fun x ↦ renderProp (equation.beta #[S, x])
            pure ({ summary with
              output := output ++ validFrom start
              outputType := s!"recurrence of the sum {renderName sum}({renderName n})"
              conditions? := ← conditionsText? "sum" given #[] },
              "Recurrence of the sum, from creative telescoping",
              ``CAS.ClosedForm.Telescoper.recurrence, statement, proof)
      let proof ← mkLambdaFVars (locals ++ hypotheses) (← mkExpectedTypeHint proof statement)
      let statement ← mkForallFVars (locals ++ hypotheses) statement
      let report ← evidenceReportMessage
        #[{ label, proposition := statement, proof, theoremName? := some theoremName }]
      return (statement, summary, #[report])
  logReport ref summary details
  offerExample (some statement)

end CAS.Command.DefiniteSum

namespace CAS.Command

open Lean Elab Command

elab_rules : command
  | `(#cas [sum $k:ident $a:term $b:term $[, $h:term]*] $f:term) =>
      DefiniteSum.logDefiniteSum f k a b h f

end CAS.Command
