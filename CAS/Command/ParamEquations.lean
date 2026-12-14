/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Isolate
public import CAS.Command.Headline
public import CAS.Command.Solving
public meta import CAS.ClosedForm.Isolate

/-!
# One equation with parameters: `#cas [solve t]`

`#cas [solve t] (lhs = rhs)`, for an equation that names symbols besides `t`, solves it for `t`
with the other symbols as parameters, by `isolate` of `CAS/ClosedForm/Isolate.lean`: an equation
of degree 1 or 2 in `t`, or in the inverse of the one divisor that holds `t`. The report gives
the roots and the conditions under which, among the values of `t` that meet the conditions on `t`,
they are exactly the solutions, and proves

`∀ p₁ … pₘ : ℝ, P₁ → … → Pⱼ → ∀ t : ℝ, T₁ → … → Tₖ → (lhs = rhs ↔ t = r₁ ∨ … ∨ t = rₙ)`

about the terms as typed: `p₁ … pₘ` are the parameters, `P₁ … Pⱼ` the conditions that do not
mention `t` and `T₁ … Tₖ` those that do, each `c ≠ 0` or `0 ≤ c`, and `r₁ … rₙ` the roots. A
condition mentions `t` only when a divisor that holds `t` is not solved for as a whole, as in
`t + 1 / t = b`, and a root can then fail it: `t / t = b` gives `t = 0` under `t ≠ 0`. A refusal
names `t` and says why (`Isolate.Refusal`): degree 3 or more, `t` inside a function, `t` cancelling
out of the equation, or `t` absent from it.

## Main definitions

* `CAS.Command.EqOneOf`: `t = v₁ ∨ … ∨ t = vₙ` for a list of values.

## Main results

* `CAS.Command.iff_of_isolate`: `isolate_sound` as an equivalence of the values of the terms,
  with the roots as a disjunction.

## Implementation notes

The elaborator declared here is tried before those of `CAS.Command.Reduce` and
`CAS.Command.Solving`: this module imports `Solving`, which declares the syntax, and Lean tries
the elaborators of later modules first. It takes an equation only when the equation names a
symbol besides `t`, and passes every other input on (`throwUnsupportedSyntax`), so that an input
without parameters, answered or refused, is reported as before.

We run `isolate` in compiled code to print the answer, and the kernel evaluates it once more on
the same input (`decideByKernel`), which fixes the roots and the conditions that the report
states. `iff_of_isolate` carries `isolate_sound` over to the terms as typed: `headlineBridge`
identifies each side, the unknown, each root and each condition with its printed term, so that
each hypothesis of the statement is literally a condition of `isolate`. The checked steps are
that theorem and `isolate_sound` for the reflected equation, which the report keeps alone when
the first fails within its heartbeat budget. Both use the one kernel decision.

## References

* Aaron Meurer, Christopher P. Smith, Mateusz Paprocki, Ondřej Čertík, Sergey B. Kirpichev,
  Matthew Rocklin, AMiT Kumar, Sergiu Ivanov, Jason K. Moore, Sartaj Singh, Thilina Rathnayake,
  Sean Vig, Brian E. Granger, Richard P. Muller, Francesco Bonazzi, Harsh Gupta, Shivam Vats,
  Fredrik Johansson, Fabian Pedregosa, Matthew J. Curry, Andy R. Terrel, Štěpán Roučka,
  Ashutosh Saboo, Isuru Fernando, Sumith Kulal, Robert Cimrman and Anthony Scopatz, "SymPy:
  symbolic computing in Python", *PeerJ Computer Science* 3 (2017), e103,
  <https://doi.org/10.7717/peerj-cs.103>. Solving one equation for one symbol with the others
  kept as symbols, the form of `#cas [solve t]` with parameters, is that of its `solve(eq, t)`,
  <https://docs.sympy.org/latest/modules/solvers/solvers.html#sympy.solvers.solvers.solve>.
  Compared with version 1.14.0, which gives the roots without the conditions they need.
-/

@[expose] public section

namespace CAS.Command

open CAS.Verified.Expr.Alg

/-- `t = v₁ ∨ … ∨ t = vₙ` for the list `[v₁, …, vₙ]`, and `False` for the empty list. -/
def EqOneOf (t : ℝ) : List ℝ → Prop
  | [] => False
  | [v] => t = v
  | v :: w :: rest => t = v ∨ EqOneOf t (w :: rest)

/-- `EqOneOf t values` holds exactly when `t` is one of `values`. -/
theorem eqOneOf_iff (t : ℝ) : ∀ values : List ℝ, EqOneOf t values ↔ ∃ v ∈ values, t = v
  | [] => by simp [EqOneOf]
  | [v] => by simp [EqOneOf]
  | v :: w :: rest => by
      rw [EqOneOf, eqOneOf_iff t (w :: rest)]
      simp

/-- An `Except` whose `toOption` is `some a` is `.ok a`. The kernel decides `isolate`'s answer in
the form `toOption = some a`, since `Option`'s equality reduces in the kernel in every file. -/
theorem eq_ok_of_toOption_eq_some {ε α : Type*} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e <;> simp_all [Except.toOption]

/-- `isolate_sound` about the values of the terms: where the sides, the unknown and the roots of
`isolate L R x` evaluate at `ρ` to `l`, `r`, `t` and `v₁, …, vₙ`, and the nonzero and nonnegative
conditions hold there, `l = r` holds exactly when `t` is one of the `vᵢ`. -/
theorem iff_of_isolate {ι : Type*} [DecidableEq ι] [Ord ι] {L R : Verified.Expr ι} {x : ι}
    {roots nonzero nonneg : List (Verified.Expr ι)}
    (h : (isolate L R x).toOption = some ⟨roots, nonzero, nonneg⟩) (ρ : ι → ℝ) {l r t : ℝ}
    {values : List ℝ} (hl : L.eval ρ = l) (hr : R.eval ρ = r) (ht : ρ x = t)
    (hroots : List.Forall₂ (fun root v ↦ root.eval ρ = v) roots values)
    (hnz : List.Forall (fun c ↦ c.eval ρ ≠ 0) nonzero)
    (hnn : List.Forall (fun c ↦ 0 ≤ c.eval ρ) nonneg) :
    l = r ↔ EqOneOf t values := by
  rw [List.forall_iff_forall_mem] at hnz hnn
  rw [← hl, ← hr, isolate_sound (eq_ok_of_toOption_eq_some h) ρ hnz hnn, eqOneOf_iff, ← ht]
  clear h hnz hnn
  induction hroots with
  | nil => simp
  | cons hhead _ ih => simp [hhead, ih]

end CAS.Command

end

public meta section

namespace CAS.Command.ParamEquations

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Tactic.Explanation
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (ReflectedExpr UnaryOperation)

/-- The two sides of `lhs = rhs`, inside any parentheses, or `none` for another input. -/
partial def equationSides? (input : Syntax) : Option (Syntax × Syntax) :=
  match input with
  | `(($inner:term)) => equationSides? inner
  | `($lhs:term = $rhs:term) => some (lhs, rhs)
  | _ => none

/-- Whether the coordinate `x` occurs in `tree`. -/
def mentions {n : Nat} (x : Fin n) : ReflectedExpr (Fin n) Nat → Bool
  | .coordinate i => i = x
  | .add a b | .mul a b | .sub a b | .div a b | .rpow a b => mentions x a || mentions x b
  | .neg a | .pow a _ | .unary _ a | .apply _ a => mentions x a
  | .nat _ | .rat .. | .constant _ => false

/-- The name of a unary function as the input writes it. -/
def unaryName : UnaryOperation → String
  | .sin => "sin"
  | .cos => "cos"
  | .atan => "atan"
  | .asin => "asin"
  | .acos => "acos"
  | .exp => "exp"
  | .log => "log"
  | .sqrt => "sqrt"

/-- The first function of `tree` applied to an argument that mentions `x`, outermost first and
then from left to right: its name as the input writes it (`sin`, `tan`, `abs`, …), or
`a real power` for a power with a real exponent. -/
def functionWith? {n : Nat} (x : Fin n) : ReflectedExpr (Fin n) Nat → Option String
  | .unary operation a => if mentions x a then some (unaryName operation) else none
  | .apply function a => if mentions x a then some function.displayName else none
  | .rpow a b => if mentions x a || mentions x b then some "a real power" else none
  | .add a b | .mul a b | .sub a b | .div a b => (functionWith? x a).or (functionWith? x b)
  | .neg a | .pow a _ => functionWith? x a
  | .nat _ | .rat .. | .constant _ | .coordinate _ => none

/-- The message of a refusal of `isolate` for the unknown `t` of `reified`, its coordinate `x`:
the reason, with `t` named, and for a function the function as the input writes it. -/
def refusalMessage (reified : ReifiedExpr) (t : Name) (x : Fin reified.names.length) :
    Isolate.Refusal (Fin reified.names.length) → String
  | .absent => s!"solve: {renderName t} does not occur in the equation"
  | .insideFunction atom =>
      let function := ((reified.surface.tree?.bind (functionWith? x))).getD
        (renderExpr reified atom)
      s!"solve: {renderName t} occurs inside {function}, which solve does not invert; with \
        numbers for the parameters, #cas [findRoot {renderName t} in [lo, hi]] (f = g) finds a \
        certified root in an interval"
  | .degree d => s!"solve: the equation has degree {d} in {renderName t}; with parameters, solve \
      takes degree 1 or 2"
  | .cancels => s!"solve: {renderName t} cancels out of the equation once its fractions are \
      cleared, so there is no equation in {renderName t} left to solve"
  | reason@.internal => s!"solve: {reason.message}"

/-- The values `[e₁, …, eₖ]` of the disjunction `t = e₁ ∨ … ∨ t = eₖ` of `count` equations. -/
partial def disjunctionValues (count : Nat) (disjunction : Lean.Expr) :
    MetaM (List Lean.Expr) := do
  if count ≤ 1 then
    let some (_, _, value) := disjunction.eq? | throwError "solve: the output is not an equation"
    return [value]
  let some (first, rest) := disjunction.app2? ``Or
    | throwError "solve: the output is not a disjunction"
  let some (_, _, value) := first.eq? | throwError "solve: the output is not an equation"
  return value :: (← disjunctionValues (count - 1) rest)

/-- `p₁ ∧ … ∧ pₖ` from the proofs, and `True` for none, as `List.Forall` unfolds. -/
def conjunction : List Lean.Expr → MetaM Lean.Expr
  | [] => pure (mkConst ``True.intro)
  | [proof] => pure proof
  | proof :: rest => do mkAppM ``And.intro #[proof, ← conjunction rest]

/-- `isolate_sound` for the reflected equation, with the lists of the answer written out. -/
def reflectedStep (hisolate : Lean.Expr) : MetaM UncheckedExplanationStep := do
  let ok ← mkAppM ``CAS.Command.eq_ok_of_toOption_eq_some #[hisolate]
  let proof ← mkAppM ``isolate_sound #[ok]
  let projections := [``Isolated.roots, ``Isolated.nonzero, ``Isolated.nonneg]
  let proposition ← Meta.transform (← inferType proof) (post := fun e ↦ do
    if e.getAppNumArgs == 2 && e.getAppFn.constName?.any projections.contains then
      return .done (← whnfR e)
    return .continue)
  return { label := "Soundness of isolate for the reflected equation", proposition,
           proof := ← mkExpectedTypeHint proof proposition, theoremName? := some ``isolate_sound }

/-- The headline of the report: `∀ p… : ℝ, P… → ∀ t : ℝ, T… → (lhs = rhs ↔ t = r₁ ∨ …)` about
the terms as typed, proved by `iff_of_isolate` from `hisolate`, the kernel's decision that
`isolate L R x` returns `answer`. -/
def headline (reified : ReifiedExpr) (x : Fin reified.names.length)
    (L R : Verified.Expr (Fin reified.names.length))
    (lhsTree? rhsTree? : Option (ReflectedExpr (Fin reified.names.length) Nat))
    (answer : Isolated (Fin reified.names.length)) (hisolate : Lean.Expr) :
    TermElabM UncheckedExplanationStep := do
  let n := reified.names.length
  let (idents, vars) := coordinateIdents reified
  let parameters := idents.extract 1 n
  let lhsTerm ← ReifiedExpr.inputTerm { reified with expr := L, surface := { tree? := lhsTree? } }
    vars
  let rhsTerm ← ReifiedExpr.inputTerm { reified with expr := R, surface := { tree? := rhsTree? } }
    vars
  let roots ← answer.roots.mapM fun root ↦ exprTerm vars root reified.resultFunction?
  let unknown := vars x
  let some last := roots.getLast? | throwError "solve: isolate returned no root"
  let mut disjunction ← `($unknown = $last)
  for root in roots.dropLast.reverse do
    disjunction ← `($unknown = $root ∨ $disjunction)
  let onUnknown (c : Verified.Expr (Fin reified.names.length)) : Bool := c.containsVar x
  -- The conditions without `t`, then those with it; each list without duplicates, the nonzero
  -- conditions before the nonnegative ones.
  let nonzeroP := (answer.nonzero.filter (!onUnknown ·)).eraseDups
  let nonnegP := (answer.nonneg.filter (!onUnknown ·)).eraseDups
  let nonzeroT := (answer.nonzero.filter onUnknown).eraseDups
  let nonnegT := (answer.nonneg.filter onUnknown).eraseDups
  let hypotheses (nonzero nonneg : List (Verified.Expr (Fin reified.names.length))) :
      TermElabM (Array (TSyntax `term)) := do
    let first ← nonzero.toArray.mapM fun c ↦ do `(($(← exprTerm vars c) : ℝ) ≠ 0)
    let second ← nonneg.toArray.mapM fun c ↦ do `((0 : ℝ) ≤ $(← exprTerm vars c))
    return first ++ second
  let onParameters ← hypotheses nonzeroP nonnegP
  let onT ← hypotheses nonzeroT nonnegT
  let inner ← realForallStatement #[idents[x.val]!] onT (← `($lhsTerm = $rhsTerm ↔ $disjunction))
  let statement ← realForallStatement parameters onParameters inner
  let binders := parameters.size + onParameters.size + 1 + onT.size
  headlineStep "Solutions for every value of the parameters" ``CAS.Command.iff_of_isolate
      statement binders fun locals conclusion ↦ do
    let tLocal := locals[parameters.size + onParameters.size]!
    let ρ ← Tactic.RealExpression.parameterVector (#[tLocal] ++ locals.extract 0 parameters.size)
    let some (equation, outputs) := conclusion.iff? | throwError "solve: not an equivalence"
    let some (_, lhs, rhs) := equation.eq? | throwError "solve: not an equation"
    let values ← disjunctionValues answer.roots.length outputs
    let hl ← headlineBridge ρ (← quoteVerifiedExpr L) lhs
    let hr ← headlineBridge ρ (← quoteVerifiedExpr R) rhs
    let ht ← headlineBridge ρ (← quoteVerifiedExpr (.var x)) tLocal
    -- `List.Forall₂ (fun root v ↦ root.eval ρ = v) roots values`, built from the last pair.
    let real := mkConst ``Real
    let expression := mkApp (mkConst ``Verified.Expr [Level.zero]) (quotedVariableType n)
    let relation ← withLocalDeclD `root expression fun root ↦ withLocalDeclD `v real fun v ↦ do
      mkLambdaFVars #[root, v] (← mkEq (← mkAppM ``Verified.Expr.eval #[ρ, root]) v)
    let mut hroots := mkApp3 (mkConst ``List.Forall₂.nil [Level.zero, Level.zero]) expression
      real relation
    let mut laterRoots : List (Verified.Expr (Fin reified.names.length)) := []
    let mut laterValues : List Lean.Expr := []
    for (root, value) in (answer.roots.zip values).reverse do
      let quoted ← quoteVerifiedExpr root
      hroots := mkAppN (mkConst ``List.Forall₂.cons [Level.zero, Level.zero])
        #[expression, real, relation, quoted, value, ← quoteVerifiedList n laterRoots,
          ← mkListLit real laterValues, ← headlineBridge ρ quoted value, hroots]
      laterRoots := root :: laterRoots
      laterValues := value :: laterValues
    -- Each condition from its hypothesis: `c.eval ρ ≠ 0` from `term ≠ 0`, `0 ≤ c.eval ρ` from
    -- `0 ≤ term`, through `c.eval ρ = term`.
    let hypothesesP := locals.extract parameters.size (parameters.size + onParameters.size)
    let hypothesesT := locals.extract (parameters.size + onParameters.size + 1) binders
    let fact (nonneg : Bool) (c : Verified.Expr (Fin reified.names.length)) : MetaM Lean.Expr := do
      let (list, offset, hyps) :=
        if onUnknown c then
          if nonneg then (nonnegT, nonzeroT.length, hypothesesT) else (nonzeroT, 0, hypothesesT)
        else
          if nonneg then (nonnegP, nonzeroP.length, hypothesesP) else (nonzeroP, 0, hypothesesP)
      let some k := list.idxOf? c | throwError "solve: a condition has no hypothesis"
      let some hypothesis := hyps[offset + k]? | throwError "solve: a condition has no hypothesis"
      let type ← instantiateMVars (← inferType hypothesis)
      let quoted ← quoteVerifiedExpr c
      if nonneg then
        let some (_, _, term) := type.le? | throwError "solve: not a nonnegativity hypothesis"
        mkAppM ``le_of_le_of_eq #[hypothesis, ← mkEqSymm (← headlineBridge ρ quoted term)]
      else
        let some (_, term, _) := type.ne? | throwError "solve: not a nonzero hypothesis"
        mkAppM ``ne_of_eq_of_ne #[← headlineBridge ρ quoted term, hypothesis]
    let hnz ← conjunction (← (answer.nonzero.mapM (fact false) : MetaM _))
    let hnn ← conjunction (← (answer.nonneg.mapM (fact true) : MetaM _))
    mkAppOptM ``CAS.Command.iff_of_isolate
      #[none, none, none, none, none, none, none, none, none, some hisolate, some ρ, none, none,
        none, none, some hl, some hr, some ht, some hroots, some hnz, some hnn]

/-- Run `#cas [solve t] (lhs = rhs)` for an equation that names a symbol besides `t`: the roots
of `isolate` with their conditions, and the theorem of `headline`, or a refusal that says why
there are none. Under `cas.suggest` the theorem is also offered as an `example`, where `cas`
proves it. Any other input is passed on to the other elaborators of `#cas [solve t]`. -/
def logParamEquation (ref : Syntax) (t : TSyntax `ident) (input : Syntax) :
    CommandElabM Unit := do
  let some (lhs, rhs) := equationSides? input | throwUnsupportedSyntax
  let left : TSyntax `term := ⟨lhs⟩
  let right : TSyntax `term := ⟨rhs⟩
  let reified ← try parseWithLeading (← `($left - $right)) [t.getId]
    catch _ => throwUnsupportedSyntax
  if reified.names.length ≤ 1 then throwUnsupportedSyntax
  let x ← coordinateAt input reified t.getId
  let .sub L R := reified.expr | throwError "solve: the input is not read as lhs - rhs"
  let (lhsTree?, rhsTree?) := match reified.surface.tree? with
    | some (.sub lhsTree rhsTree) => (some lhsTree, some rhsTree)
    | _ => (none, none)
  let answer ← match isolate L R x with
    | .ok answer => pure answer
    | .error reason => throwErrorAt input (refusalMessage reified t.getId x reason)
  let n := reified.names.length
  let (report, statement?) ← liftTermElabM do
    let isolated ← mkAppM ``Isolated.mk #[← quoteVerifiedList n answer.roots,
      ← quoteVerifiedList n answer.nonzero, ← quoteVerifiedList n answer.nonneg]
    let decision ← mkEq (← mkAppM ``Except.toOption
        #[← mkAppM ``isolate #[← quoteVerifiedExpr L, ← quoteVerifiedExpr R, toExpr x]])
      (← mkAppM ``Option.some #[isolated])
    let hisolate ← Tactic.KernelReadBack.decideByKernel "#cas [solve]" decision
    withHeadlines #[headline reified x L R lhsTree? rhsTree? answer hisolate] fun headlines ↦ do
      evidenceReportMessage #[← reflectedStep hisolate] (validated := headlines)
  let parameters := reified.names.drop 1
  let parameterNoun := if parameters.length = 1 then "parameter" else "parameters"
  let conditions := renderConditions reified { nonzero := answer.nonzero, positive := [] }
    answer.nonneg
  -- The labels follow the theorem, which has a hypothesis for each condition of the answer.
  let conditional := !(answer.nonzero.isEmpty && answer.nonneg.isEmpty)
  let whereConditions := if conditional then " where the conditions hold" else ""
  logReport ref {
    domain := s!"{renderName t.getId} ∈ ℝ, {renderRealDomain parameters}"
    input := surfaceText input
    inputType := s!"equation with the {parameterNoun} {renderNames parameters}"
    output := " ∨ ".intercalate <| answer.roots.map fun root ↦
      s!"{renderName t.getId} = {renderExpr reified root}"
    outputType := if conditional then
      "equivalent real solution predicate under the conditions"
      else "equivalent real solution predicate"
    conditions? := conditions
  } #[m!"Guarantee: the input and output are equivalent for every real value of \
      {renderName t.getId} and of the parameters{whereConditions}", report]
  offerExample statement?

end CAS.Command.ParamEquations

namespace CAS.Command

open Lean Elab Command

elab_rules : command
  | `(#cas [solve $t:ident] $input:term) => ParamEquations.logParamEquation input t input

end CAS.Command
