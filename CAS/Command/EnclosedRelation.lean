/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Tactic.Syntax
public meta import CAS.Command.Stability
public meta import CAS.Tactic.CommandShapes
public meta import CAS.Tactic.RouteRegistry

/-!
# Relations between quantities with known digits

The routes of `cas` for series and probabilities enclose the quantities of a goal between rational
numbers. This file proves or refutes the goal from such bounds. Every quantity becomes a variable.
Linear arithmetic, and `cas` for goals with other functions or constants, prove the rest. The number
of digits grows until the bounds decide the goal.

## Main definitions

* `Known`: a quantity with bounds or its exact value.
* `settleRelation`, `settle`: a relation, and a conjunction of propositions.
* `runWithDigits`: the loop of a route.
-/

public meta section

namespace CAS.Command.EnclosedRelation

open Lean Elab Tactic Meta

/-- What is known about a real number. -/
structure Known where
  /-- The number. -/
  term : Expr
  /-- The equation `term = v`, or a lower and an upper bound. -/
  facts : Array Expr
  /-- Whether the facts are the equation. -/
  exact : Bool
  deriving Inhabited

/-- The result for a proposition. -/
inductive Outcome where
  /-- A proof. -/
  | proof (proof : Expr)
  /-- A proof of the negation, with the facts that it uses. -/
  | refutation (negation : Expr) (facts : Expr)
  /-- Neither, with a reason, and whether more digits may help. -/
  | unsettled (reason : MessageData) (retry : Bool)
deriving Inhabited

/-- A tactic for relations that are linear in the quantities. -/
def linearTactic : MetaM (TSyntax `tactic) :=
  `(tactic| (intros; first
    | linarith
    | (constructor <;> linarith)
    | (rw [abs_lt]; constructor <;> linarith)
    | (rw [abs_le]; constructor <;> linarith)
    | (apply ne_of_gt; linarith)
    | (apply ne_of_lt; linarith)
    | (subst_vars; norm_num; done)))

/-- A tactic for the negation of such a relation, which is the last hypothesis. -/
def refutingTactic : MetaM (TSyntax `tactic) :=
  `(tactic| (intros; intro h; first
    | linarith
    | (rw [abs_lt] at h; linarith)
    | (rw [abs_le] at h; linarith)
    | (subst_vars; norm_num at h; done)))

/-- Whether a real term is built from the variables `xs` and numerals by field operations and
absolute values, so that rational bounds decide a relation. -/
partial def isRational (xs : Array Expr) (e : Expr) : Bool :=
  let e := e.consumeMData
  xs.contains e || e.nat?.isSome || match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      isRational xs a && isRational xs b
  | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) | (``abs, #[_, _, _, a]) => isRational xs a
  | (``HPow.hPow, #[_, _, _, _, a, k]) => isRational xs a && k.nat?.isSome
  | (``OfScientific.ofScientific, _) => true
  | _ => false

/-- Whether a real term is affine in the variables `xs`, up to absolute values. -/
partial def isAffine (xs : Array Expr) (e : Expr) : Bool :=
  let e := e.consumeMData
  let constant (e : Expr) : Bool := !xs.any fun x ↦ e.containsFVar x.fvarId!
  xs.contains e || constant e || match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      isAffine xs a && isAffine xs b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => constant a && isAffine xs b || isAffine xs a && constant b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => isAffine xs a && constant b
  | (``Neg.neg, #[_, _, a]) | (``abs, #[_, _, _, a]) => isAffine xs a
  | _ => false

/-- A relation with the quantities replaced by variables. -/
structure Abstracted where
  /-- The variables. -/
  xs : Array Expr
  /-- The quantities. -/
  terms : Array Expr
  /-- The facts about the variables. -/
  types : Array Expr
  /-- The proofs of these facts for the quantities. -/
  proofs : Array Expr
  /-- The relation. -/
  body : Expr

/-- The numbers of a list of facts `x = v` or `lo ≤ x`, `x ≤ hi`, which are the ends of the range of
each variable. -/
def Abstracted.corners (problem : Abstracted) : List (Array Expr) :=
  problem.xs.foldl (init := [#[]]) fun corners x ↦
    let ends := problem.types.filterMap fun type ↦
      let arguments := type.getAppArgs
      let (a, b) := (arguments[arguments.size - 2]!, arguments.back!)
      if a == x then some b else if b == x then some a else none
    corners.flatMap fun corner ↦ ends.toList.map (corner.push ·)

/-- Prove `∀ x …, facts → goal` with a tactic, and apply it to the
quantities. -/
def Abstracted.prove? (problem : Abstracted) (goal : Expr) (tactic : TSyntax `tactic)
    (extra : Array Expr := #[]) : TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let types := problem.types ++ (← extra.mapM fun fact ↦ inferType fact)
    let statement ← mkForallFVars problem.xs
      (types.foldr (fun type goal ↦ .forallE `h type goal .default) goal)
    let proof ← Stability.proveFrom #[] statement tactic "no proof"
    return some (mkAppN proof (problem.terms ++ problem.proofs ++ extra))
  catch _ =>
    saved.restore
    return none

/-- Replace the quantities in a relation by variables. -/
def abstractKnown {α : Type} [Inhabited α] (known : Array Known) (goal : Expr)
    (use : Abstracted → TermElabM α) : TermElabM α := do
  let used := known.filter fun k ↦ (goal.find? (· == k.term)).isSome
  let names := used.mapIdx fun i _ ↦ (Name.mkSimple s!"s{i}", fun _ ↦
    (pure (mkConst ``Real) : TermElabM Expr))
  withLocalDeclsD names fun xs ↦ do
    let replaced (e : Expr) : Expr := e.replace fun part ↦
      (used.findIdx? (·.term == part)).map (xs[·]!)
    let proofs := used.flatMap (·.facts)
    let types ← proofs.mapM fun proof ↦ return replaced (← instantiateMVars (← inferType proof))
    use { xs, terms := used.map (·.term), types, proofs, body := replaced goal }

/-- A term with its decimal literals written as fractions. -/
def fractions (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e ↦ do
    let (``OfScientific.ofScientific, #[_, _, mantissa, negative, exponent]) := e.getAppFnArgs
      | return .continue
    let literal (e : Expr) : Option ℕ := e.rawNatLit? <|> e.nat?
    let (some mantissa, some exponent) := (literal mantissa, literal exponent) | return .continue
    let real (n : ℕ) : MetaM Expr := mkNumeral (mkConst ``Real) n
    if negative.isConstOf ``Bool.true then
      return .done (← mkAppM ``HDiv.hDiv #[← real mantissa, ← real (10 ^ exponent)])
    return .done (← real (mantissa * 10 ^ exponent)))

/-- Settle a relation between real numbers, where the quantities are known to `digits` digits. A
relation that is affine in the quantities, with other constants, holds between the ends of their
ranges when it holds at the ends. The word `what` names the quantities in messages. -/
def settleRelation (known : Array Known) (goal : Expr) (digits : ℕ) (what : String) :
    TermElabM Outcome :=
  abstractKnown known goal fun problem ↦ do
    let body := problem.body
    if let some proof ← problem.prove? body (← linearTactic) then return .proof proof
    if let some negation ← problem.prove? (mkNot body) (← refutingTactic) then
      let some last := problem.proofs.back?
        | return .unsettled m!"no proof of{indentExpr goal}" false
      let facts ← problem.proofs.pop.foldrM (init := last) fun fact facts ↦
        mkAppM ``And.intro #[fact, facts]
      return .refutation negation facts
    let xs := problem.xs
    let sides := (body.getAppArgs.toList.drop (body.getAppNumArgs - 2)).toArray
    let rational := sides.all (isRational xs)
    let affine := sides.all (isAffine xs)
    let exact := known.all (·.exact)
    if body.isAppOf ``Eq && !exact then
      return .unsettled m!"the sides of{indentExpr goal}\nagree up to the computed digits, and the \
        route proves equations with {what} only for rational values" rational
    if affine && !rational && xs.size ≤ 2 && digits ≤ 120 then
      let written ← fractions body
      let tactic ← `(tactic| first
        | (rw [abs_lt]; constructor <;> cas)
        | (rw [abs_le]; constructor <;> cas)
        | cas)
      let ends ← problem.corners.mapM fun corner ↦
        observing? (Stability.proveFrom #[] (written.replaceFVars xs corner) tactic "no proof")
      if ends.all (·.isSome) then
        let combine ← `(tactic| (intros; try simp only [abs_lt, abs_le] at *
                                 first | linarith | (constructor <;> linarith)))
        if let some proof ← problem.prove? body combine (ends.filterMap id).toArray then
          return .proof proof
    if !affine && digits ≤ 40 then
      if let some proof ← problem.prove? body (← `(tactic| (intros; cas))) then
        return .proof proof
    return .unsettled m!"the bounds of the {what} do not decide{indentExpr goal}" !exact

/-- Settle a conjunction of propositions from what is known. The propositions that are not relations
between real numbers go to `other?`. -/
partial def settle (known : Array Known) (goal : Expr) (digits : ℕ) (what : String)
    (other? : Expr → TermElabM (Option Outcome) := fun _ ↦ return none) : TermElabM Outcome := do
  let goal := goal.consumeMData
  let again (p : Expr) := settle known p digits what other?
  if let some (p, q) := goal.and? then
    let project (rule : Name) (negation : Expr) : MetaM Expr :=
      withLocalDeclD `h goal fun h ↦ do mkLambdaFVars #[h] (.app negation (← mkAppM rule #[h]))
    match ← again p with
    | .proof hp => match ← again q with
        | .proof hq => return .proof (← mkAppM ``And.intro #[hp, hq])
        | .refutation negation facts => return .refutation (← project ``And.right negation) facts
        | failure => return failure
    | .refutation negation facts => return .refutation (← project ``And.left negation) facts
    | failure => return failure
  if let some outcome ← other? goal then return outcome
  settleRelation known goal digits what

/-- The numbers of digits after the decimal point that a route tries. -/
def precisions : List ℕ := [12, 40, 120, 510]

/-- The loop of a route: `attempt digits` settles the goal `target` with this number of digits. -/
def runWithDigits (route : String) (target : Expr) (precisions : List ℕ)
    (attempt : ℕ → TacticM Outcome) : TacticM Unit := do
  let mut failure : MessageData := "internal error"
  for digits in precisions do
    match ← attempt digits with
    | .proof proof =>
        closeMainGoal `cas (← mkExpectedTypeHint proof target)
        return
    | .refutation negation facts => Tactic.CommandShapes.refute route target negation facts
    | .unsettled reason retry =>
        failure := reason
        unless retry do break
  throwError failure

end CAS.Command.EnclosedRelation
