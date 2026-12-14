/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Certificate
public import CAS.Constant.Round
public import CAS.Tactic.Syntax
public meta import CAS.Command.Goals
public meta import CAS.Constant.Search.Answer
public meta import CAS.Constant.Search.Identity
public meta import CAS.Constant.Search.Ladder
public meta import CAS.Constant.Search.Round
public meta import CAS.Constant.Search.Zero
public meta import CAS.Tactic.CommandShapes
public meta import CAS.Tactic.DerivativeBridge
public meta import CAS.Tactic.KernelReadBack
public meta import CAS.Tactic.RouteRegistry

/-!
# Closed order relations, identities and roundings in bare `cas`

`constantOrder` is the stage of bare `cas`, registered with `@[cas_route]` at priority 1250
(before `arithmetic`), that proves `a < b`, `a ≤ b`, `a > b`, `a ≥ b` and `a ≠ b` between closed
real terms by the sign search of `CAS.Constant.Search`. It takes a goal when its two sides have
no free variable after unfolding local definitions, `a - b` reifies into a closed checked
expression (`CAS.Elaboration.RealExpression.reify`), and that expression has no rational value
(`Verified.Expr.evalRat?`), so that rational goals stay with `arithmetic` (`isClosedOrderGoal`).

The proof is an ordinary term. The kernel decides the check of the sign certificate of `a - b`
(`SignCert.pos`, `SignCert.neg`), `DerivativeBridge.loweringBridgeSyntax` proves that the
evaluation of the reification is `a - b`, and `lt_of_sub_pos` or `lt_of_sub_neg`, then
`le_of_lt`, `ne_of_lt` or `ne_of_gt`, give the goal. A certificate of the opposite sign refutes
the goal: the stage fails with "this goal is false" and the proved statement, and `cas` tries no
other route (`CommandShapes.refute`). It refutes only a goal whose negation the certificate proves,
in a context whose locals are all local definitions, since any other local, a hypothesis or a
term of an empty type, may prove the goal; otherwise it fails as any route does and `cas` goes on.
A value that the rounds within `cas.constant.maxBits` do not separate from `0` goes to the zero
search (`CAS.Constant.Search.zero`): a zero certificate (`ZeroCert.eval_eq_zero`) proves
`a - b = 0`, hence `a = b` (`eq_of_sub_eq_zero`), which proves `≤` and `≥` (`le_of_eq`) and
refutes `<`, `>` and `≠`. When the zero search fails too, the answer search rewrites the
degenerate nodes of `a - b`, such as `log 0`, `x / 0` or `√b` with `b ≤ 0`, by their values
(`Search.answer`), and its answer proves the sign (`Answer.pos`, `Answer.neg`,
`Answer.eval_eq_zero`). When it finds none, the identity path (`Search.identity`) proves
`a - b = 0` when the side-conditioned pipeline of the identity routes reduces it to `0`, as for
`sin 1 ^ 2 + cos 1 ^ 2 ≤ 1`. A value without an answer fails with the last enclosure; it
disproves nothing.

`constantIdentity`, registered at priority 1040 (after `checkedIdentity`), proves `a = b` between
closed real terms with the same searches (`isClosedIdentityGoal`), and refutes it when the sign
search proves `a < b` or `b < a`. It also proves the rounding
`Model.roundReal fmt mode x = Model.ofNatBits w` of a closed real term `x` to an IEEE format
of FloatLib, for a constructor `mode` and a numeral `w`, by the rounding search
(`CAS.Constant.Search.round`) and `RoundCert.roundReal_eq`; a certificate of another word fails
the route without refuting the goal, since `Model.ofNatBits` reads its word modulo the width. A
cast such as `((2 : ℕ) : ℝ)` does not reify, so a goal with one is left to the other routes.
-/

public meta section

namespace CAS.Constant

open Lean Elab Tactic Meta
open CAS.Continuum

/-- The relations that `constantOrder` proves, between the two sides `a` and `b`. -/
private inductive Relation where
  | lt
  | le
  | ne

/-- The sides `a` and `b` and the relation of a target `a < b`, `a ≤ b` or `a ≠ b` over `ℝ`, with
`a > b` read as `b < a` and `a ≥ b` as `b ≤ a` (`Command.Goals.relation?`). -/
private def relation? (target : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Relation)) := do
  let target ← instantiateMVars target
  if let some (a, b, strict) ← Command.Goals.relation? target then
    return some (a, b, if strict then .lt else .le)
  let real (type : Lean.Expr) := type.consumeMData.isConstOf ``Real
  match target.consumeMData.getAppFnArgs with
  | (``Ne, #[type, a, b]) => return if real type then some (a, b, .ne) else none
  | (``Not, #[equation]) =>
      match equation.consumeMData.getAppFnArgs with
      | (``Eq, #[type, a, b]) => return if real type then some (a, b, .ne) else none
      | _ => return none
  | _ => return none

/-- `Elaboration.RealExpression.closed?` of `x`, when its reification has no rational value
unless `rational` holds. -/
private def closed? (x : Lean.Expr) (rational : Bool) :
    MetaM (Option (Lean.Expr × Lean.Expr × Verified.Expr (Fin 0))) := do
  let some closed@(_, _, expression) ← Elaboration.RealExpression.closed? x | return none
  if !rational && (Verified.Expr.evalRat? Fin.elim0 expression).isSome then return none
  return some closed

/-- `closed?` of the difference `a - b`, without a rational value. -/
private def closedDifference? (a b : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Verified.Expr (Fin 0))) := do
  closed? (← mkAppM ``HSub.hSub #[a, b]) false

/-- The goal predicate of `constantOrder`: the target is an order relation or `≠` between closed
real terms whose difference reifies, without a rational value. -/
def isClosedOrderGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let some (a, b, _) ← relation? target | return false
  return (← closedDifference? a b).isSome

/-- A proof of `x = t` for the evaluation `x` of a quoted reification of the closed term `t`, by
`DerivativeBridge.loweringBridgeSyntax`. -/
private def bridge (x t : Lean.Expr) : MetaM Lean.Expr := do
  let statement ← mkEq x t
  let goal ← mkFreshExprSyntheticOpaqueMVar statement
  let remaining ←
    try
      Tactic.KernelReadBack.withSuppressedMessagesMeta <|
        Tactic.KernelReadBack.runTacticOnGoal goal.mvarId!
          (← Tactic.DerivativeBridge.loweringBridgeSyntax)
    catch _ =>
      throwError "cas could not identify the checked expression with the goal's terms"
  unless remaining.isEmpty do
    throwError "cas could not identify the checked expression with the goal's terms"
  mkExpectedTypeHint (← instantiateMVars goal) statement

/-- The proof of `p` about `a - b` from the proof `fact` of `p` about the evaluation `x` of the
quoted reification of the closed term `difference = a - b`, with `x` abstracted out of the type of
`fact` (`bridge`). -/
private def transport (fact x difference : Lean.Expr) : MetaM Lean.Expr := do
  let factType ← instantiateMVars (← inferType fact)
  let motive := mkLambda `x .default (mkConst ``Real) (← kabstract factType x)
  mkEqNDRec motive fact (← bridge x difference)

/-- What the searches prove about `a - b`: `b < a` or `a < b` (`strict`), or `a = b` (`equal`),
with the theorem that proved it. -/
private inductive Proved where
  | strict (proof : Lean.Expr) (positive : Bool) (theoremName : Name)
  | equal (proof : Lean.Expr) (theoremName : Name)

/-- The sign search on the reification `expression` of `a - b`, quoted as `quoted`, then the zero
search when the sign is undecided or a round has no enclosure, then the rewrites of the degenerate
nodes of the answer search (`Search.answer`), then the identity path (`Search.identity`):
`b < a`, `a < b` or `a = b`. -/
private def prove (difference quoted : Lean.Expr) (expression : Verified.Expr (Fin 0)) :
    MetaM Proved := do
  let maxBits := Search.cas.constant.maxBits.get (← getOptions)
  let outcome ← Search.sign expression maxBits
  let proofOf (a : Answer) : MetaM (Lean.Expr × Name × SignType) := do
    return (← Search.answerProof quoted a, Search.theoremOf a, a.result)
  -- `fact` proves `0 < x`, `x < 0` or `x = 0` for the evaluation `x` of `quoted`.
  let (fact, name, result) ← match outcome with
    | .decided _ cert => proofOf (.sign cert)
    | .oversized .. => throwError (Search.refusal "cas" maxBits outcome)
    | _ =>
      match ← Search.zero expression maxBits with
      | .ok c => proofOf (.zero c)
      | .error reason => do
        if let some a := (← Search.answer maxBits Search.maxRewrites expression true) then
          proofOf a else
        let some (proof, _) ← Search.identity expression quoted maxBits
          | throwError m!"{Search.refusal "cas" maxBits outcome}\nNo zero certificate: \
              {reason}.{Search.identityNote expression}"
        pure (proof, ``Verified.Expr.eval_eq_of_sideConditionPipeline_run_essential, .zero)
  let type ← instantiateMVars (← inferType fact)
  match result with
  | .zero =>
    return .equal (← mkAppM ``eq_of_sub_eq_zero #[← transport fact (type.getArg! 1) difference])
      name
  | result =>
    let positive := result == .pos
    let fact ← transport fact (type.getArg! (if positive then 3 else 2)) difference
    return .strict (← mkAppM (if positive then ``lt_of_sub_pos else ``lt_of_sub_neg) #[fact])
      positive name

/-- Fail with "this goal is false" when `negation` proves the negation of `target` and every local
is a local definition, and as any route does otherwise. A local other than a definition, such as
`h : PLift (π < 3)` or `x : Empty`, may prove the goal, so the route refutes only in a context of
local definitions. -/
private def refute {α : Type} (route : String) (target negation proved : Lean.Expr) :
    TacticM α := do
  let locals := (← getLCtx).any fun d ↦ !d.isImplementationDetail && !d.isLet
  if !locals && (← isDefEq (← inferType negation) (mkNot target)) then
    CommandShapes.refute m!"this goal is false: cas proved{indentExpr (← inferType proved)}"
  throwError "cas {route} route: cas proved{indentExpr (← inferType proved)}\n\
    which contradicts the goal under the standard order of ℝ"

/-- Close the main goal `target` with `proof`, for the route `route`. -/
private def close (route : String) (target proof : Lean.Expr) (theoremName : Name) :
    TacticM Tactic.RouteRegistry.Result := do
  unless ← isDefEq (← inferType proof) target do
    throwError "cas {route} route: the proved statement{indentExpr (← inferType proof)}\n\
      does not match the goal"
  (← getMainGoal).assign proof
  replaceMainGoal []
  return { replay := ← `(tactic| cas), finalAttribution? := some theoremName }

/-- The route of bare `cas` for order relations and `≠` between closed real terms, registered
under `constantOrder`. -/
@[cas_route constantOrder (priority := 1250) (goal := isClosedOrderGoal)]
def constantOrder : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (a, b, relation) ← relation? target
    | throwError "cas constantOrder route: expected an order relation or ≠ over ℝ"
  let some (difference, quoted, expression) ← closedDifference? a b
    | throwError "cas constantOrder route: the two sides are not closed real constants"
  match ← prove difference quoted expression with
  | .equal equal theoremName =>
    match relation with
    | .le => close "constantOrder" target (← mkAppM ``le_of_eq #[equal]) theoremName
    | .lt => refute "constantOrder" target (← mkAppM ``Eq.not_lt #[equal]) equal
    | .ne => refute "constantOrder" target (← mkAppM ``not_not_intro #[equal]) equal
  | .strict strict positive theoremName =>
    match relation, positive with
    | .lt, false => close "constantOrder" target strict theoremName
    | .le, false => close "constantOrder" target (← mkAppM ``le_of_lt #[strict]) theoremName
    | .ne, false => close "constantOrder" target (← mkAppM ``ne_of_lt #[strict]) theoremName
    | .ne, true => close "constantOrder" target (← mkAppM ``ne_of_gt #[strict]) theoremName
    | relation, true =>
      -- The negation proves `¬ a < b` or `¬ a ≤ b`.
      refute "constantOrder" target
        (← mkAppM (if relation matches .lt then ``lt_asymm else ``not_le_of_gt) #[strict]) strict

/-- The sides `a` and `b` of a target `a = b` over `ℝ`. -/
private def equation? (target : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  match (← instantiateMVars target).consumeMData.getAppFnArgs with
  | (``Eq, #[type, a, b]) => return if type.consumeMData.isConstOf ``Real then some (a, b) else none
  | _ => return none

open FloatLib.Floats.Formats.BinaryInterchange in
open FloatLib.Floats.Formats.BinaryInterchange.Model in
/-- The format, its widths, the direction, the real term and the word of a target
`Model.roundReal fmt mode x = Model.ofNatBits w` with `zeroSign` false: when `fmt` is a closed
IEEE format whose widths reduce to numerals (`CEGA.Elaboration.formatWidths?`), `mode` a
constructor of `IEEERoundingMode` and `w` a numeral. -/
private def rounding? (target : Lean.Expr) :
    MetaM (Option (Lean.Expr × ℕ × ℕ × IEEERoundingMode × Lean.Expr × ℕ)) := do
  let_expr Eq _ lhs rhs := (← instantiateMVars target).consumeMData | return none
  let_expr Model.roundReal fmt mode x zeroSign := lhs.consumeMData | return none
  let_expr Model.ofNatBits _ w := rhs.consumeMData | return none
  unless zeroSign.consumeMData.isConstOf ``Bool.false do return none
  if fmt.hasFVar || fmt.hasMVar then return none
  let some (e, f, true) ← CEGA.Elaboration.formatWidths? fmt | return none
  let some mode := IEEERoundingMode.all.find? (toExpr · == mode.consumeMData) | return none
  let w := w.consumeMData
  let some w := w.rawNatLit? <|> w.nat? | return none
  return some (fmt, e, f, mode, x, w)

/-- The goal predicate of `constantIdentity`: the target is an equation between closed real terms
whose difference reifies, without a rational value, or the rounding
`Model.roundReal fmt mode x = Model.ofNatBits w` of a closed real term `x` that reifies
(`rounding?`). -/
def isClosedIdentityGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  if let some (_, _, _, _, x, _) ← rounding? target then
    return (← closed? x true).isSome
  let some (a, b) ← equation? target | return false
  return (← closedDifference? a b).isSome

/-- The proof of the rounding `Model.roundReal fmt mode x = Model.ofNatBits w` of the closed real
term `x`, by the rounding search (`Search.round`) with `FloatFormat.ieee` of the widths `e` and
`f` of `fmt`, the kernel's check of its certificate in `fmt` (`Search.roundProof`) and the bridge
from the reification of `x` to `x`. -/
private def proveRounding (fmt : Lean.Expr) (e f : ℕ)
    (mode : FloatLib.Floats.Formats.BinaryInterchange.Model.IEEERoundingMode) (x : Lean.Expr)
    (w : ℕ) : MetaM (Lean.Expr × Name) := do
  let some (x, quoted, expression) ← closed? x true
    | throwError "cas constantIdentity route: the rounded term is not a closed real constant"
  let some format := Search.ieee? e f
    | throwError "cas constantIdentity route: the format has no IEEE binary format of its widths"
  let maxBits := Search.cas.constant.maxBits.get (← getOptions)
  let c ← match ← Search.round format mode expression maxBits with
    | .certified c => pure c
    | .refused outcome => throwError (Search.roundRefusal "cas" maxBits outcome)
    | .breakpoint b outcome reason =>
      throwError (Search.breakpointRefusal "cas" maxBits b outcome reason)
  -- `fact` proves `Model.roundReal fmt mode v = Model.ofNatBits c.word` for the evaluation `v`.
  let fact ← Search.roundProof fmt (← Search.isIEEEProof fmt) mode quoted c
  let type ← instantiateMVars (← inferType fact)
  let proof ← transport fact ((type.getArg! 1).getArg! 2) x
  unless c.word = w do
    throwError "cas constantIdentity route: cas proved{indentExpr (← inferType proof)}\n\
      whose word is not the goal's"
  return (proof, ``RoundCert.roundReal_eq)

/-- The route of bare `cas` for equations between closed real terms, registered under
`constantIdentity`. -/
@[cas_route constantIdentity (priority := 1040) (goal := isClosedIdentityGoal)]
def constantIdentity : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if let some (fmt, e, f, mode, x, w) ← rounding? target then
    let (proof, theoremName) ← proveRounding fmt e f mode x w
    return ← close "constantIdentity" target proof theoremName
  let some (a, b) ← equation? target
    | throwError "cas constantIdentity route: expected an equation over ℝ"
  let some (difference, quoted, expression) ← closedDifference? a b
    | throwError "cas constantIdentity route: the two sides are not closed real constants"
  match ← prove difference quoted expression with
  | .equal equal theoremName => close "constantIdentity" target equal theoremName
  | .strict strict positive _ =>
    refute "constantIdentity" target
      (← mkAppM (if positive then ``ne_of_gt else ``ne_of_lt) #[strict]) strict

end CAS.Constant
