/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import CAS.Elaboration.DefEq
public meta import CAS.Tactic.Explanation
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Basic
public meta import Lean.Util.Recognizers
public meta import Mathlib.Lean.Expr.Basic

/-!
# Goal shapes of the Mathematica-style commands

`isAlgebraStatement` recognizes, by head symbols alone, the goals whose proofs the `command` route
of bare `cas` builds with the algebra, matrix and number theory commands
(`CAS.Command.AlgebraGoals`): equalities with a side headed by `gcd`, `lcm`,
`Polynomial.natDegree`, `Inv.inv`, `Matrix.rank`, `Matrix.charpoly`, `Matrix.transpose`,
`Matrix.trace`, `Matrix.mulVec`, `Real.Gamma`, `jacobiSym`, a finite sum or product, a modular
power `a ^ b % m`, a coefficient `p.coeff n`, or a quotient or remainder `p / q`, `p % q` of
polynomials, also under universal quantifiers; and the LU and PLU factorizations of
`isFactorizationStatement`. `ExactTactic` tries that route for these shapes in
its `algebraStatement` stage, after the determinant stage and the routes of higher priority but
before its arithmetic routes would expand, for example, a modular power with a huge exponent. A
refutation by that route or by a registered route ends the search: `refute` says that the goal is
false, and only when the kernel has checked a proof of its negation. `relation?` reads
an order goal `a ≤ b` or `a < b` over `ℝ`, with `≥` and `>` unfolded, for the sign routes of
`CAS.Command.Goals` and `CAS.Tactic.Constant`.
-/

public meta section

namespace CAS.Tactic.CommandShapes

open Lean Meta
open CAS.Tactic.Explanation (kernelCheckedProof)

/-- The heads of equality sides that the algebra route treats. -/
def algebraHeads : List Name :=
  [`GCDMonoid.gcd, `GCDMonoid.lcm, `Polynomial.natDegree, `Inv.inv, `Matrix.rank,
   `Matrix.charpoly, `Matrix.transpose, `Matrix.trace, `Matrix.mulVec, `Finset.sum,
   `Finset.prod, `Real.Gamma, `jacobiSym]

/-- Whether `e` is `a ^ b % m`. -/
def isModularPower (e : Expr) : Bool :=
  e.isAppOfArity `HMod.hMod 6 && (e.getArg! 4).consumeMData.isAppOfArity `HPow.hPow 6

/-- Whether `e` is `p.coeff n`, which elaborates to a coercion of `AddMonoidAlgebra.coeff p`:
Mathlib's `Polynomial R` is `AddMonoidAlgebra R ℕ`. -/
def isPolynomialCoeff (e : Expr) : Bool :=
  e.isAppOfArity `DFunLike.coe 6 && (e.getArg! 4).consumeMData.isAppOf `AddMonoidAlgebra.coeff

/-- Whether `type` is a polynomial ring, written `Polynomial R` or unfolded to
`AddMonoidAlgebra R ℕ`. -/
def isPolynomialRing (type : Expr) : Bool :=
  type.isAppOf `Polynomial ||
    (type.isAppOfArity `AddMonoidAlgebra 3 && (type.getArg! 1).consumeMData.isConstOf `Nat)

/-- Whether `e` is `p / q` or `p % q` in a polynomial ring. -/
def isPolynomialDivision (e : Expr) : Bool :=
  (e.isAppOfArity `HDiv.hDiv 6 || e.isAppOfArity `HMod.hMod 6) &&
    isPolynomialRing (e.getArg! 0).consumeMData

/-- Whether `e`, a side of an equality (possibly under the binders of a universally quantified
statement), is headed by one of `algebraHeads` or is a modular power, a polynomial coefficient, or
a quotient or remainder of polynomials. -/
def isAlgebraSide (e : Expr) : Bool :=
  let e := e.consumeMData
  algebraHeads.any (e.isAppOf ·) || isModularPower e || isPolynomialCoeff e ||
    isPolynomialDivision e

/-- The conjuncts of a conjunction. -/
partial def conjuncts (proposition : Expr) : Array Expr :=
  let proposition := proposition.consumeMData
  if proposition.isAppOfArity `And 2 then
    conjuncts proposition.getAppArgs[0]! ++ conjuncts proposition.getAppArgs[1]!
  else #[proposition]

/-- Whether the proposition states an LU or PLU factorization, as `#cas [luDecomposition]` and
`#cas [pluDecomposition]` do: a conjunction, possibly under `∃`, of clauses in any order with an
equation that has a product on a side, and a triangularity, `M.IsLowerTriangular`,
`M.IsUpperTriangular` or the `M.BlockTriangular b` that they abbreviate. -/
partial def isFactorizationStatement (target : Expr) : Bool :=
  let target := target.consumeMData
  if target.isAppOfArity `Exists 2 then
    target.appArg!.isLambda && isFactorizationStatement target.appArg!.bindingBody!
  else
    let clauses := conjuncts target
    let isProduct (e : Expr) := e.consumeMData.isAppOfArity `HMul.hMul 6
    clauses.any (fun e ↦ e.eq?.any fun (_, lhs, rhs) ↦ isProduct lhs || isProduct rhs) &&
      clauses.any fun e ↦ [`Matrix.IsLowerTriangular, `Matrix.IsUpperTriangular,
        `Matrix.BlockTriangular].any e.isAppOf

/-- Whether the proposition is a goal of the algebra route: an equation with a side that
`isAlgebraSide` accepts, or such an equation under universal quantifiers (the finite sums and
products over `Finset.range (n + c)` or `Finset.Icc 1 n`), or an LU or PLU factorization
(`isFactorizationStatement`). -/
partial def isAlgebraStatement (target : Expr) : Bool :=
  let target := target.consumeMData
  if let .forallE _ _ body _ := target then
    isAlgebraStatement body
  else match target.eq? with
    | some (_, lhs, rhs) => isAlgebraSide lhs || isAlgebraSide rhs
    | none => isFactorizationStatement target

/-- The relation `lhs ≤ rhs` or `lhs < rhs` of an order goal over `ℝ`, after unfolding `≥` and
`>`, with whether it is strict. -/
def relation? (target : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let target ← whnfR target
  if let some (type, lhs, rhs) := target.le? then
    if ← Elaboration.DefEq.agree type (mkConst `Real) then return some (lhs, rhs, false)
  if let some (type, lhs, rhs) := target.lt? then
    if ← Elaboration.DefEq.agree type (mkConst `Real) then return some (lhs, rhs, true)
  return none

/-- The tag of a refutation: a route of bare `cas` proved the negation of the goal (`refute`), so
no other route is tried. -/
def refutedTag : Name := `CAS.Command.AlgebraGoals.refuted

/-- Whether an exception is a refutation (see `refutedTag`). -/
def isRefutation : Exception → Bool
  | .error _ (.tagged tag _) => tag == refutedTag
  | _ => false

/-- Fail with "this goal is false" and the statement of `proved`, when `negation` proves the
negation of the goal `target` and the kernel accepts that proof; bare `cas` reports this error and
tries no other route (`refutedTag`). The goal is the statement for all locals, so `negation` proves
`¬ ∀ x …, target` over the locals `x …` of the context, or `¬ target` when every local is a local
definition. A local such as `h : PLift (π < 3)` or `x : Empty` may prove the goal, so a proof of
`¬ target` in such a context is an ordinary failure of the route `route`, and so is a proof of
something else, as for `a < b` under another order than the standard one; the error says which of the
two it is. The declaration that the kernel checks is not kept. -/
def refute {α : Type} (route : String) (target negation proved : Expr) : MetaM α := do
  let statement ← instantiateMVars (← inferType proved)
  let locals := (← getLCtx).foldl (init := #[]) fun found d ↦
    if d.isImplementationDetail then found else found.push d
  let type ← inferType negation
  let refuted ← isDefEq type (mkNot target)
  let closed := mkNot (← mkForallFVars (locals.map (·.toExpr)) target)
  let proposition? ← if refuted && locals.all (·.isLet) then pure (some (mkNot target))
    else if ← isDefEq type closed then pure (some closed) else pure none
  if let some proposition := proposition? then
    withoutModifyingEnv <| discard <|
      kernelCheckedProof s!"cas {route}" proposition (← instantiateMVars negation)
    throw <| .error (← getRef) <| .tagged refutedTag
      m!"this goal is false: cas proved{indentExpr statement}"
  let consequence := if refuted then "contradicts the goal, unless a local of the context proves it"
    else "does not refute the goal as it is stated"
  throwError "cas {route}: cas proved{indentExpr statement}\nwhich {consequence}"

end CAS.Tactic.CommandShapes
