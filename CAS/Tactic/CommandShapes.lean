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
polynomials, also under universal quantifiers; and the Jordan normal form of
`#cas [jordanForm]`, also with `P` and `J` existentially quantified (`isJordanStatement`).
`ExactTactic` tries that route for these shapes in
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

/-- Whether the proposition has the shape of the theorem of `#cas [jordanForm]`,
`A = P * J * P⁻¹ ∧ IsUnit P ∧ J.BlockTriangular id ∧ …`, possibly with `P` and `J` existentially
quantified, as in `∃ P J, A = P * J * P⁻¹ ∧ …`. -/
partial def isJordanStatement (target : Expr) : Bool :=
  let target := target.consumeMData
  if target.isAppOfArity `Exists 2 then
    match target.appArg!.consumeMData with
    | .lam _ _ body _ => isJordanStatement body
    | _ => false
  else if !target.isAppOfArity `And 2 then false
  else
    let eqPart := (target.getArg! 0).consumeMData
    let rest := (target.getArg! 1).consumeMData
    if !eqPart.isAppOfArity `Eq 3 || !rest.isAppOfArity `And 2 then false
    else
      let unitPart := (rest.getArg! 0).consumeMData
      let rest2 := (rest.getArg! 1).consumeMData
      unitPart.isAppOf `IsUnit && rest2.isAppOfArity `And 2 &&
        (rest2.getArg! 0).consumeMData.isAppOf `Matrix.BlockTriangular

/-- Whether the proposition is a goal of the algebra route: an equation with a side that
`isAlgebraSide` accepts, or such an equation under universal quantifiers (the finite sums and
products over `Finset.range (n + c)` or `Finset.Icc 1 n`), or a Jordan normal form
(`isJordanStatement`). -/
partial def isAlgebraStatement (target : Expr) : Bool :=
  let target := target.consumeMData
  if isJordanStatement target then true
  else if let .forallE _ _ body _ := target then
    isAlgebraStatement body
  else match target.eq? with
    | some (_, lhs, rhs) => isAlgebraSide lhs || isAlgebraSide rhs
    | none => false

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
negation of `target`, the kernel accepts that proof, and every local is a local definition; bare
`cas` reports this error and tries no other route (`refutedTag`). A local other than a definition,
such as `h : PLift (π < 3)` or `x : Empty`, may prove the goal, so in such a context, or when
`negation` proves something else, as for `a < b` under another order than the standard one, the error
is an ordinary failure of the route `route`, which says which of the two it is. The declaration that
the kernel checks is not kept. -/
def refute {α : Type} (route : String) (target negation proved : Expr) : MetaM α := do
  let statement ← instantiateMVars (← inferType proved)
  let locals := (← getLCtx).any fun d ↦ !d.isImplementationDetail && !d.isLet
  let refuted ← isDefEq (← inferType negation) (mkNot target)
  if !locals && refuted then
    withoutModifyingEnv <| discard <|
      kernelCheckedProof s!"cas {route}" (mkNot target) (← instantiateMVars negation)
    throw <| .error (← getRef) <| .tagged refutedTag
      m!"this goal is false: cas proved{indentExpr statement}"
  let consequence := if refuted then "contradicts the goal, unless a local of the context proves it"
    else "does not refute the goal as it is stated"
  throwError "cas {route}: cas proved{indentExpr statement}\nwhich {consequence}"

end CAS.Tactic.CommandShapes
