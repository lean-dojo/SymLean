/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Certificate
public meta import CAS.Constant.Search.Answer
public meta import CAS.Tactic.DerivativeBridge
public meta import CAS.Tactic.KernelReadBack

/-!
# The identity path for closed real expressions

`Search.identity` proves `e = 0` for a closed expression `e` that the side-conditioned pipeline of
the identity routes reduces to `0` (`Verified.Expr.sideConditionPipeline`), as
`sin 1 ^ 2 + cos 1 ^ 2 - 1`, whose atoms `sin 1` and `cos 1` the zero search does not relate. The
kernel certifies the run of the pipeline on `e - 0` (`DerivativeBridge.certifyZeroDifference`)
against the side list of the compiled run, in one evaluation when the two agree, the sign search
certifies each side condition of the run, and `sideHolds_of_allSides` turns the kernel's check of
these certificates into the premise of
`Verified.Expr.eval_eq_of_sideConditionPipeline_run_essential`.

The kernel's evaluation of the pipeline is a whnf that heartbeats do not interrupt. On
`(√2 + √3 + √5 + √7) · (log 6 - log 2 - log 3)`, which the pipeline does not reduce to `0`, the
kernel's run took 17.5 s, and on its square the kernel's run went past 13 GB before it was
stopped. So the path runs the compiled pipeline first and gives the expression to the kernel only
when the compiled run gives `0`, and before both it refuses an expression with an `exponent` above
`maxIdentityDegree` or with a node whose `expansion` exceeds `maxIdentityExpansion`
(`identityTakes`, `CAS/Constant/Search/Cost.lean`), which the refusal names (`identityNote`). Both
bounds are syntactic upper bounds, so the path also refuses some cheap expressions, as
`(sin 1 ^ 2 + cos 1 ^ 2 + 1) ^ 7 - 128`.

The path takes `e` only when the compiled pipeline reduces `e - 0` to `0`, so the canonical
fallback of `DerivativeBridge.certifyZeroDifference` does not run here.
-/

public meta section

namespace CAS.Constant.Search

open Lean Meta

/-- The line of a refusal of `expr` that names the bound of the identity path when it does not take
`expr`, and the empty string otherwise. -/
def identityNote (expr : Verified.Expr (Fin 0)) : String :=
  if identityTakes expr then "" else
    if maxIdentityDegree < exponent expr then
      s!"\nNo identity: the expression has an exponent of {exponent expr} (Search.exponent), more \
        than the {maxIdentityDegree} (Search.maxIdentityDegree) that the identity path \
        normalizes."
    else
      s!"\nNo identity: a node may build a polynomial of more than {maxIdentityExpansion} terms \
        (Search.deepExpansion, Search.maxIdentityExpansion), which the identity path does not \
        normalize."

/-- The proof of `expr.eval Fin.elim0 = 0` by the identity path, for the quoted closed expression
`quoted` of `expr`, with the number of its side conditions, or `none`: when the path does not take
`expr` (`identityTakes`), when the compiled pipeline does not reduce `e - 0` to `0`, when the sign
search within `maxBits` bits does not certify a side condition, or when a step of the proof
fails. -/
def identity (expr : Verified.Expr (Fin 0)) (quoted : Lean.Expr) (maxBits : ℕ) :
    MetaM (Option (Lean.Expr × ℕ)) := do
  unless identityTakes expr do return none
  let run := (Verified.Expr.sideConditionPipeline (ι := Fin 0)).run (expr.sub (.nat 0))
  unless run.expr == .nat 0 do return none
  let index := mkApp (mkConst ``Fin) (mkNatLit 0)
  let elim := mkApp (mkConst ``Fin.elim0 [1]) (mkConst ``Real)
  let zero ← mkAppOptM ``Verified.Expr.nat #[some index, some (toExpr (0 : ℕ))]
  try
    let (claim, goal) ← Tactic.DerivativeBridge.certifyZeroDifference "sign" index elim quoted zero
      (some (run.nonzero.map (Verified.Expr.mapVars (κ := ℕ) Fin.elim0)))
    let side := (← instantiateMVars (← goal.getType)).appArg!
    let closed := (← Tactic.KernelReadBack.readBackList index side).map
      (Verified.Expr.mapVars fun _ ↦ .nat 0)
    let some certs ← signs? closed maxBits | return none
    let check ← mkEq (mkApp2 (mkConst ``allSides) (toExpr certs) side) (mkConst ``Bool.true)
    goal.assign (mkApp3 (mkConst ``sideHolds_of_allSides) (toExpr certs) side
      (← decideAt (certs.map (·.precision)) check))
    let evalZero ← CAS.Tactic.DerivativeBridge.evalZeroProof index elim
    return some (← mkEqTrans (← instantiateMVars claim) evalZero, certs.length)
  catch _ => return none

end CAS.Constant.Search
