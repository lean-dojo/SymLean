/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public meta import CAS.ClosedForm.Pipeline.Configured
public meta import CAS.Constant.Search.Cost
public import CAS.Constant.Search.Cost
public import CAS.Tactic.KernelReadBack
public meta import CAS.Tactic.KernelReadBack

/-!
# Normalizer runs in compiled code before the kernel's

A certificate of the exact tactics states a normalizer run together with its result: a normal form
and a list of conditions. The kernel needs hundreds of times longer than compiled code for one
run, so the tactics find the result here, on the input read back as data over `ℕ`, and the kernel
evaluates the run once, for the certificate.

## Main definitions

* `input?` reads the input of a run, when the compiled run is short
  (`Constant.Search.pipelineTakes`) or, for the runs that include the canonical form, when
  `Constant.Search.identityTakes` takes it;
* `summandInputs?` is `input?` for the summands of a sum with its stated value;
* `finRun` is the run of `Verified.Expr.simplifyFinSideClaimRoute`, whose canonical form depends on
  the number of coordinates.

## Implementation notes

Nothing computed here is trusted: the result shapes a statement that
`KernelReadBack.decideByKernel` certifies. A compiled run cannot be interrupted and takes no
heartbeats, so it is bounded by the size of the polynomials that the input can build. A caller
evaluates the run in the kernel when `input?` returns `none`.
-/

public meta section

namespace CAS.Tactic.CompiledRun

open Lean Meta KernelReadBack

/-- The data of the input `expr : Verified.Expr (Fin m)` of a normalizer run, or `none` when `takes`
does not accept it or the term does not evaluate to data. -/
def input? (atomIndex expr : Expr)
    (takes : Verified.Expr Nat → Bool := Constant.Search.pipelineTakes) :
    MetaM (Option (Verified.Expr Nat)) := do
  try
    let data ← readBackExpression atomIndex expr
    return if takes data then some data else none
  catch _ =>
    return none

/-- The data of the summands `summands : List (Verified.Expr (Fin m))` and of the stated value
`stated` of a sum, or `none` when `Constant.Search.pipelineTakes` does not accept one of them or the
terms do not evaluate to data. -/
def summandInputs? (atomIndex summands stated : Expr) :
    MetaM (Option (List (Verified.Expr Nat) × Verified.Expr Nat)) := do
  try
    let (stated, summands) ← readBackPair atomIndex stated summands
    return if (stated :: summands).all Constant.Search.pipelineTakes then some (summands, stated)
      else none
  catch _ =>
    return none

/-- An expression whose variables are below `n + 1`, over `Fin (n + 1)`. -/
def overFin (n : Nat) (expr : Verified.Expr Nat) : Verified.Expr (Fin (n + 1)) :=
  expr.mapVars fun i ↦ .var (Fin.ofNat (n + 1) i)

/-- An expression over `Fin n`, over `ℕ`. -/
def overNat {n : Nat} (expr : Verified.Expr (Fin n)) : Verified.Expr Nat :=
  expr.mapVars fun i ↦ .var i.val

/-- The normal form and the conditions of `Verified.Expr.simplifyFinSideClaimRoute` on `expr`, whose
variables are below `n`. -/
def finRun (n : Nat) (expr : Verified.Expr Nat) : Verified.Expr Nat × List (Verified.Expr Nat) :=
  match n with
  | 0 => run (n := 0) (expr.mapVars fun _ ↦ .nat 0)
  | n + 1 => run (overFin n expr)
where
  /-- The run over `Fin n`. -/
  run {n : Nat} (expr : Verified.Expr (Fin n)) : Verified.Expr Nat × List (Verified.Expr Nat) :=
    let route := Verified.Expr.simplifyFinSideClaimRoute expr
    (overNat route.rhs, route.nonzero.map overNat)

end CAS.Tactic.CompiledRun
