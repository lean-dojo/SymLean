/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

import CAS.Command.Common
import CAS.Expr.AutomaticSign

/-!
# The domain of an expression as conditions on its parts

Lean's functions are total: `x / 0 = 0`, `√x = 0` for `x < 0`, `log x = log |x|`, and a real power
of a negative base has a value too. An oracle's answer that satisfies an equation only through
these conventions is not a solution of the equation as it is written on paper, so the commands
that substitute an answer (`CASOracle.Solve`, `CASOracle.DSolve`) also prove the conditions under
which every part of the equation has its usual value. `domain` reads them off the expressions,
never off the oracle's answer.
-/

namespace CASOracle

open Lean CAS

/-- What a condition says about its expression `e`: `e ≠ 0`, `0 < e` or `0 ≤ e`. -/
inductive Requirement where
  | nonzero
  | positive
  | nonnegative
  deriving BEq

/-- A condition on the value of an expression. -/
structure Condition (n : Nat) where
  expr : Verified.Expr (Fin n)
  requirement : Requirement
  deriving BEq

namespace Condition

/-- The condition as a proposition about the term `t` of its expression. -/
def statement {n : Nat} (c : Condition n) (t : Term) : MacroM Term :=
  match c.requirement with
  | .nonzero => `($t ≠ 0)
  | .positive => `(0 < $t)
  | .nonnegative => `(0 ≤ $t)

/-- The condition as the reports print it, for the text `shown` of its expression. -/
def text {n : Nat} (c : Condition n) (shown : String) : String :=
  match c.requirement with
  | .nonzero => s!"{shown} ≠ 0"
  | .positive => s!"{shown} > 0"
  | .nonnegative => s!"{shown} ≥ 0"

/-- Whether the condition holds for the value `v` of its expression. -/
def holdsFor {n : Nat} (c : Condition n) (v : ℚ) : Bool :=
  match c.requirement with
  | .nonzero => v ≠ 0
  | .positive => 0 < v
  | .nonnegative => 0 ≤ v

/-- Whether the condition holds at every point by the structure of its expression, as `2 ≠ 0` and
`0 < exp x` do. -/
def automatic {n : Nat} (c : Condition n) : Bool :=
  match c.requirement with
  | .nonzero => Verified.Expr.AutomaticSign.nonzero c.expr
  | .positive => Verified.Expr.AutomaticSign.positive c.expr
  | .nonnegative => Verified.Expr.AutomaticSign.nonnegative c.expr

end Condition

/-- The conditions under which every part of `e` has its usual value as a real number: nonzero
divisors, positive arguments of `log`, nonnegative arguments of `√`, positive bases of real powers
(nonnegative ones for a positive exponent), and arguments of `asin` and `acos` in `[-1, 1]`.

With `differentiable` they are the conditions of the derivative rules, for a family of solutions
that is differentiated: the arguments of `√` and the bases of real powers are positive, and the
argument of `log` is only nonzero, since `log |x|` has the derivative `1 / x` on both sides of
`0`. -/
partial def conditions {n : Nat} (differentiable : Bool) :
    Verified.Expr (Fin n) → List (Condition n)
  | .div a b => ⟨b, .nonzero⟩ :: (conditions differentiable a ++ conditions differentiable b)
  | .log a => ⟨a, if differentiable then .nonzero else .positive⟩ :: conditions differentiable a
  | .sqrt a => ⟨a, if differentiable then .positive else .nonnegative⟩ ::
      conditions differentiable a
  | .rpow a b =>
      ⟨a, if !differentiable && Verified.Expr.AutomaticSign.positive b then .nonnegative
        else .positive⟩ :: (conditions differentiable a ++ conditions differentiable b)
  | .asin a | .acos a =>
      if differentiable then conditions differentiable a
      else ⟨.sub (.nat 1) (.pow a 2), .nonnegative⟩ :: conditions differentiable a
  | .add a b | .mul a b | .sub a b => conditions differentiable a ++ conditions differentiable b
  | .neg a | .pow a _ | .sin a | .cos a | .atan a | .exp a => conditions differentiable a
  | _ => []

/-- The conditions of all the expressions `parts` (`conditions`), each once and without those that
hold at every point (`Condition.automatic`). -/
def domain {n : Nat} (parts : Array (Verified.Expr (Fin n))) (differentiable : Bool := false) :
    Array (Condition n) :=
  parts.foldl (init := #[]) fun found part ↦
    (conditions differentiable part).foldl (init := found) fun found c ↦
      if c.automatic || found.contains c then found else found.push c

end CASOracle
