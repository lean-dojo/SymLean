/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Expr.RationalEvaluation
public meta import CAS.Expr.RationalEvaluation

/-!
# Syntactic cost bounds of the searches for closed real expressions

The bounds that the searches read off a closed expression before they give it to the kernel:
`exponent`, its largest exponent, and `expansion`, upper bounds of the numbers of terms of the
polynomials that compiling it over its atoms builds, with `deepExpansion` for the nodes inside its
atoms. The zero search refuses an expression above `maxDegree` or `maxExpansion`
(`CAS/Constant/Search/Zero.lean`), and the identity path one that `identityTakes` refuses
(`CAS/Constant/Search/Identity.lean`). The checked identity route of bare `cas` reads
`identityTakes` as well and leaves a closed equation that the identity path does not take to the
routes of closed constants (`CAS/ExactTactic.lean`). The module needs only the expression
language, so the exact tactics import these bounds without the searches.
-/

public meta section

namespace CAS.Constant.Search

/-- The nodes of an expression, each after the nodes inside it. -/
def nodes (x : Verified.Expr (Fin 0)) : List (Verified.Expr (Fin 0)) :=
  (match x with
    | .add a b | .mul a b | .sub a b | .div a b | .rpow a b => nodes a ++ nodes b
    | .neg a | .pow a _ | .sin a | .cos a | .atan a | .asin a | .acos a | .exp a | .log a
    | .sqrt a => nodes a
    | _ => []) ++ [x]

/-- An upper bound of the number of terms of `p ^ k` for a polynomial `p` of `t` terms, the number
`C(t + k - 1, k)` of monomials of degree `k` in `t` variables, saturating at `cap + 1`. -/
def powTerms (cap t k : ℕ) : ℕ :=
  if k = 0 then 1 else if t ≤ 1 then t else if cap < k then cap + 1 else
    min (cap + 1) ((t + k - 1).descFactorial k / k.factorial)

/-- Upper bounds of the numbers of terms of the numerator and of the denominator that `compile` of
the zero search builds for an expression, with its atoms as variables, and of the largest
polynomial that it builds on the way, each saturating at `cap + 1`. -/
def expansion (cap : ℕ) (expr : Verified.Expr (Fin 0)) : ℕ × ℕ × ℕ :=
  let node (largest num den : ℕ) :=
    let num := min (cap + 1) num
    let den := min (cap + 1) den
    (num, den, max largest (max num den))
  match expr with
  | .add a b | .sub a b =>
    let ((na, da, la), (nb, db, lb)) := (expansion cap a, expansion cap b)
    node (max la lb) (na * db + nb * da) (da * db)
  | .mul a b =>
    let ((na, da, la), (nb, db, lb)) := (expansion cap a, expansion cap b)
    node (max la lb) (na * nb) (da * db)
  | .div a b =>
    let ((na, da, la), (nb, db, lb)) := (expansion cap a, expansion cap b)
    node (max la lb) (na * db) (da * nb)
  | .neg a => expansion cap a
  | .pow a k =>
    let (na, da, la) := expansion cap a
    node la (powTerms cap na k) (powTerms cap da k)
  | _ => (1, 1, 1)

/-- The largest exponent of an expression: of its natural powers `a ^ n`, and the numerator and
the denominator of each rational exponent `b` of a real power `a ^ b`. The kernel computes these
powers one factor at a time. -/
def exponent : Verified.Expr (Fin 0) → ℕ
  | .add a b | .mul a b | .sub a b | .div a b => max (exponent a) (exponent b)
  | .neg a | .sin a | .cos a | .atan a | .asin a | .acos a | .exp a | .log a | .sqrt a =>
    exponent a
  | .pow a n => max n (exponent a)
  | .rpow a b => max (max (exponent a) (exponent b))
      (((Verified.Expr.evalRat? Fin.elim0 b).map fun r ↦ max r.num.natAbs r.den).getD 0)
  | _ => 0

/-- The largest `expansion` of a node of an expression that the identity path takes. With heartbeats
off, `Search.identity` took 3.2 s on `A sin 1 ^ 2 + A cos 1 ^ 2 - A` for `A = (√2 + √3) ^ 2`, of
expansion 9, 5.3 s for `A = (√2 + √3) ^ 3`, of expansion 12, and 61.3 s at 10.4 GB for
`A = (√2 + √3 + √5) ^ 3`, of expansion 30; its kernel step is a whnf that heartbeats do not
interrupt. -/
def maxIdentityExpansion : ℕ := 12

/-- The largest `exponent` of an expression that the identity path takes. With heartbeats off,
`Search.identity` took 2.3 s on `cos 1 ^ 12 - cos 1 ^ 10 (1 - sin 1 ^ 2)` and 27.0 s on the same
form with `40`. -/
def maxIdentityDegree : ℕ := 12

/-- The largest `expansion` of a node of `expr`, which bounds the polynomials of its skeleton and of
the arguments of its atoms, saturating at `cap + 1`. -/
def deepExpansion (cap : ℕ) (expr : Verified.Expr (Fin 0)) : ℕ :=
  (nodes expr).foldl (fun m x ↦ max m (expansion cap x).2.2) 0

/-- Whether the identity path takes `expr`: whether its `exponent` is at most `maxIdentityDegree`
and no node of `expr` has an `expansion` above `maxIdentityExpansion`. The expansion counts a power
of one atom as one term, so `cos 1 ^ 1000 - cos 1 ^ 998 * (1 - sin 1 ^ 2)` has expansion 3, and
its compiled pipeline ran more than 300 s. The checked identity route of bare `cas` skips a closed
equation whose difference the identity path does not take, since its kernel run is the same. -/
def identityTakes (expr : Verified.Expr (Fin 0)) : Bool :=
  exponent expr ≤ maxIdentityDegree &&
    deepExpansion maxIdentityExpansion expr ≤ maxIdentityExpansion

end CAS.Constant.Search
