/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Certificate
public import CAS.ClosedForm.Pipeline.Configured

/-!
# Answers to the sign question of a closed real expression

Mathlib's real functions are total: `a / 0 = 0`, `log 0 = 0`, `log (-b) = log b`, `√b = 0` for
`b ≤ 0`, `0 ^ c = 0` for `c ≠ 0` and `b ^ 0 = 1`. An `Answer` gives the sign of a closed
expression `e : Verified.Expr (Fin 0)`: a sign certificate (`SignCert`), a zero certificate
(`ZeroCert`), or a rewrite of a degenerate node of `e` by its value, with the answers of the
guards that make the node degenerate and the answer of the rewritten expression. The rewrites
come before any atom is compiled, so that the certificates see only nodes away from their
singular points. The check `Answer.check` is a closed Boolean that the kernel decides by
evaluation, and an answer that checks gives the sign of `e`, for every closed expression.

## Main definitions

* `CAS.Constant.Rewrite`: the seven rewrites `divZero`, `logZero`, `logNeg`, `sqrtNonpos`,
  `rpowInt`, `rpowZeroBase` and `rpowZeroExp`, with the value each gives its node
  (`Rewrite.apply`), the guards of its premises (`Rewrite.guards`) and the signs it needs of them
  (`Rewrite.needs`).
* `CAS.Constant.Answer`: a sign certificate, a zero certificate, or a rewrite with two premises and
  the answer of the rewritten expression; `Answer.result`, the sign it claims, `Answer.check`, and
  `Answer.unread`, the premise of a rewrite that reads none.

## Main results

* `CAS.Constant.Rewrite.eval_apply`: a rewrite whose guards have the signs it needs keeps the value
  of its node, and `Rewrite.eval_step` the value of the expression whose occurrences of the node it
  replaces (`Rewrite.step`), which `Answer.check` and `RoundCert.check` share.
* `CAS.Constant.Answer.sound`: an answer that checks gives the sign of the expression;
  `Answer.eval_eq_zero`, `Answer.pos` and `Answer.neg` read it off.

## Implementation notes

`Answer.rewrite` has two premise fields instead of a list, which keeps `Answer` an inductive type
that is not nested; no rewrite has more than two premises. `rpowZeroBase` reads both premises
(`b = 0` and `c ≠ 0`), `rpowInt` reads none, since its test is `evalRat?`, and every other rewrite
reads the first (`Rewrite.reads`). The rewritten expression replaces every occurrence of the node
by its value (`Verified.Expr.replaceSubterm`), which keeps the value of the expression
(`Verified.Expr.eval_replaceSubterm`).
-/

@[expose] public section

namespace CAS.Constant

/-- A rewrite of a degenerate node by the value that Mathlib's total functions give it. -/
inductive Rewrite where
  /-- `a / b` is `0` when `b = 0` (`div_zero`). -/
  | divZero
  /-- `log b` is `0` when `b = 0` (`Real.log_zero`). -/
  | logZero
  /-- `log b` is `log (-b)` (`Real.log_neg_eq_log`), used when `b < 0`. -/
  | logNeg
  /-- `√b` is `0` when `b ≤ 0` (`Real.sqrt_eq_zero_of_nonpos`). -/
  | sqrtNonpos
  /-- `b ^ c` is `b ^ n` or `1 / b ^ n` when `c` evaluates to the integer `n` or `-n` by `evalRat?`
  (`Real.rpow_intCast`). -/
  | rpowInt
  /-- `b ^ c` is `0` when `b = 0` and `c ≠ 0` (`Real.zero_rpow`). -/
  | rpowZeroBase
  /-- `b ^ c` is `1` when `c = 0` (`Real.rpow_zero`). -/
  | rpowZeroExp
  deriving DecidableEq, Repr

namespace Rewrite

/-- The value that the rewrite gives the node, or `none` when the node does not have its shape. -/
def apply : Rewrite → Verified.Expr (Fin 0) → Option (Verified.Expr (Fin 0))
  | .divZero, .div _ _ | .logZero, .log _ | .sqrtNonpos, .sqrt _ | .rpowZeroBase, .rpow _ _ =>
    some (.nat 0)
  | .logNeg, .log b => some (.log (.neg b))
  | .rpowZeroExp, .rpow _ _ => some (.nat 1)
  | .rpowInt, .rpow b c => (Verified.Expr.evalRat? Fin.elim0 c).bind fun q ↦
    if q.den = 1 then
      some (if 0 ≤ q.num then .pow b q.num.toNat else .div (.nat 1) (.pow b q.num.natAbs))
    else none
  | _, _ => none

/-- The guards of the two premises of the rewrite at the node: the divisor, the argument of the
logarithm or the radicand, and for a real power the base and the exponent, or the exponent. -/
def guards : Rewrite → Verified.Expr (Fin 0) → Verified.Expr (Fin 0) × Verified.Expr (Fin 0)
  | .rpowZeroBase, .rpow b c => (b, c)
  | .rpowZeroExp, .rpow _ c => (c, c)
  | _, .div _ b | _, .log b | _, .sqrt b => (b, b)
  | _, node => (node, node)

/-- Whether the signs of the guards are the ones the rewrite needs. -/
def needs : Rewrite → SignType → SignType → Bool
  | .divZero, s, _ | .logZero, s, _ | .rpowZeroExp, s, _ => s == 0
  | .logNeg, s, _ => s == -1
  | .sqrtNonpos, s, _ => s != 1
  | .rpowInt, _, _ => true
  | .rpowZeroBase, s, s' => s == 0 && s' != 0

/-- Which of the two premises the rewrite reads. -/
def reads : Rewrite → Bool × Bool
  | .rpowInt => (false, false)
  | .rpowZeroBase => (true, true)
  | _ => (true, false)

/-- `b ^ q` for a rational `q` with denominator `1` is the power of `b` by the integer `q.num`. -/
theorem rpow_of_den_eq_one (x : ℝ) {q : ℚ} (hq : q.den = 1) :
    x ^ (q : ℝ) = if 0 ≤ q.num then x ^ q.num.toNat else 1 / x ^ q.num.natAbs := by
  have hcast : (q : ℝ) = ((q.num : ℤ) : ℝ) := by
    rw [← Rat.cast_intCast, Rat.intCast_num_of_den_eq_one hq]
  rw [hcast, Real.rpow_intCast]
  split_ifs with hnum
  · rw [← zpow_natCast, Int.toNat_of_nonneg hnum]
  · rw [one_div, ← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (not_le.mp hnum),
      neg_neg]

/-- A rewrite whose read guards have signs that it needs keeps the value of its node. -/
theorem eval_apply {kind : Rewrite} {node value : Verified.Expr (Fin 0)} {s s' : SignType}
    (h : kind.apply node = some value) (hneeds : kind.needs s s' = true)
    (h₁ : kind.reads.1 = true → SignType.sign ((kind.guards node).1.eval Fin.elim0) = s)
    (h₂ : kind.reads.2 = true → SignType.sign ((kind.guards node).2.eval Fin.elim0) = s') :
    value.eval Fin.elim0 = node.eval Fin.elim0 := by
  cases kind <;> cases node <;> simp only [apply, reduceCtorEq] at h
  all_goals simp only [reads, guards, forall_const] at h₁ h₂
  all_goals simp only [needs, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true] at hneeds
  · cases Option.some.inj h
    simp [← h₁, sign_eq_zero_iff] at hneeds
    simp [hneeds]
  · cases Option.some.inj h
    simp [← h₁, sign_eq_zero_iff] at hneeds
    simp [hneeds]
  · cases Option.some.inj h
    simp [Real.log_neg_eq_log]
  · cases Option.some.inj h
    rw [← h₁] at hneeds
    simp only [Verified.Expr.eval]
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp fun hpos ↦ hneeds (sign_pos hpos)), Nat.cast_zero]
  · rename_i b c
    obtain ⟨q, hq, hvalue⟩ := Option.bind_eq_some_iff.mp h
    have hc : c.eval Fin.elim0 = q := by
      rw [← Verified.Expr.evalRat?_sound Fin.elim0 hq]
      congr 1
      funext i
      exact i.elim0
    split_ifs at hvalue with hden hnum
    all_goals cases Option.some.inj hvalue
    · simp only [Verified.Expr.eval, hc, rpow_of_den_eq_one _ hden, ite_eq_left hnum]
    · simp only [Verified.Expr.eval, hc, rpow_of_den_eq_one _ hden, ite_eq_right hnum, Nat.cast_one]
  · cases Option.some.inj h
    rw [← h₁, ← h₂] at hneeds
    simp only [sign_eq_zero_iff] at hneeds
    simp [hneeds.1, Real.zero_rpow hneeds.2]
  · cases Option.some.inj h
    simp [← h₁, sign_eq_zero_iff] at hneeds
    simp [hneeds]

/-- The expression `x` with every occurrence of `node` replaced by its value under `kind`
(`Verified.Expr.replaceSubterm`), when the signs `s` and `s'` of the guards are the ones the rewrite
needs, `ok` and `ok'`, the checks of the answers of the guards, hold for each guard it reads, and
the node has the shape of the rewrite; `none` otherwise. -/
def step (kind : Rewrite) (node : Verified.Expr (Fin 0)) (s s' : SignType) (ok ok' : Bool)
    (x : Verified.Expr (Fin 0)) : Option (Verified.Expr (Fin 0)) :=
  if kind.needs s s' && (!kind.reads.1 || ok) && (!kind.reads.2 || ok') then
    (kind.apply node).map fun value ↦ Verified.Expr.replaceSubterm node value x
  else none

/-- A step whose guards have the signs `s` and `s'` when their checks hold keeps the value of the
expression. -/
theorem eval_step {kind : Rewrite} {node x y : Verified.Expr (Fin 0)} {s s' : SignType}
    {ok ok' : Bool} (h : kind.step node s s' ok ok' x = some y)
    (h₁ : ok = true → SignType.sign ((kind.guards node).1.eval Fin.elim0) = s)
    (h₂ : ok' = true → SignType.sign ((kind.guards node).2.eval Fin.elim0) = s') :
    y.eval Fin.elim0 = x.eval Fin.elim0 := by
  unfold step at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hneeds, hr₁⟩, hr₂⟩ := hc
  obtain ⟨value, hvalue, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Verified.Expr.eval_replaceSubterm Fin.elim0 (eval_apply hvalue hneeds
    (fun hr ↦ h₁ (hr₁.resolve_left (by simp [hr])))
    (fun hr ↦ h₂ (hr₂.resolve_left (by simp [hr])))) x

end Rewrite

/-- An answer to the sign question of a closed expression: a sign certificate, a zero certificate,
an enclosure that is the point `0`, or a rewrite of a degenerate node, with the answers of the
guards of its two premises and the answer of the expression with the node rewritten. -/
inductive Answer where
  /-- A sign certificate of the expression. -/
  | sign (c : SignCert)
  /-- A zero certificate of the expression. -/
  | zero (c : ZeroCert)
  /-- The enclosure of the expression at the precision `p` is `[0, 0]`, as for `sin 0`. -/
  | point (p : Continuum.DigitsEval.Precision)
  /-- The rewrite `kind` of every occurrence of `node`, with the answers of its guards, of which a
  rewrite that reads fewer than two ignores the others, and the answer `rest` of the rewritten
  expression. -/
  | rewrite (kind : Rewrite) (node : Verified.Expr (Fin 0)) (premise premise' : Answer)
      (rest : Answer)

namespace Answer

/-- The answer of a premise that a rewrite does not read: the zero certificate without atoms of
`0`. -/
def unread : Answer := .zero ⟨[], [], [], ⟨1, [(1, [])], none, []⟩⟩

/-- The sign that the answer claims. -/
def result : Answer → SignType
  | .sign c => if 0 < c.lo then 1 else -1
  | .zero _ | .point _ => 0
  | .rewrite _ _ _ _ rest => rest.result

/-- The check of an answer on an expression: the certificate checks, or the enclosure lies in
`[0, 0]` with the bases of the real powers certified positive, or the rewrite's guards have
the signs it needs by the answers of its premises, the node has the shape of the rewrite, and
`rest` checks on the expression with every occurrence of the node replaced by its value. -/
def check : Answer → Verified.Expr (Fin 0) → Bool
  | .sign c, x => c.check x
  | .zero c, x => c.check x
  | .point p, x => Continuum.DigitsEval.enclosureCheck p (expLog x) 0 0 && basesPositive p x
  | .rewrite kind node premise premise' rest, x =>
    (kind.step node premise.result premise'.result (premise.check (kind.guards node).1)
      (premise'.check (kind.guards node).2) x).any fun y ↦ rest.check y

/-- An answer that checks gives the sign of the expression. -/
theorem sound : ∀ {a : Answer} {x : Verified.Expr (Fin 0)}, a.check x = true →
    SignType.sign (x.eval Fin.elim0) = a.result
  | .sign _, _, h => SignCert.sign_eq h
  | .zero _, _, h => by rw [ZeroCert.eval_eq_zero h, sign_zero]; rfl
  | .point p, x, h => by
    rw [check, Bool.and_eq_true] at h
    have hb := Continuum.DigitsEval.of_enclosureCheck h.1 Fin.elim0
    rw [eval_expLog h.2, Rat.cast_zero] at hb
    rw [le_antisymm hb.2 hb.1, sign_zero]
    rfl
  | .rewrite kind node premise premise' rest, x, h => by
    obtain ⟨y, hy, hrest⟩ := (Option.any_eq_true _ _).mp h
    rw [← Rewrite.eval_step hy (fun hc ↦ sound hc) (fun hc ↦ sound hc)]
    exact sound (a := rest) hrest

variable {a : Answer} {x : Verified.Expr (Fin 0)}

/-- An answer that checks with the result `0` proves that the expression is `0`. -/
theorem eval_eq_zero (h : a.check x = true) (hr : a.result = 0) : x.eval Fin.elim0 = 0 :=
  sign_eq_zero_iff.mp ((sound h).trans hr)

/-- An answer that checks with the result `1` proves that the expression is positive. -/
theorem pos (h : a.check x = true) (hr : a.result = 1) : 0 < x.eval Fin.elim0 :=
  sign_eq_one_iff.mp ((sound h).trans hr)

/-- An answer that checks with the result `-1` proves that the expression is negative. -/
theorem neg (h : a.check x = true) (hr : a.result = -1) : x.eval Fin.elim0 < 0 :=
  sign_eq_neg_one_iff.mp ((sound h).trans hr)

end Answer

end CAS.Constant
