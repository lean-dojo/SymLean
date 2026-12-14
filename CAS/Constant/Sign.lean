/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.IntervalEval.Digits
public import Mathlib.Basic.Sign.Basic

/-!
# Certified signs of closed real expressions

A sign certificate of a closed expression `e : Verified.Expr (Fin 0)` is a precision of the
interval evaluator `DigitsEval.eval` and two rationals `lo ≤ hi` on the same side of `0`. Its check
`SignCert.check` is a closed Boolean that the kernel decides by evaluation: the enclosure of `e`,
with each real power `a ^ b` written `exp (log a * b)`, at that precision lies in `[lo, hi]`, each
base `a` is certified positive at that precision, and `0 < lo` or `hi < 0`. A check that evaluates
to `true` fixes the sign of the real value of `e`, for every closed expression and at every
precision.

## Main definitions

* `CAS.Constant.expLog`: an expression with its real powers written `exp (log a * b)` and `e`
  written `exp 1`.
* `CAS.Constant.basesPositive`: the check that the bases of the real powers are positive.
* `CAS.Constant.SignCert`: the precision and the bounds of a sign certificate.
* `CAS.Constant.SignCert.check`: its check on a closed expression.
* `CAS.Constant.ladder`: the precisions that the sign search of `CAS.Constant.Search` tries, round
  by round.

## Main results

* `CAS.Constant.eval_expLog`: `expLog` keeps the value when the bases are positive.
* `CAS.Constant.SignCert.bounds`: a certificate that checks bounds the value by `lo` and `hi`.
* `CAS.Constant.SignCert.sign_eq`: the sign of the value is `.pos` when `0 < lo` and `.neg`
  otherwise.
* `CAS.Constant.SignCert.ne_zero`, `CAS.Constant.SignCert.pos`, `CAS.Constant.SignCert.neg`: its
  corollaries, the value is not zero, positive when `0 < lo` and negative when `hi < 0`.

## Implementation notes

Round `r` of the ladder is `(DigitsEval.precisionFor 6).doubled r`, that is `59 · 2 ^ r` bits,
`30 · 2 ^ r` series terms and `53 · 2 ^ r` logarithm terms.

FloatLib's enclosures of a real power and of `e`, its registered calls, compute with exact
rationals, and a real power costs about ten times more per doubling of the precision: `π ^ e`
took 0.09 s, 2.0 s, 24.7 s and 268 s at rounds 0 to 3 in the interpreter. Written by `expLog`,
they use the exponential and the logarithm of the elementary table on the grid of the precision,
and the enclosure of `e ^ π - π ^ e` takes 7 ms, 7 ms, 12 ms, 24 ms, 44 ms and 119 ms at rounds 0
to 5 in the interpreter.
-/

@[expose] public section

namespace CAS.Constant

open CAS.Continuum

/-- `expr` with every real power `a ^ b` written `exp (log a * b)` and `e` written `exp 1`, so that
`DigitsEval.eval` encloses them with the exponential and the logarithm of FloatLib's elementary
table, on the grid of its precision. FloatLib's own calls for them compute with exact rationals,
whose sizes grow with the precision. The value is unchanged when every base is positive
(`eval_expLog`). -/
def expLog {ι : Type*} : Verified.Expr ι → Verified.Expr ι
  | .e => .exp (.nat 1)
  | .rpow a b => .exp (.mul (.log (expLog a)) (expLog b))
  | .add a b => .add (expLog a) (expLog b)
  | .mul a b => .mul (expLog a) (expLog b)
  | .sub a b => .sub (expLog a) (expLog b)
  | .div a b => .div (expLog a) (expLog b)
  | .neg a => .neg (expLog a)
  | .pow a n => .pow (expLog a) n
  | .sin a => .sin (expLog a)
  | .cos a => .cos (expLog a)
  | .atan a => .atan (expLog a)
  | .asin a => .asin (expLog a)
  | .acos a => .acos (expLog a)
  | .exp a => .exp (expLog a)
  | .log a => .log (expLog a)
  | .sqrt a => .sqrt (expLog a)
  | expr => expr

/-- Whether the base `a` of every real power `a ^ b` in `expr` has an enclosure of `expLog a` at
precision `p` with a positive lower end. -/
def basesPositive (p : DigitsEval.Precision) : Verified.Expr (Fin 0) → Bool
  | .rpow a b =>
      (match DigitsEval.eval p DigitsEval.closedEnv (expLog a) with
        | some I => decide (0 < I.lo)
        | none => false) && basesPositive p a && basesPositive p b
  | .add a b | .mul a b | .sub a b | .div a b => basesPositive p a && basesPositive p b
  | .neg a | .pow a _ | .sin a | .cos a | .atan a | .asin a | .acos a | .exp a | .log a
  | .sqrt a => basesPositive p a
  | _ => true

/-- When the bases of the real powers of `expr` are certified positive, `expLog expr` has the
value of `expr`, by `Real.rpow_def_of_pos`. -/
theorem eval_expLog {p : DigitsEval.Precision} {expr : Verified.Expr (Fin 0)}
    (h : basesPositive p expr = true) : (expLog expr).eval Fin.elim0 = expr.eval Fin.elim0 := by
  induction expr with
  | rpow a b iha ihb =>
      simp only [basesPositive, Bool.and_eq_true] at h
      obtain ⟨⟨hbase, ha⟩, hb⟩ := h
      cases hI : DigitsEval.eval p DigitsEval.closedEnv (expLog a) with
      | none => simp [hI] at hbase
      | some I =>
          simp only [hI, decide_eq_true_eq] at hbase
          have hmem := DigitsEval.eval_sound p DigitsEval.closedEnv Fin.elim0
            (fun i ↦ i.elim0) (expLog a) hI
          rw [iha ha] at hmem
          have hpos : 0 < a.eval Fin.elim0 :=
            lt_of_lt_of_le (by exact_mod_cast hbase) hmem.1
          simp only [expLog, Verified.Expr.eval, iha ha, ihb hb, Real.rpow_def_of_pos hpos]
  | e => simp [expLog]
  | _ => simp_all [expLog, basesPositive]

/-- A sign certificate of a closed expression: the precision of the interval evaluator and
rational bounds of the value. -/
structure SignCert where
  /-- The precision at which `DigitsEval.eval` encloses the value. -/
  precision : DigitsEval.Precision
  /-- A lower bound of the value. -/
  lo : ℚ
  /-- An upper bound of the value. -/
  hi : ℚ
  deriving DecidableEq, Repr

/-- A real whose sign is positive or negative, as the checks of `SignCert` and `PolySign` give
it, is not zero. -/
theorem ne_zero_of_sign_eq {x : ℝ} {p : Prop} [Decidable p]
    (h : SignType.sign x = if p then .pos else .neg) : x ≠ 0 :=
  sign_ne_zero.mp (by rw [h]; split_ifs <;> decide)

namespace SignCert

/-- The check of `c` on `expr`: the enclosure of `expLog expr` at `c.precision` lies in
`[c.lo, c.hi]`, the base of every real power of `expr` is certified positive at that precision
(`basesPositive`), and `0 < c.lo` or `c.hi < 0`. -/
def check (c : SignCert) (expr : Verified.Expr (Fin 0)) : Bool :=
  DigitsEval.enclosureCheck c.precision (expLog expr) c.lo c.hi &&
    basesPositive c.precision expr && (decide (0 < c.lo) || decide (c.hi < 0))

variable {c : SignCert} {expr : Verified.Expr (Fin 0)}

/-- A certificate that checks bounds the value of the expression by `c.lo` and `c.hi`. -/
theorem bounds (h : c.check expr = true) :
    (c.lo : ℝ) ≤ expr.eval Fin.elim0 ∧ expr.eval Fin.elim0 ≤ c.hi := by
  simp only [check, Bool.and_eq_true] at h
  rw [← eval_expLog h.1.2]
  exact DigitsEval.of_enclosureCheck h.1.1 Fin.elim0

/-- A certificate that checks fixes the sign of the value: positive when `0 < c.lo`, negative
otherwise. -/
theorem sign_eq (h : c.check expr = true) :
    SignType.sign (expr.eval Fin.elim0) = if 0 < c.lo then .pos else .neg := by
  have hb := bounds h
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  split_ifs with hlo
  · exact sign_pos (lt_of_lt_of_le (by exact_mod_cast hlo) hb.1)
  · exact sign_neg (lt_of_le_of_lt hb.2 (by exact_mod_cast h.2.resolve_left hlo))

/-- A certificate that checks proves that the value is not zero. -/
theorem ne_zero (h : c.check expr = true) : expr.eval Fin.elim0 ≠ 0 :=
  ne_zero_of_sign_eq (sign_eq h)

/-- A certificate that checks with a positive lower bound proves that the value is positive. -/
theorem pos (h : c.check expr = true) (hlo : 0 < c.lo) : 0 < expr.eval Fin.elim0 :=
  sign_eq_one_iff.mp ((sign_eq h).trans (ite_eq_left hlo))

/-- A certificate that checks with a negative upper bound proves that the value is negative. -/
theorem neg (h : c.check expr = true) (hhi : c.hi < 0) : expr.eval Fin.elim0 < 0 := by
  have hle : c.lo ≤ c.hi := by exact_mod_cast (bounds h).1.trans (bounds h).2
  exact sign_eq_neg_one_iff.mp ((sign_eq h).trans (ite_eq_right (hle.trans hhi.le).not_gt))

end SignCert

/-- The precision of round `r` of the sign search: `(DigitsEval.precisionFor 6).doubled r`. -/
def ladder (r : ℕ) : DigitsEval.Precision :=
  (DigitsEval.precisionFor 6).doubled r

end CAS.Constant
