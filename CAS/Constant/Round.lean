/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Answer
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.LimitProof

/-!
# Certified correct rounding of closed real expressions

A rounding certificate of a closed expression `e : Verified.Expr (Fin 0)` in an IEEE binary format
`fmt` and a rounding direction `mode` names the storage word `w` of the rounding of the real value
of `e`. Its check `RoundCert.check` is a closed Boolean that the kernel decides by evaluation, and
`RoundCert.roundReal_eq` turns a check that evaluates to `true` into
`Model.roundReal fmt mode (e.eval Fin.elim0) = Model.ofNatBits w`, for every closed expression,
every IEEE format of FloatLib and every one of its six directions. An exact zero rounds to `+0`.

## Main definitions

* `CAS.Constant.RoundCert`: a rounding certificate. `enclosure` is a precision of the interval
  evaluator at which FloatLib's test `settleRounding?` accepts the enclosure of the value, with a
  sign certificate of the value when the test needs its sign; `exact` is a rational `q` with an
  answer (`CAS.Constant.Answer`) that proves `e - q = 0`, for a value on a rounding boundary,
  which no enclosure settles; `rewrite` is a rewrite of a degenerate node, as in `Answer`.
* `CAS.Constant.RoundCert.word`: the storage word that a certificate names.
* `CAS.Constant.RoundCert.check`: its check on a closed expression.

## Main results

* `CAS.Constant.roundReal_eq_of_eq`: a real equal to a rational `q` rounds to the word of
  FloatLib's rounding of `q`.
* `CAS.Constant.RoundCert.roundReal_eq`: a certificate that checks gives the rounding of the
  value.

## Implementation notes

The enclosure is that of `CAS.Constant.expLog e`, with the bases of the real powers certified
positive at the same precision, as in `SignCert.check`; FloatLib's `RationalInterval` is the
interval of the evaluator without its order proof (`RationalInterval.toFloatLib`). The sign that
`settleRounding?` reads is `some true` for a sign certificate with a negative upper bound and
`some false` otherwise (`signOf_of_neg`, `signOf_of_pos`).

## References

* Abraham Ziv, "Fast evaluation of elementary mathematical functions with correctly rounded last
  bit", *ACM Transactions on Mathematical Software* 17(3) (1991), pp. 410-423,
  <https://doi.org/10.1145/114697.116813>. Correct rounding from an enclosure at a precision high
  enough that its ends round alike, the case `enclosure`.
* Christoph Q. Lauter and Vincent Lefèvre, "An Efficient Rounding Boundary Test for pow(x, y) in
  Double Precision", *IEEE Transactions on Computers* 58(2) (2009), pp. 197-207,
  <https://doi.org/10.1109/TC.2008.202>. When the value is a rounding boundary, a floating-point
  number or the midpoint of two, the ends of an enclosure that holds it inside round differently,
  so Ziv's method needs these cases filtered out; the case `exact` proves that the value is the
  boundary and rounds the boundary itself.
-/

@[expose] public section

namespace CAS.Constant

open CAS.Continuum
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

/-- A real equal to the rational `q` rounds to the encoding of the storage word of FloatLib's
rounding of `q`. -/
theorem roundReal_eq_of_eq {fmt : FloatFormat} {mode : IEEERoundingMode} {x : ℝ} {q : ℚ} {w : ℕ}
    (hx : x = q) (hw : (AlgebraicRounding.roundRat fmt mode q).toNatBits = w) :
    roundReal fmt mode x = ofNatBits w := by
  rw [hx, ← AlgebraicRounding.roundRat_eq_roundReal, ← hw, ofNatBits_toNatBits]

/-- A rounding certificate of a closed expression in a format and a direction. -/
inductive RoundCert where
  /-- The enclosure of the value at `precision` settles the rounding to the word `word`, with the
  sign certificate `sign` of the value when the test reads the sign. -/
  | enclosure (precision : DigitsEval.Precision) (sign : Option SignCert) (word : ℕ)
  /-- The value is the rational `q` by the answer `value` of the difference, and rounds to the word
  `word`. -/
  | exact (q : ℚ) (value : Answer) (word : ℕ)
  /-- The rewrite `kind` of every occurrence of `node`, with the answers of its guards, and the
  certificate `rest` of the rewritten expression. -/
  | rewrite (kind : Rewrite) (node : Verified.Expr (Fin 0)) (premise premise' : Answer)
      (rest : RoundCert)

namespace RoundCert

/-- The storage word that a certificate names. -/
def word : RoundCert → ℕ
  | .enclosure _ _ w | .exact _ _ w => w
  | .rewrite _ _ _ _ rest => rest.word

/-- The check of a certificate on an expression, in the format `fmt` and the direction `mode`: the
bases of the real powers are certified positive at the precision and the sign certificate checks,
and `settleRounding?` accepts the enclosure of `expLog x` with the word; or the answer proves that
`x` minus the rational is `0` and FloatLib rounds the rational to the word; or the rewrite applies
as in `Answer.check` and `rest` checks on the rewritten expression. -/
def check (fmt : FloatFormat) (mode : IEEERoundingMode) :
    RoundCert → Verified.Expr (Fin 0) → Bool
  | .enclosure p sign w, x =>
    basesPositive p x && sign.all (·.check x) &&
      match DigitsEval.eval p DigitsEval.closedEnv (expLog x) with
      | some J => (AlgebraicRounding.settleRounding? fmt mode (sign.map fun c ↦ decide (c.hi < 0))
          J.toFloatLib).map toNatBits == some w
      | none => false
  | .exact q value w, x =>
    value.check (.sub x (.rat q.num q.den)) && value.result == 0 &&
      (AlgebraicRounding.roundRat fmt mode q).toNatBits == w
  | .rewrite kind node premise premise' rest, x =>
    (kind.step node premise.result premise'.result (premise.check (kind.guards node).1)
      (premise'.check (kind.guards node).2) x).any fun y ↦ rest.check fmt mode y

/-- What a sign certificate that checks tells `settleRounding?`: `some true` when its upper bound
is negative, and `some false` otherwise. -/
theorem signOf {c : SignCert} {x : Verified.Expr (Fin 0)} (h : c.check x = true) :
    AlgebraicRounding.SignOf (some (decide (c.hi < 0))) (x.eval Fin.elim0) := by
  by_cases hhi : c.hi < 0
  · simpa [hhi] using AlgebraicRounding.signOf_of_neg (SignCert.neg h hhi)
  · have hlo : 0 < c.lo := by
      simp only [SignCert.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.2.resolve_right hhi
    simpa [hhi] using AlgebraicRounding.signOf_of_pos (SignCert.pos h hlo)

variable {fmt : FloatFormat} {mode : IEEERoundingMode}

/-- A certificate that checks in an IEEE format gives the rounding of the value of the expression:
the encoding of the word it names. -/
theorem roundReal_eq (hfmt : fmt.isIEEE = true) :
    ∀ {c : RoundCert} {x : Verified.Expr (Fin 0)}, c.check fmt mode x = true →
      roundReal fmt mode (x.eval Fin.elim0) = ofNatBits c.word
  | .enclosure p sign w, x, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨hbases, hsign⟩, h⟩ := h
    split at h
    · rename_i J hJ
      have hmem := DigitsEval.eval_sound p DigitsEval.closedEnv Fin.elim0 (fun i ↦ i.elim0) _ hJ
      rw [eval_expLog hbases] at hmem
      have hx := (FloatLib.Numerics.RationalInterval.contains_iff_containsReal J.toFloatLib _).mpr
        ((J.toFloatLib_containsReal_iff _).mpr hmem)
      obtain ⟨result, hresult, rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h)
      have hs : AlgebraicRounding.SignOf (sign.map fun c ↦ decide (c.hi < 0)) (x.eval Fin.elim0) :=
        match sign, hsign with
        | none, _ => AlgebraicRounding.signOf_none _
        | some _, hc => signOf hc
      rw [AlgebraicRounding.roundReal_eq_of_settleRounding? hfmt mode hx hs hresult, word,
        ofNatBits_toNatBits]
    · cases h
  | .exact q value w, x, h => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hvalue, hzero⟩, hw⟩ := h
    have hq := Answer.eval_eq_zero hvalue hzero
    simp only [Verified.Expr.eval, ← Rat.cast_def, sub_eq_zero] at hq
    exact roundReal_eq_of_eq hq hw
  | .rewrite kind node premise premise' rest, x, h => by
    obtain ⟨y, hy, hrest⟩ := (Option.any_eq_true _ _).mp h
    rw [← Rewrite.eval_step hy (fun hc ↦ Answer.sound hc) (fun hc ↦ Answer.sound hc), word]
    exact roundReal_eq hfmt hrest

end RoundCert

end CAS.Constant
