/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Sign
public meta import CAS.Constant.Sign
public meta import CAS.CEGA.Elaboration
public meta import CAS.Command.Digits

/-!
# The sign search for closed real expressions

`Search.sign` looks for a sign certificate (`CAS.Constant.SignCert`) of a closed expression. It
evaluates the expression, with its real powers written `exp (log a * b)` (`expLog`), by
`DigitsEval.eval` at the precisions `ladder r` of the rounds `r = 0, 1, …` whose bits stay
within the option `cas.constant.maxBits`, and stops at the first enclosure that excludes `0`.
Its bounds are the ends of that enclosure rounded outward to five significant decimal digits
(`shortDecimal`), which keeps them on the side of `0` of the enclosure. `Search.signProof` has the
kernel decide the check of the certificate (`decideClosedCertificate`, without native code) and
returns the proof that the value is positive or negative.

The search runs outside the kernel and is untrusted: a certificate it returns is used only
through its check. With the default `cas.constant.maxBits = 2048` the rounds have 59, 118, 236,
472, 944 and 1888 bits. A value that is `0`, or closer to `0` than the last round resolves, gets
no certificate, and the search reports the last enclosure (`Outcome.undecided`), or that the last
round has none (`Outcome.unbounded`). A round where an exponential `exp a` or a natural power
`a ^ n` may have a logarithm `a` or `n · log |a|` beyond `16 · maxBits` in absolute value is
refused before its enclosure (`Outcome.oversized`).

A lower bound on how close to `0` a nonzero constant of a given expression size can be would
bound the rounds that the search needs. Such bounds are conjectures (see the references), so the
search has the budget `cas.constant.maxBits` instead.

## References

* Joris van der Hoeven, "Zero-testing, witness conjectures and differential diophantine
  approximation", Prépublications d'Orsay 2001-62, 2001,
  <https://www.texmacs.org/joris/witness/witness-abs.html>. Zero tests of constants by evaluation
  to a number of digits, and witness conjectures, lower bounds for nonzero constants in terms of
  the sizes of the expressions that represent them.
-/

public meta section

namespace CAS.Constant.Search

open Lean Meta
open CAS.Continuum

/-- The largest number of bits of a round of the precision ladder, for the sign, zero and rounding
searches; the rounds whose bits exceed it are not tried, and an exponential or a power whose
logarithm may exceed `16` times it is refused (`maxExponent`). -/
register_option cas.constant.maxBits : Nat := {
  defValue := 2048
  descr := "maximum number of bits of the working precision of the searches of #cas [sign], \
    #cas [round], the exact value of #cas [N] and cas on closed constants; an exponential or a \
    power whose logarithm exceeds 16 times it is refused"
}

/-- The number of rounds `r` with `(ladder r).bits ≤ maxBits`. -/
def rounds (maxBits : ℕ) : ℕ :=
  ((List.range 64).filter fun r ↦ (ladder r).bits ≤ maxBits).length

/-- `q` to `digits` significant decimal digits, rounded by `rounding`: the integer `m`, of `digits`
digits when `digits > 0`, and the exponent `k`, possibly negative, of the rounded value
`m / 10 ^ k`. -/
def significant (q : ℚ) (digits : ℕ) (rounding : ℚ → ℤ) : ℤ × ℤ :=
  if q = 0 then (0, 0) else
    let k := (digits : ℤ) - 1 - Command.Digits.decimalExponent |q|
    let m := rounding (q * 10 ^ k)
    -- A value just below a power of ten can round up to `10 ^ digits`, which has one digit more.
    if 0 < digits ∧ m.natAbs = 10 ^ digits then (m / 10, k - 1) else (m, k)

/-- `q` rounded to five significant decimal digits, up when `up` and down otherwise
(`significant`). -/
def shortDecimal (q : ℚ) (up : Bool) : ℤ × ℤ :=
  significant q 5 fun scaled ↦ if up then ⌈scaled⌉ else ⌊scaled⌋

/-- The value `m / 10 ^ k` of `shortDecimal q up`. -/
def shortValue (q : ℚ) (up : Bool) : ℚ :=
  let (m, k) := shortDecimal q up
  (m : ℚ) / 10 ^ k

/-- `m / 10 ^ k` as text, in scientific notation below `10 ^ (-6)` and for a negative `k`. -/
def renderPair (m k : ℤ) : String :=
  let sign := if m < 0 then "-" else ""
  if 0 ≤ k then sign ++ Command.Digits.renderSmall m.natAbs k.toNat
  else sign ++ Command.Digits.renderScaled m.natAbs (-k).toNat

/-- `shortDecimal q up` as text, in scientific notation below `10 ^ (-6)` and from `10 ^ 5` on. -/
def renderShort (q : ℚ) (up : Bool) : String :=
  let (m, k) := shortDecimal q up
  renderPair m k

/-- The sign certificate at precision `p` read off the enclosure `I`, when `I` excludes `0`. -/
def certificate? (p : DigitsEval.Precision) (I : RationalInterval) : Option SignCert :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨p, shortValue I.lo false, shortValue I.hi true⟩ else none

/-- The largest absolute value of the logarithm of an exponential or a natural power that the sign
search encloses, `16 · maxBits`. The value of `exp x` has about `1.44 · |x|` binary digits before
or after the point, and so do the bounds of its certificate, which the kernel check and the report
compute with: `#cas [sign]` takes 0.2 s, 1.1 s and 5.8 s on `exp (exp 10)`, `exp (exp 11)` and
`exp (exp 12)`, whose arguments are about `22026`, `59874` and `162755`, while the enclosure itself
takes under 10 ms. -/
def maxExponent (maxBits : ℕ) : ℕ :=
  16 * maxBits

/-- The enclosure at precision `p` of the logarithm of the first exponential `exp a` or natural
power `a ^ n` in `expr`, innermost first, that may exceed `bound` in absolute value: of `a`, or of
`n · log (a ^ 2) / 2`. A logarithm is enclosed only after the subterms inside it pass, so each
enclosure has its exponentials and powers within `bound`. A logarithm without an enclosure at `p`
passes, as for a power of an interval that contains `0`; the search runs this at each round. -/
def oversized? (p : DigitsEval.Precision) (bound : ℚ) :
    Verified.Expr (Fin 0) → Option RationalInterval
  | .exp a => (oversized? p bound a).orElse fun _ ↦ beyond a
  | .pow a n => (oversized? p bound a).orElse fun _ ↦
      beyond (.div (.mul (.nat n) (.log (.pow a 2))) (.nat 2))
  | .add a b | .mul a b | .sub a b | .div a b | .rpow a b =>
      (oversized? p bound a).orElse fun _ ↦ oversized? p bound b
  | .neg a | .sin a | .cos a | .atan a | .asin a | .acos a | .log a | .sqrt a =>
      oversized? p bound a
  | _ => none
where
  /-- The enclosure of `x` at `p` when its absolute value may exceed `bound`. -/
  beyond (x : Verified.Expr (Fin 0)) : Option RationalInterval :=
    (DigitsEval.eval p DigitsEval.closedEnv x).filter fun I ↦ bound < max |I.lo| |I.hi|

/-- The result of the sign search. -/
inductive Outcome where
  /-- A certificate whose check the evaluator passes. -/
  | decided (round : ℕ) (cert : SignCert)
  /-- No round within `cas.constant.maxBits` excludes `0`; the enclosure of the last round, if any
  round ran. -/
  | undecided (last : Option (DigitsEval.Precision × RationalInterval))
  /-- The last round within `cas.constant.maxBits` has no enclosure, at this precision: a logarithm
  of a value or a real power of a base not certified positive, or a quotient by an interval that
  contains `0`. -/
  | unbounded (precision : DigitsEval.Precision)
  /-- At the round of this precision, an exponential or a natural power has a logarithm, with this
  enclosure, beyond `maxExponent`; the earlier rounds found no sign. -/
  | oversized (precision : DigitsEval.Precision) (logarithm : RationalInterval)

/-- The sign search on the closed expression `expr`, over the rounds within `maxBits` bits. Round
`r` encloses `expLog expr` at `ladder r` and has a certificate when the enclosure excludes `0` and
the bases of the real powers are certified positive (`SignCert.check`). A round without an
enclosure goes on to the next one. Each round starts with `Core.checkSystem`, so that the heartbeat
limit and a cancellation stop the search between rounds, and an exponential or a natural power
whose logarithm may exceed `maxExponent maxBits` stops it before the round's enclosure
(`oversized?`). The search runs the rounds from `start` up to and without `stop`. -/
def sign (expr : Verified.Expr (Fin 0)) (maxBits : ℕ) (start : ℕ := 0)
    (stop : ℕ := rounds maxBits) : CoreM Outcome := do
  let step (r : ℕ) : StateT Outcome CoreM (Option Outcome) := do
    Core.checkSystem "the sign search"
    let p := ladder r
    if let some I := oversized? p (maxExponent maxBits) (expLog expr) then
      return some (.oversized p I)
    match DigitsEval.eval p DigitsEval.closedEnv (expLog expr), basesPositive p expr with
    | some I, true =>
        set (Outcome.undecided (some (p, I)))
        return (certificate? p I).map fun c ↦ .decided r c
    | _, _ =>
        set (Outcome.unbounded p)
        return none
  match ← (DigitsEval.firstRound? (stop - start) (step <| start + ·)).run (.undecided none) with
  | (some (_, outcome), _) => return outcome
  | (none, last) => return last

/-- The rounds of the sign search that run before the zero search (`signOrZero`): 59, 118 and 236
bits. A value that they do not separate from `0` is `0` or below about `2 ^ (-236)`. -/
def roundsBeforeZero : ℕ := 3

/-- The sign search on `expr`, with the zero search `zero` after `roundsBeforeZero` rounds: the
outcome of the sign search and the result of the zero search, `none` when a round decides the sign
or stops at an oversized exponent. The later rounds, up to 2048 bits by default, cost seconds on
a value that is `0`, so they run only when the zero search fails; the outcome is then that of all
the rounds. -/
def signOrZero {α : Type} (expr : Verified.Expr (Fin 0)) (maxBits : ℕ)
    (zero : CoreM (Except String α)) : CoreM (Outcome × Option (Except String α)) := do
  let settled (outcome : Outcome) := outcome matches .decided .. | .oversized ..
  let early := min roundsBeforeZero (rounds maxBits)
  let first ← sign expr maxBits (stop := early)
  if settled first then return (first, none)
  let found ← zero
  if found matches .ok _ then return (first, some found)
  let last ← if early < rounds maxBits then sign expr maxBits (start := early) else pure first
  return (last, if settled last then none else some found)

/-- The refusal of a search that ends with `outcome`, which is not `.decided`, under the name
`command`, with `unsettled` as the reason of a last enclosure that excludes `0`. -/
def refusal (command : String) (maxBits : ℕ) (outcome : Outcome) (unsettled : String := "") :
    MessageData :=
  match outcome with
  | .decided _ _ => m!"{command}: internal error: a decided sign was refused"
  | .unbounded p =>
      m!"{command}: no enclosure within cas.constant.maxBits = {maxBits} bits, up to the round of \
        {p.bits} bits\n\
        A logarithm or a real power has an argument or a base not certified positive, or a divisor \
        is not certified nonzero."
  | .oversized p I =>
      m!"{command}: at {p.bits} bits, an exponential or a power has a logarithm in \
        [{renderShort I.lo false}, {renderShort I.hi true}], beyond ±{maxExponent maxBits} = \
        16 · cas.constant.maxBits\n\
        Its value has about 1.44 times as many binary digits before or after the point; raise the \
        option to enclose it."
  | .undecided none =>
      m!"{command}: undecided within cas.constant.maxBits = {maxBits} bits; raise the option\n\
        The first round has {(ladder 0).bits} bits."
  | .undecided (some (p, I)) =>
      m!"{command}: undecided within cas.constant.maxBits = {maxBits} bits; raise the option\n\
        Last enclosure, at {p.bits} bits: [{renderShort I.lo false}, {renderShort I.hi true}], of \
        width {renderShort (I.hi - I.lo) true}\n\
        {if I.lo ≤ 0 ∧ 0 ≤ I.hi then s!"The value is 0, or closer to 0 than {p.bits} bits resolve."
          else unsettled}"

deriving instance ToExpr for SignCert

/-- The kernel's decision of `check`, with the recursion depth of
`Command.Digits.withSeriesRecDepth` at the precision of the most series terms among `precisions`, or
at the first round of the ladder when there are none. -/
def decideAt (precisions : List DigitsEval.Precision) (check : Lean.Expr) : MetaM Lean.Expr :=
  Command.Digits.withSeriesRecDepth
      (precisions.foldl (fun p q ↦ if p.terms < q.terms then q else p) (ladder 0)) <|
    CAS.CEGA.Elaboration.decideClosedCertificate check false

/-- The proof of `0 < expr.eval Fin.elim0` or of `expr.eval Fin.elim0 < 0`, as the certificate
`c` says, for the quoted closed expression `expr`: `SignCert.pos` or `SignCert.neg` applied to the
kernel's decision of `c.check expr = true`, with the recursion depth of
`Command.Digits.withSeriesRecDepth`. -/
def signProof (expr : Lean.Expr) (c : SignCert) : MetaM Lean.Expr := do
  let cert := toExpr c
  let check ← mkEq (mkApp2 (mkConst ``SignCert.check) cert expr) (mkConst ``Bool.true)
  let partialProof := mkApp3 (mkConst (if 0 < c.lo then ``SignCert.pos else ``SignCert.neg))
    cert expr (← decideAt [c.precision] check)
  let .forallE _ side _ _ ← whnfR (← inferType partialProof)
    | throwError "sign: unexpected certificate theorem shape"
  return mkApp partialProof (← mkDecideProof side)

end CAS.Constant.Search
