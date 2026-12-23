/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Constant.Round
public meta import CAS.Constant.Round
public meta import CAS.Constant.Search.Answer

/-!
# The rounding search for closed real expressions

`Search.round` finds a rounding certificate (`CAS.Constant.RoundCert`) of a closed expression `e`
in an IEEE binary format and a direction. It is Ziv's loop over the rounds of the precision ladder
within `cas.constant.maxBits`, with FloatLib's `settleRounding?` as its test, and with the exact
branch for a value on a rounding boundary, since an enclosure with a boundary other than `0`
strictly inside does not settle at any precision. At round `r` it encloses `expLog e` at
`ladder r`.

* When `settleRounding?` accepts the enclosure, the certificate is `RoundCert.enclosure`.
* When the enclosure contains `0`, the sign search runs once. A sign certificate is the sign that
  `settleRounding?` reads near `0`, and the loop goes on at the round where the sign search found
  it. A value without a sign goes to the zero search and the answer search of `e`, and an answer
  that proves `e = 0` is `RoundCert.exact 0`.
* Otherwise the loop reads the breakpoints of the direction inside the enclosure (`breakpoints`):
  the values of the encodings from FloatLib's rounding of the lower end down to that of the upper
  end up, for a directed mode, and for a nearest mode the midpoint of each and the next value away
  from `0`, which is the overflow threshold after the largest finite value. When there is exactly
  one, `b`, the sign search runs on `e - b`: a sign separates `e` from `b`, and the loop goes on
  at the round where the sign search found it; no sign sends `e - b` to the zero search and the
  answer search, and an answer that proves `e = b` is `RoundCert.exact b`.
* When no round has an enclosure, as for a quotient by `0`, the search rewrites the first
  degenerate node, as the answer search does (`rewriteAt`), and rounds the rewritten expression,
  which gives `RoundCert.rewrite`.

The search runs outside the kernel and is untrusted: `roundProof` has the kernel decide the check
of the certificate (`RoundCert.check`) in the format and the direction of the statement, and
`RoundCert.roundReal_eq` gives the theorem. The search computes with `FloatFormat.ieee` of the
widths of the format, which is the format of the statement: an IEEE format has the bias and the
encoding of its widths (`FloatFormat.isIEEE_eq_true_iff`).

## References

* Abraham Ziv, "Fast evaluation of elementary mathematical functions with correctly rounded last
  bit", *ACM Transactions on Mathematical Software* 17(3) (1991), pp. 410-423,
  <https://doi.org/10.1145/114697.116813>. The loop: an enclosure at a precision, the rounding
  when its ends round alike, and a higher precision otherwise.
* Christoph Q. Lauter and Vincent Lefèvre, "An Efficient Rounding Boundary Test for pow(x, y) in
  Double Precision", *IEEE Transactions on Computers* 58(2) (2009), pp. 197-207,
  <https://doi.org/10.1109/TC.2008.202>. The exact and midpoint cases inside Ziv's method: when
  the value is a rounding boundary, a floating-point number or the midpoint of two, the ends of an
  enclosure that holds it inside round differently at every precision, so the loop need not stop,
  and the article gives a test of these cases for `pow` in double precision. The exact branch here
  proves instead that the value is the boundary.
-/

public meta section

namespace CAS.Constant.Search

open Lean Meta
open CAS.Continuum
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

/-- Whether the direction rounds to nearest, with ties to even or away from zero. -/
def nearest : IEEERoundingMode → Bool
  | .nearest | .nearestAway => true
  | _ => false

/-- The largest number of encodings that an enclosure may meet for `breakpoints` to read them. -/
def maxWords : ℕ := 5

/-- The breakpoints of the direction `mode` in the enclosure `J` of a value, when `J` excludes `0`
and meets at most `maxWords` encodings, from FloatLib's rounding of `J.lo` down to that of `J.hi`
up: their finite values for a directed mode, and for a nearest mode the midpoint of each and the
next value away from `0`, the value of the next encoding, or after the largest finite value
`±m · 2 ^ k` the power `±(m + 1) · 2 ^ k`, which makes the midpoint the overflow threshold.
`none` when `J` meets more encodings. -/
def breakpoints (fmt : FloatFormat) (mode : IEEERoundingMode) (J : RationalInterval) :
    Option (List ℚ) :=
  let a := (AlgebraicRounding.roundRat fmt .down J.lo).toNatBits
  let b := (AlgebraicRounding.roundRat fmt .up J.hi).toNatBits
  let value (w : ℕ) := toDyadic? (ofNatBits (fmt := fmt) w)
  if maxWords < max a b - min a b + 1 then none else
    some <| ((List.range (max a b - min a b + 1)).filterMap fun i ↦
      (value (min a b + i)).map fun d ↦
        if nearest mode then
          let next := (value (min a b + i + 1)).getD { d with significand := d.significand + 1 }
          (d.toRat + next.toRat) / 2
        else d.toRat).filter fun q ↦ J.lo ≤ q ∧ q ≤ J.hi

/-- The refusal of the rounding search that ends with `outcome`, under the name `command`. -/
def roundRefusal (command : String) (maxBits : ℕ) (outcome : Outcome) : MessageData :=
  refusal command maxBits outcome
    s!"The enclosure holds more than one breakpoint of the direction, or meets more than \
      {maxWords} encodings of the format."

/-- The exponent of the largest power of `2` that divides `n ≠ 0`. -/
def twoAdic (n : ℕ) : ℕ :=
  ((Nat.toDigits 2 n).reverse.takeWhile (· == '0')).length

/-- A dyadic rational as `m · 2^k` with an odd `m`: `m` for `k = 0` and `2^k` for `m = 1`. -/
def renderDyadic (q : ℚ) : String :=
  if q = 0 then "0" else
    let j := twoAdic q.num.natAbs
    let m := q.num.natAbs / 2 ^ j
    let k : ℤ := j - q.den.log2
    let sign := if q < 0 then "-" else ""
    if k = 0 then s!"{sign}{m}" else if m = 1 then s!"{sign}2^{k}" else s!"{sign}{m} · 2^{k}"

/-- A dyadic rational as its integer part, truncated toward `0`, and the rest by `renderDyadic`,
as in `1 + 2^-53`. -/
def renderSum (q : ℚ) : String :=
  let n := q.num.tdiv q.den
  let rest := q - n
  if n = 0 then renderDyadic q
  else if rest = 0 then toString n
  else if 0 < rest then s!"{n} + {renderDyadic rest}"
  else s!"{n} - {renderDyadic (-rest)}"

/-- The refusal of the rounding search under the name `command` when the sign search of the value
minus the breakpoint `b` ends with `outcome` and neither the zero search nor the answer search
proves the difference `0` (`exact`), for the zero search's `reason`. -/
def breakpointRefusal (command : String) (maxBits : ℕ) (b : ℚ) (outcome : Outcome)
    (reason : String) : MessageData :=
  let value := if b = 0 then "the value" else s!"the value minus the breakpoint {renderSum b}"
  m!"{refusal s!"{command}, the sign of {value}" maxBits outcome}\nNo zero certificate: {reason}."

/-- The result of the rounding search. -/
inductive RoundOutcome where
  /-- A certificate whose check the evaluator passes. -/
  | certified (cert : RoundCert)
  /-- No round settles the rounding, as the sign search's outcome says. -/
  | refused (outcome : Outcome)
  /-- The sign search of the value minus the breakpoint `b` gives `outcome`, no sign, and neither
  the zero search nor the answer search proves the difference `0`, for the zero search's
  `reason`. -/
  | breakpoint (b : ℚ) (outcome : Outcome) (reason : String)

/-- What the loop carries from round to round: the sign certificate of the value, once the sign
search found one, the breakpoints that a sign separates from the value, and the outcome of the last
round. -/
structure RoundState where
  /-- The sign certificate of the value, if the sign search found one. -/
  sign : Option SignCert := none
  /-- The breakpoints that a sign certificate separates from the value. -/
  separated : List ℚ := []
  /-- The outcome of the last round, for a refusal. -/
  last : Outcome := .undecided none

/-- An answer that proves `expr = b`: the enclosure `[0, 0]` of `expr - b`, else the zero
certificate of `expr - b`, else an answer of the answer search from its rewrites whose result is
`0`; the reason of the zero search when neither gives one. `searched` is the result of the zero
search when the caller has run it. -/
def exact (expr : Verified.Expr (Fin 0)) (maxBits : ℕ) (b : ℚ)
    (searched : Option (Except String ZeroCert) := none) : CoreM (Except String Answer) := do
  let difference := Verified.Expr.sub expr (.rat b.num b.den)
  if let some a := point? difference then return .ok a
  match ← searched.getDM (zero difference maxBits) with
  | .ok c => return .ok (Answer.zero c)
  | .error reason =>
    let found ← answer maxBits maxRewrites difference true
    return match found.filter (·.result = 0) with
      | some a => .ok a
      | none => .error reason

/-- The exact branch at the breakpoint `b`, where the sign search of `expr - b` gave `outcome` and
the zero search gave `searched`:
`RoundCert.exact b` with the answer of `exact` that proves `expr = b`. -/
def exactAt (fmt : FloatFormat) (mode : IEEERoundingMode) (expr : Verified.Expr (Fin 0))
    (maxBits : ℕ) (b : ℚ) (outcome : Outcome) (searched : Option (Except String ZeroCert)) :
    CoreM RoundOutcome :=
  return match ← exact expr maxBits b searched with
    | .ok a => .certified (.exact b a (AlgebraicRounding.roundRat fmt mode b).toNatBits)
    | .error reason => .breakpoint b outcome reason

/-- The rounds from `r` on of the rounding search of `expr`, at most `fuel` of them, from the state
`s`. -/
def roundFrom (fmt : FloatFormat) (mode : IEEERoundingMode) (expr : Verified.Expr (Fin 0))
    (maxBits : ℕ) : ℕ → ℕ → RoundState → CoreM RoundOutcome
  | 0, _, s => return .refused s.last
  | fuel + 1, r, s => do
    if rounds maxBits ≤ r then return .refused s.last
    Core.checkSystem "the rounding search"
    let p := ladder r
    if let some I := oversized? p (maxExponent maxBits) (expLog expr) then
      return .refused (.oversized p I)
    let next (s : RoundState) (r' : ℕ) := roundFrom fmt mode expr maxBits fuel (max r' (r + 1)) s
    let some J := (DigitsEval.eval p DigitsEval.closedEnv (expLog expr)).filter fun _ ↦
        basesPositive p expr
      | next { s with last := .unbounded p } 0
    let s := { s with last := .undecided (some (p, J)) }
    let negative := s.sign.map fun c ↦ decide (c.hi < 0)
    if let some m := AlgebraicRounding.settleRounding? fmt mode negative J.toFloatLib then
      return .certified (.enclosure p s.sign m.toNatBits)
    if J.lo ≤ 0 ∧ 0 ≤ J.hi then
      if s.sign.isSome then return ← next s 0
      match ← signOrZero expr maxBits (zero (.sub expr (.rat 0 1)) maxBits) with
      | (.decided r' c, _) => next { s with sign := some c } r'
      | (.oversized p I, _) => return .refused (.oversized p I)
      | (outcome, searched) => exactAt fmt mode expr maxBits 0 outcome searched
    else
      let some [b] := breakpoints fmt mode J | next s 0
      if b ∈ s.separated then return ← next s 0
      let difference := Verified.Expr.sub expr (.rat b.num b.den)
      match ← signOrZero difference maxBits (zero difference maxBits) with
      | (.decided r' _, _) => next { s with separated := b :: s.separated } r'
      | (.oversized p I, _) => return .refused (.oversized p I)
      | (outcome, searched) => exactAt fmt mode expr maxBits b outcome searched

/-- The rounding search of `expr` in the format `fmt` and the direction `mode`: the rounds of
`roundFrom`, and when the last one has no enclosure, the rewrite of the first degenerate node of
`nodes expr` (`rewriteAt`) with the rounding search of the rewritten expression, at most `chain`
rewrites in a row. -/
def round (fmt : FloatFormat) (mode : IEEERoundingMode) (expr : Verified.Expr (Fin 0))
    (maxBits : ℕ) (chain : ℕ := (nodes expr).length) : CoreM RoundOutcome := do
  let outcome ← roundFrom fmt mode expr maxBits (rounds maxBits) 0 {}
  let .refused (.unbounded _) := outcome | return outcome
  match chain with
  | 0 => return outcome
  | chain + 1 =>
    for node in nodes expr do
      let some (kind, premise, premise') ← rewriteAt (fun g ↦ answer maxBits maxRewrites g) node
        | continue
      let some value := kind.apply node | continue
      let rest ← round fmt mode (Verified.Expr.replaceSubterm node value expr) maxBits chain
      return match rest with
        | .certified c => .certified (.rewrite kind node premise premise' c)
        | other => other
    return outcome
termination_by chain

/-- The IEEE format `FloatFormat.ieee e f` of the widths `e` and `f`, which the search computes
with for every format of these widths. -/
def ieee? (e f : ℕ) : Option FloatFormat :=
  if h : 2 ≤ e ∧ 0 < f then some (FloatFormat.ieee e f h.1 h.2) else none

/-- The proof of `fmt.isIEEE = true` for the format term `fmt`: FloatLib's lemma
`FloatFormat.isIEEE_n` for a format `FloatFormat.n` of its catalog, and the kernel's decision
otherwise. -/
def isIEEEProof (fmt : Lean.Expr) : MetaM Lean.Expr := do
  if let .const name [] := fmt then
    let isIEEE := name.getPrefix ++ Name.mkSimple ("isIEEE_" ++ name.getString!)
    if (← getEnv).contains isIEEE then return mkConst isIEEE
  mkDecideProof (← mkEq (mkApp (mkConst ``FloatFormat.isIEEE) fmt) (mkConst ``Bool.true))

/-- The precisions of the certificates of a rounding certificate. -/
def roundPrecisions : RoundCert → List DigitsEval.Precision
  | .enclosure p sign _ => p :: (sign.map (·.precision)).toList
  | .exact _ value _ => answerPrecisions value
  | .rewrite _ _ premise premise' rest =>
    answerPrecisions premise ++ answerPrecisions premise' ++ roundPrecisions rest

/-- The rewrites of a rounding certificate, outermost first, with their nodes, then those of the
answer of its exact value, whose nodes are nodes of the value minus the breakpoint. -/
def roundRewrites : RoundCert → List (Rewrite × Verified.Expr (Fin 0))
  | .rewrite kind node _ _ rest => (kind, node) :: roundRewrites rest
  | .exact _ value _ => rewrites value
  | .enclosure .. => []

/-- The certificate that ends the rewrites of a rounding certificate. -/
def roundFinal : RoundCert → RoundCert
  | .rewrite _ _ _ _ rest => roundFinal rest
  | c => c

/-- The kernel term of a rounding certificate. -/
def quoteRoundCert : RoundCert → MetaM Lean.Expr
  | .enclosure p sign w =>
    return mkApp3 (mkConst ``RoundCert.enclosure) (toExpr p) (toExpr sign) (toExpr w)
  | .exact q value w =>
    return mkApp3 (mkConst ``RoundCert.exact) (toExpr q) (← quoteAnswer value) (toExpr w)
  | .rewrite kind node premise premise' rest =>
    return mkApp5 (mkConst ``RoundCert.rewrite) (toExpr kind) (← Command.quoteVerifiedExpr node)
      (← quoteAnswer premise) (← quoteAnswer premise') (← quoteRoundCert rest)

deriving instance ToExpr for IEEERoundingMode

/-- The proof of `Model.roundReal fmt mode (expr.eval Fin.elim0) = Model.ofNatBits w`, with the
word `w = c.word` as a numeral, for the format term `fmt`, the proof `hfmt` of
`fmt.isIEEE = true` and the quoted closed expression `expr`: `RoundCert.roundReal_eq` applied to
the kernel's decision of `c.check fmt mode expr = true`, with the recursion depth of
`Command.Digits.withSeriesRecDepth` at the largest precision of `c`. -/
def roundProof (fmt hfmt : Lean.Expr) (mode : IEEERoundingMode) (expr : Lean.Expr)
    (c : RoundCert) : MetaM Lean.Expr := do
  let cert ← quoteRoundCert c
  let check ← mkEq (mkApp4 (mkConst ``RoundCert.check) fmt (toExpr mode) cert expr)
    (mkConst ``Bool.true)
  let proof := mkAppN (mkConst ``RoundCert.roundReal_eq)
    #[fmt, toExpr mode, hfmt, cert, expr, ← decideAt (roundPrecisions c) check]
  -- The word as a numeral, in place of `RoundCert.word` of the quoted certificate.
  let type ← inferType proof
  let word := mkApp (type.getArg! 2).appFn! (toExpr c.word)
  mkExpectedTypeHint proof (← mkEq (type.getArg! 1) word)

end CAS.Constant.Search
