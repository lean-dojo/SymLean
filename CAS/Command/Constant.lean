/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Digits
public import CAS.Constant.Search.Answer
public import CAS.Constant.Search.Identity
public import CAS.Constant.Search.Ladder
public import CAS.Constant.Search.Round
public import CAS.Constant.Search.Zero
public meta import CAS.Command.Digits
public meta import CAS.Constant.Search.Answer
public meta import CAS.Constant.Search.Identity
public meta import CAS.Constant.Search.Ladder
public meta import CAS.Constant.Search.Round
public meta import CAS.Constant.Search.Zero
public meta import CAS.Tactic.RouteRegistry

/-!
# Certified signs and roundings: `#cas [sign]` and `#cas [round]`

`#cas [sign] e` decides the sign of a closed real expression `e` and proves it. The theorem is
`0 < e`, `e < 0` or `e = 0`, and `b < a`, `a < b` or `a = b` when `e` is a difference `a - b`.
`#cas [round fmt mode] e` rounds `e` correctly to an IEEE binary format of FloatLib in one of its
six directions and proves `Model.roundReal fmt mode e = Model.ofNatBits w`. The backend
`Round.exactDigits` of the mode `N` gives the exact decimal value of an expression that no round
of `N` resolves, such as `√2 √8 = 4`.

## Implementation notes

The backends registered for the mode `sign` (`Tactic.RouteRegistry.runCommandBackends`) run first.
`CAS.Constant.Search.sign` finds a sign certificate outside the kernel, at the first round of the
precision ladder of `CAS/Constant/Sign.lean` whose enclosure of `CAS.Constant.expLog e` excludes `0`
and certifies the bases of the real powers positive. `Search.signProof` has the kernel decide the
certificate's check, and `SignCert.pos` or `SignCert.neg` gives the sign of `Verified.Expr.eval`,
which `Digits.cleanProof` restates in real notation. A difference `a - b` is then moved across with
`lt_of_sub_pos` or `lt_of_sub_neg`. When the first rounds (`Search.roundsBeforeZero`) do not
separate the value from `0`, `CAS.Constant.Search.zeroWithProvider` looks for a zero certificate
(`CAS.Constant.ZeroCert`), with the name of the annihilator provider whose membership it uses, which
the report gives, and the later rounds, within `cas.constant.maxBits`, run only when it finds none
(`Search.signOrZero`); `Search.zeroProof` has the kernel decide its check, `ZeroCert.eval_eq_zero`
gives `e = 0`, and `eq_of_sub_eq_zero` gives `a = b`. When it finds none, the answer search
(`CAS.Constant.Search.answer`) rewrites the degenerate nodes of `e`, such as `log 0` or `x / 0`, by
their values and answers the rewritten expression, and `Search.answerProof` has the kernel decide
the check of the answer (`CAS.Constant.Answer`). When it finds none either, the identity path
(`CAS.Constant.Search.identity`) has the kernel certify that the side-conditioned pipeline of the
identity routes reduces `e` to `0`, with sign certificates of its side conditions. A value without
an answer is refused, with the last enclosure and the reason of the zero search.

`#cas [round]` runs `CAS.Constant.Search.round`, the rounding search of
`CAS/Constant/Search/Round.lean`, with `FloatFormat.ieee` of the widths of the format, and
`Search.roundProof` has the kernel decide the check of the rounding certificate
(`CAS.Constant.RoundCert`) over the format term of the command: the format of FloatLib's catalog
that it names, or `FloatFormat.ieee e f`. The theorem and the report print the names of
`FloatLib.Floats.Formats.BinaryInterchange` and its namespace `Model` without their prefixes.
`Round.exactDigits` proves `e = q` for `q = 0` when the first enclosure of `N` holds it, and, when
that fails, for the decimal `q` of `d` significant digits nearest its midpoint, with `Search.exact`,
the zero search and the answer search of `e - q`; they do not run the identity path.
-/

public meta section

namespace CAS.Command.Sign

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Continuum CAS.Constant

/-- The theorem of `#cas [sign]` from the proof `clean`, in real notation, that the value of
`expression` is positive (`positive`) or negative: `b < a` or `a < b` when `expression` is
`a - b`, and `clean` itself, `0 < e` or `e < 0`, otherwise. -/
def restate (expression : Verified.Expr (Fin 0)) (positive : Bool) (clean : Lean.Expr) :
    MetaM Lean.Expr := do
  match expression with
  | .sub _ _ => mkAppM (if positive then ``lt_of_sub_pos else ``lt_of_sub_neg) #[clean]
  | _ => return clean

/-- The theorem of a zero answer from the proof `clean`, in real notation, that the value of
`expression` is `0`: `a = b` when `expression` is `a - b` (`sub_eq_zero`), and `clean` itself,
`e = 0`, otherwise. -/
def restateZero (expression : Verified.Expr (Fin 0)) (clean : Lean.Expr) : MetaM Lean.Expr := do
  match expression with
  | .sub _ _ => mkAppM ``eq_of_sub_eq_zero #[clean]
  | _ => return clean

/-- Report the zero answer of `#cas [sign]` for the certificate `c` of `expression`, with the row
`Annihilator` when the membership of the annihilator provider `provider` proves it. -/
def logZero (input : Syntax) (expression : Verified.Expr (Fin 0)) (c : ZeroCert)
    (provider : Option Name) : CommandElabM Unit := do
  let (statement, report) ← liftTermElabM do
    let clean ← Digits.cleanProof (← Search.zeroProof (← quoteVerifiedExpr expression) c)
    let stated ← restateZero expression clean
    return (toString (← ppExpr (← inferType stated)),
      ← evidenceReportMessage #[← proofStep "Certified zero" ``ZeroCert.eval_eq_zero stated])
  logReport input {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := "zero"
    outputType := "certified sign"
    furtherResults := #[("Theorem", statement), ("Certificate", Search.summary c)] ++
      (provider.map fun name ↦ ("Annihilator", s!"`{name}`")).toArray
  } #[
    computationNode "Certified zero search" #[
      m!"The sign search found no enclosure that excludes 0; the zero search reduced the \
        numerator over the relations of the radicals, rational powers, exponentials and \
        logarithms",
      m!"Guarantee: the kernel checked the relation of each root step, that the numerator, each \
        canceled polynomial, each difference of the arguments of a congruence step and the proved \
        side of each exp-log step, times its multiplier, lie in the ideal of the facts before \
        them, and the sign of each multiplier"
    ],
    report
  ]

/-- Report the zero answer of `#cas [sign]` by the identity path: `proof` proves that the value of
`expression` is `0` with `sides` side conditions. -/
def logIdentity (input : Syntax) (expression : Verified.Expr (Fin 0)) (proof : Lean.Expr)
    (sides : ℕ) : CommandElabM Unit := do
  let name := ``Verified.Expr.eval_eq_of_sideConditionPipeline_run_essential
  let (statement, report) ← liftTermElabM do
    let stated ← restateZero expression (← Digits.cleanProof proof)
    return (toString (← ppExpr (← inferType stated)),
      ← evidenceReportMessage #[← proofStep "Certified identity" name stated])
  logReport input {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := "zero"
    outputType := "certified sign"
    furtherResults := #[("Theorem", statement), ("Side conditions", s!"{sides}")]
  } #[
    computationNode "Certified identity" #[
      m!"The sign, zero and answer searches found no certificate; the side-conditioned pipeline \
        of the identity routes reduced the expression to 0",
      m!"Guarantee: the kernel checked the run of the pipeline and the sign certificate of each \
        side condition of the run"
    ],
    report
  ]

/-- The certificate that ends the answer `a`, as the reports give it: the size of a zero
certificate, or the enclosure of a sign certificate. -/
def certificate (a : Answer) : String :=
  match Search.final a with
  | .zero c => Search.summary c
  | .sign c => s!"an enclosure [{Search.renderShort c.lo false}, \
      {Search.renderShort c.hi true}] at {c.precision.bits} bits"
  | .point p => s!"the enclosure [0, 0] at {p.bits} bits"
  | .rewrite .. => ""

/-- Report the answer `a` of `#cas [sign]`: an enclosure `[0, 0]`, or a rewrite of degenerate nodes
of `expression`. -/
def logAnswer (input : Syntax) (expression : Verified.Expr (Fin 0)) (a : Answer) :
    CommandElabM Unit := do
  let name := Search.theoremOf a
  let (statement, rewrites, report) ← liftTermElabM do
    let clean ← Digits.cleanProof (← Search.answerProof (← quoteVerifiedExpr expression) a)
    let stated ← if a.result = .zero then restateZero expression clean
      else restate expression (a.result = .pos) clean
    return (toString (← ppExpr (← inferType stated)), ← Search.renderRewrites (Search.rewrites a),
      ← evidenceReportMessage #[← proofStep "Certified answer" name stated])
  logReport input {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := match a.result with
      | .pos => "positive"
      | .neg => "negative"
      | .zero => "zero"
    outputType := "certified sign"
    furtherResults := #[("Theorem", statement)] ++
      (if a matches .rewrite .. then #[("Rewrites", rewrites)] else #[]) ++
      #[("Certificate", certificate a)]
  } #[
    if a matches .point _ then computationNode "Certified enclosure" #[
      m!"The interval evaluator encloses the value in [0, 0]",
      m!"Guarantee: the kernel checked that enclosure"]
    else computationNode "Certified answer search" #[
      m!"The sign and the zero search found no certificate; the answer search rewrote the \
        degenerate nodes by the values of Mathlib's total functions and answered the rewritten \
        expression",
      m!"Guarantee: the kernel checked the answers of the guards of each rewrite, that the \
        rewritten node has the value given, and the certificate of the rewritten expression"
    ],
    report
  ]

/-- Run `#cas [sign] e`, after the backends registered for the mode `sign`. -/
def logSign (input : Syntax) : CommandElabM Unit := do
  if ← Tactic.RouteRegistry.runCommandBackends `sign (← getRef) then return
  let expression ← Digits.parseClosed "sign" input
  let maxBits := Search.cas.constant.maxBits.get (← getOptions)
  let (outcome, searched) ← liftCoreM <|
    Search.signOrZero expression maxBits (Search.zeroWithProvider expression maxBits)
  let .decided round cert := outcome
    | if outcome matches .oversized .. then
        throwErrorAt input (Search.refusal "sign" maxBits outcome)
      if let some a := Search.point? expression then
        return ← logAnswer input expression a
      let noCertificate (reason : MessageData) : CommandElabM Unit := do
        -- The outcome of all the rounds: a zero certificate stops the sign search early.
        let outcome ← liftCoreM <| Search.sign expression maxBits
        throwErrorAt input
          m!"{Search.refusal "sign" maxBits outcome}\nNo zero certificate: {reason}."
      match searched.getD (.error "") with
      | .ok (c, provider) =>
        try logZero input expression c provider catch e => noCertificate e.toMessageData
      | .error reason =>
        let found ← liftCoreM <| Search.answer maxBits Search.maxRewrites expression true
        if let some a := found then
          try logAnswer input expression a catch e => noCertificate e.toMessageData
          return
        let identity ← liftTermElabM do
          Search.identity expression (← quoteVerifiedExpr expression) maxBits
        if let some (proof, sides) := identity then
          try logIdentity input expression proof sides catch e => noCertificate e.toMessageData
          return
        throwErrorAt input m!"{Search.refusal "sign" maxBits outcome}\nNo zero certificate: \
          {reason}.{Search.identityNote expression}"
  let positive := decide (0 < cert.lo)
  let (statement, value, report) ← liftTermElabM do
    let clean ← Digits.cleanProof (← Search.signProof (← quoteVerifiedExpr expression) cert)
    -- `clean` proves `0 < e` or `e < 0` for the real term `e` of the input.
    let value ← ppExpr ((← inferType clean).getArg! (if positive then 3 else 2))
    let stated ← restate expression positive clean
    let statement ← ppExpr (← inferType stated)
    let theoremName := Search.theoremOf (.sign cert)
    return (toString statement, toString value,
      ← evidenceReportMessage #[← proofStep "Certified sign" theoremName stated])
  let p := cert.precision
  logReport input {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := if positive then "positive" else "negative"
    outputType := "certified sign"
    furtherResults := #[("Theorem", statement),
      (s!"Certified enclosure ({p.bits} bits)",
        s!"{Search.renderShort cert.lo false} ≤ {value} ≤ {Search.renderShort cert.hi true}")]
  } #[
    computationNode "Certified sign search" #[
      m!"Round {round} of the precision ladder: {p.bits} bits, {p.terms} series terms, \
        {p.logTerms} logarithm terms",
      m!"Guarantee: the kernel checked that the enclosure at this precision lies between the \
        printed bounds, which exclude 0"
    ],
    report
  ]

end CAS.Command.Sign

namespace CAS.Command.Round

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Continuum CAS.Constant
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

/-- The direction that the identifier `id` names, a constructor of `IEEERoundingMode`
(`IEEERoundingMode.all`), and `nearest` without one. -/
def direction : Option Ident → CommandElabM IEEERoundingMode
  | none => return .nearest
  | some id => do
    let some mode := IEEERoundingMode.all.find? (toString · == id.getId.eraseMacroScopes.toString)
      | throwErrorAt id "`{id.getId}` is not a rounding direction; the directions are \
          {", ".intercalate (IEEERoundingMode.all.map (s!"`{·}`"))}"
    return mode

/-- Where the exact value `b` of an expression lies among the values of the format `fmt`: on a
value, at the midpoint of the two values around it, with the rule of the nearest direction `mode`
for ties, or beyond the largest finite value. -/
def breakpointText (fmt : FloatFormat) (mode : IEEERoundingMode) (b : ℚ) : String :=
  let ties := if mode == .nearestAway then "ties go away from zero"
    else "ties go to the even encoding"
  match (AlgebraicRounding.roundRat fmt .down b).toRat?,
      (AlgebraicRounding.roundRat fmt .up b).toRat? with
  | some lo, some hi =>
    if lo = b then s!"exact value {Search.renderSum b}, a value of the format"
    else s!"exact value {Search.renderSum b}, the midpoint of {Search.renderSum lo} and \
      {Search.renderSum hi}; {ties}"
  | _, _ => s!"exact value {Search.renderSum b}, the overflow threshold; {ties}"

/-- The significant decimal digits that a round trip through a binary format of precision `p`
needs, `⌈p log₁₀ 2⌉ + 1`: 17 for binary64. -/
def roundTripDigits (p : ℕ) : ℕ :=
  Nat.log 10 (2 ^ p - 1) + 2

/-- The storage word `w` of a format of `width` bits in hexadecimal, with `⌈width / 4⌉` digits. -/
def renderWord (width w : ℕ) : String :=
  let digits := (String.ofList (Nat.toDigits 16 w)).toUpper
  "0x" ++ String.ofList (List.replicate ((width + 3) / 4 - digits.length) '0') ++ digits

/-- What the rounding certificate `c` rests on, as the report gives it. -/
def certificate (fmt : FloatFormat) (mode : IEEERoundingMode) (c : RoundCert) : String :=
  match Search.roundFinal c with
  | .enclosure p none _ => s!"an enclosure at {p.bits} bits"
  | .enclosure p (some s) _ =>
    s!"an enclosure at {p.bits} bits, with the sign at {s.precision.bits} bits"
  | .exact b _ _ => breakpointText fmt mode b
  | .rewrite .. => ""

/-- Run `#cas [round fmt mode] e`: the format by `CEGA.Elaboration.parseArithmeticItem`, the
rounding search `Search.round` with `FloatFormat.ieee` of its widths, and the theorem over the
format of FloatLib's catalog that `fmt` names, or else over `FloatFormat.ieee e f`. -/
def logRound (input format : Syntax) (modeName : Option Ident) : CommandElabM Unit := do
  let mode ← direction modeName
  let .float name e f ← liftTermElabM <| CEGA.Elaboration.parseArithmeticItem format
    | throwErrorAt format "round needs an IEEE binary format, such as `binary64`"
  let some fmt := Search.ieee? e f
    | throwErrorAt format "the format `{name}` has no IEEE binary format of its widths"
  let expression ← Digits.parseClosed "round" input
  let maxBits := Search.cas.constant.maxBits.get (← getOptions)
  let c ← match ← liftCoreM <| Search.round fmt mode expression maxBits with
    | .certified c => pure c
    | .refused outcome => throwErrorAt input (Search.roundRefusal "round" maxBits outcome)
    | .breakpoint b outcome reason =>
      throwErrorAt input (Search.breakpointRefusal "round" maxBits b outcome reason)
  -- The theorem and the report print the names of FloatLib's binary formats without namespaces.
  let formats := `FloatLib.Floats.Formats.BinaryInterchange
  let names := [OpenDecl.simple formats [], .simple (formats ++ `Model) []]
  withScope (fun scope ↦ { scope with openDecls := names ++ scope.openDecls }) do
  let (statement, rewrites, report) ← liftTermElabM do
    let (term, isIEEE) ← match ← CEGA.Elaboration.catalogFormat? format with
      | some term => pure (term, ← Search.isIEEEProof term)
      | none => CEGA.Elaboration.formatTerms e f
    let clean ← Digits.cleanProof
      (← Search.roundProof term isIEEE mode (← quoteVerifiedExpr expression) c)
    return (toString (← ppExpr (← inferType clean)),
      ← Search.renderRewrites (Search.roundRewrites c),
      ← evidenceReportMessage #[← proofStep "Certified rounding" ``RoundCert.roundReal_eq clean])
  let digits := roundTripDigits (f + 1)
  let sign := if 2 ^ (e + f) ≤ c.word then "-" else "+"
  let (value, decimal) := match (Model.ofNatBits (fmt := fmt) c.word).toRat? with
    | some 0 => (sign ++ "0", sign ++ "0")
    | some q =>
      let (m, k) := Search.significant q digits round
      (Search.renderDyadic q, Search.renderPair m k)
    | none => (sign ++ "∞", sign ++ "∞")
  logReport input {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := renderWord (1 + e + f) c.word
    outputType := s!"correctly rounded {name}, {mode}"
    furtherResults := #[("Theorem", statement), ("Exact value", value),
      (s!"Decimal ({digits} digits)", decimal)] ++
      (if rewrites.isEmpty then #[] else #[("Rewrites", rewrites)]) ++
      #[("Certificate", certificate fmt mode c)] ++
      match Search.roundFinal c with
      | .exact _ value _ => #[("Zero certificate", Sign.certificate value)]
      | _ => #[]
  } #[
    computationNode "Certified rounding search" #[
      m!"Ziv's loop over the precision ladder with FloatLib's test settleRounding?, the sign \
        search near 0 and at the breakpoints, and the zero search and the answer search at a \
        breakpoint that no enclosure separates",
      m!"Guarantee: the kernel checked the certificate against FloatLib's rounding in the format \
        and the direction: its enclosure, or its proof that the value is the breakpoint"
    ],
    report
  ]

/-- The rounds of `N` after its first five, of at most `4 · bits` bits, for a value whose sign the
sign search decides at `bits` bits: the first `digits` digits at the first round that resolves
them, and the enclosure of the last round tried. -/
def smallDigits (digits bits : ℕ) (expression : Verified.Expr (Fin 0)) :
    CommandElabM (Option (DigitsEval.Precision × Digits.Outcome) × Option RationalInterval) := do
  let base := DigitsEval.precisionFor digits
  let mut last := none
  for r in [5:64] do
    let p := base.doubled r
    if 4 * bits < p.bits then break
    let some I := DigitsEval.eval p DigitsEval.closedEnv (Digits.enclosed p expression).1 | break
    if let some outcome := Digits.resolve? digits I then return (some (p, outcome), some I)
    last := some I
  return (none, last)

/-- The exact value of `#cas [N d] e` when no round of `N` resolves its `d` digits, as for a value
on a decimal boundary: the first of `0`, when the enclosure at the first precision of `N` holds it,
and the decimal `q` of `d` significant digits nearest its midpoint that `Search.exact` proves equal
to `e`. It declines every other command, and a value that the search does not prove or whose search
throws, which `N` then certifies with the enclosure. A value that the enclosure at the first
precision does not separate from `0` first goes through `Search.signOrZero`, with the search of `0`
as its zero search, and when that gives a sign, through `smallDigits`, whose last enclosure then
gives `q`. -/
@[cas_route N]
def exactDigits : Tactic.RouteRegistry.CommandBackend := fun stx ↦ do
  let `(#cas [N $digits:num] $input:term) := stx | return false
  let expression ← Digits.parseClosed "N" input
  let some I := DigitsEval.eval (DigitsEval.precisionFor digits.getNat) DigitsEval.closedEnv
      expression | return false
  let maxBits := Search.cas.constant.maxBits.get (← getOptions)
  let exact (q : ℚ) : CoreM (Except String Answer) :=
    try Search.exact expression maxBits q catch _ => pure (.error "")
  let mut J := I
  let mut zero := none
  if I.lo ≤ 0 ∧ 0 ≤ I.hi then
    let (outcome, searched) ← liftCoreM (Search.signOrZero expression maxBits (exact 0))
    zero := searched
    if let .decided _ cert := outcome then
      let (resolved, last) ← smallDigits digits.getNat cert.precision.bits expression
      if let some (p, outcome) := resolved then
        Digits.reportDigits (← getRef) digits.getNat input expression p outcome
        return true
      J := last.getD I
  let (m, k) := Search.significant ((J.lo + J.hi) / 2) digits.getNat round
  let candidates := ((if J.lo ≤ 0 ∧ 0 ≤ J.hi then [0] else []) ++
    [(m : ℚ) / (10 : ℚ) ^ k]).eraseDups
  let searched := zero
  let some (q, a) ← candidates.findSomeM? fun q ↦ do
      match ← liftCoreM (if q = 0 then searched.getDM (exact 0) else exact q) with
      | .ok a => pure (some (q, a))
      | .error _ => pure none
    | return false
  let difference := Verified.Expr.sub expression (.rat q.num q.den)
  let (statement, rewrites, report) ← liftTermElabM do
    let clean ← Digits.cleanProof (← Search.answerProof (← quoteVerifiedExpr difference) a)
      [``div_one]
    let stated ← Sign.restateZero difference clean
    return (toString (← ppExpr (← inferType stated)),
      ← Search.renderRewrites (Search.rewrites a),
      ← evidenceReportMessage #[← proofStep "Certified exact value" (Search.theoremOf a) stated])
  -- The least `j ≥ 0` with `q · 10 ^ j` an integer prints `q` without trailing zeros.
  let j := ((List.range (k.toNat + 1)).find? fun j ↦ (q * 10 ^ j).den = 1).getD k.toNat
  logReport digits {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := Search.renderPair (q * 10 ^ j).num j
    outputType := "exact value"
    furtherResults := #[("Theorem", statement)] ++
      (if rewrites.isEmpty then #[] else #[("Rewrites", rewrites)]) ++
      #[("Certificate", Sign.certificate a)]
  } #[
    computationNode "Certified exact value" #[
      m!"No round of the precision ladder resolves the digits; the certificate proves that the \
        value is {if q = 0 then "0" else s!"the nearest decimal of {digits.getNat} significant \
        digits"}",
      m!"Guarantee: the kernel checked the certificate that the value minus the decimal is 0"
    ],
    report
  ]
  return true

end CAS.Command.Round

namespace CAS.Command

open Lean Elab Command

set_option linter.style.longLine false in
/-- `#cas [sign] e` decides the sign of the closed real expression `e` and proves it.

## Theorem
`0 < e` or `e < 0` (`CAS.Constant.SignCert.pos`, `CAS.Constant.SignCert.neg`), or `e = 0`
(`CAS.Constant.ZeroCert.eval_eq_zero`), or after rewrites of degenerate nodes one of the three
by `CAS.Constant.Answer.pos`, `Answer.neg` or `Answer.eval_eq_zero`, or `e = 0` by the identity
path (`CAS.Verified.Expr.eval_eq_of_sideConditionPipeline_run_essential`). When `e` is a difference
`a - b`, the theorem is `b < a`, `a < b` or `a = b` instead. The report also gives the enclosure
of the value that the kernel checked, with bounds of five significant digits, or for `e = 0` the
size of the zero certificate and the annihilator provider whose membership it uses, if any, and
the rewrites with the Mathlib lemmas that give them.

## Conditions and limits
`e` is closed and uses the calculator grammar of `#cas`, as for `#cas [N d]`. The sign is read off
an interval enclosure at 59, 118 and 236 bits, at the first round that excludes `0`. A value that
these three rounds do not separate from `0` goes to the zero search, and the later rounds, which
double the bits up to `cas.constant.maxBits`, run only when that search finds no certificate. The
zero search proves `e = 0` from the relations `(√a) ^ 2 = a` and `(a ^ (p / q)) ^ q = a ^ p`
of the square roots and rational powers whose radicand or base is certified positive, by a Gröbner
basis of these relations and products with conjugates. When these do not suffice, it adds the
relations `∏ uᵢ ^ kᵢ = ∏ uⱼ ^ (-kⱼ)` between these roots, with integers `k` of height at most 4 on
at most 3 roots, that it proves the same way, such as `∛(2/9) = ∛2 ∛(1/9)` for Ramanujan's
`∛(∛2 - 1) = ∛(1/9) - ∛(2/9) + ∛(4/9)`, and it identifies `f a` with `f b` when it proves `a = b`,
as `exp (√2 √2)` with `exp 2`. It uses the functional equations of `exp` and `log` the same way:
`exp u`, `e`, `log a` and `a ^ b`, for a certified positive `a` and an exponent `b` that is no
rational literal, are `exp x` for `x = u`, `1`, `log a` and `log a * b`, and for a relation
`∑ kᵢ xᵢ = 0` between these `x`, with the same bounds on `k`, the search proves `∑ kᵢ xᵢ = 0` or
`∏ yᵢ ^ kᵢ = ∏ yⱼ ^ (-kⱼ)` for `yᵢ = exp xᵢ` and adds the other, as in `log 6 = log 2 + log 3`,
`exp √3 ^ 2 = exp √12` and `exp (π e) = exp π ^ e`. A package can propose more relations, and a
multiplier with cofactors, with `@[cas_route relation]` and `@[cas_route annihilator]`
(`CAS.Tactic.RouteRegistry`); the search checks each proposal before it uses it. SymLean registers
no annihilator; with Hex (`lake -R -Khex=on build CASHex`), `CASHex.Annihilator` registers one,
which factors the facts over number fields and proves Cardano's `∛(√5 + 2) - ∛(√5 - 2) = 1`. A zero
that needs another relation, such as Machin's `4 atan (1/5) - atan (1/239) = π / 4`, is refused with
the last enclosure, as is a value closer to `0` than the last round resolves. So is a zero that no
product with conjugates of certified sign and at most 400 terms reaches, such as Cardano's without
Hex, and one whose certificate has more than 400 terms (`Search.maxTerms`), such as
`(√2 + √3) ^ 40 = (5 + 2 √2 √3) ^ 20`. An expression with an exponent above 10000
(`Search.maxDegree`), a natural power or the numerator or the denominator of a rational exponent, is
refused before the search, since the enclosures of such a power take too long, and so is one with a
sum to a power above 120 (`Search.maxSumDegree`), as `(1 + √2) ^ 200`, whose many terms would take
the kernel over a minute. An expression whose polynomial over its atoms has more than 600 terms
(`Search.maxExpansion`), such as `(√2 + √3 + √5 + √7) ^ 30` with 5456, is refused too, and the
search builds no conjugate of more than 400 terms. The order of the terms does not matter:
`4 ^ (1/6) - 2 ^ (1/3)` and `2 ^ (1/3) - 4 ^ (1/6)` are `zero` with the same certificate. Large
exponents of one term cost little, so `√2 ^ 1000 - 2 ^ 500` and `4 ^ (1/6000) - 8 ^ (1/9000)` are
`zero` too. A real power `a ^ b` is enclosed as `exp (log a * b)`, which needs a base `a` certified
positive; a round where a base, the argument of a logarithm or a divisor is not certified goes on to
the next round, or after the third round to the zero search. When neither search answers, a
degenerate node is rewritten by the value of Lean's total functions: `x / 0 = 0`, `log 0 = 0`,
`log (-b) = log b`, `√b = 0` for `b ≤ 0`, `b ^ (n : ℝ) = b ^ n` for an integer `n` and a base `b`
not certified positive, `0 ^ c = 0` for `c ≠ 0` and `b ^ 0 = 1`, each with the sign of its guard
from the same searches, and the rewritten expression is answered in turn, with one rewrite for each
degenerate node and guards at most 4 rewrites deep (`Search.maxRewrites`). So `1 / (√2 √2 - 2) + 1`
is `1` by `div_zero`. When the rewrites give no answer either, the identity path proves `e = 0` when
the side-conditioned pipeline of the identity routes reduces `e` to `0`, with sign certificates of
its side conditions, as `sin 1 ^ 2 + cos 1 ^ 2 = 1` and `exp (π e) = exp π ^ e`; it does not take an
expression with an exponent above 12 (`Search.maxIdentityDegree`) or with a node whose polynomial
over its atoms may have more than 12 terms (`Search.maxIdentityExpansion`), such as `(√2 + √3) ^ 4`
with 15, since the kernel's run of the pipeline is a whnf that heartbeats do not interrupt. At each
round, an exponential `exp a` or a natural power `a ^ n` whose logarithm, `a` or `n · log |a|`, may
exceed `16 · cas.constant.maxBits` in absolute value, 32768 by default, is refused before the
enclosure, even inside a moderate value such as `1 - exp (-50000)`; a power of an interval that
contains `0` is not checked. Casts such as `((2 : ℕ) : ℝ)` are not read.

## Options
`set_option cas.constant.maxBits n` sets the largest working precision in bits, default 2048, and
the largest logarithm of an exponential or a power, `16 * n`.

## Examples
```lean
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))
```
```output
Output (certified sign): negative
Theorem: rexp (π * √163) < 640320 ^ 3 + 744
Certified enclosure (118 bits): -7.5004 × 10^-13 ≤ rexp (π * √163) - (640320 ^ 3 + 744) ≤ -7.4986 × 10^-13
```
```lean
#cas [sign] (exp pi - pi ^ E)
```
```output
Output (certified sign): positive
Theorem: π ^ rexp 1 < rexp π
Certified enclosure (59 bits): 0.68153 ≤ rexp π - π ^ rexp 1 ≤ 0.68154
```
```lean
#cas [sign] (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))
```
```output
Output (certified sign): zero
Theorem: √(5 + 2 * √6) = √2 + √3
Certificate: 4 atoms, 5 facts, multipliers of 2 and 3 terms, 7 cofactor terms
```
```lean
#cas [sign] (log (sqrt 2 * sqrt 2 - 2) + 1 - 1)
```
```output
Output (certified sign): zero
Theorem: log (√2 * √2 - 2) + 1 = 1
Rewrites: log (√2 * √2 - 2) = 0 (Real.log_zero)
```

## In a proof
```lean
example : Real.exp (Real.pi * Real.sqrt 163) < 640320 ^ 3 + 744 := by
  cas
```
Bare `cas` proves `<`, `≤`, `>`, `≥`, `≠` and `=` between closed real terms of this grammar, not
all rational, with the same searches, and `≤` or `≥` that holds with equality by the zero search,
the rewrites or the identity path. When the sign contradicts the goal and every local is a local
definition, it fails with "this goal is false" and the proved statement; otherwise it goes on to
its other routes.

## See also
Mathematica `Sign` and `RealSign`. The modes `N` and `enclose`, and the tactic `cega`.

## Possible issues
```lean
#cas [sign] (x - 1)
```
```output
sign needs a closed expression; free symbols: x
```
Substitute a rational value for each variable.
```lean
set_option cas.constant.maxBits 64 in
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))
```
```output
sign: undecided within cas.constant.maxBits = 64 bits; raise the option
Last enclosure, at 59 bits: [-62.673, 58.229], of width 120.91
The value is 0, or closer to 0 than 59 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
```
The value is about `-7.5 × 10^-13`, closer to `0` than 59 bits resolve at a magnitude of
`2.6 × 10^17`; the default of 2048 bits decides it at 118 bits.
```lean
#cas [sign] ((-2) ^ pi)
```
```output
sign: no enclosure within cas.constant.maxBits = 2048 bits, up to the round of 1888 bits
A logarithm or a real power has an argument or a base not certified positive, or a divisor is not certified nonzero.
No zero certificate: Real.rpow of a negative base is exp (log |x| * y) * cos (π * y) (Real.rpow_def_of_neg), which the search does not use; write -(8 ^ (1/3)) for the real cube root of -8.
```
The base is negative and the exponent is not an integer; write the power in the form of
`Real.rpow_def_of_neg` instead.
```lean
#cas [sign] (exp (exp 20))
```
```output
sign: at 59 bits, an exponential or a power has a logarithm in [4.8516 × 10^8, 4.8517 × 10^8], beyond ±32768 = 16 · cas.constant.maxBits
Its value has about 1.44 times as many binary digits before or after the point; raise the option to enclose it.
```
The value is a number of about 700 million bits.
-/
syntax (name := casSignCommand) "#cas" "[" &"sign" "]" term : command

elab_rules : command
  | `(#cas [sign] $expr:term) => Sign.logSign expr

set_option linter.style.longLine false in
/-- `#cas [round fmt mode] e` rounds the closed real expression `e` correctly to the IEEE binary
format `fmt` in the direction `mode` and proves it.

## Theorem
`Model.roundReal fmt mode e = Model.ofNatBits w` (`CAS.Constant.RoundCert.roundReal_eq`), in
FloatLib's terms: the rounding of the real value of `e` is the encoding of the storage word `w`.
`zeroSign` is `false`, so an exact zero rounds to `+0`. The theorem is stated over the format of
FloatLib's catalog that `fmt` names, with its lemma `FloatFormat.isIEEE_n`, and over
`FloatFormat.ieee e f` otherwise. The report also gives `w` in hexadecimal, the exact value of
the encoding as `m · 2^k` with `m` odd, its decimal with as many significant digits as a round
trip through the format needs, `⌈p log₁₀ 2⌉ + 1` for the precision `p` (17 for binary64, 36 for
binary128, 9 for binary32, 5 for binary16 and 4 for bfloat16), what the certificate rests on,
the rewrites of degenerate nodes that the certificate uses (`Search.roundRewrites`: those of the
rounding certificate and of the answer of an exact value), and for a value on a breakpoint the
size of the zero certificate that puts it there, as for `#cas [sign]`. The hexadecimal, the exact
value and the decimal are read off the word outside the kernel.

## Conditions and limits
`fmt` is a format of FloatLib's catalog, such as `binary16`, `bfloat16`, `binary32`, `binary64`
or `binary128`, a term `(ieee e f)`, or a string `"binary(p := 113, emax := 16383)"`, as for the
arithmetic of `cega`; a format that is not IEEE is refused. `mode` is a constructor of
`IEEERoundingMode`: `nearest`, the default, `nearestAway`, `towardZero`, `up`, `down` or `away`.
`e` is closed and uses the calculator grammar of `#cas`, as for `#cas [sign]`. The search is
Ziv's loop over the rounds of the precision ladder of `#cas [sign]` within
`cas.constant.maxBits`, with FloatLib's test `settleRounding?`, which needs the sign of a value
near `0` from the sign search. An enclosure that holds one breakpoint of the direction, a value
of the format for a directed mode or a midpoint between two values for a nearest mode, goes to the
sign search of the value minus the breakpoint, and when that finds no sign, to the zero search and
the answer search, without the identity path of `#cas [sign]`, which prove that the value is the
breakpoint, as for `exp (log (1 + 2^(-53)))`, whose value is the midpoint of `1` and `1 + 2^-52`.
A value that no round separates from a breakpoint and that the searches do not prove equal to it
is refused, and so is a value whose enclosure at the last round holds more than one breakpoint or
meets more than 5 encodings (`Search.maxWords`). When no round has an
enclosure, the degenerate nodes are rewritten as for `#cas [sign]`, so `π + 1 / (√2 √2 - 2)` rounds
as `π`. The limits of `#cas [sign]` on exponents and on the logarithms of exponentials and powers
apply.

## Options
`set_option cas.constant.maxBits n` sets the largest working precision in bits, default 2048.

## Examples
```lean
#cas [round binary64] (exp (pi * sqrt 163))
```
```output
Output (correctly rounded binary64, nearest): 0x438D25C31625A017
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (π * √163)) = ofNatBits 4867588292077789207
Exact value: 8204294145024023 · 2^5
Decimal (17 digits): 2.6253741264076874 × 10^17
Certificate: an enclosure at 118 bits
```
The value is `640320^3 + 744 - 7.4993 × 10^-13`. The values of binary64 near it are `32` apart,
and the nearest is `262537412640768736`.
```lean
#cas [round binary64] (exp (log (1 + 2^(-53))))
```
```output
Output (correctly rounded binary64, nearest): 0x3FF0000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (log (1 + 1 / 2 ^ 53))) = ofNatBits 4607182418800017408
Exact value: 1
Decimal (17 digits): 1.0000000000000000
Certificate: exact value 1 + 2^-53, the midpoint of 1 and 1 + 2^-52; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term
```
The sign search of the value minus the midpoint finds no sign up to 1888 bits, so no enclosure
settles the rounding. The zero search proves that the value is `1 + 2^-53`, and FloatLib rounds the
tie to the even encoding, `1`.
```lean
#cas [round binary64 up] (exp (log (1 + 2^(-53))))
```
```output
Output (correctly rounded binary64, up): 0x3FF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.up (rexp (log (1 + 1 / 2 ^ 53))) = ofNatBits 4607182418800017409
Exact value: 4503599627370497 · 2^-52
Decimal (17 digits): 1.0000000000000002
Certificate: an enclosure at 59 bits
```
```lean
#cas [round bfloat16] (E)
```
```output
Output (correctly rounded bfloat16, nearest): 0x402E
Theorem: roundReal FloatFormat.bfloat16 IEEERoundingMode.nearest (rexp 1) = ofNatBits 16430
Exact value: 87 · 2^-5
Decimal (4 digits): 2.719
Certificate: an enclosure at 59 bits
```

## In a proof
```lean
open FloatLib.Floats.Formats.BinaryInterchange in
example : Model.roundReal FloatFormat.binary64 .nearest Real.pi = Model.ofNatBits 0x400921FB54442D18 := by
  cas
```
Bare `cas` proves `Model.roundReal fmt mode x = Model.ofNatBits w` for a closed real term `x` of
this grammar, a constructor `mode` and a numeral `w`, with the same search.

## See also
MPFR's correctly rounded functions, Mathematica `N` with a precision. The modes `N` and `sign`,
and the tactic `cega`.

## Possible issues
```lean
#cas [round e4m3] (pi)
```
```output
the format `e4m3` is not an IEEE format (`FloatFormat.isIEEE` is false for it). The float arithmetic of `cega` and the rounding of `#cas [round]` take IEEE formats only; `FloatFormat.ieee 4 3` has the same widths
```
FloatLib's theorem of the rounding test holds for IEEE formats only.
```lean
#cas [round binary64 towardZero] (-exp (-2000))
```
```output
round, the sign of the value: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.5224 × 10^-569, 0], of width 4.5224 × 10^-569
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
```
The value is about `-2.5765 × 10^-869`, inside the last enclosure, whose width is the absolute
resolution of the last round, so neither its sign nor its rounding to `-0` is certified.
-/
syntax (name := casRoundCommand) "#cas" "[" &"round" term:max (ppSpace ident)? "]" term : command

elab_rules : command
  | `(#cas [round $format:term $[$mode:ident]?] $expr:term) => Round.logRound expr format mode

end CAS.Command
