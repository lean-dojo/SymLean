/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.CEGA.Elaboration
public import CAS.Command.Common
public import CAS.Constant.Sign
public meta import CAS.CEGA.Elaboration
public meta import CAS.Constant.Sign
public meta import CAS.Tactic.RouteRegistry

/-!
# Certified decimal digits: `#cas [N d]`

`#cas [N d] e` prints the first `d` significant decimal digits of a closed real expression `e`
and proves them. The digits are the truncation of the true value toward zero: for a positive
value the theorem is `m / 10 ^ k ≤ e < (m + 1) / 10 ^ k`, where `m` has `d` digits, and for a
negative value `-(m + 1) / 10 ^ k < e ≤ -m / 10 ^ k`. Large values use `m 10 ^ k` instead.

The expression uses the calculator grammar of `#cas`: rational arithmetic, natural and integer
powers, `sqrt`, `exp`, `log`, `sin`, `cos`, `tan`, `atan`, `asin`, `acos`, the hyperbolic
functions, real powers with positive base, and the constants `pi` (also written `π` or `Pi`)
and `E`.

## Implementation notes

The search runs outside the kernel. We evaluate the expression with the interval evaluator
`DigitsEval.eval` of `CAS/Continuum/IntervalEval/Digits.lean` at the precision
`(DigitsEval.precisionFor d).doubled r` of round `r = 0, …, 4`, which doubles the bits, the
series terms and the logarithm terms from one round to the next, and stop at the first enclosure
from which `resolve?` reads all `d` digits (`DigitsEval.firstRound?`). An expression with a real
power or `e` whose bases are certified positive at the precision is evaluated as
`CAS.Constant.expLog` writes it, `a ^ b` as `exp (log a * b)` and `e` as `exp 1`, as the sign
search does (`enclosed`): FloatLib's own enclosures of these compute with exact rationals and cost
about ten times more per doubling of the precision. `certify` applies
`DigitsEval.of_lowerCheck_decimal` (or `of_upperCheck_decimal`, `of_lowerCheck_scaled`,
`of_upperCheck_scaled`) at that precision, and `CAS.CEGA.Elaboration.decideClosedCertificate` has
the kernel decide its check without native code; for an expression written by `expLog`, the
kernel also decides that the bases are positive (`CAS.Constant.basesPositive`), and
`CAS.Constant.eval_expLog` carries the bounds back to the expression. The comparison of the
enclosure with the two decimal bounds is sound at every precision, so the precision only decides
whether the check succeeds. When four doublings do not resolve the digits (for instance when the
value is a decimal with fewer than `d` digits, such as `cos (pi / 3)`), the backends registered
for the mode `N` run (`Tactic.RouteRegistry.runCommandBackends`), and when none answers we
certify the decimal enclosure with `d` places of the first round instead (`enclosureOutcome`,
`DigitsEval.of_enclosureCheck_decimal`). SymLean's backend (`CAS.Command.Round.exactDigits`)
goes on to higher precision for a small value, whose sign the sign search finds although the
enclosures here contain `0`, and prints the exact value of a decimal that the zero search proves
equal to `e`.
-/

public meta section

namespace CAS.Command.Digits

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression
open CAS.Continuum

/-- Replace the coordinates `π`, `Pi` and `E` by the constants they denote. -/
def closeNamedConstants : ReflectedExpr Name Nat → ReflectedExpr Name Nat
  | .coordinate name =>
      if name == `π || name == `Pi then .constant .pi
      else if name == `E then .constant .e
      else .coordinate name
  | .add lhs rhs => .add (closeNamedConstants lhs) (closeNamedConstants rhs)
  | .mul lhs rhs => .mul (closeNamedConstants lhs) (closeNamedConstants rhs)
  | .sub lhs rhs => .sub (closeNamedConstants lhs) (closeNamedConstants rhs)
  | .div lhs rhs => .div (closeNamedConstants lhs) (closeNamedConstants rhs)
  | .neg arg => .neg (closeNamedConstants arg)
  | .pow base exponent => .pow (closeNamedConstants base) exponent
  | .unary operation arg => .unary operation (closeNamedConstants arg)
  | .apply function arg => .apply function (closeNamedConstants arg)
  | .rpow base exponent => .rpow (closeNamedConstants base) (closeNamedConstants exponent)
  | expression => expression

private def coordinateNames : ReflectedExpr Name Nat → List Name
  | .coordinate name => [name]
  | .add lhs rhs | .mul lhs rhs | .sub lhs rhs | .div lhs rhs | .rpow lhs rhs =>
      coordinateNames lhs ++ coordinateNames rhs
  | .neg arg | .pow arg _ | .unary _ arg | .apply _ arg => coordinateNames arg
  | _ => []

/-- Parse a closed calculator expression, an argument of the mode or call `command` (which the
refusals name), into the checked expression language. A refusal of the parser keeps its reason
after that name (`gamma: unsupported symbolic function 'foo'; …`). -/
def parseClosed (command : String) (stx : Syntax) : CommandElabM (Verified.Expr (Fin 0)) := do
  let parsed ← try parseExpr stx catch error =>
    match error with
    | .error ref message => throw (.error ref m!"{command}: {message}")
    | _ => throw error
  let named := closeNamedConstants parsed
  let free := (coordinateNames named).eraseDups
  unless free.isEmpty do
    throwErrorAt stx "{command} needs a closed expression; free symbols: {renderNames free}"
  match ReflectedExpr.toVerifiedExprM? (m := Id) (ι' := Fin 0)
      (fun _ ↦ none) (fun exponent ↦ some exponent) named with
  | some expression => return expression
  | none => throwErrorAt stx "{command} could not lower this expression to the checked language"

/-- The decimal exponent `E` with `10 ^ E ≤ q < 10 ^ (E + 1)`, for positive `q`. -/
def decimalExponent (q : ℚ) : Int := Id.run do
  let mut exponent : Int :=
    ((toString q.num.natAbs).length : Int) - ((toString q.den).length : Int)
  -- The digit counts give the exponent up to one; the loops correct it.
  while (10 : ℚ) ^ (exponent + 1) ≤ q do
    exponent := exponent + 1
  while q < (10 : ℚ) ^ exponent do
    exponent := exponent - 1
  return exponent

/-- How the certified digits were obtained. -/
inductive Outcome where
  /-- A positive value with `m / 10 ^ k ≤ x < (m + 1) / 10 ^ k`. -/
  | positiveDecimal (m k : Nat)
  /-- A negative value with `-(m + 1) / 10 ^ k < x ≤ -m / 10 ^ k`. -/
  | negativeDecimal (m k : Nat)
  /-- A large positive value with `m 10 ^ k ≤ x < (m + 1) 10 ^ k`. -/
  | positiveScaled (m k : Nat)
  /-- A large negative value with `-(m + 1) 10 ^ k < x ≤ -m 10 ^ k`. -/
  | negativeScaled (m k : Nat)
  /-- A closed enclosure `lo ≤ x ≤ hi` with decimal endpoints over `10 ^ k`. -/
  | enclosure (lo hi : Int) (k : Nat)

/-- The bounds of a number `x` that an outcome states: `lo / 10 ^ k ≤ x` and `x ≤ hi / 10 ^ k`,
where each inequality may be strict, and `10 ^ k` is a factor for `scaled`. -/
structure Bounds where
  /-- The numerator of the lower bound. -/
  lo : Int
  /-- The numerator of the upper bound. -/
  hi : Int
  /-- The exponent of ten. -/
  k : Nat
  /-- Whether the bounds are `lo * 10 ^ k` and `hi * 10 ^ k`. -/
  scaled : Bool := false
  /-- Whether the lower bound is strict. -/
  strictLo : Bool := false
  /-- Whether the upper bound is strict. -/
  strictHi : Bool := false

/-- The bounds that an outcome states. Truncated digits exclude the end away from zero. -/
def Outcome.bounds : Outcome → Bounds
  | .positiveDecimal m k => { lo := m, hi := m + 1, k, strictHi := true }
  | .negativeDecimal m k => { lo := -(m + 1), hi := -m, k, strictLo := true }
  | .positiveScaled m k => { lo := m, hi := m + 1, k, scaled := true, strictHi := true }
  | .negativeScaled m k => { lo := -(m + 1), hi := -m, k, scaled := true, strictLo := true }
  | .enclosure lo hi k => { lo, hi, k }

/-- The bound with the numerator `z`. -/
def Bounds.value (B : Bounds) (z : Int) : ℚ :=
  if B.scaled then z * 10 ^ B.k else z / 10 ^ B.k

/-- The bound with the numerator `z` as a real number, with a power of ten or, for `literal`, with
its value. -/
def Bounds.term (B : Bounds) (z : Int) (literal := false) : MetaM Lean.Expr := do
  let magnitude ← realNumeral z.natAbs
  let numerator ← if z < 0 then mkAppM ``Neg.neg #[magnitude] else pure magnitude
  if B.k = 0 then return numerator
  let power ← if literal then realNumeral (10 ^ B.k) else
    mkAppM ``HPow.hPow #[← realNumeral 10, toExpr B.k]
  mkAppM (if B.scaled then ``HMul.hMul else ``HDiv.hDiv) #[numerator, power]

/-- The statement of the bounds for the real number `x`. -/
def Bounds.statement (B : Bounds) (x : Lean.Expr) (literal := false) : MetaM Lean.Expr := do
  let relation (strict : Bool) : Name := if strict then ``LT.lt else ``LE.le
  mkAppM ``And #[← mkAppM (relation B.strictLo) #[← B.term B.lo literal, x],
    ← mkAppM (relation B.strictHi) #[x, ← B.term B.hi literal]]

/-- A proof of `B.statement x` from proofs of `a < x` or `a ≤ x` and of `x < b` or `x ≤ b` for
rational numbers `a` and `b` between the bounds. -/
def Bounds.prove (B : Bounds) (lower upper : Lean.Expr) (literal := false) : MetaM Lean.Expr := do
  let read (proof : Lean.Expr) : MetaM (Bool × Lean.Expr × Lean.Expr) := do
    match (← instantiateMVars (← inferType proof)).getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) => return (true, a, b)
    | (``LE.le, #[_, _, a, b]) => return (false, a, b)
    | _ => throwError "internal error: a bound"
  -- The step from the bound to the number that the given proof compares with `x`.
  let step (strict : Bool) (a b : Lean.Expr) : MetaM Lean.Expr :=
    withOptions (Lean.exponentiation.threshold.set · 10000) <| Term.TermElabM.run' do
      let goal ← mkAppM (if strict then ``LT.lt else ``LE.le) #[a, b]
      let proof ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← `(by norm_num)) goal
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
  let relax (needed : Bool) (proof : Lean.Expr) : MetaM Lean.Expr := do
    if needed || !(← read proof).1 then return proof else mkAppM ``le_of_lt #[proof]
  let (strictLower, a, x) ← read lower
  let (strictUpper, _, b) ← read upper
  let lower ← mkAppM ``Trans.trans
    #[← step (B.strictLo && !strictLower) (← B.term B.lo literal) a, lower]
  let upper ← mkAppM ``Trans.trans
    #[upper, ← step (B.strictHi && !strictUpper) b (← B.term B.hi literal)]
  mkExpectedTypeHint (← mkAppM ``And.intro #[← relax B.strictLo lower, ← relax B.strictHi upper])
    (← B.statement x literal)

/-- Truncated digits of a positive interval, when both endpoints agree on them. -/
def positiveDigits? (digits : Nat) (lo hi : ℚ) : Option Outcome :=
  let exponent := decimalExponent lo
  let shift : Int := (digits : Int) - 1 - exponent
  if 0 ≤ shift then
    let k := shift.toNat
    let m := ⌊lo * 10 ^ k⌋.toNat
    if hi < ((m : ℚ) + 1) / 10 ^ k then some (.positiveDecimal m k) else none
  else
    let k := (-shift).toNat
    let m := ⌊lo / 10 ^ k⌋.toNat
    if hi < ((m : ℚ) + 1) * 10 ^ k then some (.positiveScaled m k) else none

/-- Truncated digits of the enclosure `I`, if it determines them. -/
def resolve? (digits : Nat) (I : RationalInterval) : Option Outcome :=
  if 0 < I.lo then
    positiveDigits? digits I.lo I.hi
  else if I.hi < 0 then
    match positiveDigits? digits (-I.hi) (-I.lo) with
    | some (.positiveDecimal m k) =>
        if (-((m : ℚ) + 1)) / 10 ^ k < I.lo then some (.negativeDecimal m k) else none
    | some (.positiveScaled m k) =>
        if -((m : ℚ) + 1) * 10 ^ k < I.lo then some (.negativeScaled m k) else none
    | _ => none
  else
    none

/-- A decimal enclosure of `I` with `digits` places after the point. -/
def enclosureOutcome (digits : Nat) (I : RationalInterval) : Outcome :=
  .enclosure ⌊I.lo * 10 ^ digits⌋ ⌈I.hi * 10 ^ digits⌉ digits

/-- Render `m / 10 ^ k` as a decimal string. -/
def renderDecimal (m : Nat) (k : Nat) : String :=
  let s := toString m
  if k = 0 then s
  else if s.length > k then
    let point := s.length - k
    String.ofList (s.toList.take point) ++ "." ++ String.ofList (s.toList.drop point)
  else
    "0." ++ String.ofList (List.replicate (k - s.length) '0') ++ s

/-- Render `m 10 ^ k` in scientific notation. -/
def renderScaled (m : Nat) (k : Nat) : String :=
  let s := toString m
  let exponent := s.length - 1 + k
  let mantissa :=
    if s.length = 1 then s
    else String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)
  s!"{mantissa} × 10^{exponent}"

/-- Render a signed decimal `z / 10 ^ k`. -/
def renderSigned (z : Int) (k : Nat) : String :=
  if z < 0 then "-" ++ renderDecimal z.natAbs k else renderDecimal z.natAbs k

/-- Render `m / 10 ^ k`, in scientific notation when the value is below `10 ^ (-6)`. -/
def renderSmall (m k : Nat) : String :=
  let s := toString m
  if k ≥ s.length + 6 then
    let mantissa :=
      if s.length = 1 then s
      else String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)
    s!"{mantissa} × 10^-{k + 1 - s.length}"
  else renderDecimal m k

/-- The displayed result. -/
def renderOutcome : Outcome → String
  | .positiveDecimal m k => renderSmall m k
  | .negativeDecimal m k => "-" ++ renderSmall m k
  | .positiveScaled m k => renderScaled m k
  | .negativeScaled m k => "-" ++ renderScaled m k
  | .enclosure lo hi k => s!"[{renderSigned lo k}, {renderSigned hi k}]"

/-- Simplification set that turns `Verified.Expr.eval` and numeral casts into ordinary real
notation, extended by the lemmas `extra`, the definitions `unfold`, which it unfolds, and the
lemmas `reversed`, which it uses from right to left. -/
def cleanSimpTheorems (extra : List Name := []) (unfold : List Name := [])
    (reversed : List Name := []) : MetaM SimpTheorems := do
  let mut theorems : SimpTheorems := {}
  theorems ← theorems.addDeclToUnfold ``Verified.Expr.eval
  for name in unfold do
    theorems ← theorems.addDeclToUnfold name
  for name in reversed do
    theorems ← theorems.addConst name (inv := true)
  for name in [``Nat.cast_ofNat, ``Nat.cast_one, ``Nat.cast_zero, ``Int.cast_ofNat,
      ``Int.cast_one, ``Int.cast_zero, ``Int.cast_neg, ``Nat.cast_add] ++ extra do
    theorems ← theorems.addConst name
  return theorems

/-- Restate a proof about `Verified.Expr.eval` in ordinary real notation. -/
def cleanProof (proof : Lean.Expr) (extra : List Name := []) (unfold : List Name := [])
    (simprocs : Bool := false) (reversed : List Name := []) : MetaM Lean.Expr := do
  let type ← inferType proof
  let context ← Simp.mkContext {}
    (simpTheorems := #[← cleanSimpTheorems extra unfold reversed])
    (congrTheorems := ← getSimpCongrTheorems)
  -- Mathlib v4.37's default simproc `forallImpEq` rewrites `∀ a, … → a = c → …` by substituting
  -- `c` for `a`. That changes the shape of a statement, which this cleanup must keep.
  let defaults := (← Simp.getSimprocs).erase `ForallImpEq.forallImpEq
  let procs : Simp.SimprocsArray := if simprocs then #[defaults] else #[]
  let (result, _) ← simp type context procs
  match result.proof? with
  | none => mkExpectedTypeHint proof result.expr
  | some equality => mkEqMP equality proof

/-- The binder names of `original` on the same binders of `changed`. -/
partial def restoreNames : Lean.Expr → Lean.Expr → Lean.Expr
  | .forallE n t₁ b₁ _, .forallE _ t₂ b₂ bi =>
      .forallE n (restoreNames t₁ t₂) (restoreNames b₁ b₂) bi
  | .lam n t₁ b₁ _, .lam _ t₂ b₂ bi => .lam n (restoreNames t₁ t₂) (restoreNames b₁ b₂) bi
  | .app f₁ a₁, .app f₂ a₂ => .app (restoreNames f₁ f₂) (restoreNames a₁ a₂)
  | _, changed => changed

/-- Evaluate the closed numeral arithmetic in a statement by `norm_num`, keeping the decimal
bounds `m / 10 ^ k` as they are. -/
def evaluateNumerals (proof : Lean.Expr) : MetaM Lean.Expr := do
  let type ← inferType proof
  let isBound (e : Lean.Expr) : Bool :=
    e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).isAppOfArity ``HPow.hPow 6
  let methods : Simp.Methods := {
    pre := fun e ↦ if isBound e then return .done { expr := e }
      else Mathlib.Meta.NormNum.tryNormNum (post := false) e
    post := fun e ↦ if isBound e then return .done { expr := e }
      else Mathlib.Meta.NormNum.tryNormNum (post := true) e
    discharge? := Simp.dischargeGround }
  let context ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← Simp.main type context (methods := methods)
  let restored := restoreNames type result.expr
  match result.proof? with
  | none => mkExpectedTypeHint proof restored
  | some equality => mkExpectedTypeHint (← mkEqMP equality proof) restored

/-- The recursion depth per series term of the kernel checks of `N`, `#cas [sign]` and `cas`.
FloatLib's binary-grid exponential sums its series by a right-nested recursion whose depth grows
with the series degree, so the kernel check needs `maxRecDepth` raised to about 4 per series term.
Lean's default of 512 stops it at a degree of 400; degree 480 checks at a depth of 1024, 960 at
2048 and 1920 at 4096, and 960 fails at 1024. This stays until FloatLib evaluates the series by
rectangular splitting; the test of `withSeriesRecDepth` is in `CAS/Examples/Constant/Sign.lean`. -/
def seriesRecDepth : ℕ := 4

/-- `x` with `maxRecDepth` raised to `seriesRecDepth * p.terms` when it is lower. It is a limit of
elaboration, so the checks that it lets through are as sound as the others. -/
def withSeriesRecDepth {α : Type} (p : DigitsEval.Precision) (x : MetaM α) : MetaM α :=
  withOptions (fun o ↦ maxRecDepth.set o (max (maxRecDepth.get o) (seriesRecDepth * p.terms))) x

/-- The expression that `#cas [N d]` encloses at precision `p`, and whether it is
`Constant.expLog expression`: it is when `expression` has a real power or `e` and the bases of its
real powers are certified positive at `p` (`Constant.basesPositive`), and then
`Constant.eval_expLog` gives it the value of `expression`. -/
def enclosed (p : DigitsEval.Precision) (expression : Verified.Expr (Fin 0)) :
    Verified.Expr (Fin 0) × Bool :=
  let rewritten := CAS.Constant.expLog expression
  if rewritten != expression && CAS.Constant.basesPositive p expression then (rewritten, true)
  else (expression, false)

/-- The proof of the reported statement, checked by the kernel, with the recursion depth of
`withSeriesRecDepth`. For an expression that `enclosed` writes with `Constant.expLog`, the check is
on `expLog expression`, and `Constant.eval_expLog`, whose premise the kernel decides too, rewrites
the bounds to the value of `expression`. -/
def certify (precision : DigitsEval.Precision) (expression : Verified.Expr (Fin 0))
    (outcome : Outcome) : MetaM Lean.Expr := do
  let precisionTerm := toExpr precision
  let expressionTerm ← quoteVerifiedExpr expression
  let viaExpLog := (enclosed precision expression).2
  let enclosedTerm ← if viaExpLog then
      mkAppOptM ``CAS.Constant.expLog #[some (mkApp (mkConst ``Fin) (mkNatLit 0)),
        some expressionTerm]
    else pure expressionTerm
  let rho ← Term.TermElabM.run' do
    Term.elabTerm (← `((Fin.elim0 : Fin 0 → ℝ))) none
  let (theoremName, args) := match outcome with
    | .positiveDecimal m k => (``DigitsEval.of_lowerCheck_decimal, #[toExpr m, toExpr k])
    | .negativeDecimal m k => (``DigitsEval.of_upperCheck_decimal, #[toExpr m, toExpr k])
    | .positiveScaled m k => (``DigitsEval.of_lowerCheck_scaled, #[toExpr m, toExpr k])
    | .negativeScaled m k => (``DigitsEval.of_upperCheck_scaled, #[toExpr m, toExpr k])
    | .enclosure lo hi k =>
        (``DigitsEval.of_enclosureCheck_decimal, #[toExpr lo, toExpr hi, toExpr k])
  let partialProof ←
    mkAppOptM theoremName (#[some precisionTerm, some enclosedTerm] ++ args.map some)
  let .forallE _ checkType _ _ ← whnfR (← inferType partialProof)
    | throwError "N: unexpected certificate theorem shape"
  let check ← withSeriesRecDepth precision <|
    CAS.CEGA.Elaboration.decideClosedCertificate checkType false
  let bounds := mkApp2 partialProof check rho
  unless viaExpLog do return ← cleanProof bounds
  let positiveType ← mkEq (mkApp2 (mkConst ``CAS.Constant.basesPositive) precisionTerm
    expressionTerm) (mkConst ``Bool.true)
  let positive ← withSeriesRecDepth precision <|
    CAS.CEGA.Elaboration.decideClosedCertificate positiveType false
  -- `equality` proves `(expLog e).eval Fin.elim0 = e.eval Fin.elim0`.
  let equality ← mkAppOptM ``CAS.Constant.eval_expLog
    #[some precisionTerm, some expressionTerm, some positive]
  let some (_, rewritten, value) := (← inferType equality).eq?
    | throwError "N: unexpected shape of CAS.Constant.eval_expLog"
  let body ← kabstract (← instantiateMVars (← inferType bounds)) rewritten
  let transported ← mkEqNDRec (mkLambda `x .default (mkConst ``Real) body) bounds equality
  cleanProof (← mkExpectedTypeHint transported (body.instantiate1 value))

/-- Prove `outcome` for the value of `expression` at `precision` and report it as the answer of
`#cas [N digits] input`. -/
def reportDigits (ref : Syntax) (digits : Nat) (input : Syntax)
    (expression : Verified.Expr (Fin 0)) (precision : DigitsEval.Precision) (outcome : Outcome) :
    CommandElabM Unit := do
  let report ← liftTermElabM do
    let proof ← certify precision expression outcome
    let step := match outcome with
      | .enclosure _ _ _ => "Certified decimal enclosure"
      | _ => "Certified decimal digits"
    evidenceReportMessage #[← proofStep step ``DigitsEval.eval_sound proof]
  let outputType := match outcome with
    | .enclosure _ _ _ => "certified decimal enclosure"
    | _ => s!"first {digits} significant digits, truncated"
  logReport ref {
    domain := "closed real expression"
    input := surfaceText input
    inputType := "scalar ℝ"
    output := renderOutcome outcome
    outputType
  } #[
    computationNode "Certified numerical evaluation" #[
      m!"Working precision: {precision.bits} bits, {precision.terms} series terms, \
        {precision.logTerms} logarithm terms",
      (match outcome with
        | .enclosure _ _ _ => m!"Guarantee: the real value lies in the printed decimal enclosure"
        | _ => m!"Guarantee: every printed digit is a digit of the real value, \
            truncated toward zero")
    ],
    report
  ]

/-- Run `#cas [N d] e`, with the backends registered for the mode `N` when no round resolves the
digits. -/
def logDigits (ref : Syntax) (digits : Nat) (input : Syntax) : CommandElabM Unit := do
  checkDigitCount ref "N" digits
  let expression ← parseClosed "N" input
  let base := DigitsEval.precisionFor digits
  let enclose (round : Nat) : CommandElabM RationalInterval := do
    let p := base.doubled round
    let some I := DigitsEval.eval p DigitsEval.closedEnv (enclosed p expression).1
      | throwErrorAt input "N could not enclose this expression: a logarithm or square root \
          of a value not certified positive, a quotient by an interval containing zero, or a \
          real power with a base not certified positive"
    return I
  let (precision, outcome) ←
    match ← DigitsEval.firstRound? 5 fun round ↦ return resolve? digits (← enclose round) with
    | some (round, outcome) => pure (base.doubled round, outcome)
    | none =>
      if ← Tactic.RouteRegistry.runCommandBackends `N (← getRef) then return
      pure (base, enclosureOutcome digits (← enclose 0))
  reportDigits ref digits input expression precision outcome

end CAS.Command.Digits

namespace CAS.Command

open Lean Elab Command

/-- `#cas [N d] e` prints the first `d` significant decimal digits of the closed real expression
`e`, truncated toward zero, and proves them.

## Theorem
For a positive value whose printed digits form the integer `m`, the report proves
`m / 10 ^ k ≤ e ∧ e < (m + 1) / 10 ^ k`, and for a negative value
`-(m + 1) / 10 ^ k < e ∧ e ≤ -m / 10 ^ k` (`CAS.Continuum.DigitsEval.eval_sound`). A value with more
than `d` digits before the point has `m * 10 ^ k` in place of `m / 10 ^ k`. The working precision is
doubled up to four times, and further for a value close to `0` whose sign `#cas [sign]` finds, such
as `exp (-1000)`. When this does not resolve the digits, as for `cos (pi / 3)`, whose value `1 / 2`
has a short decimal expansion, the report proves a decimal enclosure
`lo / 10 ^ k ≤ e ∧ e ≤ hi / 10 ^ k` instead, unless the zero search proves that `e` is the decimal
`q` of `d` significant digits nearest the enclosure; then the report prints `q` exactly and proves
`e = q` (`CAS.Constant.ZeroCert.eval_eq_zero`, or `CAS.Constant.Answer.eval_eq_zero` after rewrites
of degenerate nodes), as in `√2 * √8 = 4`.

## Conditions and limits
`e` is closed and uses the calculator grammar of `#cas`: rational arithmetic, natural and integer
powers, `sqrt`, `exp`, `log`, `sin`, `cos`, `tan`, `atan`, `asin`, `acos`, the hyperbolic
functions, real powers with a positive base, and the constants `pi` (also `π` or `Pi`) and `E`.
`BesselJ n q` with an integer order `n`, `erf q` and the orthogonal polynomials at a rational
point `q` have their own routes; `BesselJ` and `erf` accept at most 30 digits. `d` is between 1
and the option `cas.maxDigits`.

## Options
`set_option cas.maxDigits n` sets the largest `d`, default 2000.

## Examples
```lean
#cas [N 20] (sqrt 2)
```
```output
Output (first 20 significant digits, truncated): 1.4142135623730950488
```
```lean
#cas [N 10] (exp 1 + pi)
```
```output
Output (first 10 significant digits, truncated): 5.859874482
```
```lean
#cas [N 20] (cos (pi / 3))
```
```output
Output (certified decimal enclosure): [0.49999999999999999999, 0.50000000000000000001]
```
```lean
#cas [N 10] (sqrt 2 * sqrt 8)
```
```output
Output (exact value): 4
Theorem: √2 * √8 = 4
Certificate: 2 atoms, 2 facts, a multiplier of 2 terms, 2 cofactor terms
```

## In a proof
```lean
theorem digits_sqrt_two : Real.sqrt 2 ≤ 1.415 := by
  cega
```
The tactic `cega` proves a bound that the printed digits imply.

## See also
Mathematica `N`, SymPy `N` and `evalf`. The modes `enclose`, `nintegrate` and `findRoot`, and the
tactic `cega`.

## Possible issues
```lean
#cas [N 15] (x + 1)
```
```output
N needs a closed expression; free symbols: x
```
Substitute a rational value for each variable, or enclose the expression on a box with
`#cas [enclose x in [a, b]]`.
```lean
#cas [N 0] (pi)
```
```output
N accepts between 1 and 2000 digits
```
Ask for at least one digit; `set_option cas.maxDigits` raises the upper limit.
-/
syntax (name := casDigitsCommand) "#cas" "[" &"N" num "]" term : command

elab_rules : command
  | `(#cas [N $digits:num] $expr:term) =>
      Digits.logDigits digits digits.getNat expr

end CAS.Command
