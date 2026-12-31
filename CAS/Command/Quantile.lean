/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Probability
public import CAS.Probability.Quantile
public meta import CAS.Command.Probability
public meta import CAS.Probability.Quantile

/-!
# Quantiles

`#cas [quantile X ~ Normal m v] p` gives the least number `x` with `p ≤ P(X ≤ x)`. A registered
theorem `HasQuantile μ p x` gives a closed form. Otherwise a search finds the digits, or the natural
number for a law on `ℕ`, and two values of the distribution function prove them. When the search
meets a number at which the distribution function is the level, and a registered theorem
`IncreasesTo μ x` says that its values at all smaller numbers are smaller, this number is the
quantile.

## Main definitions

* `Distribution`: the distribution function of a law for the search.
* `Comparison`: how one of its values compares with the level.
* `findReal`, `findInteger`: the searches.
* `proveComparison`: a proof of `P(…) < p` or `p ≤ P(…)`.
* `least?`: the quantile with its proof, from a theorem or for a law on the integers.
* `searchReal`: the quantile of a law on `ℝ` from a search, a number or digits.
* `logQuantile`: the command.
-/

public meta section

namespace CAS.Command.Quantile

open Lean Elab Command Meta
open CAS.Continuum
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.InfoView
open CAS.Command.Expectation
open CAS.Command.Probability

/-! ## The distribution function -/

/-- The probabilities `P(X < x)` of a law for a search, with a level. -/
structure Distribution where
  /-- The law. -/
  law : Lean.Expr
  /-- The space of the law. -/
  space : Space
  /-- The probability of `X < x`, a function of `x`. -/
  below : Lean.Expr
  /-- The level. -/
  level : Lean.Expr

/-- Read the distribution function of a law without parameters from the registered tails. -/
def Distribution.read (law level : Lean.Expr) : MetaM Distribution := do
  let space ← spaceOf law
  let below? ← withLocalDeclD `x space.type fun x ↦ do
    for theoremName in ← LawRegistry.theorems ``Probability.HasTail do
      let found? ← withoutModifyingState do
        let value ← mkConstWithFreshMVarLevels theoremName
        let (_, _, conclusion) ← forallMetaTelescope (← inferType value)
        let arguments := conclusion.getAppArgs
        let #[law', x', b, _] := arguments.extract (arguments.size - 4) | return none
        unless ← matchLaw law' law <&&> isDefEq x' x do return none
        let b ← instantiateMVars b
        -- The other theorems are about the numbers outside of the support.
        unless x.occurs b && !b.hasExprMVar do return none
        return some (← mkLambdaFVars #[x] b)
      if found?.isSome then return found?
    return none
  let some below := below?
    | throwError "no tail probabilities are known for the law{indentD (← lawText law)}\nA theorem \
        `HasTail μ x b c` with the attribute `cas_law` would give them."
  return { law, space, below, level }

/-- A rational number as an element of the space. -/
private def Distribution.point (F : Distribution) (x : ℚ) : MetaM Lean.Expr := do
  if F.space == .real then return ← Stability.rationalTerm x
  let magnitude ← mkNumeral F.space.type x.num.natAbs
  if x < 0 then mkAppM ``Neg.neg #[magnitude] else return magnitude

/-- An enclosure of `P(X < x) - p`, or the reason why there is none. -/
def Distribution.enclose (F : Distribution) (x : ℚ) (bits : ℕ) :
    MetaM (Except String RationalInterval) := do
  let probability ← if F.space == .natural && x ≤ 0 then realNumeral 0
    else pure (F.below.beta #[← F.point x])
  let difference ← mkAppM ``HSub.hSub #[probability, F.level]
  let some value ← Enclosed.read? (← evaluateValue difference).expr
    | return .error "its value there is not a sum of functions with enclosures"
  return value.at bits

/-- How a probability `P` compares with the level `p`. -/
inductive Comparison where
  /-- The inequality `P < p`. -/
  | below
  /-- The equation `P = p`. -/
  | equal
  /-- The inequality `p ≤ P`, which does not exclude `P = p`. -/
  | reaches
  deriving BEq, Inhabited

/-- What an enclosure of `P - p` shows, if it decides one of the relations. -/
def Comparison.of? (I : RationalInterval) : Option Comparison :=
  if I.hi < 0 then some .below
  else if I.lo = 0 && I.hi = 0 then some .equal
  else if 0 ≤ I.lo then some .reaches
  else none

/-- How `P(X < x)` compares with `p`, and the middle of an enclosure of the difference. More bits
are used until the enclosure decides it. The result is the reason when the distribution function has
no enclosure at `x`. -/
def Distribution.compare? (F : Distribution) (x : ℚ) (bits : ℕ) :
    MetaM (Except String (Comparison × ℚ)) := do
  let mut bits := bits
  for _ in [0:6] do
    checkSystem "quantile"
    match ← F.enclose x bits with
    | .error reason => return .error reason
    | .ok I =>
        if let some comparison := Comparison.of? I then
          return .ok (comparison, (I.lo + I.hi) / 2)
    bits := 2 * bits
  throwError "the enclosures of P(X < {x}) do not separate it from the level"

/-- The result of `Distribution.compare?`, or an error. -/
def Distribution.compare (F : Distribution) (x : ℚ) (bits : ℕ) : MetaM (Comparison × ℚ) := do
  match ← F.compare? x bits with
  | .ok result => return result
  | .error reason => throwError "the distribution function has no enclosure at {x}: {reason}"

/-- The next number of a search that goes away from `0`: twice the last one `x`, or the middle
between it and the nearest number `blocked?` without an enclosure. -/
private def nextOutward (x : ℚ) (blocked? : Option ℚ) : ℚ :=
  blocked?.elim (2 * x) fun blocked ↦ (x + blocked) / 2

/-! ## Searches -/

/-- The least integer `k` with `p ≤ P(X < k)`. -/
def findInteger (F : Distribution) : MetaM ℤ := do
  let bits := 60
  let isBelow (k : ℤ) : MetaM Bool := return (← F.compare k bits).1 == .below
  -- `low` is below the level and `high` is not.
  let mut low : ℤ := 0
  let mut high : ℤ := 1
  if ← isBelow 0 then
    let mut blocked? : Option ℚ := none
    repeat
      match ← F.compare? high bits with
      | .error _ => blocked? := some high
      | .ok (comparison, _) =>
          unless comparison == .below do break
          low := high
      high := ⌊nextOutward low blocked?⌋
      if 2 ^ 40 < high then throwError "the quantile is over 2^40"
      -- The error of `compare` for the number after `low`.
      if high = low then discard <| F.compare (low + 1) bits
  else
    if F.space == .natural then throwError "the level is not positive"
    low := -1
    high := 0
    while !(← isBelow low) do
      high := low
      low := 2 * low
      if low < -2 ^ 40 then throwError "the quantile is below -2^40"
  while 1 < high - low do
    let middle := (low + high) / 2
    if ← isBelow middle then low := middle else high := middle
  return high

/-- The interval of a search, with `P(X ≤ low) < p ≤ P(X ≤ high)`. -/
structure Bracket where
  /-- The lower end. -/
  low : ℚ
  /-- The upper end. -/
  high : ℚ
  /-- About `P(X ≤ low) - p`. -/
  atLow : ℚ
  /-- About `P(X ≤ high) - p`. -/
  atHigh : ℚ

/-- A number `x` that a search finds to be the quantile when the law has no atom at `x`. With an
atom there `P(X ≤ x)` is over the level, and the quantile can be smaller: for the law with the mass
`1/2` at `-1` and at `0` and the level `1/2` the probability `P(X < 0)` is the level, and the
quantile is `-1`. The equation `P(X ≤ x) = p` is proved in `searchReal`. -/
structure Hit where
  /-- The number `x`, with `P(X < x) = p`. -/
  value : ℚ
  /-- The proof of `IncreasesTo μ x`. -/
  increases : Lean.Expr

/-- A search for an interval around the quantile, which ends early when it meets the quantile. -/
abbrev Search := ExceptT Hit MetaM

/-- Replace an end of the interval by `x`, a number between them, from the result of `compare`. The
search ends when `P(X < x)` is the level and the distribution function increases to `x`. -/
def Bracket.update (B : Bracket) (F : Distribution) (x : ℚ) (comparison : Comparison) (value : ℚ) :
    Search Bracket := do
  if comparison == .below then return { B with low := x, atLow := value }
  if comparison == .equal then
    if let some increases ← increasesTo? x then throwThe Hit { value := x, increases }
  return { B with high := x, atHigh := value }
where
  /-- A proof that the distribution function increases to `x`, from a registered theorem. -/
  increasesTo? (x : ℚ) : MetaM (Option Lean.Expr) := do
    let point ← F.point x
    let found? ← try fromRegistry (← IO.mkRef #[]) ``Probability.IncreasesTo fun conclusion ↦ do
        let #[law, y] := conclusion.getAppArgs | return false
        matchLaw law F.law <&&> isDefEq y point
      catch _ => pure none
    let some (_, _, proof) := found? | return none
    return some (← mkExpectedTypeHint proof (← mkAppM ``Probability.IncreasesTo #[F.law, point]))

/-- Replace an end of the interval by `x`, a number between them. -/
def Bracket.refine (B : Bracket) (F : Distribution) (bits : ℕ) (x : ℚ) : Search Bracket := do
  let (comparison, value) ← F.compare x bits
  B.update F x comparison value

/-- The quantile, when the search meets it, or an interval around it that determines `digits`
significant digits, with these digits. The digits are an enclosure when the quantile is too close to
a decimal number for its digits. -/
def findReal (F : Distribution) (digits : ℕ) :
    MetaM (Except Hit (Bracket × Digits.Outcome)) := ExceptT.run (m := MetaM) do
  let bits := digits * 10 / 3 + 20
  -- The powers of two on the side of the quantile, until they enclose it.
  let (atZero, value) ← F.compare 0 bits
  let side : ℚ := if atZero == .below then 1 else -1
  let mut B : Bracket := { low := 0, high := 0, atLow := value, atHigh := value }
  B ← B.update F 0 atZero value
  let mut (x, last) := (side, 0)
  let mut blocked? : Option ℚ := none
  for _ in [0:400] do
    match ← F.compare? x bits with
    | .error _ => blocked? := some x
    | .ok (comparison, value) =>
        B ← B.update F x comparison value
        if B.low < B.high then break
        last := x
    x := nextOutward last blocked?
  unless B.low < B.high do
    throwError "the search found no numbers around the quantile where the distribution function \
      has an enclosure"
  for _ in [0:2000] do
    let I : RationalInterval := if h : B.low ≤ B.high then ⟨⟨_, _⟩, h⟩ else .const B.low
    if let some outcome := Digits.resolve? digits I then return (B, outcome)
    let middle := (B.low + B.high) / 2
    -- The quantile can be 0 without a theorem for it, and then no interval has its digits.
    if atZero == .equal && B.high = 0 && -B.low * 10 ^ digits < 1 then
      return (B, Digits.enclosureOutcome digits I)
    -- An end at 0 says nothing about the size.
    if B.low = 0 || B.high = 0 then
      B ← B.refine F bits middle
      continue
    let width := B.high - B.low
    let places := (digits : ℤ) - 1 - Digits.decimalExponent (min |B.low| |B.high|)
    let unit : ℚ := 10 ^ (-places)
    if width * 10 ^ 6 < unit then return (B, Digits.enclosureOutcome places.toNat I)
    -- The number with these digits between the ends decides on which side of it the quantile is.
    let decimal := (⌈B.high / unit⌉ - 1 : ℤ) * unit
    if width ≤ unit && B.low < decimal then
      B ← B.refine F bits decimal
    -- A secant step with a second point on the other side of the zero, and a bisection when the
    -- interval does not shrink enough.
    let fine : ℚ := 10 ^ (3 + max places (-Digits.decimalExponent width))
    let snap (x : ℚ) : ℚ := round (x * fine) / fine
    let within (B : Bracket) (x : ℚ) : Bool := B.low < x && x < B.high
    let slope := (B.atHigh - B.atLow) / (B.high - B.low)
    let secant := if slope = 0 then middle else snap (B.low - B.atLow / slope)
    let first := if within B secant then secant else snap ((B.low + B.high) / 2)
    B ← B.refine F bits first
    if slope ≠ 0 then
      let (value, step) := if B.low = first then (B.atLow, 1 / fine) else (B.atHigh, -1 / fine)
      let second := snap (first - 2 * value / slope + step)
      if within B second then B ← B.refine F bits second
    if width < 2 * (B.high - B.low) then
      let middle := snap ((B.low + B.high) / 2)
      if within B middle then B ← B.refine F bits middle
  throwError "the search does not find the digits of the quantile"

/-! ## Proofs -/

/-- A proof of the relation `comparison` between the probability of the event and the level. -/
def proveComparison (law event level : Lean.Expr) (comparison : Comparison) :
    MetaM Lean.Expr := do
  let unmet ← IO.mkRef #[]
  let result ← probability unmet law event
  let forms ← result.forms unmet
  unless (← unmet.get).isEmpty do throwError "conditions are missing"
  let (value, same) := forms.special
  -- A level such as `0.95` is a fraction in the enclosures.
  let fraction ← match ← rational? level with
    | some q => Stability.rationalTerm q
    | none => pure level
  let some sameLevel ← prove? (← mkEq level fraction) (← `(tactic| norm_num))
    | throwError "internal error: the level"
  let difference ← mkAppM ``HSub.hSub #[value, fraction]
  let some enclosed ← Enclosed.read? difference
    | throwError "the probability{indentExpr value}\nhas no enclosure"
  let zero ← realNumeral 0
  let mut bits := 60
  for _ in [0:8] do
    checkSystem "quantile"
    let I ← match enclosed.at bits with
      | .ok I => pure I
      | .error reason =>
          throwError "the probability{indentExpr value}\nhas no enclosure: {reason}"
    let equation ← mkEqTrans result.proof same
    let prove (statement : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
      enclosed.prove bits statement (← `(tactic| linarith))
    match comparison with
    | .below => if I.hi < 0 then
        let comparison ← mkAppM ``lt_of_sub_neg #[← prove fun e ↦ mkAppM ``LT.lt #[e, zero]]
        return ← mkAppM ``lt_of_lt_of_eq
          #[← mkAppM ``lt_of_eq_of_lt #[equation, comparison], ← mkEqSymm sameLevel]
    | .equal => if I.lo = 0 && I.hi = 0 then
        let comparison ← mkAppM ``eq_of_sub_eq_zero #[← prove fun e ↦ mkEq e zero]
        return ← mkEqTrans (← mkEqTrans equation comparison) (← mkEqSymm sameLevel)
    | .reaches => if 0 ≤ I.lo then
        let comparison ← mkAppM ``le_of_sub_nonneg #[← prove fun e ↦ mkAppM ``LE.le #[zero, e]]
        return ← mkAppM ``le_of_eq_of_le
          #[sameLevel, ← mkAppM ``le_of_le_of_eq #[comparison, ← mkEqSymm equation]]
    bits := 2 * bits
  throwError "the enclosures do not compare the probability with the level"

/-- The statement `p ≤ μ.real (Set.Iic x)` or `μ.real (Set.Iic x) < p`. -/
private def comparisonType (law level x : Lean.Expr) (isBelow : Bool) (strict : Bool := false) :
    MetaM Lean.Expr := do
  let set ← mkAppM (if strict then ``Set.Iio else ``Set.Iic) #[x]
  let probability ← mkAppM ``MeasureTheory.Measure.real #[law, set]
  if isBelow then mkAppM ``LT.lt #[probability, level] else mkAppM ``LE.le #[level, probability]

/-- The event that a value of the law is at most `x`, or less for `strict`. -/
private def eventUpTo (space : Space) (x : Lean.Expr) (strict : Bool := false) : MetaM Lean.Expr :=
  withLocalDeclD `y space.type fun y ↦ do
    mkLambdaFVars #[y] (← mkAppM (if strict then ``LT.lt else ``LE.le) #[y, x])

/-- The probabilities on both sides of a quantile: proofs of `P(X ≤ lo) < p`, or `P(X < lo) < p`
for `strict`, and of `p ≤ P(X ≤ hi)`. -/
def proveSides (law level lo hi : Lean.Expr) (space : Space) (strict : Bool) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let first ← proveComparison law (← eventUpTo space lo strict) level .below
  let second ← proveComparison law (← eventUpTo space hi) level .reaches
  return (← mkExpectedTypeHint first (← comparisonType law level lo true strict),
    ← mkExpectedTypeHint second (← comparisonType law level hi false))

/-! ## The answer -/

/-- The set `{y | p ≤ μ.real (Set.Iic y)}`. -/
def levels (law level : Lean.Expr) (space : Space) : MetaM Lean.Expr := do
  withLocalDeclD `y space.type fun y ↦ do
    mkAppM ``Set.ofPred #[← mkLambdaFVars #[y] (← comparisonType law level y false)]

/-- The statement that `x` is the least number whose distribution function reaches the level, for
the law and for a random variable. -/
private def leastStatements (law level x proof : Lean.Expr) (space : Space) (random : Name)
    (theoremName : Name) : MetaM (Array (String × Lean.Expr × Lean.Expr × Name)) := do
  let set ← levels law level space
  let statement ← mkAppM ``IsLeast #[set, x]
  let proof ← mkExpectedTypeHint proof statement
  let (second, secondProof) ← withRandoms #[random] #[law] fun binders source ↦ do
    let .independent _ _ _ _ proofs := source | throwError "internal error"
    let same ← mkAppM ``Probability.levels_of_hasLaw #[proofs[0]!, level]
    let some (_, left, _) := (← instantiateMVars (← inferType same)).eq?
      | throwError "internal error: an equation"
    let motive ← withLocalDeclD `s (← inferType set) fun s ↦ do
      mkLambdaFVars #[s] (← mkAppM ``IsLeast #[s, x])
    let proposition := motive.beta #[left]
    let moved ← mkExpectedTypeHint (← mkEqMPR (← mkCongrArg motive same) proof) proposition
    return (← mkForallFVars binders proposition, ← mkLambdaFVars binders moved)
  return #[("Quantile", statement, proof, theoremName),
    ("Quantile of a random variable with this law", second, secondProof, theoremName)]

/-- Simplify a quantile of a theorem. -/
private def simplifyQuantile (unmet : Unmet) (x : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let evaluated ← evaluateValue x
  let mut equations ← rootEquations evaluated.expr
  for f in subterms evaluated.expr (·.isAppOf ``FloatLib.Numerics.ndtri) do
    let #[p] := f.getAppArgs | continue
    if (← rational? p) == some (1 / 2) then
      let some same ← prove? (← mkEq f (← realNumeral 0))
          (← `(tactic| (convert FloatLib.Numerics.ndtri_half using 2 <;> norm_num))) | continue
      equations := equations.push (f, ← realNumeral 0, same)
  equations := equations ++ (← baseEquations evaluated.expr) ++ (← logarithms evaluated.expr)
  let (rooted, first) ← replaceTerms equations evaluated.expr
  let first ← mkEqTrans (← evaluated.getProof) first
  let (value, second) ← simplifyValue unmet rooted
  -- The formula of the theorem is kept when it is as short.
  if (← renderTerm rooted).length ≤ (← renderTerm value).length then return (rooted, first)
  return (value, ← mkEqTrans first second)
where
  /-- The logarithms of rational numbers, as those of numbers over 1. -/
  logarithms (e : Lean.Expr) : MetaM (Array Equation) := do
    let mut equations := #[]
    for f in subterms e (·.isAppOf ``Real.log) do
      let #[a] := f.getAppArgs | continue
      let some q ← rational? a | continue
      unless 0 < q do continue
      let log (q : ℚ) : MetaM Lean.Expr :=
        return mkApp (mkConst ``Real.log) (← Stability.rationalTerm q)
      let value ← if q < 1 then mkAppM ``Neg.neg #[← log q⁻¹] else log q
      if value == f then continue
      let some same ← prove? (← mkEq f value) (← `(tactic|
          first | (rw [← Real.log_inv]; congr 1; norm_num) | (congr 1; norm_num))) | continue
      equations := equations.push (f, value, same)
    return equations

/-- A quantile as the least number whose distribution function reaches the level. -/
structure Least where
  /-- The quantile. -/
  value : Lean.Expr
  /-- The proof of `IsLeast {y | p ≤ μ.real (Set.Iic y)} value`. -/
  proof : Lean.Expr
  /-- The theorem behind it. -/
  theoremName : Name
  deriving Inhabited

/-- The quantile of a law on `ℝ` from a search. -/
inductive Searched where
  /-- The quantile. -/
  | exact (least : Least)
  /-- The digits, with the statements. The first one has the bounds. -/
  | digits (text : String) (statements : Array (String × Lean.Expr × Lean.Expr × Name))
  deriving Inhabited

/-- Search for the quantile of a law on `ℝ` without parameters, to `digits` digits. -/
def searchReal (law level : Lean.Expr) (digits : ℕ) : MetaM Searched := do
  let F ← Distribution.read law level
  let finite (x : Lean.Expr) : MetaM Lean.Expr := do
    probabilityInstance (← IO.mkRef #[]) law x
  let (B, outcome) ← match ← findReal F digits with
    | .ok found => pure found
    | .error hit =>
      let value ← F.point hit.value
      let same ← proveComparison law (← eventUpTo .real value) level .equal
      let quantile ← mkAppOptM ``Probability.IncreasesTo.hasQuantile
        #[level, value, law, ← finite value, hit.increases, same]
      return .exact { value, proof := ← mkAppM ``Probability.HasQuantile.isLeast #[quantile]
                      theoremName := ``Probability.IncreasesTo.hasQuantile }
  let (lo, hi) := (← F.point B.low, ← F.point B.high)
  let (first, second) ← proveSides law level lo hi .real false
  let sides ← mkAppM ``And.intro #[first, second]
  let around ← mkAppOptM ``Probability.sInf_mem_of_lt_of_le
    #[level, law, ← finite lo, lo, hi, first, second]
  let enclosure ← outcome.bounds.prove (← mkAppM ``And.left #[around])
    (← mkAppM ``And.right #[around])
  return .digits (Digits.renderOutcome outcome) #[
    ("Certified digits", ← inferType enclosure, enclosure, ``Probability.sInf_mem_of_lt_of_le),
    ("The distribution function around the quantile", ← inferType sides, sides,
      ``CAS.Probability.TailFunction.bounds_of_isWithin)]

/-- The quantile of a law at a level: a closed form, or the integer that a search finds. The result
is `none` for a law on `ℝ` without a closed form. -/
def least? (unmet : Unmet) (law level : Lean.Expr) : MetaM (Option Least) := do
  let space ← spaceOf law
  let positive? ← require? unmet (← mkAppM ``LT.lt #[← realNumeral 0, level])
  let small? ← require? unmet (← mkAppM ``LT.lt #[level, ← realNumeral 1])
  unless positive?.isSome && small?.isSome do throwError "conditions are missing"
  unless space == .real do
    if law.hasFVar || level.hasFVar then
      throwError "the quantile of a law on the integers is searched for, so the parameters and the \
        level are numbers"
    let F ← Distribution.read law level
    let x ← F.point ((← findInteger F) - 1 : ℤ)
    let (first, second) ← proveSides law level x x space true
    let finite ← probabilityInstance (← IO.mkRef #[]) law x
    let proof ← mkAppOptM ``Probability.isLeast_of_lt_of_le
      #[level, none, none, none, law, finite, x, first, second]
    return some { value := x, proof, theoremName := ``Probability.isLeast_of_lt_of_le }
  let found? ← fromRegistry unmet ``Probability.HasQuantile fun conclusion ↦ do
    let #[law', level', _] := conclusion.getAppArgs | return false
    matchLaw law' law <&&> isDefEq level' level
  let some (theoremName, conclusion, proof) := found?
    | do
      unless ← hasTails law do
        throwError "nothing is known about the quantiles of the law{indentD (← lawText law)}"
      return none
  let some x := conclusion.getAppArgs.back? | throwError "internal error: a quantile"
  let (value, same) ← simplifyQuantile unmet x
  unless (← unmet.get).isEmpty do throwError "conditions are missing"
  let quantile ← mkExpectedTypeHint proof (← mkAppM ``Probability.HasQuantile #[law, level, x])
  let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    mkLambdaFVars #[x] (← mkAppM ``Probability.HasQuantile #[law, level, x])
  let quantile ← mkExpectedTypeHint (← mkEqMP (← mkCongrArg motive same) quantile)
    (motive.beta #[value])
  return some { value, proof := ← mkAppM ``Probability.HasQuantile.isLeast #[quantile]
                theoremName }

/-- The quantile of a law at a level. -/
def answer (unmet : Unmet) (law level : Lean.Expr) (random : Name) (digits : ℕ) :
    MetaM Answer := do
  let space ← spaceOf law
  let closed := !law.hasFVar && !level.hasFVar
  let formula? ← least? unmet law level
  let least ← match formula? with
    | some least => pure least
    | none =>
      unless closed do
        throwError "no closed form of the quantile is known for the law\
          {indentD (← lawText law)}\nWith numbers for the parameters the digits are computed."
      match ← searchReal law level digits with
      | .exact least => pure least
      | .digits text statements => return { value? := none, digits? := some text, statements }
  let { value, proof, theoremName } := least
  let statements ← leastStatements law level value proof space random theoremName
  let exact : Answer := { value? := some value, digits? := none, statements }
  if space != .real || !closed then return exact
  -- A number from a search is printed with the digits that the search was asked for.
  if formula?.isSome && (← rational? value).isSome &&
      (← renderTerm value).length ≤ maxFraction then return exact
  if (value.find? (·.isConstOf ``FloatLib.Numerics.ndtri)).isSome then
    return exact.withDigits <| ← optionalDigits do
      let .digits text further ← searchReal law level digits | return none
      return some (text, further)
  return exact.withDigits <| ← certifiedDigits? value digits
    (← mkAppM ``IsLeast.csInf_eq #[proof]) ``CAS.Continuum.DigitsEval.eval_sound

/-- Run `#cas [quantile X ~ law] p`. -/
def logQuantile (ref : Syntax) (digits : ℕ) (declarations : Array Expectation.Declaration)
    (assumptions : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  if maxDigits < digits then throwErrorAt ref "quantile: at most {maxDigits} digits"
  let question : Question := {
    command := "quantile", sample := "(19/20)", sides := #[input], kind := fun _ ↦ .real
    elaborate := fun _ parameters random ↦ do
      if (← parseWithLeading input []).names.contains random then
        throwError "the level is a number between 0 and 1, and it contains the random variable"
      realTermOver parameters input
    answer := fun unmet law level random ↦ answer unmet law level random digits }
  question.log ref declarations assumptions input

end CAS.Command.Quantile

namespace CAS.Command

open Lean Elab Command

/-- `#cas [quantile X ~ law] p` gives the quantile of a law at the level `p`, the least number `x`
with `p ≤ P(X ≤ x)`: a formula where one is known, and certified digits when there are no
parameters. The laws and the assumptions are those of `#cas [probability X ~ law] event`.

## Theorem
For a formula, a law on the integers and an exact number from the search the report proves
`IsLeast {y | p ≤ μ.real (Set.Iic y)} x` for the measure `μ` of Mathlib, and the same with
`P.real {ω | X ω ≤ y}` for every random variable `X` with this law. The digits are bounds of
`sInf {y | p ≤ μ.real (Set.Iic y)}`. For a law without a formula they follow from two values of the
distribution function, one below the level and one not below it, and the report shows these two
inequalities as well. The exact number from the search is one at which the distribution function is
the level, with smaller values at all smaller numbers (`CAS.Probability.IncreasesTo`), such as `1/2`
for `Beta 2 2` at the level `1/2`. Without the second property such a number can be larger than the
quantile, and the report has digits.

## Conditions and limits
The level satisfies `0 < p` and `p < 1`. `Normal`, `Exponential`, `Uniform` and `Pareto` have
formulas, where `ndtri` is the inverse of the standard normal distribution function
(`FloatLib.Numerics.ndtri`). For `Gamma`, `ChiSquared` and `Beta` and for the laws on `ℕ` and `ℤ`
the parameters and the level are numbers, with the limits of the mode `probability` for digits.
Quantiles of `Bernoulli` are not computed. A theorem `CAS.Probability.HasQuantile μ p x` with the
attribute `cas_law` adds a formula.

## Options
`(digits := d)` gives `d` significant digits, 10 by default and at most 100.

## Examples
```lean
#cas [quantile X ~ Normal 0 1] 0.975
```
```output
Output (quantile): ndtri(39/40)
Digits: 1.959963984
```
```lean
#cas [quantile X ~ Exponential r] 1/2
```
```output
Output (quantile): log(2)/r
Conditions: 0 < r
```
```lean
#cas [quantile N ~ Poisson 3] 0.95
```
```output
Output (quantile): 6
```

## In a proof
```lean
open MeasureTheory ProbabilityTheory in
theorem quantile_normal :
    |sInf {y | 0.975 ≤ (gaussianReal 0 1).real (Set.Iic y)} - 1.96| < 1 / 10 ^ 4 := by
  cas
```
`cas` proves statements `IsLeast {y | p ≤ μ.real (Set.Iic y)} x`, and equations and inequalities
with the infimum of such a set for a law on `ℝ`.

## See also
Mathematica `Quantile` and `InverseCDF`, SymPy `quantile`. The mode `probability` for the value of
the distribution function.

## Possible issues
```lean
#cas [quantile X ~ Gamma a r] p
```
```output
quantile: no closed form of the quantile is known for the law
```
With numbers for the parameters the digits are computed.
```lean
#cas [quantile X ~ Normal 0 1] 1
```
```output
quantile: the formula needs 1 < 1, which is false here
```
A normal variable has no largest value.
-/
syntax (name := casQuantileCommand)
  "#cas" optConfig "[" &"quantile" casRandomPart,+ "]" term : command

elab_rules : command
  | `(#cas $cfg:optConfig [quantile $parts,*] $input:term) => do
      let (declarations, assumptions) ← readParts "quantile" parts.getElems
      Quantile.logQuantile (← getRef) (← parseDigitsOption "quantile" cfg 10)
        declarations assumptions input

end CAS.Command
