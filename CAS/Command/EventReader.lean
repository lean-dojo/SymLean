/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ExpectationSolver
public meta import CAS.Command.ExpectationSolver

/-!
# Events of one random variable

An event such as `|X - m| ≥ 2 ∨ X = 0` is a proposition `p x` about the value `x` of a variable. The
reader solves its comparisons for `x`, sorts the ends, and writes the event as a union of disjoint
half-open intervals. For a law without atoms on the real numbers this is meant up to the ends, which
are finitely many points. For the natural numbers and the integers it is exact.

## Main definitions

* `Space`: the numbers over which a law is a measure.
* `Event`: the intervals of an event with the proof of the equivalence.
* `readEvent`: the reader.
-/

@[expose] public section

namespace CAS.Command.Probability

variable {a b α t x : ℝ}

/-- The inequality `a < b` is `t < x` when `b - a` is a positive multiple of `x - t`. -/
theorem lt_iff_of_pos (hα : 0 < α) (h : b - a = α * (x - t)) : a < b ↔ t < x := by
  rw [← sub_pos, h, mul_pos_iff_of_pos_left hα, sub_pos]

/-- The inequality `a < b` is `x < t` when `b - a` is a negative multiple of `x - t`. -/
theorem lt_iff_of_neg (hα : α < 0) (h : b - a = α * (x - t)) : a < b ↔ x < t := by
  rw [← sub_pos, h, ← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.mpr hα), neg_sub, sub_pos]

/-- The inequality `a ≤ b` is `t ≤ x` when `b - a` is a positive multiple of `x - t`. -/
theorem le_iff_of_pos (hα : 0 < α) (h : b - a = α * (x - t)) : a ≤ b ↔ t ≤ x := by
  rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left hα, sub_nonneg]

/-- The inequality `a ≤ b` is `x ≤ t` when `b - a` is a negative multiple of `x - t`. -/
theorem le_iff_of_neg (hα : α < 0) (h : b - a = α * (x - t)) : a ≤ b ↔ x ≤ t := by
  rw [← sub_nonneg, h, ← neg_mul_neg, mul_nonneg_iff_of_pos_left (neg_pos.mpr hα), neg_sub,
    sub_nonneg]

/-- The equation `a = b` is `x = t` when `b - a` is a nonzero multiple of `x - t`. -/
theorem eq_iff_of_ne (hα : α ≠ 0) (h : b - a = α * (x - t)) : a = b ↔ x = t := by
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero, or_iff_right hα, sub_eq_zero]

/-- For `0 ≤ a`, the square of `b` is greater than `a` exactly when `b` is outside `[-√a, √a]`. -/
theorem lt_sq_iff {a : ℝ} (b : ℝ) (ha : 0 ≤ a) : a < b ^ 2 ↔ b < -√a ∨ √a < b := by
  rw [← not_le, Real.sq_le ha, not_and_or, not_le, not_le]

/-- The square of `b` is at least `a` exactly when `b ≤ -√a` or `√a ≤ b`, for every real `a`. -/
theorem le_sq_iff (a b : ℝ) : a ≤ b ^ 2 ↔ b ≤ -√a ∨ √a ≤ b := by
  rw [← not_lt, Real.sq_lt, not_and_or, not_lt, not_lt]

end CAS.Command.Probability

end

public meta section

namespace CAS.Command.Probability

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Algebra (RatFun)
open CAS.Command.Expectation

/-! ## Linear forms -/

/-- The numbers over which a law is a measure. -/
inductive Space where
  /-- The real numbers. -/
  | real
  /-- The natural numbers. -/
  | natural
  /-- The integers. -/
  | integer
  deriving BEq, Inhabited

/-- The type of the numbers. -/
def Space.type : Space → Lean.Expr
  | .real => mkConst ``Real
  | .natural => mkConst ``Nat
  | .integer => mkConst ``Int

/-- The space of a law. -/
def spaceOf (law : Lean.Expr) : MetaM Space := do
  let some space := (← whnfR (← inferType law)).getAppArgs[0]? | throwError "expected a measure"
  if space.isConstOf ``Real then return .real
  if space.isConstOf ``Nat then return .natural
  if space.isConstOf ``Int then return .integer
  throwError "a law is a measure on ℝ, ℕ or ℤ, and this one is on {space}"

/-- A linear form `slope * x + rest` over `N` atoms. -/
private structure Linear (N : ℕ) where
  /-- The factor of the variable. -/
  slope : RatFun N
  /-- The rest. -/
  rest : RatFun N

/-- Read a term as a linear form in the atom `0`. -/
private def linear? {N : ℕ} (reading : Verified.Expr ℕ) : Option (Linear N) := do
  let r := (← ratFun? (Ideal.overAtoms N reading)).reduce
  let x ← (List.finRange N).head?
  guard (r.den.all fun (_, m) ↦ m x = 0)
  guard (r.num.all fun (_, m) ↦ m x ≤ 1)
  let (rest, slope) := r.num.partition fun (_, m) ↦ m x = 0
  let slope : MvPoly N := slope.map fun (c, m) ↦ (c, fun i ↦ if i = x then 0 else m i)
  return ⟨(RatFun.mk slope r.den).reduce, (RatFun.mk rest r.den).reduce⟩

/-- The constant of a rational function. -/
private def constant? {N : ℕ} (r : RatFun N) : Option ℚ := do
  return (← Algebra.constValue? r.num) / (← Algebra.constValue? r.den)

/-- Read the casts between number types, which respect the arithmetic. -/
private partial def readCasts (e : Lean.Expr) : AtomM (Option (Verified.Expr ℕ)) := do
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) => some <$> readRational readCasts a
  | (``HSub.hSub, #[type, _, _, _, _, _]) =>
      if type.isConstOf ``Nat then
        throwError "{← renderTerm e} is a difference of natural numbers, which is never \
          negative; write it for integers"
      return none
  | (``HDiv.hDiv, #[type, _, _, _, _, _]) =>
      unless type.isConstOf ``Real do
        throwError "{← renderTerm e} is a rounded quotient of integers; multiply the comparison by \
          the denominator"
      return none
  | _ => return none

/-! ## Events -/

/-- An end of an interval. -/
structure End where
  /-- The number. -/
  term : Lean.Expr
  /-- Its value when it is rational. -/
  value? : Option ℚ
  deriving Inhabited

/-- The logical form of an event. -/
inductive Shape where
  /-- `x < t`, for the end with this index. -/
  | less (i : ℕ)
  /-- `t ≤ x`. -/
  | atLeast (i : ℕ)
  /-- A constant. -/
  | const (value : Bool)
  /-- Both. -/
  | and (p q : Shape)
  /-- One of two. -/
  | or (p q : Shape)
  /-- Not. -/
  | not (p : Shape)
  deriving Inhabited

/-- The truth of an event between the ends: `isBelow i` says that the numbers are below the end
`i`. -/
def Shape.holds (isBelow : ℕ → Bool) : Shape → Bool
  | .less i => isBelow i
  | .atLeast i => !isBelow i
  | .const value => value
  | .and p q => p.holds isBelow && q.holds isBelow
  | .or p q => p.holds isBelow || q.holds isBelow
  | .not p => !p.holds isBelow

/-- Rename the ends. -/
def Shape.map (f : ℕ → ℕ) : Shape → Shape
  | .less i => .less (f i)
  | .atLeast i => .atLeast (f i)
  | .const value => .const value
  | .and p q => .and (p.map f) (q.map f)
  | .or p q => .or (p.map f) (q.map f)
  | .not p => .not (p.map f)

/-- The state of the reader: the ends, and the equivalences for the comparisons. -/
structure Reading where
  /-- The ends in the order of their appearance. -/
  ends : Array End := #[]
  /-- Proofs of equivalences and inequalities. -/
  facts : Array Lean.Expr := #[]

/-- The monad of the reader. -/
abbrev EventM := StateRefT Reading MetaM

/-- The index of an end. -/
private def addEnd (e : End) : EventM ℕ := do
  let ends := (← get).ends
  for h : i in [0:ends.size] do
    if e.value?.isSome && ends[i].value? == e.value? then return i
    if ← withReducible <| isDefEq ends[i].term e.term then return i
  modify fun s ↦ { s with ends := s.ends.push e }
  return ends.size

/-- Record a fact. -/
private def addFact (proof : Lean.Expr) : EventM Unit :=
  modify fun s ↦ { s with facts := s.facts.push proof }

/-- A comparison. -/
private inductive Relation where
  | lt | le | eq

/-- The linear form of `b - a` in `x`, with its atoms. -/
private def difference (space : Space) (x a b : Lean.Expr) :
    MetaM ((N : ℕ) × Linear N × Array Lean.Expr) := do
  let (reading, atoms) ← ((do
    discard <| atom x
    return Verified.Expr.sub (← readRational readCasts b) (← readRational readCasts a) :
      AtomM _).run #[])
  let refuse {α : Type} : MetaM α := do
    let others := if space == .real then "squares, exponentials and absolute values are read"
      else "absolute values are read for a law on the integers"
    throwError "the comparison of{indentExpr a}\nwith{indentExpr b}\nis not linear in the \
      variable, and besides only {others}"
  if (atoms.extract 1).any (x.occurs ·) then refuse
  let some form := linear? (N := atoms.size) reading | refuse
  return ⟨atoms.size, form, atoms⟩

/-- Solve a comparison of real numbers for `x`. -/
private def solveReal (unmet : Unmet) (x a b : Lean.Expr) (relation : Relation) :
    EventM Shape := do
  let ⟨_, form, atoms⟩ ← difference .real x a b
  if form.slope.num.isEmpty then
    -- The comparison does not depend on the variable.
    let statement ← match relation with
      | .lt => mkAppM ``LT.lt #[a, b]
      | .le => mkAppM ``LE.le #[a, b]
      | .eq => mkEq a b
    if let some proof ← prove? statement (← signTactic) then
      addFact proof
      return .const true
    if let some proof ← prove? (mkNot statement) (← `(tactic| first
        | (norm_num; done) | (push Not; first | positivity | linarith) | (intro h; linarith))) then
      addFact proof
      return .const false
    throwError "whether {← renderProp statement} holds is not known"
  let ratio := (form.rest.neg.div form.slope).reduce
  let t ← ratFunTerm atoms ratio
  let slope ← ratFunTerm atoms form.slope
  let zero ← realNumeral 0
  let positive? : Option (Bool × Lean.Expr) ← match constant? form.slope with
    | some c => do
        let statement ← if 0 < c then mkAppM ``LT.lt #[zero, slope]
          else mkAppM ``LT.lt #[slope, zero]
        pure ((← prove? statement (← signTactic)).map (decide (0 < c), ·))
    | none => do
        if let some proof ← prove? (← mkAppM ``LT.lt #[zero, slope]) (← signTactic) then
          pure (some (true, proof))
        else if let some proof ← prove? (← mkAppM ``LT.lt #[slope, zero]) (← signTactic) then
          pure (some (false, proof))
        else pure none
  let (positive, sign) : Bool × Lean.Expr ← match positive? with
    | some found => pure found
    | none =>
        -- Positive parameters are the usual ones.
        let negative := (form.slope.num ++ form.slope.den).foldl (fun s (c, _) ↦ s != (c < 0)) false
        let some proof ← require? unmet (← if negative then mkAppM ``LT.lt #[slope, zero]
            else mkAppM ``LT.lt #[zero, slope])
          | throwError "conditions are missing"
        pure (!negative, proof)
  let equation ← proveRational unmet (← mkAppM ``HSub.hSub #[b, a])
    (← mkAppM ``HMul.hMul #[slope, ← mkAppM ``HSub.hSub #[x, t]])
  let i ← addEnd { term := t, value? := constant? ratio }
  let theoremName := match relation, positive with
    | .lt, true => ``lt_iff_of_pos
    | .lt, false => ``lt_iff_of_neg
    | .le, true => ``le_iff_of_pos
    | .le, false => ``le_iff_of_neg
    | .eq, _ => ``eq_iff_of_ne
  let sign ← if let .eq := relation then
      if positive then mkAppM ``ne_of_gt #[sign] else mkAppM ``ne_of_lt #[sign]
    else pure sign
  addFact (← mkAppM theoremName #[sign, equation])
  if let .eq := relation then return .const false
  return if positive then .atLeast i else .less i

/-- A term of the space `space` for a polynomial with integer coefficients, in terms of natural
numbers and integers. -/
private def integerTerm {N : ℕ} (space : Space) (atoms : Array Lean.Expr) (p : MvPoly N) :
    MetaM Lean.Expr := do
  let type := space.type
  let p := mvNormalize p
  let numeral (k : ℕ) : MetaM Lean.Expr := mkNumeral type k
  let monomial (c : ℚ) (m : MvMonomial N) : MetaM Lean.Expr := do
    unless c.den = 1 do throwError "an end of the event is not an integer"
    let mut factors := #[]
    for i in List.finRange N do
      if m i = 0 then continue
      let base := atoms[i.val]!
      let base ← if space == .integer && (← inferType base).isConstOf ``Nat then
          mkAppOptM ``Nat.cast #[type, none, base]
        else if (← inferType base) == type then pure base
        else throwError "the end {base} of the event is not of the type {type}"
      factors := factors.push
        (← if m i = 1 then pure base else mkAppM ``HPow.hPow #[base, mkNatLit (m i)])
    if c.num.natAbs != 1 || factors.isEmpty then
      factors := #[← numeral c.num.natAbs] ++ factors
    (factors.extract 1).foldlM (fun a b ↦ mkAppM ``HMul.hMul #[a, b]) factors[0]!
  let (positive, negative) := p.partition fun (c, _) ↦ 0 < c
  if space == .natural && !negative.isEmpty then
    if positive.isEmpty then return ← numeral 0
    throwError "an end of the event, {← mkAppM ``HSub.hSub #[← sum numeral monomial positive,
      ← sum numeral monomial negative]}, can be a negative number"
  let first ← sum numeral monomial positive
  if negative.isEmpty then return first
  if positive.isEmpty then return ← mkAppM ``Neg.neg #[← sum numeral monomial negative]
  mkAppM ``HSub.hSub #[first, ← sum numeral monomial negative]
where
  /-- The sum of the terms of a polynomial. -/
  sum (numeral : ℕ → MetaM Lean.Expr) (monomial : ℚ → MvMonomial N → MetaM Lean.Expr)
      (p : MvPoly N) : MetaM Lean.Expr := do
    -- The constants come last.
    let (constants, others) := p.partition fun (_, m) ↦ (List.finRange N).all (m · = 0)
    match others ++ constants with
    | [] => numeral 0
    | (c, m) :: rest => rest.foldlM (init := ← monomial c m) fun e (c, m) ↦ do
        mkAppM ``HAdd.hAdd #[e, ← monomial c m]

/-- The least integer that is at least `-rest / slope`, or larger than that, as an end. The rest has
the constant denominator `den`. -/
private def integerEnd {N : ℕ} (space : Space) (atoms : Array Lean.Expr) (rest : RatFun N)
    (slope den : ℚ) (strict : Bool) : EventM ℕ := do
  if let some c := constant? rest then
    let q := -c / slope
    let q : ℤ := if strict then ⌊q⌋ + 1 else ⌈q⌉
    let q := if space == .natural then max q 0 else q
    let term ← mkNumeral space.type q.natAbs
    let term ← if q < 0 then mkAppM ``Neg.neg #[term] else pure term
    return ← addEnd { term, value? := some q }
  unless |slope| = 1 do
    throwError "the factor of the variable in a comparison is {slope}, and an end of the event \
      depends on a parameter"
  let p := Algebra.scalePoly (-1 / (den * slope)) rest.num
  let p := if strict then mvNormalize (p ++ [(1, fun _ ↦ 0)]) else p
  addEnd { term := ← integerTerm space atoms p, value? := none }

/-- Solve a comparison of integers for `x`. -/
private def solveInteger (space : Space) (x a b : Lean.Expr) (relation : Relation) :
    EventM Shape := do
  let ⟨_, form, atoms⟩ ← difference space x a b
  let some slope := constant? form.slope
    | if form.slope.num.isEmpty then
        throwError "a comparison in the event does not depend on the variable"
      throwError "the factor of the variable in a comparison is not a number"
  if slope = 0 then throwError "a comparison in the event does not depend on the variable"
  unless form.rest.isPoly do throwError "a comparison in the event is not between integers"
  let some den := Algebra.constValue? form.rest.den | throwError "internal error"
  let endOf := integerEnd space atoms form.rest slope den
  match relation, decide (0 < slope) with
  | .lt, true => return .atLeast (← endOf true)
  | .lt, false => return .less (← endOf false)
  | .le, true => return .atLeast (← endOf false)
  | .le, false => return .less (← endOf true)
  | .eq, _ =>
      if let some c := constant? form.rest then
        let q := -c / slope
        unless q.den = 1 && (space == .integer || 0 ≤ q) do return .const false
      return .and (.atLeast (← endOf false)) (.less (← endOf true))

/-- The term in an absolute value on one side of a comparison, when it contains `x`. -/
private def absolute? (x e : Lean.Expr) : Option Lean.Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``abs, #[_, _, _, a]) => if x.occurs a then some a else none
  | _ => none

/-- The theorems for an exponential. Its comparison is their right side. -/
private def exponentialRules : List Name :=
  [``Real.lt_log_iff_exp_lt, ``Real.le_log_iff_exp_le, ``Real.log_lt_iff_lt_exp,
    ``Real.log_le_iff_le_exp]

/-- The theorem that solves a comparison of a square or an exponential of a real number with a
constant. -/
private def inverse? (space : Space) (x a b : Lean.Expr) (strict : Bool) : Option Name := do
  guard (space == .real)
  let (varying, onLeft) ← if x.occurs a then
      if x.occurs b then none else some (a, true)
    else some (b, false)
  match varying.consumeMData.getAppFnArgs with
  | (``HPow.hPow, #[_, _, _, _, _, k]) =>
      guard (k.nat? = some 2)
      return match onLeft, strict with
        | true, true => ``Real.sq_lt
        | true, false => ``Real.sq_le
        | false, true => ``lt_sq_iff
        | false, false => ``le_sq_iff
  | (``Real.exp, _) =>
      return match onLeft, strict with
        | true, true => ``Real.lt_log_iff_exp_lt
        | true, false => ``Real.le_log_iff_exp_le
        | false, true => ``Real.log_lt_iff_lt_exp
        | false, false => ``Real.log_le_iff_le_exp
  | _ => none

/-- Read a proposition about `x`: the ends of its comparisons, with their solutions, and its logical
form. -/
partial def readShape (unmet : Unmet) (space : Space) (x p : Lean.Expr) : EventM Shape := do
  let p := (← instantiateMVars p).consumeMData
  let again := readShape unmet space x
  let solve (a b : Lean.Expr) (relation : Relation) : EventM Shape :=
    if space == .real then solveReal unmet x a b relation else solveInteger space x a b relation
  match p.getAppFnArgs with
  | (``True, _) => return .const true
  | (``False, _) => return .const false
  | (``And, #[p, q]) => return .and (← again p) (← again q)
  | (``Or, #[p, q]) => return .or (← again p) (← again q)
  | (``Not, #[p]) => return .not (← again p)
  | (``GT.gt, #[_, _, a, b]) => again (← mkAppM ``LT.lt #[b, a])
  | (``GE.ge, #[_, _, a, b]) => again (← mkAppM ``LE.le #[b, a])
  | (``Ne, #[_, a, b]) => return .not (← again (← mkEq a b))
  | (``Eq, #[_, a, b]) => solve a b .eq
  | (``LT.lt, #[_, _, a, b]) =>
      match absolute? x a, absolute? x b with
      | some a, none => throughAbs ``abs_lt a b again
      | none, some b => throughAbs ``lt_abs a b again
      | _, _ => match inverse? space x a b true with
        | some rule => throughInverse rule p a b again
        | none => solve a b .lt
  | (``LE.le, #[_, _, a, b]) =>
      match absolute? x a, absolute? x b with
      | some a, none => throughAbs ``abs_le a b again
      | none, some b => throughAbs ``le_abs a b again
      | _, _ => match inverse? space x a b false with
        | some rule => throughInverse rule p a b again
        | none => solve a b .le
  | _ => throwError "the event is built from comparisons, ∧, ∨ and ¬, and this part is not:\
      {indentExpr p}"
where
  /-- Rewrite a comparison with an absolute value. -/
  throughAbs (rule : Name) (a b : Lean.Expr) (again : Lean.Expr → EventM Shape) :
      EventM Shape := do
    through rule (← match rule with
      | ``abs_lt => do mkAppM ``LT.lt #[← mkAppM ``abs #[a], b]
      | ``abs_le => do mkAppM ``LE.le #[← mkAppM ``abs #[a], b]
      | ``lt_abs => do mkAppM ``LT.lt #[a, ← mkAppM ``abs #[b]]
      | _ => do mkAppM ``LE.le #[a, ← mkAppM ``abs #[b]]) again
  /-- Solve a comparison of a square or an exponential with a constant, which decides it when it is
  negative. -/
  throughInverse (rule : Name) (p a b : Lean.Expr) (again : Lean.Expr → EventM Shape) :
      EventM Shape := do
    let onLeft := x.occurs a
    let (varying, constant) := if onLeft then (a, b) else (b, a)
    let zero ← realNumeral 0
    let isSquare := varying.isAppOf ``HPow.hPow
    let some sign ← prove? (← mkAppM (if isSquare then ``LT.lt else ``LE.le) #[constant, zero])
        (← signTactic) | through rule p again
    let positive ← if isSquare then mkAppM ``sq_nonneg #[varying.getAppArgs[4]!]
      else mkAppM ``Real.exp_pos #[varying.getAppArgs[0]!]
    let tactic ← `(tactic| (try intro h) <;> linarith)
    let some proof ← prove? (if onLeft then mkNot p else p) tactic #[sign, positive]
      | throwError "internal error: a sign"
    addFact proof
    return .const !onLeft
  /-- Rewrite the comparison `wanted` with an equivalence `rule`. -/
  through (rule : Name) (wanted : Lean.Expr) (again : Lean.Expr → EventM Shape) :
      EventM Shape := do
    let value ← mkConstWithFreshMVarLevels rule
    let (arguments, _, conclusion) ← forallMetaTelescope (← inferType value)
    let some (left, right) := conclusion.iff? | throwError "internal error: an equivalence"
    let reversed := exponentialRules.contains rule
    unless ← isDefEq (if reversed then right else left) wanted do
      throwError "internal error: a comparison"
    for argument in arguments do
      unless ← argument.mvarId!.isAssigned do
        let type ← instantiateMVars (← inferType argument)
        if (← isClass? type).isSome then argument.mvarId!.assign (← synthInstance type)
        else
          let some proof ← require? unmet type | throwError "conditions are missing"
          argument.mvarId!.assign proof
    let proof ← instantiateMVars (mkAppN value arguments)
    let proof ← if reversed then mkAppM ``Iff.symm #[proof] else pure proof
    let some (_, right) := (← instantiateMVars (← inferType proof)).iff?
      | throwError "internal error: an equivalence"
    addFact proof
    let before := (← get).ends.size
    let shape ← again right
    let (lower, upper) ← match shape with
      | .and (.atLeast i) (.less j) | .and (.less j) (.atLeast i) => pure (i, j)
      | .or (.less i) (.atLeast j) | .or (.atLeast j) (.less i) => pure (i, j)
      | _ => return shape
    -- The ends in the order for a positive bound.
    if upper < lower && before ≤ upper then
      modify fun s ↦ { s with ends := s.ends.swapIfInBounds lower upper }
      return shape.map fun i ↦ if i = lower then upper else if i = upper then lower else i
    return shape

/-! ## Intervals -/

/-- A half-open interval between two ends, without an end when it does not stop there. -/
structure Piece where
  /-- The left end, which belongs to the interval. -/
  lower? : Option End
  /-- The right end, which does not. -/
  upper? : Option End
  deriving Inhabited

/-- The set of the numbers of an interval. -/
def Piece.toSet (piece : Piece) (space : Space) : MetaM Lean.Expr :=
  match piece.lower?, piece.upper? with
  | none, none => mkAppOptM ``Set.univ #[space.type]
  | some a, none => mkAppM ``Set.Ici #[a.term]
  | none, some b => mkAppM ``Set.Iio #[b.term]
  | some a, some b => mkAppM ``Set.Ico #[a.term, b.term]

/-- An event as a union of intervals. -/
structure Event where
  /-- The intervals from left to right. -/
  pieces : Array Piece
  /-- Their union, nested to the right. -/
  set : Lean.Expr
  /-- The finite set off which the event agrees with the union. -/
  exceptions : Lean.Expr
  /-- The proof of `∀ x ∉ exceptions, p x ↔ x ∈ set`, or without the condition for integers. -/
  agree : Lean.Expr
  /-- The ends of the comparisons. -/
  ends : Array Lean.Expr
  /-- The proofs of `a ≤ b` for neighbouring ends. -/
  orders : Array Lean.Expr
  deriving Inhabited

/-- A proof of `a ≤ b`, also for real constants. -/
def proveOrder? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let statement ← mkAppM ``LE.le #[a, b]
  if let some proof ← prove? statement (← `(tactic| first
      | (norm_num; done) | linarith | positivity | lia)) then return some proof
  if (← inferType a).isConstOf ``Real then
    -- The sign of the difference with its factors apart.
    let condition ← tidyCondition statement
    unless condition == statement do
      if let some sign ← prove? condition (← signTactic) then
        if let some proof ← prove? statement (← `(tactic| linarith)) #[sign] then return some proof
  unless a.hasFVar || b.hasFVar do
    if let some proof ← prove? statement (← `(tactic| cas)) then return some proof
  return none

/-- Sort the ends, with proofs of the inequalities between neighbours. An order that does not follow
from the hypotheses is recorded in `unmet`. -/
private def sortEnds (unmet : Unmet) (ends : Array End) :
    MetaM (Array ℕ × Array Lean.Expr) := do
  let mut order : Array ℕ := #[]
  for h : i in [0:ends.size] do
    let mut position := order.size
    for h : j in [0:order.size] do
      let other := ends[order[j]]!
      let before : Bool ← match ends[i].value?, other.value? with
        | some a, some b => pure (a < b)
        | _, _ =>
            if (← proveOrder? other.term ends[i].term).isSome then pure false
            else pure (← proveOrder? ends[i].term other.term).isSome
      if before then
        position := j
        break
    order := order.insertIdx! position i
  let mut proofs := #[]
  for h : j in [0:order.size - 1] do
    let (a, b) := (ends[order[j]!]!.term, ends[order[j + 1]!]!.term)
    let proof ← match ← proveOrder? a b with
      | some proof => pure proof
      | none => do
          let some proof ← require? unmet (← mkAppM ``LE.le #[a, b])
            | throwError "conditions are missing"
          pure proof
    proofs := proofs.push proof
  return (order, proofs)

/-- Write `a ≥ b`, `a > b` and `a ≠ b` in a term as `b ≤ a`, `b < a` and `¬ a = b`. -/
private def plainRelations (e : Lean.Expr) : Lean.Expr :=
  e.replace fun e ↦ match e with
    | .app (.app (.app (.app (.const ``GE.ge us) type) inst) a) b =>
        some (mkApp4 (.const ``LE.le us) type inst b a)
    | .app (.app (.app (.app (.const ``GT.gt us) type) inst) a) b =>
        some (mkApp4 (.const ``LT.lt us) type inst b a)
    | .app (.app (.app (.const ``Ne us) type) a) b =>
        some (mkNot (mkApp3 (.const ``Eq us) type a b))
    | _ => none

/-- Prove `goal` from `facts` with a tactic for which the terms `terms` are variables, and then also
the propositions that `isOpaque` selects from the facts. A statement about the order of the ends
does not depend on the numbers. -/
def proveAbstractly (terms : Array Lean.Expr) (isOpaque : Array Lean.Expr → Array Lean.Expr)
    (facts : Array Lean.Expr) (goal : Lean.Expr) (tactic : TSyntax `tactic)
    (failure : MessageData) : MetaM Lean.Expr := do
  -- A term may contain another one, so the deeper terms are first. The instances of the order may
  -- differ between the facts.
  let abstracted (terms xs : Array Lean.Expr) (e : Lean.Expr) : MetaM Lean.Expr := do
    let pairs := (terms.zip xs).qsort fun a b ↦ b.1.approxDepth < a.1.approxDepth
    pairs.foldlM (init := e) fun e (t, x) ↦ do
      return (← withReducibleAndInstances (kabstract e t)).instantiate1 x
  let over (terms : Array Lean.Expr) (k : Array Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    withLocalDeclsD (← terms.mapM fun t ↦ return (`t, fun _ ↦ inferType t)) k
  let wanted ← instantiateMVars goal
  let goal := plainRelations wanted
  let types ← facts.mapM fun fact ↦ do
    return plainRelations (← instantiateMVars (← inferType fact))
  over terms fun xs ↦ do
    let types ← types.mapM (abstracted terms xs)
    let goal ← abstracted terms xs goal
    let propositions := isOpaque types
    let general ← over propositions fun ps ↦ do
      let types ← types.mapM fun type ↦ return (`h, ← abstracted propositions ps type)
      withLocalDeclsDND types fun hypotheses ↦ do
        let goal ← abstracted propositions ps goal
        mkLambdaFVars (ps ++ hypotheses) (← Stability.proveFrom #[] goal tactic failure)
    let general ← mkLambdaFVars xs (mkAppN general propositions)
    mkExpectedTypeHint (mkAppN (general.beta terms) facts) wanted

/-- The comparisons that the facts of the reader solve, and the constant ones. Comparisons of two
variables stay. -/
private def solvedComparisons (facts : Array Lean.Expr) : Array Lean.Expr :=
  facts.foldl (init := #[]) fun found fact ↦
    let p := match fact.iff?, fact with
      | some (p, _), _ => p
      | _, .forallE _ p (.const ``False _) _ => p
      | _, _ => fact.not?.getD fact
    let isOrder := (p.isAppOf ``LT.lt || p.isAppOf ``LE.le || p.isAppOf ``Eq) &&
      p.appArg!.isFVar && p.appFn!.appArg!.isFVar
    if isOrder || found.contains p then found else found.push p

/-- Read the event `fun x ↦ p x` as a union of intervals. -/
def readEvent (unmet : Unmet) (space : Space) (event : Lean.Expr) : MetaM Event := do
  withLocalDeclD event.bindingName! space.type fun x ↦ do
    let p := event.beta #[x]
    let (shape, reading) ← (readShape unmet space x p).run {}
    let ends := reading.ends
    let (order, orders) ← sortEnds unmet ends
    let holds (region : ℕ) : Bool :=
      shape.holds fun i ↦ region ≤ (order.idxOf? i).getD 0
    let mut pieces : Array Piece := #[]
    let mut opened : Option (Option End) := none
    -- There is no natural number below 0.
    let start := if space == .natural &&
      (order[0]?.bind fun i ↦ ends[i]?.bind (·.value?)) == some 0 then 1 else 0
    for region in [start:ends.size + 1] do
      let left := if region = start then none else some ends[order[region - 1]!]!
      match opened, holds region with
      | none, true => opened := some left
      | some start, false =>
          pieces := pieces.push { lower? := start, upper? := left }
          opened := none
      | _, _ => pure ()
    if let some start := opened then pieces := pieces.push { lower? := start, upper? := none }
    let setType ← mkAppM ``Set #[space.type]
    let empty ← mkAppOptM ``EmptyCollection.emptyCollection #[setType, none]
    let sets ← pieces.mapM (·.toSet space)
    let set ← match sets.toList.reverse with
      | [] => pure empty
      | last :: rest => rest.foldlM (init := last) fun union s ↦ mkAppM ``Max.max #[s, union]
    let exceptions ← if space == .real then
        ends.foldrM (init := empty) fun e set ↦
          mkAppOptM ``Insert.insert #[none, setType, none, e.term, set]
      else pure empty
    let goal ← mkAppM ``Iff #[p, ← mkAppM ``Membership.mem #[set, x]]
    let facts := reading.facts ++ orders
    let failure := m!"the event was not recognized as the union of intervals{indentExpr set}"
    let agree ← if space == .real then do
        let outside := mkNot (← mkAppM ``Membership.mem #[exceptions, x])
        withLocalDeclD `hx outside fun hx ↦ do
          let comparisons := solvedComparisons ∘ (·.pop)
          let proof ← proveAbstractly (ends.map (·.term)) comparisons (facts.push hx) goal
            (← `(tactic|
            (simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, Set.mem_union, Set.mem_Iio,
               Set.mem_Ici, Set.mem_Ico, Set.mem_univ, or_false, not_or, not_false_eq_true,
               ne_eq] at *) <;> grind)) failure
          mkLambdaFVars #[x, hx] proof
      else do
        let proof ← Stability.proveFrom orders goal (← `(tactic|
          (simp only [Set.mem_empty_iff_false, Set.mem_union, Set.mem_Iio, Set.mem_Ici, Set.mem_Ico,
             Set.mem_univ, abs_lt, abs_le, lt_abs, le_abs, ge_iff_le, gt_iff_lt, iff_true]) <;>
            first | lia | (norm_cast <;> lia))) failure
        mkLambdaFVars #[x] proof
    return { pieces, set, exceptions, agree, ends := ends.map (·.term), orders }

end CAS.Command.Probability
