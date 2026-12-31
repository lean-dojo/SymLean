/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteIntegral
public import CAS.Command.EventReader
public meta import CAS.Command.DefiniteIntegral
public meta import CAS.Command.EventReader

/-!
# Functions that are given in pieces

A function with `if … then … else …`, `|u|`, `max u v` or `min u v` has one formula without these on
each of finitely many intervals. `piecesOf` finds the intervals inside of a given one and the
formulas, and proves the equations. A condition is a comparison that `readShape` solves, or one of a
sine or cosine of a linear function with `0`, such as in `|sin x|`.

## Main definitions

* `Piece`: an open interval with a formula and the proof that the function is equal to it there.
* `piecesOf`: the pieces of a function on an interval.
-/

@[expose] public section

namespace CAS.Command.Piecewise

open Real

/-- The sine is positive between `2 * j * π` and `(2 * j + 1) * π`. The argument `v` is given by its
distances from the two ends, with the slope `c`. -/
theorem sin_pos_of_mem {v c a b y : ℝ} {j : ℤ} (hc : 0 < c) (ha : a < y) (hb : y < b)
    (h₁ : v - 2 * j * π = c * (y - a)) (h₂ : (2 * j + 1) * π - v = c * (b - y)) : 0 < sin v := by
  rw [← sin_sub_int_mul_two_pi v j]
  have h₁' := mul_pos hc (sub_pos.mpr ha)
  have h₂' := mul_pos hc (sub_pos.mpr hb)
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The sine is negative between `(2 * j - 1) * π` and `2 * j * π`. -/
theorem sin_neg_of_mem {v c a b y : ℝ} {j : ℤ} (hc : 0 < c) (ha : a < y) (hb : y < b)
    (h₁ : v - (2 * j - 1) * π = c * (y - a)) (h₂ : 2 * j * π - v = c * (b - y)) : sin v < 0 := by
  have := sin_pos_of_mem (v := -v) (j := -j) (a := -b) (b := -a) (y := -y) hc
    (neg_lt_neg hb) (neg_lt_neg ha) (by push_cast; linarith) (by push_cast; linarith)
  rwa [sin_neg, neg_pos] at this

/-- The sign of the cosine from the one of the sine with another phase. -/
theorem cos_pos_of_sin {v : ℝ} (h : 0 < sin (v + π / 2)) : 0 < cos v := by
  rwa [sin_add_pi_div_two] at h

/-- The sign of a cosine from that of a shifted sine, for negative values. -/
theorem cos_neg_of_sin {v : ℝ} (h : sin (v + π / 2) < 0) : cos v < 0 := by
  rwa [sin_add_pi_div_two] at h

end CAS.Command.Piecewise

end

public meta section

namespace CAS.Command.Piecewise

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation

/-- An open interval on which a function `f` has one formula. -/
structure Piece where
  /-- The left end. -/
  lower : Lean.Expr
  /-- The right end. -/
  upper : Lean.Expr
  /-- The proof of `lower < upper`. -/
  ordered : Lean.Expr
  /-- The formula, a function. -/
  formula : Lean.Expr
  /-- The proof of `∀ x, lower < x → x < upper → f x = formula x`. -/
  agree : Lean.Expr
  deriving Inhabited

/-- An approximation of a real term without variables. It only tells which statement to prove. -/
private partial def approximation? (e : Lean.Expr) : Option Float :=
  let binary (f : Float → Float → Float) (a b : Lean.Expr) :=
    return f (← approximation? a) (← approximation? b)
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?.map Float.ofNat
  | (``Real.pi, _) => some 3.141592653589793
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => binary (· + ·) a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => binary (· - ·) a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => binary (· * ·) a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => binary (· / ·) a b
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      return (← approximation? a) ^ (Float.ofNat (← n.nat?))
  | (``Neg.neg, #[_, _, a]) => (- ·) <$> approximation? a
  | (``abs, #[_, _, _, a]) => Float.abs <$> approximation? a
  | (``Real.sqrt, #[a]) => Float.sqrt <$> approximation? a
  | (``Real.exp, #[a]) => Float.exp <$> approximation? a
  | (``Real.log, #[a]) => Float.log <$> approximation? a
  | (``Real.sin, #[a]) => Float.sin <$> approximation? a
  | (``Real.cos, #[a]) => Float.cos <$> approximation? a
  | _ => none

/-- Whether a condition without variables is likely to hold, `none` also when the sides of a
comparison are close. -/
private partial def likely? (c : Lean.Expr) : Option Bool := do
  let less (a b : Lean.Expr) : Option Bool := do
    let (u, v) := (← approximation? a, ← approximation? b)
    guard (1e-9 < (u - v).abs)
    return u < v
  match c.consumeMData.getAppFnArgs with
  | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) => less a b
  | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) => less b a
  | (``Eq, #[_, a, b]) => do
      discard <| less a b
      return false
  | (``Ne, #[_, a, b]) => do
      discard <| less a b
      return true
  | (``And, #[p, q]) => return (← likely? p) && (← likely? q)
  | (``Or, #[p, q]) => return (← likely? p) || (← likely? q)
  | (``Not, #[p]) => (! ·) <$> likely? p
  | _ => none

/-- A proof of `a < b`, also for real constants. -/
private def proveLess? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let statement ← mkAppM ``LT.lt #[a, b]
  if let some proof ← prove? statement (← `(tactic| first
      | (norm_num; done)
      | linarith
      | positivity
      | (have := Real.pi_pos; linarith))) then return some proof
  let condition ← tidyCondition statement
  unless condition == statement do
    if let some sign ← prove? condition (← signTactic) then
      if let some proof ← prove? statement (← `(tactic| linarith)) #[sign] then return some proof
  unless a.hasFVar || b.hasFVar do
    if let some proof ← prove? statement (← `(tactic| cas)) then return some proof
  return none

/-- A term that has different formulas, `if c then a else b`, `|u|`, `max u v` or `min u v`, by the
condition that decides which one it is. The result is `none` for other terms. -/
private def condition? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  match e.getAppFnArgs with
  | (``ite, #[_, c, _, _, _]) => return some c
  | (``abs, #[_, _, _, u]) => return some (← mkAppM ``LE.le #[← realNumeral 0, u])
  | (``Max.max, #[_, _, u, v]) | (``Min.min, #[_, _, u, v]) =>
      return some (← mkAppM ``LE.le #[u, v])
  | _ => return none

/-- The formula of the term `e` with the proof of the equation, from a proof of its condition when
`holds`, and otherwise from one of the negation. -/
private def branch (e : Lean.Expr) (holds : Bool) (proof : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let equation ← match e.getAppFnArgs with
    | (``ite, #[type, c, dec, a, b]) =>
        mkAppOptM (if holds then ``ite_eq_left else ``ite_eq_right)
          #[c, dec, proof, type, a, b]
    | (``abs, #[_, _, _, _]) =>
        if holds then mkAppM ``abs_of_nonneg #[proof]
        else mkAppM ``abs_of_neg #[← mkAppM ``lt_of_not_ge #[proof]]
    | (``Max.max, _) =>
        if holds then mkAppM ``max_eq_right #[proof]
        else mkAppM ``max_eq_left #[← mkAppM ``le_of_not_ge #[proof]]
    | _ =>
        if holds then mkAppM ``min_eq_left #[proof]
        else mkAppM ``min_eq_right #[← mkAppM ``le_of_not_ge #[proof]]
  let some (_, left, right) := (← instantiateMVars (← inferType equation)).eq?
    | throwError "internal error: a formula"
  if left == e then return (right, equation)
  return (right, ← mkExpectedTypeHint equation (← mkEq e right))

/-- A sine or cosine of a linear function `v` whose zeros divide the interval in rational
proportions. -/
private structure Wave where
  /-- The function. -/
  isSin : Bool
  /-- The argument. -/
  argument : Lean.Expr
  /-- `v / π` at the lower end of the interval, plus `1 / 2` for the cosine. -/
  start : ℚ
  /-- The same at the upper end. -/
  stop : ℚ

/-- The rational value of `e / π`. -/
private def multipleOfPi? (e : Lean.Expr) : MetaM (Option ℚ) := do
  let quotient ← mkAppM ``HDiv.hDiv #[e, mkConst ``Real.pi]
  let (reading, atoms) ← (readRational (fun _ ↦ return none) quotient : AtomM _).run #[]
  let some r := ratFun? (Ideal.overAtoms atoms.size reading) | return none
  let r := r.reduce
  let some a := Algebra.constValue? r.num | return none
  let some b := Algebra.constValue? r.den | return none
  return some (a / b)

/-- The sines and cosines of `x` in a condition. -/
private def wavesOf (x lower upper e : Lean.Expr) : MetaM (Array Wave) := do
  let terms := subterms e fun e ↦
    (e.isAppOfArity ``Real.sin 1 || e.isAppOfArity ``Real.cos 1) && x.occurs e
  terms.mapM fun term ↦ do
    let argument := term.appArg!
    let isSin := term.isAppOf ``Real.sin
    let at_ (p : Lean.Expr) := do
      let some r ← multipleOfPi? (argument.replaceFVar x p)
        | throwError "the zeros of {← renderTerm term} are only known when its argument is a \
            rational multiple of π at the ends of the interval"
      return if isSin then r else r + 1 / 2
    let (start, stop) := (← at_ lower, ← at_ upper)
    if start = stop then throwError "{← renderTerm term} does not depend on the variable"
    return { isSin, argument, start, stop }

/-- The zero of a wave where `v / π` is the integer `k`. -/
private def Wave.zero (wave : Wave) (lower upper : Lean.Expr) (k : ℤ) : MetaM Lean.Expr := do
  let t := (k - wave.start) / (wave.stop - wave.start)
  let scaled (c : ℚ) (e : Lean.Expr) := do mkAppM ``HMul.hMul #[← Stability.rationalTerm c, e]
  let sum ← mkAppM ``HAdd.hAdd #[← scaled (1 - t) lower, ← scaled t upper]
  let (reading, atoms) ← (readRational (fun _ ↦ return none) sum : AtomM _).run #[]
  let some r := ratFun? (N := atoms.size) (Ideal.overAtoms atoms.size reading)
    | throwError "internal error: a zero"
  ratFunTerm atoms r.reduce

/-- The integers strictly between two rational numbers. -/
private def integersBetween (a b : ℚ) : List ℤ :=
  let (a, b) := (min a b, max a b)
  let first := a.floor + 1
  (List.range (b.ceil - first).toNat).map fun i ↦ first + i

/-- The sign of a wave on a piece between `p` and `q`, for `y` with `hp : p < y` and
`hq : y < q`. -/
private def Wave.sign (wave : Wave) (unmet : Unmet) (lower upper p q y hp hq : Lean.Expr)
    (x : Lean.Expr) (middle : ℚ) : MetaM Lean.Expr := do
  -- `v / π` lies between `k` and `k + 1` on the piece.
  let k := (wave.start + middle * (wave.stop - wave.start)).floor
  let increasing := wave.start < wave.stop
  let (first, last) := if increasing then (k, k + 1) else (k + 1, k)
  let a ← wave.zero lower upper first
  let b ← wave.zero lower upper last
  let some hap ← Probability.proveOrder? a p | throwError "internal error: a zero"
  let some hqb ← Probability.proveOrder? q b | throwError "internal error: a zero"
  let ha ← mkAppM ``lt_of_le_of_lt #[hap, hp]
  let hb ← mkAppM ``lt_of_lt_of_le #[hq, hqb]
  let two ← realNumeral 2
  let half ← mkAppM ``HDiv.hDiv #[mkConst ``Real.pi, two]
  let v := wave.argument.replaceFVar x y
  let v ← if wave.isSin then pure v else mkAppM ``HAdd.hAdd #[v, half]
  -- The slope, as the difference of the values at the zeros.
  let slope ← mkAppM ``HDiv.hDiv #[mkConst ``Real.pi, ← mkAppM ``HSub.hSub #[b, a]]
  let some hab ← proveLess? a b | throwError "internal error: a zero"
  let hc ← mkAppM ``div_pos #[mkConst ``Real.pi_pos, ← mkAppM ``sub_pos_of_lt #[hab]]
  let even : Bool := k % 2 == 0
  let j := toExpr (if even then k / 2 else (k + 1) / 2)
  if increasing then
    let rule ← mkAppOptM (if even then ``sin_pos_of_mem else ``sin_neg_of_mem)
      #[v, slope, a, b, y, j, hc, ha, hb]
    close rule
  else
    -- The function decreases, so the ends change their places.
    let neg (e : Lean.Expr) := mkAppM ``Neg.neg #[e]
    let rule ← mkAppOptM (if even then ``sin_pos_of_mem else ``sin_neg_of_mem)
      #[v, slope, ← neg b, ← neg a, ← neg y, j, hc, ← mkAppM ``neg_lt_neg #[hb],
        ← mkAppM ``neg_lt_neg #[ha]]
    close rule
where
  /-- Prove the two equations of the rule. -/
  close (rule : Lean.Expr) : MetaM Lean.Expr := do
    let mut proof := rule
    for _ in [0:2] do
      let .forallE _ equation _ _ ← instantiateMVars (← inferType proof)
        | throwError "internal error: a sign"
      let some (_, left, right) := equation.eq? | throwError "internal error: a sign"
      let left' ← evaluateValue left
      let h ← proveRational unmet left'.expr right
      proof := mkApp proof (← mkEqTrans (← left'.getProof) h)
    if wave.isSin then return proof
    let positive := (← instantiateMVars (← inferType proof)).getAppArgs[2]!.nat? == some 0
    mkAppM (if positive then ``cos_pos_of_sin else ``cos_neg_of_sin) #[proof]

/-- Decide a condition from the context and the facts. The answer to try first is `guess?`. -/
private def decide? (c : Lean.Expr) (facts : Array Lean.Expr) (guess? : Option Bool) :
    MetaM (Option (Bool × Lean.Expr)) := do
  let linear (holds : Bool) := if holds
    then `(tactic| first | linarith | (constructor <;> linarith))
    else `(tactic| (intro h; first | linarith | (obtain ⟨h₁, h₂⟩ := h; linarith)))
  let grind (_ : Bool) := `(tactic| grind)
  let first := guess?.getD true
  let facts := facts.push (mkConst ``Real.pi_pos)
  for (tactic, holds) in [(linear, first), (linear, !first), (grind, first), (grind, !first)] do
    if guess? = some !holds then continue
    if let some proof ← prove? (if holds then c else mkNot c) (← tactic holds) facts then
      return some (holds, proof)
  -- A comparison of real constants.
  let some holds := guess? | return none
  if c.hasFVar then return none
  let goal := if holds then c else mkNot c
  return (holds, ·) <$> (← prove? goal (← `(tactic| ((try push Not); cas))))

/-- The order of two points, `none` when it does not follow from the hypotheses. -/
private def order? (a b : Lean.Expr) : MetaM (Option Ordering) := do
  if let (some u, some v) := (approximation? a, approximation? b) then
    return some (if (u - v).abs < 1e-9 then .eq else if u < v then .lt else .gt)
  if (← proveLess? a b).isSome then return some .lt
  if (← proveLess? b a).isSome then return some .gt
  let equation ← mkEq a b
  if (← prove? equation (← `(tactic| first | (norm_num; done) | linarith))).isSome then
    return some .eq
  return none

/-- The order of two points when all variables in them are positive. This only chooses the condition
that is asked for. -/
private def positiveOrder? (a b : Lean.Expr) : MetaM (Option Ordering) := do
  let places := (collectFVars (collectFVars {} a) b).fvarIds.map mkFVar
  let real ← places.filterM fun v ↦ return (← inferType v).isConstOf ``Real
  let positive ← real.mapM fun v ↦ do
    return (`h, ← mkAppM ``LT.lt #[← realNumeral 0, v])
  withLocalDeclsDND positive fun _ ↦ order? a b

/-- The points between `lower` and `upper` in their order, with the proofs for all neighbours. An
order that does not follow from the hypotheses is recorded in `unmet`. -/
private def sortPoints (unmet : Unmet) (lower upper hbounds : Lean.Expr)
    (points : Array Lean.Expr) : MetaM (Array Lean.Expr × Array Lean.Expr) := do
  let mut sorted := #[lower, upper]
  for t in points do
    -- The number of points before `t`, `none` when `t` is one of them or outside.
    let mut position? := some 0
    for h : i in [0:sorted.size] do
      match ← order? t sorted[i] with
      | some .lt => break
      | some .gt => position? := some (i + 1)
      | some .eq => position? := none; break
      | none =>
          let above := (← positiveOrder? t sorted[i]).getD (if i = 0 then .gt else .lt)
          discard <| require? unmet (← if above == .gt then mkAppM ``LT.lt #[sorted[i], t]
            else mkAppM ``LT.lt #[t, sorted[i]])
          throwError "conditions are missing"
    let some position := position? | continue
    unless 0 < position && position < sorted.size do continue
    sorted := sorted.insertIdx! position t
  if sorted.size = 2 then return (sorted, #[hbounds])
  let proofs ← (Array.range (sorted.size - 1)).mapM fun i ↦ do
    let some proof ← proveLess? sorted[i]! sorted[i + 1]!
      | throwError "whether {← renderTerm sorted[i]!} is less than {← renderTerm sorted[i + 1]!} \
          is not known"
    return proof
  return (sorted, proofs)

/-- The points where a condition can change, with facts for its proof. -/
private structure Changes where
  /-- The points, also outside of the interval. -/
  points : Array Lean.Expr := #[]
  /-- The solutions of the comparisons. -/
  facts : Array Lean.Expr := #[]
  /-- The sines and cosines. -/
  waves : Array Wave := #[]

/-- Read a condition on `x` in the interval between `lower` and `upper`. -/
private def changesOf (unmet : Unmet) (lower upper x c : Lean.Expr) : MetaM Changes := do
  let waves ← wavesOf x lower upper c
  let mut points := #[]
  for wave in waves do
    for k in integersBetween wave.start wave.stop do
      points := points.push (← wave.zero lower upper k)
  unless waves.isEmpty do return { points, waves }
  let (_, reading) ← (Probability.readShape unmet .real x c).run {}
  let mut facts := reading.facts
  for t in reading.ends do
    let simpler ← DefiniteIntegral.specialValues t.term
    points := points.push simpler.expr
    unless simpler.expr == t.term do facts := facts.push (← simpler.getProof)
  return { points, facts }

/-- The pieces of the function `body` of `x` on an interval, from left to right. -/
partial def piecesOf (unmet : Unmet) (lower upper ordered x body : Lean.Expr) :
    MetaM (Array Piece) :=
  go lower upper ordered body
where
  /-- The middle of a piece. -/
  middle (p q : Lean.Expr) : MetaM Lean.Expr := do
    mkAppM ``HDiv.hDiv #[← mkAppM ``HAdd.hAdd #[p, q], ← realNumeral 2]
  /-- The position of the middle of a piece, as a proportion of the interval. -/
  middleOf (wave : Wave) (p q : Lean.Expr) : MetaM ℚ := do
    let numerator ← mkAppM ``HSub.hSub #[← middle p q, lower]
    let denominator ← mkAppM ``HSub.hSub #[upper, lower]
    let (reading, atoms) ← (readRational (fun _ ↦ return none)
      (← mkAppM ``HDiv.hDiv #[numerator, denominator]) : AtomM _).run #[]
    let some r := ratFun? (Ideal.overAtoms atoms.size reading) | throwError "internal error"
    let r := r.reduce
    if let (some a, some b) := (Algebra.constValue? r.num, Algebra.constValue? r.den) then
      return a / b
    let some position := do
        return (← approximation? numerator) / (← approximation? denominator)
      | throwError "the sign of the sine or cosine of {← renderTerm wave.argument} is not \
          known between {← renderTerm p} and {← renderTerm q}"
    return (position * 1048576).round.toInt64.toInt / 1048576
  /-- The pieces on a part of the interval. One condition is decided after the other. -/
  go (left right ordered e : Lean.Expr) : MetaM (Array Piece) := do
    let mut candidates := #[]
    for term in subterms e fun e ↦ x.occurs e do
      if let some c ← condition? term then candidates := candidates.push (term, c)
    if candidates.isEmpty then
      let agree ← withLocalDeclD `hp (← mkAppM ``LT.lt #[left, x]) fun hp ↦ do
        withLocalDeclD `hq (← mkAppM ``LT.lt #[x, right]) fun hq ↦ do
          mkLambdaFVars #[x, hp, hq] (← mkEqRefl e)
      return #[{ lower := left, upper := right, ordered, formula := ← mkLambdaFVars #[x] e, agree }]
    -- The largest term whose condition is read.
    candidates := candidates.qsort fun a b ↦ b.1.approxDepth < a.1.approxDepth
    let mut found? := none
    let mut failure? := none
    for (term, c) in candidates do
      let changes? ← if x.occurs c then
          try some <$> changesOf unmet lower upper x c catch error =>
            unless (← unmet.get).isEmpty do throw error
            failure? := some error
            pure none
        else pure (some {})
      if let some changes := changes? then
        found? := some (term, c, changes)
        break
    let some (term, c, changes) := found?
      | throw (failure?.getD (.error .missing "internal error: a condition"))
    let (sorted, orders) ← sortPoints unmet left right ordered changes.points
    let mut pieces := #[]
    for h : i in [0:orders.size] do
      let (p, q) := (sorted[i]!, sorted[i + 1]!)
      let (changed, equation) ← withLocalDeclD `hp (← mkAppM ``LT.lt #[p, x]) fun hp ↦ do
        withLocalDeclD `hq (← mkAppM ``LT.lt #[x, q]) fun hq ↦ do
          let signs ← changes.waves.mapM fun wave ↦ do
            wave.sign unmet lower upper p q x hp hq x (← middleOf wave p q)
          let guess? := likely? (c.replaceFVar x (← middle p q))
          let some (holds, proof) ← decide? c (changes.facts ++ signs) guess?
            | throwError "whether {← renderProp c} holds between {← renderTerm p} and \
                {← renderTerm q} is not known"
          let (value, equation) ← branch term holds proof
          let (changed, step) ← replaceTerms #[(term, value, equation)] e
          return (changed, ← mkLambdaFVars #[x, hp, hq] step)
      for piece in ← go p q orders[i] changed do
        -- The part of the piece lies between `p` and `q`.
        let agree ← withLocalDeclD `hp (← mkAppM ``LT.lt #[piece.lower, x]) fun hp ↦ do
          withLocalDeclD `hq (← mkAppM ``LT.lt #[x, piece.upper]) fun hq ↦ do
            let some hp' ← outside? p piece.lower | throwError "internal error: a piece"
            let some hq' ← outside? piece.upper q | throwError "internal error: a piece"
            let first := mkApp3 equation x (← mkAppM ``lt_of_le_of_lt #[hp', hp])
              (← mkAppM ``lt_of_lt_of_le #[hq, hq'])
            mkLambdaFVars #[x, hp, hq] (← mkEqTrans first (mkApp3 piece.agree x hp hq))
        pieces := pieces.push { piece with agree }
    return pieces
  /-- The proof of `a ≤ b` for the ends of a part. -/
  outside? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
    if a == b then return some (← mkAppM ``le_refl #[a])
    return ← (← proveLess? a b).mapM fun h ↦ mkAppM ``le_of_lt #[h]

/-- The value of a function at a point, a term without conditions, with the proof of the equation.
The result is `none` when a condition is not decided. -/
def valueAt? (unmet : Unmet) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let mut current := e
  let mut proof ← mkEqRefl e
  for _ in [0:100] do
    let mut candidates := #[]
    for term in subterms current fun _ ↦ true do
      if let some c ← condition? term then candidates := candidates.push (term, c)
    -- The smallest term first, so that its condition has no further ones.
    candidates := candidates.qsort fun a b ↦ a.1.approxDepth < b.1.approxDepth
    let some (term, c) := candidates[0]? | return some (current, proof)
    let (simpler, same) ← DefiniteIntegral.valuesAt unmet c
    let some (holds, h) ← decide? simpler #[] (likely? simpler) | return none
    let h ← mkAppM ``Iff.mpr #[← mkAppM (if holds then ``iff_of_eq else ``not_congr)
      #[← if holds then pure same else mkAppM ``iff_of_eq #[same]], h]
    let (value, equation) ← branch term holds h
    let (changed, step) ← replaceTerms #[(term, value, equation)] current
    current := changed
    proof ← mkEqTrans proof step
  return none

end CAS.Command.Piecewise
