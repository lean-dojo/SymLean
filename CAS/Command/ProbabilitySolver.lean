/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.EventReader
public import CAS.Probability.Tail
public meta import CAS.Command.EventReader
public meta import CAS.Probability.Tail

/-!
# Probabilities of events

`probability` finds and proves the probability of an event under a law. The event is a union of
half-open intervals (`readEvent`), and the registered theorems about the law give the probability of
each: the tails `HasTail μ x b c` at the ends, or a sum of `HasMass μ {k} v` for a few values.

## Main definitions

* `tailAt`, `massAt`: the instances of the registered theorems.
* `massOf`: the probability of an interval.
* `probability`: the probability of an event as the theorems give it.
* `Result.forms`: the same with closed forms and error functions.
-/

@[expose] public section

namespace CAS.Command.Probability

open FloatLib.Numerics CAS.Analysis.SpecialFunctions

/-- A value of `-z` gives that of `z`. -/
theorem eq_neg_of_neg_eq {z w : ℝ} (h : -z = w) : z = -w := by rw [← h, neg_neg]

/-- The lower tail of the gamma function at a natural number. -/
theorem igamma_natCast_add_one (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    igamma (k + 1) x = 1 - Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / j.factorial := by
  rw [← igammac_natCast_add_one k hx, igammac]
  ring

/-- The normal distribution function at `z = √2 * w`. -/
theorem ndtr_eq_of_eq {z w : ℝ} (h : z / √2 = w) : ndtr z = (1 + CAS.erf w) / 2 := by
  rw [ndtr_eq, h]

/-- The normal distribution function at `0`. -/
theorem ndtr_eq_half {z : ℝ} (h : z / √2 = 0) : ndtr z = 1 / 2 := by
  rw [ndtr_eq, h, CAS.erf_zero, add_zero]

/-- The normal distribution function at `z = -√2 * w`. -/
theorem ndtr_eq_of_eq_neg {z w : ℝ} (h : z / √2 = -w) : ndtr z = (1 - CAS.erf w) / 2 := by
  rw [ndtr_eq, h, CAS.erf_neg, sub_eq_add_neg]

end CAS.Command.Probability

end

public meta section

namespace CAS.Command.Probability

open Lean Meta Elab
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation

/-! ## The registered theorems -/

/-- The first registered theorem with the conclusion `head …` that `match?` accepts and whose
conditions follow from the hypotheses. Theorems with a condition that is false are left out. When
none is left whose conditions follow, those of the first are recorded in `unmet`. -/
def fromRegistry (unmet : Unmet) (head : Name) (match? : Lean.Expr → MetaM Bool) :
    MetaM (Option (Name × Lean.Expr × Lean.Expr)) := do
  let mut failure? := none
  let mut missing? := none
  for theoremName in ← LawRegistry.theorems head do
    let saved ← saveState
    let needed ← IO.mkRef #[]
    let result ← try instantiate? needed theoremName match?
      catch error =>
        failure? := failure? <|> some error
        pure none
    if let some (conclusion, some proof) := result then return some (theoremName, conclusion, proof)
    if result.isSome && missing?.isNone then missing? := some (← needed.get)
    saved.restore
  if let some missing := missing? then
    unmet.modify (· ++ missing)
    throwError "conditions are missing"
  if let some failure := failure? then throw failure
  return none

/-- The probabilities of the values below a number and of the others. -/
structure Tail where
  /-- The registered theorem. -/
  theoremName : Name
  /-- The proof of `HasTail law x b c`. -/
  proof : Lean.Expr
  deriving Inhabited

/-- The tails of a law at `x`. -/
def tailAt (unmet : Unmet) (law x : Lean.Expr) : MetaM Tail := do
  let found? ← fromRegistry unmet ``Probability.HasTail fun conclusion ↦ do
    let arguments := conclusion.getAppArgs
    let #[law', x', _, _] := arguments.extract (arguments.size - 4) | return false
    matchLaw law' law <&&> isDefEq x' x
  let some (theoremName, conclusion, proof) := found?
    | throwError "no tail probabilities are known for the law{indentD (← lawText law)}\nA theorem \
        `HasTail μ x b c` with the attribute `cas_law` would give them."
  -- The number as it is given, not as the theorem has it.
  let arguments := conclusion.getAppArgs
  let n := arguments.size
  let statement := mkAppN conclusion.getAppFn ((arguments.set! (n - 4) law).set! (n - 3) x)
  return { theoremName, proof := ← mkExpectedTypeHint proof statement }

/-- The probability of one value, when a theorem gives it. -/
def massAt (unmet : Unmet) (law x : Lean.Expr) : MetaM (Option (Name × Lean.Expr)) := do
  let some space := (← whnfR (← inferType law)).getAppArgs[0]? | throwError "expected a measure"
  let one ← mkAppOptM ``Singleton.singleton #[none, ← mkAppM ``Set #[space], none, x]
  let found? ← fromRegistry unmet ``Probability.HasMass fun conclusion ↦ do
    let arguments := conclusion.getAppArgs
    let #[law', set, _] := arguments.extract (arguments.size - 3) | return false
    matchLaw law' law <&&> isDefEq set one
  let some (theoremName, conclusion, proof) := found? | return none
  let arguments := conclusion.getAppArgs
  let n := arguments.size
  let statement := mkAppN conclusion.getAppFn ((arguments.set! (n - 3) law).set! (n - 2) one)
  return some (theoremName, ← mkExpectedTypeHint proof statement)

/-- The functions whose values are not elementary. -/
def specialFunctions : Array Name := #[``FloatLib.Numerics.igamma, ``FloatLib.Numerics.igammac,
  ``FloatLib.Numerics.betainc, ``FloatLib.Numerics.ndtr]

/-- Whether the tails of a law are elementary functions. -/
private def hasElementaryTails (law : Lean.Expr) : MetaM Bool := do
  let mut found := false
  for theoremName in ← LawRegistry.theorems ``Probability.HasTail do
    let elementary? ← withoutModifyingState do
      let (_, _, conclusion) ← forallMetaTelescope (← getConstInfo theoremName).type
      let arguments := conclusion.getAppArgs
      let #[law', _, b, _] := arguments.extract (arguments.size - 4) | return none
      unless ← matchLaw law' law do return none
      return some (b.find? fun e ↦ specialFunctions.any e.isConstOf).isNone
    if elementary? == some false then return false
    if elementary?.isSome then found := true
  return found

/-- Whether a theorem gives the tails of a law. -/
def hasTails (law : Lean.Expr) : MetaM Bool := do
  (← LawRegistry.theorems ``Probability.HasTail).anyM fun theoremName ↦ withoutModifyingState do
    let (_, _, conclusion) ← forallMetaTelescope (← getConstInfo theoremName).type
    let arguments := conclusion.getAppArgs
    let some law' := arguments[arguments.size - 4]? | return false
    matchLaw law' law

/-- An instance that says that the law is a probability measure. -/
def probabilityInstance (unmet : Unmet) (law x : Lean.Expr) : MetaM Lean.Expr := do
  let type ← mkAppM ``MeasureTheory.IsProbabilityMeasure #[law]
  if let some found ← synthInstance? type then return found
  mkAppM ``Probability.HasTail.isProbabilityMeasure #[(← tailAt unmet law x).proof]

/-- An instance that says that the law has no atoms. -/
private def atomlessInstance (unmet : Unmet) (law : Lean.Expr) : MetaM Lean.Expr := do
  let found? ← fromRegistry unmet ``MeasureTheory.NullSingletonClass fun conclusion ↦ do
    let some law' := conclusion.getAppArgs.back? | return false
    matchLaw law' law
  let type ← mkAppM ``MeasureTheory.NullSingletonClass #[law]
  if let some (_, _, proof) := found? then return ← mkExpectedTypeHint proof type
  let some found ← synthInstance? type
    | throwError "it is not known that the law{indentD (← lawText law)}\ngives every number the \
        probability 0. A theorem `NullSingletonClass μ` with the attribute `cas_law` says so."
  return found

/-! ## Intervals -/

/-- The largest number of values that are added up. -/
def maxValues : ℕ := 12

/-- The tactic that decides memberships in intervals, from the order of their ends. -/
private def membershipTactic : MetaM (TSyntax `tactic) :=
  `(tactic| (intros; simp only [Set.mem_empty_iff_false, Set.mem_union, Set.mem_Iio, Set.mem_Ici,
    Set.mem_Ico, Set.mem_univ, Set.mem_singleton_iff, not_or, not_and, not_lt, not_le] at *) <;>
    first | lia | grind)

/-- A statement about all numbers from the order of the ends, which are variables in `ends`. -/
private def proveMembership (ends orders : Array Lean.Expr) (goal : Lean.Expr) :
    MetaM Lean.Expr := do
  proveAbstractly ends (fun _ ↦ #[]) orders goal (← membershipTactic)
    m!"internal error: the intervals{indentExpr goal}"

/-- Write the set of a proof of `HasMass μ s v` as `t`. -/
private def changeSet (proof t : Lean.Expr) (space : Space) (orders : Array Lean.Expr) :
    MetaM Lean.Expr := do
  let arguments := (← instantiateMVars (← inferType proof)).getAppArgs
  let some s := arguments[arguments.size - 2]? | throwError "internal error: a mass"
  if s == t then return proof
  let same ← withLocalDeclD `x space.type fun x ↦ do
    mkForallFVars #[x] (← mkAppM ``Iff #[← mkAppM ``Membership.mem #[s, x],
      ← mkAppM ``Membership.mem #[t, x]])
  mkAppM ``Probability.HasMass.congr_set #[proof, ← proveMembership #[] orders same]

/-- The probability of the numbers `i, …, j - 1`, one after the other. -/
private def sumOfMasses (unmet : Unmet) (law : Lean.Expr) (i j : ℕ) :
    MetaM (Option (Name × Lean.Expr)) := do
  let mut result? : Option (Name × Lean.Expr) := none
  for k in [i:j] do
    let some (theoremName, mass) ← massAt unmet law (mkNatLit k) | return none
    match result? with
    | none =>
        let interval ← mkAppM ``Set.Ico #[mkNatLit k, mkNatLit (k + 1)]
        result? := some (theoremName, ← changeSet mass interval .natural #[])
    | some (_, sum) =>
        let order ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit i, mkNatLit k])
        let next ← mkAppM ``Probability.HasMass.succ #[sum, mass, order]
        let interval ← mkAppM ``Set.Ico #[mkNatLit i, mkNatLit (k + 1)]
        let arguments := (← instantiateMVars (← inferType next)).getAppArgs
        result? := some (theoremName, ← mkExpectedTypeHint next
          (← mkAppM ``Probability.HasMass #[law, interval, arguments.back!]))
  return result?

/-- Whether an interval of integers has one element. -/
private def single? (space : Space) (piece : Piece) : MetaM (Option Lean.Expr) := do
  if space == .real then return none
  let (some a, some b) := (piece.lower?, piece.upper?) | return none
  if let (some x, some y) := (a.value?, b.value?) then
    return if y = x + 1 then some a.term else none
  let next ← mkAppM ``HAdd.hAdd #[a.term, ← mkNumeral space.type 1]
  let some _ ← prove? (← mkEq b.term next) (← `(tactic| lia)) | return none
  return some a.term

/-- The probability of an interval: a theorem behind it, and the proof of `HasMass μ s v`. -/
def massOf (unmet : Unmet) (law : Lean.Expr) (space : Space) (piece : Piece)
    (orders : Array Lean.Expr) : MetaM (Name × Lean.Expr) := do
  let set ← piece.toSet space
  if let some x ← single? space piece then
    let before := (← unmet.get).size
    let mass? ← try massAt unmet law x catch error => do
      -- The theorem does not hold for this value; the tails may.
      if before < (← unmet.get).size then throw error
      pure none
    if let some (theoremName, mass) := mass? then
      return (theoremName, ← changeSet mass set space orders)
  if space == .natural && !(← hasElementaryTails law) then
    let bound (e : End) : Option ℕ := e.value?.map (·.num.toNat)
    match piece.lower?, piece.upper?, piece.lower?.bind bound, piece.upper?.bind bound with
    | none, some _, _, some j =>
        if j ≤ maxValues then
          if let some (theoremName, sum) ← sumOfMasses unmet law 0 j then
            return (theoremName, ← changeSet sum set space #[])
    | some _, none, some i, _ =>
        if i ≤ maxValues then
          if let some (theoremName, sum) ← sumOfMasses unmet law 0 i then
            let some _ ← synthInstance? (← mkAppM ``MeasureTheory.IsProbabilityMeasure #[law])
              | throwError "internal error: a probability measure"
            return (theoremName, ← mkAppM ``Probability.HasMass.ici #[sum])
    | some _, some _, some i, some j =>
        if j - i ≤ maxValues then
          if let some (theoremName, sum) ← sumOfMasses unmet law i j then
            return (theoremName, ← changeSet sum set space #[])
    | _, _, _, _ => pure ()
  match piece.lower?, piece.upper? with
  | none, none => do
      let instance' ← probabilityInstance unmet law (← mkNumeral space.type 1)
      return (``Probability.HasMass.univ,
        ← mkAppOptM ``Probability.HasMass.univ #[none, none, law, instance'])
  | none, some b => do
      let tail ← tailAt unmet law b.term
      return (tail.theoremName, ← mkAppM ``Probability.HasTail.iio #[tail.proof])
  | some a, none => do
      let tail ← tailAt unmet law a.term
      return (tail.theoremName, ← mkAppM ``Probability.HasTail.ici #[tail.proof])
  | some a, some b => do
      let first ← tailAt unmet law a.term
      let last ← tailAt unmet law b.term
      let statement ← mkAppM ``LE.le #[a.term, b.term]
      let some order ← prove? statement (← `(tactic| first | (norm_num; done) | linarith | lia))
          orders
        | throwError "internal error: the order of the ends"
      return (first.theoremName, ← mkAppM ``Probability.HasTail.ico
        #[first.proof, last.proof, order])

/-! ## Events -/

/-- A probability with its proof. -/
structure Result where
  /-- The law. -/
  law : Lean.Expr
  /-- The event, a function of the value of the variable. -/
  event : Lean.Expr
  /-- The probability, `μ.real {x | p x}`. -/
  left : Lean.Expr
  /-- Its value. -/
  value : Lean.Expr
  /-- The proof of `left = value`. -/
  proof : Lean.Expr
  /-- The proof that the event is measurable. -/
  measurable : Lean.Expr
  /-- The theorem about the law. -/
  theoremName : Name
  deriving Inhabited

/-- The set `{x | p x}` of an event. -/
def eventSet (event : Lean.Expr) : MetaM Lean.Expr := mkAppM ``Set.ofPred #[event]

/-- The probability of an event under the Bernoulli law on two values. -/
private def bernoulli? (law event : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (``ProbabilityTheory.bernoulliMeasure, #[_, _, x, y, p]) := law.getAppFnArgs | return none
  let decide (x : Lean.Expr) : MetaM Lean.Expr := do
    let statement := event.beta #[x]
    let tactic ← `(tactic| first | (norm_num; done) | (norm_num; linarith) | grind)
    if let some proof ← prove? statement tactic then return ← mkAppM ``iff_true_intro #[proof]
    if let some proof ← prove? (mkNot statement) tactic then
      return ← mkAppM ``iff_false_intro #[proof]
    throwError "whether {← renderProp statement} holds is not known"
  let rule ← mkAppOptM ``Probability.real_bernoulli_of_iff
    #[none, none, none, x, y, p, event, none, none, none, none, ← decide x, ← decide y]
  let some (_, _, value) := (← instantiateMVars (← inferType rule)).eq?
    | throwError "internal error: an equation"
  return some (value, rule)

/-- The probability of an event under a law, as the registered theorems give it. -/
def probability (unmet : Unmet) (law event : Lean.Expr) : MetaM Result := do
  let space ← spaceOf law
  let set ← eventSet event
  let left ← mkAppM ``MeasureTheory.Measure.real #[law, set]
  let reading ← readEvent unmet space event
  let finite ← mkAppOptM ``Set.toFinite #[none, reading.exceptions, none]
  let measurableEvent (mass? : Option Lean.Expr) : MetaM Lean.Expr := do
    let statement ← mkAppM ``MeasurableSet #[set]
    let proof ← if space == .real then do
        let measurable ← match mass? with
          | some mass => mkAppM ``Probability.HasMass.measurableSet #[mass]
          | none => do
              let some proof ← prove? (← mkAppM ``MeasurableSet #[reading.set])
                  (← `(tactic| measurability))
                | throwError "internal error: a measurable set"
              pure proof
        mkAppM ``Probability.measurableSet_of_agree
          #[measurable, reading.exceptions, finite, reading.agree]
      else mkAppOptM ``MeasurableSet.of_discrete #[none, none, none, set]
    mkExpectedTypeHint proof statement
  if let some (value, proof) ← bernoulli? law event then
    return { law, event, left, value, proof := ← mkExpectedTypeHint proof (← mkEq left value)
             measurable := ← measurableEvent none
             theoremName := ``Probability.real_bernoulli }
  let mut theoremName := ``Probability.HasMass.empty
  let mut mass? : Option Lean.Expr := none
  for piece in reading.pieces.reverse do
    let (name, mass) ← massOf unmet law space piece reading.orders
    theoremName := name
    mass? := some <| ← match mass? with
      | none => pure mass
      | some others => do
          let setOf (mass : Lean.Expr) : MetaM Lean.Expr := do
            let arguments := (← instantiateMVars (← inferType mass)).getAppArgs
            return arguments[arguments.size - 2]!
          let (s, t) := (← setOf mass, ← setOf others)
          let some one := piece.lower? <|> piece.upper? | throwError "internal error: a piece"
          let instance' ← probabilityInstance unmet law one.term
          withLetDecl `inst (← inferType instance') instance' fun inst ↦ do
            let apart ← withLocalDeclD `x space.type fun x ↦ do
              mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[s, x])
                (mkNot (← mkAppM ``Membership.mem #[t, x])))
            -- The values of integers matter: `x < 2` is `x ≤ 1`.
            let ends := if space == .real then reading.ends else #[]
            let proof ← mkAppM ``Probability.HasMass.union
              #[mass, others, ← proveMembership ends reading.orders apart]
            return (← instantiateMVars proof).replaceFVar inst instance'
  let mass ← match mass? with
    | some mass => pure mass
    | none => mkAppM ``Probability.HasMass.empty #[law]
  let arguments := (← instantiateMVars (← inferType mass)).getAppArgs
  let some value := arguments.back? | throwError "internal error: a mass"
  let proof ← if space == .real then do
      let atomless ← atomlessInstance unmet law
      let rule ← mkAppOptM ``Probability.HasMass.of_agree
        #[none, none, law, atomless, none, none, mass, event, reading.exceptions, finite,
          reading.agree]
      pure rule
    else mkAppM ``Probability.HasMass.of_iff #[mass, reading.agree]
  return { law, event, left, value, proof := ← mkExpectedTypeHint proof (← mkEq left value)
           measurable := ← measurableEvent (some mass), theoremName }

/-! ## Closed forms -/

/-- The largest parameters of the incomplete gamma and beta functions that are written out. -/
def maxShape : ℕ := 12

/-- An equation with a proof, for `replaceTerms`. -/
abbrev Equation := Lean.Expr × Lean.Expr × Lean.Expr

/-- The rules that evaluate finite sums, binomial coefficients and differences of natural
numbers. -/
private def finiteRules : Array Name := #[``Finset.sum_range_succ, ``Finset.sum_range_zero,
  ``Nat.choose_zero_right, ``Nat.choose_one_right, ``Nat.choose_self, ``Nat.cast_choose_two,
  ``Nat.sub_zero, ``Int.cast_add, ``Int.cast_sub, ``Int.cast_mul, ``Int.cast_neg, ``Int.cast_pow,
  ``Int.cast_natCast, ``Int.cast_one, ``Int.cast_ofNat, ``Nat.cast_add, ``Nat.cast_mul,
  ``Nat.cast_pow, ``Nat.cast_one, ``Nat.cast_ofNat, ``one_mul, ``mul_one, ``pow_zero, ``ite_true,
  ``ite_false, ``add_zero, ``zero_add]

/-- Simplify with the rules `rules`. -/
private def simplifyWith (rules : Array Name) (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let mut theorems : SimpTheorems := {}
  for rule in rules do theorems ← theorems.addConst rule
  let context ← Simp.mkContext { decide := true } (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let result := (← simp e context (simprocs := #[← Simp.getSimprocs])).1
  return (result.expr, ← mkExpectedTypeHint (← result.getProof) (← mkEq e result.expr))

/-- One more step in a chain of equations. -/
private def chain (first : Lean.Expr × Lean.Expr)
    (step : Lean.Expr → MetaM (Lean.Expr × Lean.Expr)) : MetaM (Lean.Expr × Lean.Expr) := do
  let (next, proof) ← step first.1
  return (next, ← mkEqTrans first.2 proof)

/-- The bases of powers with symbolic exponents that are rational numbers, as fractions. -/
def baseEquations (e : Lean.Expr) : MetaM (Array Equation) := do
  let mut equations := #[]
  for power in subterms e (·.isAppOf ``HPow.hPow) do
    let #[_, _, _, _, b, k] := power.getAppArgs | continue
    if k.nat?.isSome || b.nat?.isSome then continue
    let some q ← rational? b | continue
    let value ← Stability.rationalTerm q
    if value == b then continue
    let some proof ← prove? (← mkEq b value) (← `(tactic| (norm_num; done))) | continue
    equations := equations.push (b, value, proof)
  return equations

/-- The values of binomial coefficients of numerals. -/
private def binomialEquations (e : Lean.Expr) : MetaM (Array Equation) := do
  let mut equations := #[]
  for cast in subterms e (·.isAppOf ``Nat.cast) do
    let some a := cast.getAppArgs.back? | continue
    let (``Nat.choose, #[n, k]) := a.getAppFnArgs | continue
    let (some n, some k) := (n.nat?, k.nat?) | continue
    unless n ≤ 1000 do continue
    let value ← realNumeral (n.choose k)
    let some proof ← prove? (← mkEq cast value) (← `(tactic| norm_num [Nat.choose])) | continue
    equations := equations.push (cast, value, proof)
  return equations

/-- A sign and a rational number `q` with `e = ± √q`, for a product of rational numbers and square
roots of such. -/
private def asRoot? (e : Lean.Expr) : MetaM (Option (Bool × ℚ)) := do
  if e.hasFVar then return none
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run #[]
  let mut radicands : Array ℚ := #[]
  for a in atoms do
    let (``Real.sqrt, #[b]) := a.getAppFnArgs | return none
    let some q ← rational? b | return none
    unless 0 < q do return none
    radicands := radicands.push q
  let some r := ratFun? (Ideal.overAtoms atoms.size reading) | return none
  let r := r.reduce
  if r.num.isEmpty then return some (false, 0)
  let ([(a, m)], [(b, m')]) := (r.num, r.den) | return none
  let product (m : Fin atoms.size → ℕ) : ℚ :=
    ((List.finRange atoms.size).map fun i ↦ (radicands[i.val]?.getD 1) ^ m i).prod
  return some (decide (a / b < 0), (a / b) ^ 2 * product m / product m')

/-- The term `(a / b) √s` for the square root of a rational number, with `s` without small square
factors, and small when the number is a square times a small number. -/
private def rootTerm (q : ℚ) : MetaM Lean.Expr := do
  if q = 0 then return ← realNumeral 0
  let mut outside := 1
  let mut inside := q.num.natAbs * q.den
  for d in [2:1000] do
    if inside < d * d then break
    while inside % (d * d) = 0 do
      inside := inside / (d * d)
      outside := outside * d
  -- A square of a large number times a small one.
  for s in [1:1000] do
    if inside % s = 0 && (inside / s).sqrt ^ 2 * s = inside then
      outside := outside * (inside / s).sqrt
      inside := s
      break
  let c : ℚ := (outside : ℚ) / q.den
  if inside = 1 then return ← Stability.rationalTerm c
  let root := mkApp (mkConst ``Real.sqrt) (← realNumeral inside)
  let top ← if c.num = 1 then pure root
    else mkAppM ``HMul.hMul #[← realNumeral c.num.natAbs, root]
  if c.den = 1 then return top else mkAppM ``HDiv.hDiv #[top, ← realNumeral c.den]

/-- A proof that two positive products of rational numbers and square roots are equal, by their
squares. -/
private def proveRoot? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  prove? (← mkEq a b) (← `(tactic| first
    | rfl
    | (refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
       norm_num [div_pow, mul_pow, Real.sq_sqrt])))

/-- The square roots in a term that are products of rational numbers and simpler roots, or roots of
squares of nonnegative parameters. -/
def rootEquations (e : Lean.Expr) : MetaM (Array Equation) := do
  let mut equations := #[]
  for root in subterms e (·.isAppOf ``Real.sqrt) do
    let (``Real.sqrt, #[b]) := root.getAppFnArgs | continue
    if let (``HPow.hPow, #[_, _, _, _, s, k]) := b.getAppFnArgs then
      if k.nat? = some 2 then
        if let some sign ← prove? (← mkAppM ``LE.le #[← realNumeral 0, s]) (← signTactic) then
          equations := equations.push (root, s, ← mkAppM ``Real.sqrt_sq #[sign])
      continue
    let some (_, q) ← asRoot? root | continue
    let simple ← rootTerm q
    if simple == root then continue
    let some proof ← proveRoot? root simple | continue
    equations := equations.push (root, simple, proof)
  return equations

/-- Whether most terms of a fraction are negative, or the parameters of the law come first. -/
private def isNegative (e : Lean.Expr) (later : Array FVarId) : MetaM Bool := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run #[]
  let some r := ratFun? (Ideal.overAtoms atoms.size reading) | return false
  let r := r.reduce
  let isLater (m : Fin atoms.size → ℕ) : Bool :=
    let factors := (List.finRange atoms.size).filter (m · ≠ 0)
    !factors.isEmpty && factors.all fun i ↦
      atoms[i.val]?.any fun a ↦ later.any fun x ↦ a.containsFVar x
  let flip := r.den.head?.any (·.1 < 0)
  let (negative, positive) := r.num.partition fun (c, _) ↦ (c < 0) != flip
  if negative.length ≠ positive.length then return positive.length < negative.length
  return positive.all (fun (_, m) ↦ isLater m) && !negative.all fun (_, m) ↦ isLater m

/-- A real constant as `± (a / b) √s` when it is one, or simplified, with the proof of the equation.
The first component says whether the constant is negative. -/
private def rootForm (unmet : Unmet) (e : Lean.Expr) : MetaM (Bool × Lean.Expr × Lean.Expr) := do
  let (w, proof) ← simplifyValue unmet e
  let isNeg := w.isAppOf ``Neg.neg
  let some (negative, q) ← asRoot? w | return (isNeg, w, proof)
  if q = 0 then return (false, w, proof)
  let magnitude := if let (``Neg.neg, #[_, _, a]) := w.getAppFnArgs then a else w
  let root ← rootTerm q
  let some same ← proveRoot? magnitude root | return (isNeg, w, proof)
  unless negative do return (false, root, ← mkEqTrans proof same)
  let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    mkLambdaFVars #[x] (← mkAppM ``Neg.neg #[x])
  let value := motive.beta #[root]
  return (true, value, ← mkEqTrans proof
    (← mkExpectedTypeHint (← mkCongrArg motive same) (← mkEq w value)))

/-- The value of the normal distribution function by the error function. -/
private def normalEquation? (unmet : Unmet) (e z : Lean.Expr) (later : Array FVarId) :
    MetaM (Option Equation) := do
  let two := mkApp (mkConst ``Real.sqrt) (← realNumeral 2)
  let scaled ← mkAppM ``HDiv.hDiv #[z, two]
  let result (rule : Name) (proof : Lean.Expr) : MetaM (Option Equation) := do
    let equation ← mkAppM rule #[proof]
    let some (_, _, value) := (← instantiateMVars (← inferType equation)).eq?
      | throwError "internal error: an equation"
    return some (e, value, ← mkExpectedTypeHint equation (← mkEq e value))
  let (negative, w, proof) ← rootForm unmet scaled
  if w.nat? = some 0 then return ← result ``ndtr_eq_half proof
  if negative then return ← result ``ndtr_eq_of_eq_neg proof
  unless ← isNegative w later do return ← result ``ndtr_eq_of_eq proof
  let (_, opposite) ← simplifyValue unmet (← mkAppM ``Neg.neg #[scaled])
  result ``ndtr_eq_of_eq_neg (← mkAppM ``eq_neg_of_neg_eq #[opposite])

/-- Equations that write the arguments of the error function in a term as the solver does. -/
def errorFunctionEquations (unmet : Unmet) (e : Lean.Expr) : MetaM (Array Equation) := do
  let mut equations := #[]
  for f in subterms e (·.isAppOf ``CAS.erf) do
    let #[z] := f.getAppArgs | continue
    let (_, w, proof) ← rootForm unmet z
    if w == z then continue
    equations := equations.push
      (f, mkApp (mkConst ``CAS.erf) w, ← mkCongrArg (mkConst ``CAS.erf) proof)
  return equations

/-- The values of the special functions in a term that have a closed form. -/
private def closedEquations (unmet : Unmet) (e : Lean.Expr) (later : Array FVarId) :
    MetaM (Array Equation) := do
  let mut equations := #[]
  for f in subterms e fun e ↦ specialFunctions.any e.isAppOf do
    match f.getAppFnArgs with
    | (``FloatLib.Numerics.ndtr, #[z]) =>
        if let some equation ← normalEquation? unmet f z later then
          equations := equations.push equation
    | (``FloatLib.Numerics.betainc, #[a, b, z]) =>
        let (some a, some b) := (a.nat?, b.nat?) | continue
        unless 0 < a && 0 < b && a ≤ maxShape && b ≤ maxShape do continue
        let n := a + b - 1
        let mut terms := #[]
        let complement ← mkAppM ``HSub.hSub #[← realNumeral 1, z]
        let power (x : Lean.Expr) (k : ℕ) : MetaM (Array Lean.Expr) := do
          if k = 0 then return #[]
          return #[← Telescoping.realPower x k]
        for j in [a:n + 1] do
          terms := terms.push <| ← Telescoping.realProduct
            (#[← realNumeral (n.choose j)] ++ (← power z j) ++ (← power complement (n - j)))
        let value ← Telescoping.sumTerms terms
        let general ← mkAppOptM ``Analysis.SpecialFunctions.sum_choose_eq_betainc
          #[mkNatLit n, mkNatLit a, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit a]),
            ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit a, mkNatLit n]), z]
        let some proof ← prove? (← mkEq f value) (← `(tactic|
            (rename_i h
             norm_num [Finset.sum_Icc_succ_top, Nat.choose, -one_div] at h ⊢
             first | exact h.symm | linear_combination -h))) #[general]
          | continue
        equations := equations.push (f, value, proof)
    | (name, #[a, z]) =>
        let some shape := a.nat? | continue
        unless 0 < shape && shape ≤ maxShape do continue
        let some sign ← prove? (← mkAppM ``LE.le #[← realNumeral 0, z]) (← signTactic) | continue
        let rule := if name == ``FloatLib.Numerics.igamma then ``igamma_natCast_add_one
          else ``Analysis.SpecialFunctions.igammac_natCast_add_one
        let general ← mkAppM rule #[mkNatLit (shape - 1), sign]
        let some (_, left, value) := (← instantiateMVars (← inferType general)).eq? | continue
        let some same ← prove? (← mkEq f left) (← `(tactic| (congr 1; norm_num))) | continue
        let (value, finite) ← simplifyWith finiteRules value
        equations := equations.push (f, value, ← mkEqTrans same (← mkEqTrans general finite))
    | _ => continue
  return equations

/-- Simplify the arguments of the special functions. -/
private def argumentEquations (unmet : Unmet) (e : Lean.Expr) : MetaM (Array Equation) := do
  let mut equations := #[]
  for f in subterms e fun e ↦ specialFunctions.any e.isAppOf do
    let mut current := f
    let mut proof ← mkEqRefl f
    if f.isAppOf ``FloatLib.Numerics.ndtr then continue
    for i in [0:f.getAppNumArgs] do
      let arguments := current.getAppArgs
      let (a, same) ← simplifyValue unmet arguments[i]!
      if a == arguments[i]! then continue
      let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦
        mkLambdaFVars #[x] (mkAppN current.getAppFn (arguments.set! i x))
      let next := mkAppN current.getAppFn (arguments.set! i a)
      proof ← mkEqTrans proof (← mkExpectedTypeHint (← mkCongrArg motive same)
        (← mkEq current next))
      current := next
    unless current == f do equations := equations.push (f, current, proof)
  return equations

/-- Write a fraction with a negative divisor as one with a positive divisor. -/
private def positiveDivisor (unmet : Unmet) (e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let same := (e, ← mkEqRefl e)
  let (``HDiv.hDiv, #[_, _, _, _, a, b]) := e.getAppFnArgs | return same
  unless b.isAppOf ``HSub.hSub do return same
  let some _ ← prove? (← mkAppM ``LT.lt #[b, ← realNumeral 0]) (← signTactic) | return same
  let opposite (e : Lean.Expr) : MetaM Lean.Expr := do
    let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run #[]
    let some r := ratFun? (Ideal.overAtoms atoms.size reading) | throwError "internal error"
    differenceTerm atoms (Algebra.scalePoly (-1) r.num)
  let (``HSub.hSub, _) := a.getAppFnArgs | return same
  let result ← mkAppM ``HDiv.hDiv #[← opposite a, ← opposite b]
  return (result, ← proveRational unmet e result)

/-- The value of a probability in its forms: with evaluated numerals and the special functions that
the theorems give, and with closed forms. Both come with a proof that they are equal to the value
of the result. -/
structure Forms where
  /-- The value with the functions `igamma`, `igammac`, `betainc` and `ndtr`. -/
  special : Lean.Expr × Lean.Expr
  /-- The value with closed forms. -/
  closed : Lean.Expr × Lean.Expr

/-- Simplify the value of a probability. -/
def Result.forms (result : Result) (unmet : Unmet) : MetaM Forms := do
  let start := (result.value, ← mkEqRefl result.value)
  let evaluated ← chain start fun e ↦ do
    let evaluated ← evaluateValue e
    return (evaluated.expr, ← evaluated.getProof)
  let finite ← chain evaluated (simplifyWith finiteRules)
  let based ← chain finite fun e ↦ do replaceTerms (← baseEquations e) e
  let counted ← chain based fun e ↦ do replaceTerms (← binomialEquations e) e
  let special ← chain counted fun e ↦ do replaceTerms (← argumentEquations unmet e) e
  let rooted ← chain special fun e ↦ do replaceTerms (← rootEquations e) e
  let later := (collectFVars {} result.law).fvarIds
  let written ← chain rooted fun e ↦ do replaceTerms (← closedEquations unmet e later) e
  let closed ← chain (← chain written (simplifyValue unmet ·)) (positiveDivisor unmet)
  return { special, closed }

/-- The probability of an event for a random variable with the law, from a proof of
`HasLaw X μ P`. -/
def Result.comp (result : Result) (random measure hasLaw : Lean.Expr) : MetaM Result := do
  let .forallE _ space _ _ ← whnf (← inferType random) | throwError "expected a random variable"
  let event ← withLocalDeclD `ω space fun ω ↦ do
    mkLambdaFVars #[ω] (result.event.beta #[(mkApp random ω).headBeta])
  let set ← eventSet event
  let left ← mkAppM ``MeasureTheory.Measure.real #[measure, set]
  let transfer ← mkAppOptM ``ProbabilityTheory.HasLaw.measureReal_eq
    #[none, none, none, none, none, none, none, hasLaw, result.event, result.measurable]
  let proof ← mkEqTrans transfer result.proof
  return { result with
    event, left, proof := ← mkExpectedTypeHint proof (← mkEq left result.value) }

end CAS.Command.Probability
