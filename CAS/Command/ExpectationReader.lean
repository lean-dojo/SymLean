/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ClosedFormSearch
public import CAS.Probability.Continuous
public import CAS.Probability.Discrete
public import CAS.Tactic.Constant
public import Mathlib.Tactic.NormNum.NatFactorial
public meta import CAS.Command.ClosedFormSearch
public meta import CAS.Command.Admission
public meta import CAS.Tactic.Constant
public meta import CAS.Tactic.LawRegistry
public meta import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Reading functions of random variables, and the laws of the library

`readFunction` reads a function of random variables as a polynomial in atoms. The powers with real
exponents, the reciprocals and the exponentials of the variables are atoms too, recorded as
`Leaf`s with their weights. `moments` finds the theorem with the attribute `cas_law` that gives
the moments of a law with a weight.

## Main definitions

* `readRational`, `ratFun?`, `ratFunTerm`: rational functions in atoms, and back to terms.
* `require?`, `withConditions`: the conditions on the parameters. A search records the conditions
  that it cannot prove, and runs again with them as hypotheses.
* `Weight`, `Leaf`, `readFunction`: functions of random variables.
* `Moments`, `moments`, `supports`: the registered theorems about a law.
-/

@[expose] public section

namespace CAS.Command.Expectation

/-- A reciprocal of a positive number as an exponential. -/
theorem inv_eq_exp_log {x : ℝ} (hx : 0 < x) : x⁻¹ = Real.exp (-Real.log x) := by
  rw [Real.exp_neg, Real.exp_log hx]

/-- A natural power of a positive number as an exponential. -/
theorem pow_eq_exp_log {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- A square root of a positive number as an exponential. -/
theorem sqrt_eq_exp_log {x : ℝ} (hx : 0 < x) : √x = Real.exp (Real.log x * (1 / 2)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

end CAS.Command.Expectation

end

public meta section

namespace CAS.Command.Expectation

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Telescoping (Quotient factored)
open CAS.Command.Algebra (RatFun constPoly)

/-! ## Reading -/

/-- The atoms of a reading, the coordinates of its polynomials. -/
abbrev AtomM := StateRefT (Array Lean.Expr) MetaM

/-- The coordinate of an atom. -/
def atom (e : Lean.Expr) : AtomM (Verified.Expr ℕ) := do
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducible <| isDefEq atoms[i] e then return .var i
  set (atoms.push e)
  return .var atoms.size

/-- Read a real term as a rational function in atoms: numerals, field operations and natural powers
are read, and `special` may read further terms. -/
partial def readRational (special : Lean.Expr → AtomM (Option (Verified.Expr ℕ)))
    (e : Lean.Expr) : AtomM (Verified.Expr ℕ) := do
  let e := (← instantiateMVars e).consumeMData
  if let some k := e.nat? then return .nat k
  if let some r ← special e then return r
  let read := readRational special
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← read a) (← read b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← read a) (← read b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← read a) (← read b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return .div (← read a) (← read b)
  | (``Inv.inv, #[_, _, a]) => return .div (.nat 1) (← read a)
  | (``Neg.neg, #[_, _, a]) => return .neg (← read a)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some k := k.nat? then
        unless k ≤ Admission.maxPower do throwError "an exponent is over {Admission.maxPower}"
        return .pow (← read a) k
      atom e
  | (``Nat.cast, #[_, _, k]) => if let some k := k.nat? then return .nat k else atom e
  | (``OfScientific.ofScientific, #[_, _, mantissa, sign, exponent]) =>
      if let (some m, some k) := (mantissa.rawNatLit? <|> mantissa.nat?,
          exponent.rawNatLit? <|> exponent.nat?) then
        return if sign.isConstOf ``Bool.true then .rat m (10 ^ k) else .nat (m * 10 ^ k)
      atom e
  | _ => atom e

/-- The rational function of a reading over the first `N` atoms, `none` for a division by `0`. -/
def ratFun? {N : ℕ} : Verified.Expr (Fin N) → Option (RatFun N)
  | .nat k => some (.ofPoly (constPoly N k))
  | .int k => some (.ofPoly (constPoly N k))
  | .rat p q => if q = 0 then none else some (.ofPoly (constPoly N ((p : ℚ) / q)))
  | .var i => some (.ofPoly (Algebra.varPoly i))
  | .add a b => return (← ratFun? a).add (← ratFun? b)
  | .sub a b => return (← ratFun? a).add (← ratFun? b).neg
  | .neg a => return (← ratFun? a).neg
  | .mul a b => return (← ratFun? a).mul (← ratFun? b)
  | .pow a k => return ((← ratFun? a).pow k).reduce
  | .div a b => do
      let b ← ratFun? b
      guard !(mvNormalize b.num).isEmpty
      return (← ratFun? a).div b
  | _ => none

/-- A polynomial as a real term, a sum of its positive terms minus the others. -/
def differenceTerm {N : ℕ} (atoms : Array Lean.Expr) (p : MvPoly N) : MetaM Lean.Expr := do
  let (positive, negative) := (mvNormalize p).partition (0 < ·.1)
  if positive.isEmpty then return ← Stability.signedTerm atoms p
  (mvNeg negative).foldlM (init := ← Stability.signedTerm atoms positive) fun sum term ↦ do
    mkAppM ``HSub.hSub #[sum, ← Stability.signedTerm atoms [term]]

/-- Move a negative sign into the first factor `a - b` with an odd exponent. The result is `none`
when there is no such factor. -/
private def moveSign? {N : ℕ} (factors : List (MvPoly N × ℕ)) : Option (List (MvPoly N × ℕ)) := do
  let i ← factors.findIdx? fun (p, k) ↦ k % 2 = 1 && p.any (0 < ·.1) && p.any (·.1 < 0)
  return factors.modify i fun (p, k) ↦ (mvNeg p, k)

/-- A rational function as a real term, with its linear factors apart. A factor for which
`negative` is true is written with the other sign. -/
def ratFunTerm {N : ℕ} (atoms : Array Lean.Expr) (r : RatFun N) (last : Array Lean.Expr := #[])
    (negative : MvPoly N → Bool := fun _ ↦ false) : MetaM Lean.Expr := do
  if r.num.isEmpty then return ← realNumeral 0
  let turn (product : ℚ × List (MvPoly N × ℕ)) : ℚ × List (MvPoly N × ℕ) :=
    product.2.foldr (init := (product.1, [])) fun (p, k) (c, turned) ↦
      if negative p then ((-1) ^ k * c, (mvNeg p, k) :: turned) else (c, (p, k) :: turned)
  let (a, tops) := turn (factored r.num)
  let (b, bottoms) := turn (factored r.den)
  let constant := a / b
  let (constant, tops, bottoms) :=
    if constant < 0 then
      match moveSign? tops, moveSign? bottoms with
      | some tops, _ => (-constant, tops, bottoms)
      | _, some bottoms => (-constant, tops, bottoms)
      | _, _ => (constant, tops, bottoms)
    else (constant, tops, bottoms)
  let numeral (k : ℕ) : MetaM (Array Lean.Expr) :=
    if k = 1 then pure #[] else return #[← realNumeral k]
  let powers (factors : List (MvPoly N × ℕ)) :=
    factors.toArray.mapM fun (p, k) ↦ do Telescoping.realPower (← differenceTerm atoms p) k
  let top := (← numeral constant.num.natAbs) ++ (← powers tops) ++ last
  let bottom := (← numeral constant.den) ++ (← powers bottoms)
  let term ← Quotient.toTerm ⟨top, bottom⟩
  if constant < 0 then mkAppM ``Neg.neg #[term] else return term

/-! ## Proofs of side conditions -/

/-- The value of a real term for rational values of its variables, if it is built from numerals by
the operations of a field and powers. A quotient by zero is zero, as in Mathlib. -/
private partial def valueOf? (point : FVarId → Option ℚ) (e : Lean.Expr) : Option ℚ :=
  let value := valueOf? point
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← value a) + (← value b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← value a) - (← value b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← value a) * (← value b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← value a) / (← value b)
  | (``Neg.neg, #[_, _, a]) => return -(← value a)
  | (``Inv.inv, #[_, _, a]) => return (← value a)⁻¹
  | (``HPow.hPow, #[_, _, _, _, a, k]) => return (← value a) ^ (← k.nat?)
  | (``OfNat.ofNat, #[_, k, _]) => k.rawNatLit?.map (↑)
  | _ => e.fvarId?.bind point

/-- Whether a relation between real terms holds for rational values of the variables, if both sides
have values. -/
private partial def holds? (point : FVarId → Option ℚ) (e : Lean.Expr) : Option Bool :=
  let holds := holds? point
  let compare (relation : ℚ → ℚ → Bool) (type a b : Lean.Expr) := do
    guard (type.isConstOf ``Real)
    return relation (← valueOf? point a) (← valueOf? point b)
  match e.getAppFnArgs with
  | (``LT.lt, #[type, _, a, b]) | (``GT.gt, #[type, _, b, a]) => compare (· < ·) type a b
  | (``LE.le, #[type, _, a, b]) | (``GE.ge, #[type, _, b, a]) => compare (· ≤ ·) type a b
  | (``Eq, #[type, a, b]) => compare (· == ·) type a b
  | (``Ne, #[type, a, b]) => compare (· != ·) type a b
  | (``And, #[p, q]) => return (← holds p) && (← holds q)
  | (``Or, #[p, q]) => return (← holds p) || (← holds q)
  | (``Not, #[p]) => return !(← holds p)
  | (``False, _) => some false
  | _ => none

/-- The number of points at which a statement is tested. -/
private def maxTests : ℕ := 100

/-- Whether some rational values of the variables satisfy all hypotheses, and `facts`, but not the
statement `goal`, so that it has no proof. The result is `false` when a hypothesis or the statement
is not about rational functions of real variables. -/
private def refuted (goal : Lean.Expr) (facts : Array Lean.Expr) : MetaM Bool := do
  let mut hypotheses ← facts.mapM fun h ↦ do instantiateMVars (← inferType h)
  let mut unknowns : Array FVarId := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    if declaration.type.isConstOf ``Real && !declaration.isLet then
      unknowns := unknowns.push declaration.fvarId
    else if ← isProp declaration.type then
      hypotheses := hypotheses.push (← instantiateMVars declaration.type)
  let goal ← instantiateMVars goal
  let mut state : ℕ := 20261223
  for round in [0:maxTests] do
    let mut point : Std.HashMap FVarId ℚ := {}
    for x in unknowns do
      state := (state * 1103515245 + 12345) % 2147483648
      let digits := state / 65536
      -- Numbers up to 1, 8 or 64, all of them positive in every second round.
      let value : ℚ := ((digits / 3) % 32 + 1 : ℕ) / (32 : ℚ) * (8 ^ (digits % 3) : ℕ)
      state := (state * 1103515245 + 12345) % 2147483648
      point := point.insert x <| if round % 2 = 1 && (state / 65536) % 2 = 0 then -value else value
    let some allowed := hypotheses.mapM (holds? (point[·]?)) | return false
    unless allowed.all id do continue
    let some holds := holds? (point[·]?) goal | return false
    unless holds do return true
  return false

/-- A proof of `goal` from the hypotheses in the context and the proofs `facts`, or `none`. An
inequality with a counterexample is not tried. -/
def prove? (goal : Lean.Expr) (tactic : TSyntax `tactic) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  if [``LT.lt, ``LE.le, ``Ne, ``And, ``Or, ``False].any goal.isAppOf then
    if ← refuted goal facts then return none
  Stability.prove? goal tactic facts

/-- The tactic for sign conditions that follow from the hypotheses by linear arithmetic, or from the
signs of the parts. -/
def linearSignTactic : MetaM (TSyntax `tactic) :=
  `(tactic| first
    | assumption
    | positivity
    | (norm_num; done)
    | linarith
    | (constructor <;> first | assumption | positivity | (norm_num; done) | linarith)
    | (refine ne_of_gt ?_; first | positivity | linarith)
    | (refine ne_of_lt ?_; linarith)
    | (norm_cast <;> first | assumption | lia))

/-- The tactic for sign conditions. -/
def signTactic : MetaM (TSyntax `tactic) := do
  `(tactic| first | $(← linearSignTactic):tactic | nlinarith)

/-- The conditions on the parameters that a search needs and that do not follow from the
hypotheses. -/
abbrev Unmet := IO.Ref (Array Lean.Expr)

/-- What the hypotheses say about a condition. -/
inductive Decision where
  /-- They prove it. -/
  | proved (proof : Lean.Expr)
  /-- They refute it. -/
  | refuted
  /-- Neither was found. -/
  | undecided
  deriving Inhabited

/-- Try to prove and to refute a condition from the hypotheses. -/
def decideCondition (condition : Lean.Expr) : MetaM Decision := do
  if let some proof ← prove? condition (← signTactic) then return .proved proof
  let refutation? ← prove? (mkNot condition) (← `(tactic| first
    | (norm_num; done)
    | (push Not; first | positivity | linarith)
    | (intro h; linarith)))
  if refutation?.isSome then return .refuted
  -- A condition on constants, such as `√2 ≤ 2`.
  unless condition.hasFVar do
    if let some proof ← prove? condition (← `(tactic| cas)) then return .proved proof
    if (← prove? (mkNot condition) (← `(tactic| (push Not; cas)))).isSome then return .refuted
  return .undecided

/-- Record a condition on the parameters that is not decided. One without parameters is an error. -/
def Unmet.record (unmet : Unmet) (condition : Lean.Expr) : MetaM Unit := do
  unless condition.hasFVar do
    throwError "the formula needs {← renderProp condition}, and this was not decided"
  unmet.modify (·.push condition)

/-- A proof of a condition. Without one the condition is recorded in `unmet` and the result is
`none`. A condition that the hypotheses refute is an error, and so is one without parameters that is
not decided. -/
def require? (unmet : Unmet) (condition : Lean.Expr) : MetaM (Option Lean.Expr) := do
  match ← decideCondition condition with
  | .proved proof => return some proof
  | .refuted => throwError "the formula needs {← renderProp condition}, which is false here"
  | .undecided =>
      unmet.record condition
      return none

/-- The value of a rational constant. -/
def rational? (e : Lean.Expr) : MetaM (Option ℚ) := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run #[]
  unless atoms.isEmpty do return none
  let some r := ratFun? (Ideal.overAtoms 0 reading) | return none
  let (some a, some b) := (Algebra.constValue? r.num, Algebra.constValue? r.den) | return none
  return some (a / b)

/-- The condition `0 < b - a` for `a < b` as a bound on one parameter when it is one, the same for
`a ≤ b`, the conditions `a ≠ b` and `a = b` with positive coefficients on both sides, and any other
condition as it is. -/
def tidyCondition (condition : Lean.Expr) : MetaM Lean.Expr := do
  let (relation, arguments) := condition.getAppFnArgs
  unless [``LT.lt, ``LE.le, ``Ne, ``Eq].contains relation do return condition
  let some type := arguments[0]? | return condition
  let #[a, b] := arguments.extract (arguments.size - 2) | return condition
  unless type.isConstOf ``Real do return condition
  let (difference, atoms) ← (do
    return Verified.Expr.sub (← readRational (fun _ ↦ return none) b)
      (← readRational (fun _ ↦ return none) a) : AtomM _).run #[]
  let N := atoms.size
  let some r := ratFun? (Ideal.overAtoms N difference) | return condition
  unless r.isPoly do return condition
  let some c := Algebra.constValue? r.den | return condition
  let p := Algebra.scalePoly (1 / c) r.num
  if Algebra.isConstant p then return condition
  let (content, primitive) := Algebra.primitivePart p
  if relation == ``Ne || relation == ``Eq then
    let (positive, negative) := primitive.partition fun (c, _) ↦ 0 < c
    let (left, right) := if positive.isEmpty then (mvNeg negative, [])
      else (positive, mvNeg negative)
    return ← mkAppM relation
      #[← Stability.signedTerm atoms left, ← Stability.signedTerm atoms right]
  let sign := Stability.Condition.ofPoly
    (Algebra.scalePoly (if content < 0 then -1 else 1) primitive)
  let positive ← sign.toProp atoms
  mkAppM relation (positive.getAppArgs.extract 2)

/-- The hypotheses that do not follow from the others by linear arithmetic. -/
private def irredundant (hypotheses : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut kept := hypotheses
  for h in hypotheses do
    let outside := hypotheses.filter fun x ↦ x == h || !kept.contains x
    let goal ← mkFreshExprSyntheticOpaqueMVar (← inferType h)
    let saved ← saveState
    try
      let cleared ← outside.foldrM (fun x goal ↦ goal.clear x.fvarId!) goal.mvarId!
      let remaining ← KernelReadBack.withSuppressedMessagesMeta <|
        KernelReadBack.runTacticOnGoal cleared (← `(tactic| linarith))
      if remaining.isEmpty then kept := kept.filter (· != h)
    catch _ => pure ()
    saved.restore
  return kept

/-- What a run of a search under some conditions gives. -/
private inductive Run (β : Type) where
  /-- The search ended, and its result was used. -/
  | done (value : β)
  /-- The search needs these conditions. -/
  | needs (conditions : Array Lean.Expr)
  /-- The search ended, and these conditions imply all. -/
  | follows (conditions : Array Lean.Expr)

private instance {β : Type} : Inhabited (Run β) := ⟨.needs #[]⟩

/-- Run `action`, which records the conditions that it cannot prove. They become hypotheses, and the
action runs again, until it needs no further ones. When some of them follow from the others, it runs
once more without them. `k` receives the hypotheses and the result. The conditions are refused when
the arithmetic check `Stability.hypothesesContradict` finds a contradiction among them and the
hypotheses of the local context. -/
partial def withConditions {α β : Type} [Inhabited β] (action : Unmet → MetaM α)
    (k : Array Lean.Expr → α → MetaM β) : MetaM β := do
  let run (conditions : Array Lean.Expr) (shorten : Bool) : MetaM (Run β) :=
    withLocalDeclsDND (conditions.map fun c ↦ (`h, c)) fun hypotheses ↦ do
      let unmet ← IO.mkRef #[]
      let result ← try Sum.inl <$> action unmet catch error => pure (Sum.inr error)
      let missing ← unmet.get
      if missing.isEmpty then
        match result with
        | .inr error => throw error
        | .inl value =>
            if shorten then Stability.refuseContradiction
            let kept ← if shorten then irredundant hypotheses else pure hypotheses
            if kept.size < hypotheses.size then
              return .follows (← kept.mapM fun h ↦ inferType h)
            return .done (← k hypotheses value)
      let mut conditions := conditions
      for condition in missing do
        let condition ← tidyCondition (← instantiateMVars condition)
        unless ← conditions.anyM fun c ↦ isDefEq c condition do
          conditions := conditions.push condition
      return .needs conditions
  let rec search (conditions : Array Lean.Expr) (fuel : ℕ) : MetaM β := do
    match ← run conditions true with
    | .done value => return value
    | .needs more =>
        if more.size = conditions.size || fuel = 0 then
          throwError "the search for the conditions on the parameters did not stop"
        search more (fuel - 1)
    | .follows fewer =>
        if let .done value ← run fewer false then return value
        let .done value ← run conditions false | throwError "internal error: the conditions"
        return value
  search #[] 8

/-! ## Weights -/

/-- A weight `x ^ power * (1 - x) ^ complement * exp (slope x)` of one variable. The exponents are
rational functions in the atoms, and `0` for none. -/
structure Weight where
  /-- The exponent of `x`. -/
  power : Verified.Expr ℕ := .nat 0
  /-- The exponent of `1 - x`. -/
  complement : Verified.Expr ℕ := .nat 0
  /-- The factor of `x` in the exponential. -/
  slope : Verified.Expr ℕ := .nat 0
  deriving Inhabited

/-- A term that is a constant `exp constant` times a weight for each variable. -/
structure Leaf where
  /-- The term. -/
  term : Lean.Expr
  /-- The coordinate of the term. -/
  index : ℕ
  /-- The logarithm of the constant. -/
  constant : Verified.Expr ℕ := .nat 0
  /-- The weights. -/
  weights : Array Weight

/-- The state of a reading of a function: the terms with weights found so far. -/
abbrev ReadM := StateRefT (Array Leaf) AtomM

/-- The coordinates of the variables of a function are the first ones. -/
private def variableIndex? (points : Array Lean.Expr) (e : Lean.Expr) : Option ℕ :=
  points.findIdx? (· == e)

/-- The coefficients of an affine form in the first `n` coordinates, the constant last. -/
private def affine? (n : ℕ) (form : Verified.Expr ℕ) (N : ℕ) :
    Option (Array (Verified.Expr ℕ) × Verified.Expr ℕ) := do
  let r ← ratFun? (Ideal.overAtoms N form)
  let degree (p : MvPoly N) : ℕ := p.foldl (init := 0) fun d (_, m) ↦
    max d (((List.finRange N).filter (·.val < n)).foldl (fun s i ↦ s + m i) 0)
  guard (degree r.den = 0 && degree r.num ≤ 1)
  let part (p : MvPoly N) : Verified.Expr ℕ :=
    .div ((mvPolyExpr p).mapVars fun i ↦ .var i.val) ((mvPolyExpr r.den).mapVars fun i ↦ .var i.val)
  let slopes := (Array.range n).map fun i ↦
    part <| (r.num.filter fun (_, m) ↦ (List.finRange N).any fun j ↦ j.val = i && m j = 1).map
      fun (c, m) ↦ (c, fun j ↦ if j.val = i then 0 else m j)
  let constant := part <| r.num.filter fun (_, m) ↦
    (List.finRange N).all fun j ↦ n ≤ j.val || m j = 0
  return (slopes, constant)

/-- Render a term with the name `X` for a point `X ω`. -/
private def renderOver (points : Array Lean.Expr) (e : Lean.Expr) : MetaM String := do
  let names ← points.mapM fun x ↦ x.getAppFn.fvarId!.getUserName
  withLocalDeclsD (names.map (·, fun _ ↦ pure (mkConst ``Real))) fun xs ↦
    renderTerm (e.replace fun a ↦ (points.idxOf? a).bind (xs[·]?))

/-- Read a function of the variables `points` as a polynomial in atoms, where the powers with real
exponents, the reciprocals and the exponentials of the variables are atoms and are recorded with
their weights. -/
partial def readFunction (points : Array Lean.Expr) (e : Lean.Expr) :
    ReadM (Verified.Expr ℕ) := do
  let n := points.size
  let e := (← instantiateMVars e).consumeMData
  let random (e : Lean.Expr) : Bool := points.any fun x ↦ x.occurs e
  let parameter (e : Lean.Expr) : ReadM (Verified.Expr ℕ) := liftM (m := AtomM) do
    readRational (fun e ↦ do
      -- A reciprocal of a parameter is an atom, so that the function is a polynomial in the atoms.
      match e.getAppFnArgs with
      | (``Inv.inv, #[_, _, a]) => if a.nat?.isNone then some <$> atom e else return none
      | _ => return none) e
  let leaf (term : Lean.Expr) (constant : Verified.Expr ℕ) (weights : Array Weight) :
      ReadM (Verified.Expr ℕ) := do
    let .var index ← (atom term : AtomM _) | unreachable!
    unless (← get).any (·.index = index) do
      modify (·.push { term, index, constant, weights })
    return .var index
  let single (i : ℕ) (w : Weight) : Array Weight := (Array.replicate n {}).set! i w
  let unread {α : Type} : ReadM α := do throwError "the function has the term \
      {← renderOver points e}, and only polynomials, powers x ^ s and exponentials of linear \
      forms in the variables are read"
  /- The base `x` or `1 - x` of a power. -/
  let base? (a : Lean.Expr) : ReadM (Option (Verified.Expr ℕ → Array Weight)) := do
    let atoms ← getThe (Array Lean.Expr)
    let reading ← readFunction points a
    let atoms' ← getThe (Array Lean.Expr)
    let some (slopes, constant) := affine? n reading atoms'.size | return none
    set atoms
    let value (form : Verified.Expr ℕ) : Option ℚ := do
      let r ← ratFun? (Ideal.overAtoms atoms'.size form)
      Algebra.constValue? r.num |>.bind fun a ↦ Algebra.constValue? r.den |>.map (a / ·)
    let nonzero := (List.range n).filter fun i ↦ value slopes[i]! != some 0
    let [i] := nonzero | return none
    match value slopes[i]!, value constant with
    | some 1, some 0 => return some fun s ↦ single i { power := s }
    | some (-1), some 1 => return some fun s ↦ single i { complement := s }
    | _, _ => return none
  if !random e then return ← parameter e
  if let some i := variableIndex? points e then return .var i
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return .add (← readFunction points a) (← readFunction points b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return .sub (← readFunction points a) (← readFunction points b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return .mul (← readFunction points a) (← readFunction points b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← readFunction points a)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      if !random b then
        if let some k := b.nat? then return .div (← readFunction points a) (.nat k)
      return .mul (← readFunction points a) (← readFunction points (← mkAppM ``Inv.inv #[b]))
  | (``Inv.inv, #[_, _, a]) =>
      let inverse (a : Lean.Expr) : ReadM (Verified.Expr ℕ) := do
        readFunction points (← mkAppM ``Inv.inv #[a])
      match a.getAppFnArgs with
      | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← inverse a) (← inverse b)
      | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
          return .mul (← inverse a) (← readFunction points b)
      | (``Neg.neg, #[_, _, a]) => return .neg (← inverse a)
      | (``Inv.inv, #[_, _, a]) => readFunction points a
      | (``Real.exp, #[a]) =>
          readFunction points (mkApp (mkConst ``Real.exp) (← mkAppM ``Neg.neg #[a]))
      | (``HPow.hPow, #[_, _, _, _, b, k]) =>
          let some k := k.nat? | unread
          return .pow (← inverse b) k
      | _ =>
          let some weights ← base? a | unread
          leaf e (.nat 0) (weights (.int (-1)))
  | (``Real.exp, #[a]) =>
      let reading ← readFunction points a
      let some (slopes, constant) := affine? n reading (← getThe (Array Lean.Expr)).size | unread
      leaf e constant (slopes.map fun slope ↦ { slope })
  | (``Real.sqrt, #[a]) =>
      let some weights ← base? a | unread
      leaf e (.nat 0) (weights (.rat 1 2))
  | (``HPow.hPow, #[_, exponent, _, _, a, k]) =>
      if let some k := k.nat? then
        if exponent.isConstOf ``Nat then
          unless k ≤ Admission.maxPower do
            throwError "an exponent is over {Admission.maxPower}"
          return .pow (← readFunction points a) k
      if exponent.isConstOf ``Real && !random k then
        let some weights ← base? a | unread
        return ← leaf e (.nat 0) (weights (← parameter k))
      unread
  | _ => unread

/-! ## Laws -/

/-- The rules that evaluate the products, factorials and conditions in the values of a theorem. -/
private def valueRules : Array Name := #[``Finset.prod_range_succ, ``Finset.prod_range_zero,
  ``Nat.factorial, ``Nat.doubleFactorial, ``Probability.uniformExpMoment, ``NNReal.coe_mk,
  ``NNReal.coe_zero, ``NNReal.coe_one, ``NNReal.coe_ofNat,
  ``Nat.cast_zero, ``Nat.cast_one, ``Nat.cast_ofNat, ``Nat.cast_mul, ``Nat.cast_add,
  ``Real.rpow_one, ``Real.rpow_zero, ``Real.exp_zero, ``Real.Gamma_one, ``Real.Gamma_two,
  ``Real.Gamma_one_half_eq,
  ``Real.one_rpow, ``one_mul, ``mul_one, ``zero_mul, ``mul_zero, ``add_zero, ``zero_add, ``sub_zero,
  ``pow_zero, ``pow_one, ``one_pow, ``ite_true, ``ite_false, ``div_one, ``Int.cast_ofNat,
  ``Int.cast_one, ``Int.cast_zero, ``Int.cast_neg, ``Set.Icc.coe_one, ``Set.Icc.coe_zero,
  ``Real.rpow_ofNat, ``Real.rpow_natCast, ``Real.zero_rpow, ``ne_eq, ``neg_eq_zero, ``one_ne_zero,
  ``not_false_eq_true, ``div_eq_zero_iff, ``or_false, ``false_or, ``OfNat.ofNat_ne_zero,
  ``ProbabilityTheory.beta]

/-- Evaluate the value of a theorem at a numeral, with a proof. -/
def evaluateValue (e : Lean.Expr) : MetaM Simp.Result := do
  let mut theorems : SimpTheorems := {}
  for rule in valueRules do
    theorems ← if ← isProp (← getConstInfo rule).type then theorems.addConst rule
      else theorems.addDeclToUnfold rule
  let context ← Simp.mkContext { decide := true } (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e context (simprocs := #[← Simp.getSimprocs])).1

/-- The moments of a law with a weight: the instance of a registered theorem. -/
structure Moments where
  /-- The registered theorem. -/
  theoremName : Name
  /-- The law. -/
  law : Lean.Expr
  /-- The weight. -/
  weight : Lean.Expr
  /-- The nodes, a function on the natural numbers. -/
  nodes : Lean.Expr
  /-- The values, a function on the natural numbers. -/
  values : Lean.Expr
  /-- The proof of `HasMoments law weight nodes values d`. -/
  proof : Lean.Expr
  deriving Inhabited

/-- Instantiate a registered theorem by unification of its conclusion with `match?`, and prove or
record its conditions. The result is `none` when the conclusion is another one, and the proof is
absent when a condition was recorded. -/
def instantiate? (unmet : Unmet) (theoremName : Name)
    (match? : Lean.Expr → MetaM Bool) : MetaM (Option (Lean.Expr × Option Lean.Expr)) := do
  let value ← mkConstWithFreshMVarLevels theoremName
  let (arguments, _, conclusion) ← forallMetaTelescope (← inferType value)
  unless ← match? conclusion do return none
  let mut complete := true
  for argument in arguments do
    if ← argument.mvarId!.isAssigned then continue
    let type ← instantiateMVars (← inferType argument)
    unless ← isProp type do throwError "internal error: {theoremName} has a free parameter"
    let simplified ← evaluateValue type
    if simplified.expr.isTrue then
      argument.mvarId!.assign (← mkOfEqTrue (← simplified.getProof))
      continue
    if simplified.expr.isFalse then
      throwError "the formula needs {← renderProp type}, which is false here"
    let condition ← match simplified.expr.not?.bind (·.eq?) with
      | some (_, a, b) => mkAppM ``Ne #[a, b]
      | none => pure simplified.expr
    match ← require? unmet condition with
    | some proof => argument.mvarId!.assign (← simplified.mkEqMPR proof)
    | none => complete := false
  let conclusion ← instantiateMVars conclusion
  unless complete do return some (conclusion, none)
  return some (conclusion, some (← instantiateMVars (mkAppN value arguments)))

/-- The text of a law in messages. -/
def lawText (law : Lean.Expr) : MetaM MessageData := do
  let law := match law.getAppFnArgs with
    | (``MeasureTheory.Measure.map, #[_, _, _, _, _, law]) => law
    | _ => law
  return m!"{law}"

/-- The law in a registered theorem of either kind. -/
private def lawOf? (conclusion : Lean.Expr) : Option Lean.Expr :=
  match conclusion.getAppFnArgs with
  | (``Probability.HasMoments, arguments) => arguments[0]?
  | (``Filter.Eventually, arguments) => do
      let (``MeasureTheory.ae, arguments) := (← arguments.back?).getAppFnArgs | none
      arguments.back?
  | _ => none

/-- Whether `law'`, the law of a theorem, is `law` or its definition. Only the head is unfolded, so
that two different laws are told apart quickly. -/
def matchLaw (law' law : Lean.Expr) : MetaM Bool := do
  if ← withReducible <| isDefEq law' law then return true
  if law'.getAppFn == law.getAppFn then return false
  let some law ← unfoldDefinition? law | return false
  withReducible <| isDefEq law' law

/-- Whether some registered theorem gives moments of a law. -/
def isKnownLaw (law : Lean.Expr) : MetaM Bool := do
  (← LawRegistry.theorems ``Probability.HasMoments).anyM fun theoremName ↦
    withoutModifyingState do
      let (_, _, conclusion) ← forallMetaTelescope (← getConstInfo theoremName).type
      let some law' := lawOf? conclusion | return false
      matchLaw law' law

/-- The moments of `law` with the weight `weight` up to the order `d`. -/
def moments (unmet : Unmet) (law weight : Lean.Expr) (d : ℕ) : MetaM (Option Moments) := do
  let mut failure? := none
  for theoremName in ← LawRegistry.theorems ``Probability.HasMoments do
    let saved ← saveState
    let before ← unmet.get
    let result ← try
        instantiate? unmet theoremName fun conclusion ↦ do
          let #[law', weight', _, _, d'] := conclusion.getAppArgs | return false
          unless ← matchLaw law' law do return false
          isDefEq weight' weight <&&> isDefEq d' (mkNatLit d)
      catch error =>
        failure? := failure? <|> some error
        pure none
    match result with
    | some (conclusion, proof?) =>
        let #[_, _, nodes, values, _] := conclusion.getAppArgs | unreachable!
        return proof?.map ({ theoremName, law, weight, nodes, values, proof := · })
    | none =>
        saved.restore
        unmet.set before
  if let some failure := failure? then throw failure
  let weightText : MetaM String := lambdaTelescope weight fun _ body ↦ do
    return s!"{← renderTerm body} times powers of the variable"
  if ← isKnownLaw law then
    throwError "no formula is known for the expectation of {← weightText} under the law\
      {indentD (← lawText law)}"
  throwError "no moments are known for the law{indentD (← lawText law)}\nA theorem with the \
    attribute `cas_law` would give them."

/-- The facts that hold almost everywhere under a law, with their proofs of `∀ᵐ x ∂law, p x`. -/
def supports (unmet : Unmet) (law : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut facts := #[]
  for theoremName in ← LawRegistry.theorems ``Filter.Eventually do
    let saved ← saveState
    let result ← instantiate? unmet theoremName fun conclusion ↦ do
      let some law' := lawOf? conclusion | return false
      matchLaw law' law
    match result with
    | some (_, some proof) => facts := facts.push proof
    | some (_, none) => pure ()
    | none => saved.restore
  return facts

end CAS.Command.Expectation
