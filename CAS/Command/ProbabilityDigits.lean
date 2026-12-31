/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Digits
public import CAS.Command.ProbabilitySolver
public import CAS.Probability.TailEnclosure
public meta import CAS.Command.Digits
public meta import CAS.Command.ProbabilitySolver
public meta import CAS.Probability.TailEnclosure

/-!
# Digits of probabilities

`Enclosed.at` encloses a sum of values of the functions `igamma`, `igammac`, `betainc` and `ndtr`
and of elementary constants. The kernel checks an enclosure of `FloatLib` for each special function
(`TailFunction.isWithin`), `cas` proves the bounds of the elementary constants, and linear
arithmetic adds them up.

## Main definitions

* `Leaf`: a part of the sum with a way to enclose it.
* `Enclosed`: the sum, with `Enclosed.at` for an enclosure at a precision.
* `Enclosed.prove`: a proof of bounds.
* `findDigits`: the first digits.
* `optionalDigits`: a search for digits next to an exact value, which can fail.
-/

public meta section

namespace CAS.Command.Probability

open Lean Meta Elab
open CAS.Continuum
open CAS.Probability (TailFunction)
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation

/-- Run `x` with the limits of elaboration that the enclosures of `FloatLib` and numerals with many
digits need: a larger recursion depth and larger exponents. -/
def withLargeNumerals {m : Type → Type} [MonadWithOptions m] {α : Type} (x : m α) : m α :=
  withOptions (fun o ↦ Lean.exponentiation.threshold.set
    (maxRecDepth.set o (max (maxRecDepth.get o) 100000)) 10000) x

/-! ## Constants -/

/-- An elementary constant, for the interval evaluator. -/
structure Constant where
  /-- The term. -/
  term : Lean.Expr
  /-- Its reification. -/
  reified : Verified.Expr (Fin 0)
  /-- Its value when it is rational. -/
  value? : Option ℚ
  deriving Inhabited

/-- Read an elementary constant. -/
def Constant.read? (e : Lean.Expr) : MetaM (Option Constant) := do
  let some (_, _, reified) ← RealExpression.closed? e | return none
  return some { term := e, reified, value? := ← rational? e }

/-- Round an interval outwards to the decimal places that `bits` bits give, and more for a small
value. -/
def rounded (I : RationalInterval) (bits : ℕ) : RationalInterval :=
  let small := if 0 < I.lo then (-(Digits.decimalExponent I.lo)).toNat else 0
  let scale : ℚ := 10 ^ (bits * 3 / 10 + 2 + small)
  let (lo, hi) := (⌊I.lo * scale⌋ / scale, ⌈I.hi * scale⌉ / scale)
  if h : lo ≤ hi then ⟨⟨lo, hi⟩, h⟩ else I

/-- An enclosure of a constant with about `bits` bits. -/
def Constant.enclose (c : Constant) (bits : ℕ) : Option RationalInterval :=
  match c.value? with
  | some q => some (.const q)
  | none =>
      let p := DigitsEval.precisionFor (bits * 3 / 10 + 1)
      (DigitsEval.eval p DigitsEval.closedEnv (Digits.enclosed p c.reified).1).map (rounded · bits)

/-- Prove `a ≤ b` between constants. -/
private def proveLe (a b : Lean.Expr) : MetaM Lean.Expr := do
  let statement ← mkAppM ``LE.le #[a, b]
  let some proof ← prove? statement (← `(tactic| first | (norm_num; done) | cas))
    | throwError "the bound{indentExpr statement}\nwas not proved"
  return proof

/-- Bounds of a constant: two rational numbers with proofs of `lo ≤ c` and `c ≤ hi`. -/
def Constant.bounds (c : Constant) (bits : ℕ) : MetaM (ℚ × ℚ × Lean.Expr × Lean.Expr) := do
  let some I := c.enclose bits | throwError "the constant{indentExpr c.term}\nhas no enclosure"
  return (I.lo, I.hi, ← proveLe (← Stability.rationalTerm I.lo) c.term,
    ← proveLe c.term (← Stability.rationalTerm I.hi))

/-! ## The parts of a sum -/

/-- A part of a sum. -/
inductive Leaf where
  /-- A value of a special function. -/
  | tail (term : Lean.Expr) (function : TailFunction) (argument : Constant)
  /-- An elementary constant. -/
  | constant (c : Constant)
  deriving Inhabited

/-- The term of a part. -/
def Leaf.term : Leaf → Lean.Expr
  | .tail term .. => term
  | .constant c => c.term

/-- The name of a tail function in the output. -/
def _root_.CAS.Probability.TailFunction.name : TailFunction → String
  | .normal => "ndtr"
  | .gammaLower _ => "igamma"
  | .gammaUpper _ => "igammac"
  | .beta .. => "betainc"

/-- Why a tail function is not enclosed at arguments with the upper bound `z`, or `none` when it is.
The number of terms grows with the parameters of the incomplete gamma and beta functions and with
the argument of the incomplete gamma functions, and the kernel needs about 10 seconds at these
limits. The normal distribution function has short bounds at large arguments. -/
def _root_.CAS.Probability.TailFunction.refusal? (function : TailFunction) (z : ℚ) :
    Option String :=
  let over (what : String) (q : ℚ) (limit : ℕ) : Option String :=
    if q ≤ limit then none else some s!"{what} of {function.name} is over {limit}"
  match function with
  | .normal => none
  | .gammaLower a | .gammaUpper a =>
      over "the parameter" a 2000 <|> over "the upper bound of the argument" z 2000
  | .beta a b => over "a parameter" (max a b) (if a.den = 1 && b.den = 1 then 10000 else 1000)

/-- The tail function of a term. -/
private def tail? (e : Lean.Expr) : MetaM (Option (TailFunction × Lean.Expr)) := do
  match e.getAppFnArgs with
  | (``FloatLib.Numerics.ndtr, #[z]) => return some (.normal, z)
  | (``FloatLib.Numerics.igamma, #[a, z]) => return (← rational? a).map (.gammaLower ·, z)
  | (``FloatLib.Numerics.igammac, #[a, z]) => return (← rational? a).map (.gammaUpper ·, z)
  | (``FloatLib.Numerics.betainc, #[a, b, z]) => do
      let (some a, some b) := (← rational? a, ← rational? b) | return none
      return some (.beta a b, z)
  | _ => return none

/-- An enclosure of a part, or the reason why there is none. -/
def Leaf.enclose (leaf : Leaf) (bits : ℕ) : Except String RationalInterval := do
  let found (I? : Option RationalInterval) : Except String RationalInterval :=
    I?.elim (.error "no enclosure of a part of it was found") .ok
  match leaf with
  | .constant c => found (c.enclose bits)
  | .tail _ function argument =>
      let I ← found (argument.enclose bits)
      if let some reason := function.refusal? I.hi then throw reason
      let J := function.enclose bits I.lo I.hi
      found (if h : J.lo ≤ J.hi then some (rounded ⟨⟨J.lo, J.hi⟩, h⟩ bits) else none)

/-- Proofs of `lo ≤ e` and `e ≤ hi` for a part. -/
def Leaf.bounds (leaf : Leaf) (bits : ℕ) : MetaM (Lean.Expr × Lean.Expr) := do
  match leaf with
  | .constant c =>
      let (_, _, lower, upper) ← c.bounds bits
      return (lower, upper)
  | .tail term function argument => do
      let (z₁, z₂, below, above) ← argument.bounds bits
      let .ok I := leaf.enclose bits | throwError "internal error: an enclosure"
      let (lo, hi) := (I.lo, I.hi)
      let check ← mkEq (mkAppN (mkConst ``TailFunction.isWithin) #[toExpr function, toExpr bits,
        toExpr z₁, toExpr z₂, toExpr lo, toExpr hi]) (mkConst ``Bool.true)
      let checked ← CAS.CEGA.Elaboration.decideClosedCertificate check false
      let z := argument.term
      let inside ← mkAppM ``Membership.mem #[mkApp (mkConst ``TailFunction.domain)
        (toExpr function), z]
      let (first, last) := (← Stability.rationalTerm z₁, ← Stability.rationalTerm z₂)
      let castOf (q : ℚ) (e bound : Lean.Expr) (isLower : Bool) : MetaM Lean.Expr := do
        -- The bound with the cast of the rational number that the check has.
        let cast ← mkAppOptM ``Rat.cast #[mkConst ``Real, none, toExpr q]
        let some same ← prove? (← mkEq e cast) (← `(tactic| norm_num))
          | throwError "internal error: a cast"
        let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
          mkLambdaFVars #[x] (← if isLower then mkAppM ``LE.le #[x, z] else mkAppM ``LE.le #[z, x])
        mkEqMP (← mkCongrArg motive same) bound
      let member ← match function with
        | .normal => mkExpectedTypeHint (mkConst ``True.intro) inside
        | .gammaLower _ | .gammaUpper _ =>
            mkExpectedTypeHint (← proveLe (← realNumeral 0) z) inside
        | .beta .. =>
            mkExpectedTypeHint (← mkAppM ``And.intro
              #[← proveLe (← realNumeral 0) z, ← proveLe z (← realNumeral 1)]) inside
      let general ← mkAppM ``TailFunction.bounds_of_isWithin
        #[checked, member, ← castOf z₁ first below true, ← castOf z₂ last above false]
      -- The value with the parameters as they are written.
      let value := mkApp2 (mkConst ``TailFunction.value) (toExpr function) z
      let some same ← prove? (← mkEq value term) (← `(tactic|
          (simp only [CAS.Probability.TailFunction.value] <;> (congr 1 <;> norm_num))))
        | throwError "internal error: the parameters of{indentExpr term}"
      let transport (bound : Lean.Expr) (isLower : Bool) (q : ℚ) : MetaM Lean.Expr := do
        let cast ← mkAppOptM ``Rat.cast #[mkConst ``Real, none, toExpr q]
        let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
          mkLambdaFVars #[x]
            (← if isLower then mkAppM ``LE.le #[cast, x] else mkAppM ``LE.le #[x, cast])
        mkEqMP (← mkCongrArg motive same) bound
      return (← transport (← mkAppM ``And.left #[general]) true lo,
        ← transport (← mkAppM ``And.right #[general]) false hi)

/-! ## Sums -/

/-- A sum of parts, as a tree. -/
inductive Tree where
  /-- The part with this index. -/
  | leaf (i : ℕ)
  /-- A rational number. -/
  | number (q : ℚ)
  /-- A sum. -/
  | add (a b : Tree)
  /-- A difference. -/
  | sub (a b : Tree)
  /-- A rational multiple. -/
  | scale (q : ℚ) (a : Tree)
  deriving Inhabited

/-- The enclosure of a tree. -/
def Tree.enclose (leaves : Array RationalInterval) : Tree → ℚ × ℚ
  | .leaf i => ((leaves[i]?.map (·.lo)).getD 0, (leaves[i]?.map (·.hi)).getD 0)
  | .number q => (q, q)
  | .add a b =>
      let (a₁, a₂) := a.enclose leaves
      let (b₁, b₂) := b.enclose leaves
      (a₁ + b₁, a₂ + b₂)
  | .sub a b =>
      let (a₁, a₂) := a.enclose leaves
      let (b₁, b₂) := b.enclose leaves
      (a₁ - b₂, a₂ - b₁)
  | .scale q a =>
      let (a₁, a₂) := a.enclose leaves
      if 0 ≤ q then (q * a₁, q * a₂) else (q * a₂, q * a₁)

/-- A closed value that is a sum of parts. -/
structure Enclosed where
  /-- The value. -/
  term : Lean.Expr
  /-- The parts. -/
  leaves : Array Leaf
  /-- The sum. -/
  tree : Tree
  deriving Inhabited

/-- Read a value. The result is `none` when a part is not closed or has no enclosure. -/
partial def Enclosed.read? (e : Lean.Expr) : MetaM (Option Enclosed) := do
  if e.hasFVar || e.hasMVar then return none
  let (tree?, leaves) ← (read e).run #[]
  return tree?.map ({ term := e, leaves, tree := · })
where
  /-- Read a sum, and collect its parts. -/
  read (e : Lean.Expr) : StateRefT (Array Leaf) MetaM (Option Tree) := do
    if let some q ← rational? e then return some (.number q)
    let isSpecial := (e.find? fun e ↦ specialFunctions.any e.isConstOf).isSome
    unless isSpecial do
      let some c ← Constant.read? e | return none
      return some (← push (.constant c))
    if let some (function, z) ← tail? e then
      let some argument ← Constant.read? z | return none
      return some (← push (.tail e function argument))
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
        let (some a, some b) := (← read a, ← read b) | return none
        return some (.add a b)
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
        let (some a, some b) := (← read a, ← read b) | return none
        return some (.sub a b)
    | (``Neg.neg, #[_, _, a]) => return (← read a).map (.scale (-1))
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
        if let some q ← rational? a then return (← read b).map (.scale q)
        let some q ← rational? b | return none
        return (← read a).map (.scale q)
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
        let some q ← rational? b | return none
        return (← read a).map (.scale q⁻¹)
    | _ => return none
  /-- The index of a part. -/
  push (leaf : Leaf) : StateRefT (Array Leaf) MetaM Tree := do
    let leaves ← get
    if let some i := leaves.findIdx? (·.term == leaf.term) then return .leaf i
    set (leaves.push leaf)
    return .leaf leaves.size

/-- An enclosure with about `bits` bits, or the reason why there is none. -/
def Enclosed.at (value : Enclosed) (bits : ℕ) : Except String RationalInterval := do
  let (lo, hi) := value.tree.enclose (← value.leaves.mapM (·.enclose bits))
  if h : lo ≤ hi then return ⟨⟨lo, hi⟩, h⟩ else throw "the enclosures of its parts are empty"

/-- Prove a statement `p e` about the value from enclosures of its parts with `bits` bits. The
statement is linear in the value. -/
def Enclosed.prove (value : Enclosed) (bits : ℕ) (statement : Lean.Expr → MetaM Lean.Expr)
    (tactic : TSyntax `tactic) : MetaM Lean.Expr := withLargeNumerals do
  let mut facts := #[]
  for leaf in value.leaves do
    let (lower, upper) ← leaf.bounds bits
    facts := facts ++ #[lower, upper]
  let terms := value.leaves.map (·.term)
  -- The parts are variables for the linear arithmetic.
  let real := mkConst ``Real
  let general ← withLocalDeclsD (terms.map fun _ ↦ (`x, fun _ ↦ pure real)) fun xs ↦ do
    let abstracted (e : Lean.Expr) : Lean.Expr :=
      e.replace fun a ↦ (terms.idxOf? a).bind (xs[·]?)
    let types ← facts.mapM fun fact ↦ return abstracted (← instantiateMVars (← inferType fact))
    withLocalDeclsDND (types.map (`h, ·)) fun hypotheses ↦ do
      let goal ← statement (abstracted value.term)
      let some proof ← prove? goal (← `(tactic| (push_cast at *; $tactic:tactic)))
        | throwError "the enclosures do not give{indentExpr goal}"
      mkLambdaFVars (xs ++ hypotheses) proof
  mkExpectedTypeHint (mkAppN general (terms ++ facts)) (← statement value.term)

/-! ## Digits -/

/-- The largest number of digits. -/
def maxDigits : ℕ := 100

/-- The first `digits` significant digits of a value, with the number of bits that give them. -/
def findDigits (value : Enclosed) (digits : ℕ) : MetaM (Option (ℕ × Digits.Outcome)) := do
  let needed := digits * 10 / 3 + 10
  let mut bits := needed
  for round in [0:6] do
    checkSystem "probability"
    let .ok I := value.at bits | return none
    if let some outcome := Digits.resolve? digits I then return some (bits, outcome)
    if round = 5 then return some (bits, Digits.enclosureOutcome digits I)
    -- The digits of a small value start late.
    let size := if I.lo ≤ 0 then 2 * bits else
      needed + (-(Digits.decimalExponent I.lo)).toNat * 10 / 3
    bits := max size (bits + 20 * (round + 1))
  return none

/-- A proof of the bounds that the digits mean, `Digits.Bounds.statement`, for the left side `e` of
the equation `e = v` with the value `v`. The result is the statement and the proof. -/
def proveDigits (value : Enclosed) (bits : ℕ) (outcome : Digits.Outcome)
    (equation : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let statement (e : Lean.Expr) : MetaM Lean.Expr := outcome.bounds.statement e
  let proof ← value.prove bits statement (← `(tactic| (constructor <;> linarith)))
  let some (_, left, right) := (← instantiateMVars (← inferType equation)).eq?
    | throwError "internal error: an equation"
  let motive ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do mkLambdaFVars #[x] (← statement x)
  let proof ← mkExpectedTypeHint proof (← statement right)
  return (← statement left, ← mkEqMPR (← mkCongrArg motive equation) proof)

/-- The digits that `search` finds and proves for a value that is known exactly. The result is
`none` when it fails, and then the exact value is the answer without digits. -/
def optionalDigits {α : Type} (search : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx search fun _ ↦ do
    saved.restore
    return none

end CAS.Command.Probability
