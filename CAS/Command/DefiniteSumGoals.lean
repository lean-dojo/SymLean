/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DefiniteSumSolver
public import CAS.Tactic.Syntax
public meta import CAS.Command.DefiniteSumSolver
public meta import CAS.Tactic.RouteRegistry

/-!
# Definite sums in a proof

Bare `cas` proves `∑ k ∈ I, f k = g`, and the reversed equation, by creative telescoping. Here `I`
is an interval of natural numbers (`Finset.range`, `Icc`, `Ico`, `Ioc`, `Ioo`, `Iic`, `Iio`) from a
numeral to a bound `u n + v` in one natural variable `n`, or the sum is over `Fin n` or
`Finset.antidiagonal n`. The summand `f k` is hypergeometric, and
`g` is an expression in factorials, binomial coefficients, powers and rational functions. The two
sides are real, rational, integer or natural numbers. The route `route` is registered under
`definiteSum`.

## Implementation notes

The search finds a recurrence of the sum of any order up to `Telescoping.maxOrder`, and `g` comes
from the goal, so that the route also proves values that the command cannot find. The statement is
proved for all `n ≥ s`, then for smaller `n` by `norm_num`, and `omega` proves `s ≤ n` from the
context when a first index `s > 0` remains. Divisors of `g` without `n` that are not zero by the
hypotheses are cleared first.
-/

public meta section

namespace CAS.Command.DefiniteSumGoals

open Lean Elab Tactic Meta
open CAS.Elaboration CAS.Command.Telescoping
open CAS.Command.Stability (prove?)

/-! ## Reading the goal -/

/-- An interval of natural numbers as its first number and the first number above it. -/
def interval? (set : Expr) : MetaM (Option (ℕ × Expr)) := do
  let next (e : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[e, mkNatLit 1]
  match set.consumeMData.getAppFnArgs with
  | (``Finset.range, #[b]) => return some (0, b)
  | (``Finset.Iio, #[.const ``Nat [], _, _, b]) => return some (0, b)
  | (``Finset.Iic, #[.const ``Nat [], _, _, b]) => return some (0, ← next b)
  | (``Finset.Ico, #[.const ``Nat [], _, _, a, b]) => return a.nat?.map (·, b)
  | (``Finset.Icc, #[.const ``Nat [], _, _, a, b]) => do
      let some a := a.nat? | return none
      return some (a, ← next b)
  | (``Finset.Ioo, #[.const ``Nat [], _, _, a, b]) => return a.nat?.map (· + 1, b)
  | (``Finset.Ioc, #[.const ``Nat [], _, _, a, b]) => do
      let some a := a.nat? | return none
      return some (a + 1, ← next b)
  | _ => return none

/-- The numbers `u` and `v` of a natural number `u n + v`. -/
partial def linearForm? (n e : Expr) : Option (ℤ × ℤ) := do
  let e := e.consumeMData
  if e == n then return (1, 0)
  if let some c := e.nat? then return (0, c)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      return (u + v, c + d)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      return (u - v, c - d)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do
      let (u, c) ← linearForm? n a
      let (v, d) ← linearForm? n b
      guard (u = 0 ∨ v = 0)
      return (u * d + v * c, c * d)
  | (``Nat.succ, #[a]) => do
      let (u, c) ← linearForm? n a
      return (u, c + 1)
  | _ => none

/-- The types of the two sides, with the casts to the real numbers. -/
inductive Scalar where
  /-- The real numbers. -/
  | real
  /-- A type with the injective cast `cast` and the rule `sum` for sums. -/
  | cast (injective sum : Name)

/-- The type of the two sides, when the route takes it. -/
def scalar? (type : Expr) : Option Scalar :=
  match type.consumeMData with
  | .const ``Real [] => some .real
  | .const ``Nat [] => some (.cast ``Nat.cast_injective ``Nat.cast_sum)
  | .const ``Int [] => some (.cast ``Int.cast_injective ``Int.cast_sum)
  | .const ``Rat [] => some (.cast ``Rat.cast_injective ``Rat.cast_sum)
  | _ => none

/-- A goal `∑ k ∈ I, f k = g`, where the sum may be written over `Fin n` or an antidiagonal. -/
structure Goal where
  /-- The type of the two sides. -/
  scalar : Scalar
  /-- The sum `∑ k ∈ I, f k`. -/
  sum : Expr
  /-- The proof that the side of the goal is this sum. -/
  same : Expr
  /-- The interval `I`. -/
  set : Expr
  /-- The function `f`. -/
  summand : Expr
  /-- The value `g`. -/
  value : Expr
  /-- Whether the goal is `g = ∑ k ∈ I, f k`. -/
  reversed : Bool

/-- A sum over `Fin n` or over `Finset.antidiagonal n` as one over `Finset.range`, with the proof
that they are equal, and any other term as it is. -/
def rangeSum (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  let unchanged : MetaM (Expr × Expr) := return (e, ← mkEqRefl e)
  let (``Finset.sum, #[index, _, _, set, summand]) := e.getAppFnArgs | unchanged
  let apply (rule : Name) (arguments : Array Expr) : MetaM (Expr × Expr) := do
    let proof ← mkAppM rule arguments
    let some (_, _, right) := (← inferType proof).eq? | throwError "internal error"
    let right ← Core.betaReduce right
    let (``Finset.sum, #[_, _, _, set, summand]) := right.getAppFnArgs | unchanged
    -- The components of the pairs `(k, n - k)`.
    let component? (pair : Expr) (i : ℕ) : Option Expr :=
      if pair.isAppOfArity ``Prod.mk 4 then pair.getArg! i else none
    let summand := summand.replace fun e ↦ match e.getAppFnArgs with
      | (``Prod.fst, #[_, _, pair]) => component? pair 2
      | (``Prod.snd, #[_, _, pair]) => component? pair 3
      | _ => none
    let sum ← mkAppM ``Finset.sum #[set, summand]
    return (sum, ← mkExpectedTypeHint proof (← mkEq e sum))
  match index.consumeMData.getAppFnArgs, set.consumeMData.getAppFnArgs with
  | (``Fin, #[n]), (``Finset.univ, _) =>
      let nat := mkConst ``Nat
      let some function ← withLocalDeclD `i index fun i ↦ withLocalDeclD `k nat fun k ↦ do
          let value := (← Core.betaReduce (summand.beta #[i])).replace fun e ↦
            if e == mkApp2 (mkConst ``Fin.val) n i then some k else none
          if value.containsFVar i.fvarId! then return none
          return some (← mkLambdaFVars #[k] value)
        | unchanged
      apply ``Fin.sum_univ_eq_sum_range #[function, n]
  | _, (``Finset.HasAntidiagonal.antidiagonal, #[.const ``Nat [], _, _, n]) =>
      apply ``Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk #[summand, n]
  | _, _ => unchanged

/-- The parts of a target, if it is one of the route: an equation with a sum over an interval with
a variable in its bound. -/
def goal? (target : Expr) : MetaM (Option Goal) := do
  let some (type, a, b) := target.consumeMData.eq? | return none
  let some scalar := scalar? type | return none
  for (side, value, reversed) in [(a, b, false), (b, a, true)] do
    let (sum, same) ← rangeSum side
    let (``Finset.sum, #[.const ``Nat [], _, _, set, summand]) := sum.getAppFnArgs | continue
    let some (_, above) ← interval? set | continue
    if above.hasFVar then return some { scalar, sum, same, set, summand, value, reversed }
  return none

/-- The goal predicate of `route`: an equation with a sum over an interval of natural numbers, after
any variables and hypotheses in front. -/
partial def isDefiniteSumGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  if (← goal? target).isSome then return true
  let .forallE name type body info := target.consumeMData | return false
  withLocalDecl name info type fun x ↦ isDefiniteSumGoal (body.instantiate1 x)

/-! ## Divisors of the value -/

/-- A real term `e = numerator / divisor`, where the divisor is without `n`, and absent for `1`. -/
structure Cleared where
  /-- The numerator. -/
  numerator : Expr
  /-- The divisor with the proof that it is not zero. -/
  divisor? : Option (Expr × Expr)
  /-- The proof of the equation. -/
  proof : Expr

/-- Whether the route clears the divisor `d`: a term without `n`, factorials and binomial
coefficients, whose reciprocal is not a parameter of the summand. -/
def isCleared (n : Expr) (known : Array Parameter) (d : Expr) : MetaM Bool := do
  if !d.hasFVar || d.containsFVar n.fvarId! || hasFactor d then return false
  let inverse ← mkAppM ``Inv.inv #[d]
  return !known.any (·.value == inverse)

/-- Collect the divisors of a real term that are without `n`. -/
partial def clearDivisors (n : Expr) (known : Array Parameter) (e : Expr) : MetaM Cleared := do
  let e := e.consumeMData
  let unchanged : MetaM Cleared := return ⟨e, none, ← mkEqRefl e⟩
  if !e.hasFVar then return ← unchanged
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => sum ``HAdd.hAdd ``add_div ``div_add_div a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => sum ``HSub.hSub ``sub_div ``div_sub_div a b
  | (``Neg.neg, #[_, _, a]) => do
      let a ← clearDivisors n known a
      let some (d, _) := a.divisor? | return ← unchanged
      return { a with
        numerator := ← mkAppM ``Neg.neg #[a.numerator]
        proof := ← mkEqTrans (← mkAppM ``congrArg #[← negation, a.proof])
          (← mkEqSymm (← mkAppM ``neg_div #[d, a.numerator])) }
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do
      let a' ← clearDivisors n known a
      let b' ← clearDivisors n known b
      let same ← congruence ``HMul.hMul a' b'
      let numerator ← mkAppM ``HMul.hMul #[a'.numerator, b'.numerator]
      match a'.divisor?, b'.divisor? with
      | none, none => unchanged
      | some (d, _), none => return ⟨numerator, a'.divisor?, ← mkEqTrans same
          (← mkAppM ``div_mul_eq_mul_div #[a'.numerator, d, b'.numerator])⟩
      | none, some (d, _) => return ⟨numerator, b'.divisor?, ← mkEqTrans same
          (← mkEqSymm (← mkAppM ``mul_div_assoc #[a'.numerator, b'.numerator, d]))⟩
      | some (d, hd), some (d', hd') =>
          return ⟨numerator,
            some (← mkAppM ``HMul.hMul #[d, d'], ← mkAppM ``mul_ne_zero #[hd, hd']),
            ← mkEqTrans same (← mkAppM ``div_mul_div_comm #[a'.numerator, d, b'.numerator, d'])⟩
  | (``Inv.inv, #[_, _, d]) =>
      let one ← RealExpression.realNumeral 1
      let result ← clearDivisors n known (← mkAppM ``HDiv.hDiv #[one, d])
      if result.divisor?.isNone then return ← unchanged
      return { result with
        proof := ← mkEqTrans (← mkAppM ``inv_eq_one_div #[d]) result.proof }
  | (``HDiv.hDiv, #[_, _, _, _, a, d]) => do
      if let (``HMul.hMul, #[_, _, _, _, d₁, d₂]) := d.consumeMData.getAppFnArgs then
        let result ← clearDivisors n known
          (← mkAppM ``HDiv.hDiv #[← mkAppM ``HDiv.hDiv #[a, d₁], d₂])
        if result.divisor?.isNone then return ← unchanged
        return { result with
          proof := ← mkEqTrans (← mkAppM ``div_mul_eq_div_div #[a, d₁, d₂]) result.proof }
      let a' ← clearDivisors n known a
      let same ← mkAppM ``congrArg #[← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
        mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, d]), a'.proof]
      if ← isCleared n known d then
        let hd ← proveNonzero d
        let some (d', hd') := a'.divisor? | return ⟨a, some (d, hd), ← mkEqRefl e⟩
        return ⟨a'.numerator,
          some (← mkAppM ``HMul.hMul #[d', d], ← mkAppM ``mul_ne_zero #[hd', hd]),
          ← mkEqTrans same (← mkAppM ``div_div #[a'.numerator, d', d])⟩
      let some (d', _) := a'.divisor? | unchanged
      return { a' with
        numerator := ← mkAppM ``HDiv.hDiv #[a'.numerator, d]
        proof := ← mkEqTrans same (← mkAppM ``div_right_comm #[a'.numerator, d', d]) }
  | (``HPow.hPow, #[_, _, _, _, a, k]) => do
      if k.nat?.isNone then return ← unchanged
      let a' ← clearDivisors n known a
      let some (d, hd) := a'.divisor? | unchanged
      let same ← mkAppM ``congrArg #[← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
        mkLambdaFVars #[x] (← mkAppM ``HPow.hPow #[x, k]), a'.proof]
      return ⟨← mkAppM ``HPow.hPow #[a'.numerator, k],
        some (← mkAppM ``HPow.hPow #[d, k], ← mkAppM ``pow_ne_zero #[k, hd]),
        ← mkEqTrans same (← mkAppM ``div_pow #[a'.numerator, d, k])⟩
  | _ => unchanged
where
  /-- The negation of real numbers. -/
  negation : MetaM Expr :=
    withLocalDeclD `x (mkConst ``Real) fun x ↦ do
      mkLambdaFVars #[x] (← mkAppM ``Neg.neg #[x])
  /-- The equation of `a ∘ b` with the cleared terms. -/
  congruence (operation : Name) (a b : Cleared) : MetaM Expr := do
    let real := mkConst ``Real
    let function ← withLocalDeclD `x real fun x ↦ withLocalDeclD `y real fun y ↦ do
      mkLambdaFVars #[x, y] (← mkAppM operation #[x, y])
    let raw ← mkCongr (← mkCongrArg function a.proof) b.proof
    let some (_, left, right) := (← inferType raw).eq? | throwError "internal error"
    mkExpectedTypeHint raw (← mkEq (← Core.betaReduce left) (← Core.betaReduce right))
  /-- The sum or the difference of two terms. -/
  sum (operation same different : Name) (a b : Expr) : MetaM Cleared := do
    let a' ← clearDivisors n known a
    let b' ← clearDivisors n known b
    if a'.divisor?.isNone && b'.divisor?.isNone then return ⟨e, none, ← mkEqRefl e⟩
    let equation ← congruence operation a' b'
    if let (some (d, _), some (d', _)) := (a'.divisor?, b'.divisor?) then
      if d == d' then
        return ⟨← mkAppM operation #[a'.numerator, b'.numerator], a'.divisor?,
          ← mkEqTrans equation
            (← mkEqSymm (← mkAppM same #[a'.numerator, b'.numerator, d]))⟩
    let one ← RealExpression.realNumeral 1
    let withDivisor (c : Cleared) : MetaM (Expr × Expr × Expr) := do
      match c.divisor? with
      | some (d, hd) => return (d, hd, c.proof)
      | none => return (one, ← mkAppOptM ``one_ne_zero #[mkConst ``Real, none, none, none],
          ← mkEqTrans c.proof (← mkEqSymm (← mkAppM ``div_one #[c.numerator])))
    let (_, hd, ha) ← withDivisor a'
    let (_, hd', hb) ← withDivisor b'
    let equation ← congruence operation { a' with proof := ha } { b' with proof := hb }
    let combined ← mkAppM different #[a'.numerator, b'.numerator, hd, hd']
    let proof ← mkEqTrans equation combined
    let some (_, _, right) := (← instantiateMVars (← inferType proof)).eq?
      | throwError "internal error"
    return ⟨right.appFn!.appArg!,
      some (right.appArg!, ← mkAppM ``mul_ne_zero #[hd, hd']), proof⟩

/-! ## The proof -/

/-- The variable of the upper bound with the numbers `u` and `v` of the bound `u n + v`. -/
def boundVariable (above : Expr) : MetaM (Expr × ℕ × ℤ) := do
  for id in (collectFVars {} above).fvarIds do
    let n := Expr.fvar id
    let some (u, v) := linearForm? n above | continue
    unless 0 < u do throwError "the upper bound of the sum increases with its variable"
    return (n, u.toNat, v)
  throwError "the upper bound of the sum is a linear form in one variable, such as 2 * n + 1"

/-- The proof of `∑ k ∈ I, f k = g` for real numbers, where `I` is an interval from a numeral to
a bound `u n + v`. -/
def proveSum (set summand value : Expr) : MetaM Expr := do
  let some (first, above) ← interval? set | throwError "internal error"
  let (n, slope, offset) ← boundVariable above
  let abstracted (e : Expr) : MetaM Expr := mkLambdaFVars #[n] e
  let problem : Problem := {
    interval := ← abstracted set, above := ← abstracted above
    first, slope, offset := offset - first
    summand := ← abstracted summand
    name := ← n.fvarId!.getUserName }
  let f ← problem.shifted none
  let known ← readParameters problem f []
  let cleared ← clearDivisors n known value
  let g ← abstracted cleared.numerator
  let divisor? := cleared.divisor?.map (·.1)
  let setting ← mkSetting (← readParameters problem f (g :: (divisor?.map fun d ↦
    .lam `n (mkConst ``Nat) d .default).toList))
  let (F, _) ← setting.readSummand problem f
  let recurrence ← setting.findRecurrence problem F
  -- At a later start more factors are known to be positive or to vanish.
  let mut failure : Option Exception := none
  for later in [0:laterStarts] do
    try
      let result ← setting.proveClosedForm problem
        { recurrence with start := recurrence.start + later } g divisor?
      let motive ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
        mkLambdaFVars #[n] (← mkEq (← problem.sum n) (result.value.beta #[n]))
      let (proof, start) ← extendDown motive result.proof result.start
      let bound ← mkAppM ``LE.le #[mkNatLit start, n]
      let some inside ← prove? bound (← `(tactic| omega))
        | throwError "the equation is proved for {n} ≥ {start}, and the hypotheses do not give \
            this condition"
      return ← mkEqTrans (← mkExpectedTypeHint (mkApp2 proof n inside)
        (← mkEq (← mkAppM ``Finset.sum #[set, summand]) (result.value.beta #[n])))
        (← mkEqSymm cleared.proof)
    catch error => failure := some error
  throw (failure.getD (.error .missing "internal error"))

/-- The proof of a goal. -/
def Goal.prove (goal : Goal) : MetaM Expr := do
  let .cast injective sumRule := goal.scalar | proveSum goal.set goal.summand goal.value
  let real := mkConst ``Real
  let cast (e : Expr) : MetaM Expr := do
    let type ← inferType e
    if type.isConstOf ``Nat then RealExpression.realNatCast e
    else mkAppOptM (if type.isConstOf ``Int then ``Int.cast else ``Rat.cast) #[real, none, e]
  let summand ← withLocalDeclD `k (mkConst ``Nat) fun k ↦ do
    mkLambdaFVars #[k] (← cast (goal.summand.beta #[k]))
  -- `∑ k ∈ I, (f k : ℝ)` is the cast of the sum.
  let sum ← mkAppM ``Finset.sum #[goal.set, summand]
  let some castSum ← prove? (← mkEq (← cast goal.sum) sum)
      (← `(tactic| exact $(mkIdent sumRule) _ _))
    | throwError "internal error: the sum was not cast to the real numbers"
  -- The proof that the cast of the sum is a real number.
  let transfer (value : Expr) : MetaM Expr := do
    mkEqTrans castSum (← mkExpectedTypeHint (← proveSum goal.set summand value)
      (← mkEq sum value))
  let direct : MetaM Expr := do
    let injection ← mkAppOptM injective #[real, none, none]
    return mkAppN injection #[goal.sum, goal.value, ← transfer (← cast goal.value)]
  let type ← inferType goal.value
  let natural := type.isConstOf ``Nat
  let .const operation _ := goal.value.consumeMData.getAppFn | direct
  let arguments := goal.value.consumeMData.getAppArgs
  -- `∑ k ∈ I, f k = a / b` from `b * ∑ k ∈ I, f k = a`, and for natural numbers also
  -- `∑ k ∈ I, f k = a - b` from `∑ k ∈ I, f k + b = a`.
  if operation == ``HDiv.hDiv && !type.isConstOf ``Rat then
    let #[_, _, _, _, a, b] := arguments | throwError "internal error"
    let some nonzero ← prove? (← mkAppM ``Ne #[b, ← mkNumeral type 0]) (← `(tactic| first
        | positivity | assumption | omega))
      | throwError "the hypotheses do not give that the divisor {b} is not zero"
    let nonzeroType ← inferType nonzero
    let equation ← transfer (← mkAppM operation #[← cast a, ← cast b])
    let result ← withLocalDeclD `h (← inferType equation) fun h ↦
      withLocalDeclD `hb nonzeroType fun hb ↦ do
        let product ← mkEq (← mkAppM ``HMul.hMul #[b, goal.sum]) a
        let some product ← prove? product (← `(tactic| (rify at *; field_simp at *; linarith)))
          | throwError "internal error: the quotient was not cleared"
        mkLambdaFVars #[h, hb] (← mkAppM (if natural then ``Nat.eq_div_of_mul_eq_right
          else ``Int.eq_ediv_of_mul_eq_right) #[hb, product])
    return result.beta #[equation, nonzero]
  if operation == ``HSub.hSub && natural then
    let #[_, _, _, _, a, b] := arguments | throwError "internal error"
    let equation ← transfer (← mkAppM operation #[← cast a, ← cast b])
    let result ← withLocalDeclD `h (← inferType equation) fun h ↦ do
      let sum ← mkEq (← mkAppM ``HAdd.hAdd #[goal.sum, b]) a
      let some sum ← prove? sum (← `(tactic| (rify at *; linarith)))
        | throwError "internal error: the difference was not cleared"
      mkLambdaFVars #[h] (← mkAppM ``Nat.eq_sub_of_add_eq #[sum])
    return result.beta #[equation]
  direct

/-- The route of bare `cas` for definite sums, registered under `definiteSum`. -/
@[cas_route definiteSum (priority := 1250) (goal := isDefiniteSumGoal)]
partial def route : Tactic.RouteRegistry.Closer := fun side? ↦ withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some goal ← goal? target
    | unless target.consumeMData.isForall do
        throwError "cas definiteSum route: expected an equation with a sum over an interval of \
          natural numbers"
      let (_, goal) ← (← getMainGoal).intro1P
      replaceMainGoal [goal]
      return ← route side?
  let proof ← try goal.prove catch error =>
    throwError "cas definiteSum route: {error.toMessageData}"
  let proof ← mkEqTrans goal.same proof
  let proof ← if goal.reversed then mkEqSymm proof else pure proof
  closeMainGoal `cas (← mkExpectedTypeHint proof target)
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``CAS.ClosedForm.Telescoper.rangeSum_eq }

end CAS.Command.DefiniteSumGoals
