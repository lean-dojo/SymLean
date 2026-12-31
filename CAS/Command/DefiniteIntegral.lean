/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.QuadraticMinimum
public import CAS.Calculus.ExpTrigIntegral
public import CAS.Command.ExpectationSolver
public import CAS.Command.Integration
public import CAS.IntegrationTactic
public meta import CAS.Command.ExpectationSolver
public meta import CAS.Command.Integration
public meta import CAS.IntegrationTactic

/-!
# Definite integrals of sums of products

`definiteIntegral` evaluates `∫ x in a..b, f x` for a function `f` that is a sum of products of
powers of elementary functions of `x`, with coefficients that do not depend on `x`. It integrates
each product by an antiderivative and combines the values linearly, so parameters in the
coefficients, such as the unknowns of a fit, need no search. The proof also gives the
integrability of `f`.

## Main definitions

* `specialValues`: the values of functions at numbers, such as `√4` and `sin (3 * π / 2)`.
* `definiteIntegral`: the value of an integral over an interval, with a proof.
-/

@[expose] public section

namespace CAS.Command.DefiniteIntegral

open MeasureTheory
open CAS.ExpTrig (hasExpectation_of_eq)

/-- A number is not zero when it could only be zero for two equal integers. -/
theorem ne_zero_of_intCast {t : ℝ} {a b : ℤ} (h : t = 0 → (a : ℝ) = b) (hab : a ≠ b) : t ≠ 0 :=
  fun h₀ ↦ hab (Int.cast_injective (h h₀))

/-- Products of powers of `√x` and `x` over an interval of nonnegative numbers. -/
theorem hasExpectation_sqrt_pow_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k m q r : ℕ)
    (h : k + 2 * m + 2 = 2 * q + r) :
    Probability.HasExpectation (volume.restrict (Set.Ioc a b)) (fun x ↦ √x ^ k * x ^ m)
      (2 / (k + 2 * m + 2) * (√b ^ r * b ^ q - √a ^ r * a ^ q)) := by
  have hf : Continuous fun x : ℝ ↦ √x ^ k * x ^ m := by fun_prop
  refine hasExpectation_of_eq hab (hf.intervalIntegrable a b) ?_
  have primitive (x : ℝ) (hx : 0 ≤ x) : √x ^ r * x ^ q = √x ^ (k + 2 * m + 2) := by
    rw [h, pow_add, pow_mul, Real.sq_sqrt hx, mul_comm]
  rw [primitive a ha, primitive b (ha.trans hab), mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun x ↦ 2 / ((k : ℝ) + 2 * m + 2) * √x ^ (k + 2 * m + 2)) (by fun_prop)
    (fun x hx ↦ ?_) (hf.intervalIntegrable a b)
  have hx : 0 < x := ha.trans_lt hx.1
  have hs : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hc : (k : ℝ) + 2 * m + 2 ≠ 0 := by positivity
  convert ((Real.hasDerivAt_sqrt hx.ne').pow (k + 2 * m + 2)).const_mul
    (2 / ((k : ℝ) + 2 * m + 2)) using 1
  have : √x ^ (k + 2 * m + 2 - 1) = √x ^ k * x ^ m * √x := by
    rw [show k + 2 * m + 2 - 1 = k + 2 * m + 1 by lia, pow_succ, pow_add, pow_mul √x 2 m,
      Real.sq_sqrt hx.le]
  rw [this]
  push_cast
  field_simp

/-- The integral over an interval from the expectation under the restricted measure. -/
theorem eq_of_hasExpectation {f : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b)
    (h : Probability.HasExpectation (volume.restrict (Set.Ioc a b)) f v) :
    ∫ x in a..b, f x = v :=
  (intervalIntegral.integral_of_le hab).trans h.integral_eq

end CAS.Command.DefiniteIntegral

end

public meta section

namespace CAS.Command.DefiniteIntegral

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation

/-- A real term as an expression in `points` and in further local variables, with all
coordinates. -/
private def readExpression (points : Array Lean.Expr) (e : Lean.Expr) :
    MetaM ((n : ℕ) × Verified.Expr (Fin n) × Array Lean.Expr) := do
  let config : Elaboration.RealExpression.Config := {
    operation := "cas", coordinates := points
    opaque? := fun e ↦ return e.isFVar && !points.contains e }
  let reification ← Elaboration.RealExpression.reify config e
  let some expression ← reification.toVerifiedExpr?
    | throwError "an exponent of {← renderTerm e} is not a numeral"
  return ⟨_, expression, reification.coordinates⟩

/-- The term of an expression in coordinates, which are local variables. -/
private def writeExpression {n : ℕ} (coordinates : Array Lean.Expr)
    (expression : Verified.Expr (Fin n)) : MetaM Lean.Expr := do
  let names ← coordinates.mapM fun x ↦ do return mkIdent (← x.fvarId!.getUserName)
  Term.TermElabM.run' do
    let stx ← exprTerm (fun i ↦ (names.getD i.val (mkIdent `x) : TSyntax `term)) expression
    let value ← Term.elabTermEnsuringType stx (some (mkConst ``Real))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value

/-- The equation `sin (q * π) = v`, or the one for `cos`, for a multiple of `π / 6` or `π / 4`. The
argument is reduced to `± r * π` with `0 ≤ r ≤ 1 / 2` by a multiple of `π`. -/
private def multipleOfPi? (isSin : Bool) (q : ℚ) : MetaM (Option Lean.Expr) := do
  let k := (q + 1 / 2).floor
  let r := q - k
  unless [0, 1 / 6, 1 / 4, 1 / 3, 1 / 2].contains |r| do return none
  let size := |r|.den
  let base ← if r = 0 then `((0 : ℝ))
    else if r < 0 then `(-(Real.pi / $(Syntax.mkNatLit size)))
    else `(Real.pi / $(Syntax.mkNatLit size))
  let shift ← if k < 0 then `(-($(Syntax.mkNatLit k.natAbs) : ℤ))
    else `(($(Syntax.mkNatLit k.natAbs) : ℤ))
  let function := mkIdent (if isSin then ``Real.sin else ``Real.cos)
  let rule := mkIdent (if isSin then ``Real.sin_add_int_mul_pi else ``Real.cos_add_int_mul_pi)
  Term.TermElabM.run' do
    let argument ← Term.elabTermEnsuringType (← `($base + ($shift : ℤ) * Real.pi))
      (some (mkConst ``Real))
    Term.synthesizeSyntheticMVarsNoPostponing
    let left := mkApp (← Term.elabTerm function none) (← instantiateMVars argument)
    -- The value of the function at `± r * π`, with the sign of the shift.
    let roots : List (ℚ × TSyntax `term) := [(0, ← `((0 : ℝ))), (1 / 6, ← `((1 / 2 : ℝ))),
      (1 / 4, ← `((√2 / 2 : ℝ))), (1 / 3, ← `((√3 / 2 : ℝ))), (1 / 2, ← `((1 : ℝ)))]
    let some value := roots.lookup (if isSin then |r| else 1 / 2 - |r|) | return none
    let negative := (k % 2 = 1) != (isSin && r < 0)
    let value ← if negative && !(isSin && r = 0) && !(!isSin && |r| = 1 / 2)
      then `(-$value) else pure value
    let value ← Term.elabTermEnsuringType value (some (mkConst ``Real))
    Term.synthesizeSyntheticMVarsNoPostponing
    prove? (← mkEq left (← instantiateMVars value)) (← `(tactic| (rw [$rule:ident]; norm_num)))

/-- Evaluate the applications of functions to numbers in a term, where `norm_num` or the table of
`#cas [integrate x in [a, b]]` knows the value: `√4`, `exp 0`, `sin (3 * π / 2)`. -/
def specialValues (e : Lean.Expr) : MetaM Simp.Result := do
  let context ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let empty ← Simp.mkContext {} (congrTheorems := ← getSimpCongrTheorems)
  let isFunction (e : Lean.Expr) : Bool :=
    e.isApp && e.getAppNumArgs = 1 && e.getAppFn.isConst && !e.hasFVar
  let table? (e : Lean.Expr) : MetaM (Option Simp.Result) := do
    unless #[``Real.sin, ``Real.cos].any e.isAppOf do return none
    let ⟨_, argument, _⟩ ← readExpression #[] e.appArg!
    let some q := piCoefficient? (Verified.Expr.Alg.normalize argument) | return none
    let some proof ← multipleOfPi? (e.isAppOf ``Real.sin) q | return none
    let some (_, left, value) := (← instantiateMVars (← inferType proof)).eq? | return none
    let some same ← prove? (← mkEq e.appArg! left.appArg!)
        (← `(tactic| (push_cast; ring1))) | return none
    return some { expr := value, proof? := some (← mkEqTrans (← mkCongrArg e.appFn! same) proof) }
  let evaluate (e : Lean.Expr) : SimpM Simp.Step := do
    unless isFunction e do return .continue
    let known? ← try table? e catch _ => pure none
    let known? ← if known?.isSome then pure known? else
      try some <$> (Mathlib.Meta.NormNum.deriveSimp context (e := e) : MetaM _)
      catch _ => pure none
    return known?.elim .continue .done
  return (← Simp.main e empty (methods := { pre := evaluate })).1

/-- The value of the sine or cosine `f` at `k * (n * π) + u`, for an integer `k ≠ 0` and a natural
number `n` that is not a numeral: `f u`, times `(-1) ^ n` when `k` is odd. The result is `none` when
the argument has no such multiple. -/
private def withoutMultiple? (f : Name) (argument : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) argument : AtomM _).run #[]
  let N := atoms.size
  let some r := ratFun? (Ideal.overAtoms N reading) | return none
  let r := r.reduce
  let some c := Algebra.constValue? r.den | return none
  let some pi := (List.finRange N).find? fun i ↦ atoms[i.val]!.isConstOf ``Real.pi | return none
  let natural? (i : Fin N) : Option Lean.Expr :=
    match atoms[i.val]!.getAppFnArgs with
    | (``Nat.cast, #[_, _, n]) => if n.hasFVar then some n else none
    | _ => none
  let multiple? := r.num.findSome? fun (d, m) ↦ do
    guard ((d / c).den = 1 && m pi = 1)
    let i ← (List.finRange N).find? fun i ↦ i != pi && m i ≠ 0
    guard ((List.finRange N).all fun j ↦ m j = if j = i || j = pi then 1 else 0)
    return ((d / c).num, ← natural? i, m)
  let some (k, n, m) := multiple? | return none
  let rest := r.num.filter fun (_, m') ↦ (List.finRange N).any fun i ↦ m i ≠ m' i
  let u ← expandedTerm atoms (Algebra.RatFun.mk rest r.den).reduce
  let odd : Bool := k % 2 == 1
  let j := toExpr (if odd then (k - 1) / 2 else k / 2)
  let isSin : Bool := f == ``Real.sin
  let rule := match isSin, odd with
    | true, true => ``ExpTrig.sin_of_odd_mul
    | true, false => ``ExpTrig.sin_of_even_mul
    | false, true => ``ExpTrig.cos_of_odd_mul
    | false, false => ``ExpTrig.cos_of_even_mul
  let theorem_ ← mkAppOptM rule #[argument, u, j, n]
  let .forallE _ equation _ _ ← instantiateMVars (← inferType theorem_)
    | throwError "internal error: a multiple of π"
  let some proof ← prove? equation (← `(tactic| (push_cast; ring1)))
    | throwError "internal error: a multiple of π"
  let proof := mkApp theorem_ proof
  let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq?
    | throwError "internal error: a multiple of π"
  return some (value, proof)

/-- Write `sin (-u)` as `-sin u` and `cos (-u)` as `cos u` in a term. -/
private def withParity (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let equations := (subterms e fun _ ↦ true).filterMap fun e ↦
    match e.getAppFnArgs with
    | (function, #[argument]) => match function, argument.getAppFnArgs with
        | ``Real.sin, (``Neg.neg, #[_, _, u]) => some (e, mkApp (mkConst ``Real.sin_neg) u)
        | ``Real.cos, (``Neg.neg, #[_, _, u]) => some (e, mkApp (mkConst ``Real.cos_neg) u)
        | _, _ => none
    | _ => none
  replaceTerms (← equations.mapM fun (e, proof) ↦ do
    let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq?
      | throwError "internal error: a sine"
    return (e, value, proof)) e

/-- Write the arguments of the elementary functions in a term as simplified rational functions of
the parameters, such as `π * L / L` as `π`, use that the sine is odd and the cosine even,
take multiples of `n * π` out of their arguments, and evaluate the functions with
`specialValues`. -/
def valuesAt (unmet : Unmet) (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let applications := subterms e fun e ↦
    #[``Real.sin, ``Real.cos, ``Real.sqrt, ``Real.log].any (e.isAppOfArity · 1)
  let mut equations := #[]
  for application in applications do
    let argument := application.appArg!
    let isWave := #[``Real.sin, ``Real.cos].any application.isAppOf
    unless argument.hasFVar || isWave && argument.isAppOf ``Neg.neg do continue
    let function := application.appFn!
    let (simpler, proof) ← simplifyValue unmet argument
    let mut value := mkApp function simpler
    let mut proof ← mkCongrArg function proof
    if isWave then
      if let some (other, multiple) ← withoutMultiple? function.constName! simpler then
        value := other
        proof ← mkEqTrans proof multiple
      let (other, parity) ← withParity value
      value := other
      proof ← mkEqTrans proof parity
    unless value == application do equations := equations.push (application, value, proof)
  let (rewritten, proof) ← replaceTerms equations e
  let evaluated ← specialValues rewritten
  return (evaluated.expr, ← mkEqTrans proof (← evaluated.getProof))

/-- The interval of integration, with a proof that its endpoints are in order. -/
structure Interval where
  /-- The lower endpoint. -/
  lower : Lean.Expr
  /-- The upper endpoint. -/
  upper : Lean.Expr
  /-- The proof of `lower ≤ upper`. -/
  ordered : Lean.Expr

/-- The interval between two endpoints, when the lower one is less than the upper one. Otherwise
this is an error or a condition. -/
def Interval.of (unmet : Unmet) (lower upper : Lean.Expr) : MetaM Interval := do
  let condition ← mkAppM ``LT.lt #[lower, upper]
  let ordered? ← prove? condition (← `(tactic| (have := Real.pi_pos; linarith)))
  let some ordered ← ordered?.elim (require? unmet condition) (pure ∘ some)
    | throwError "the endpoints are not in order"
  return { lower, upper, ordered := ← mkAppM ``le_of_lt #[ordered] }

/-- The number of nested steps in the search for an antiderivative. -/
private def searchFuel : ℕ := 10

/-- The integral of one function by an antiderivative: the value, the difference of the
antiderivative at the endpoints, with a proof of `HasExpectation`. -/
private def integralOf (interval : Interval) (x body : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let function ← mkLambdaFVars #[x] body
  let ⟨n, expression, coordinates⟩ ← readExpression #[x] body
  let some i := (List.finRange n)[0]? | throwError "internal error: a coordinate"
  let certificate? := do
    let candidate ← IntegrationPlanner.candidateWithFuel? i none searchFuel true expression
    IntegrationCheck.certifyCandidate? i expression candidate.simplify
  let some certificate := certificate?
    | throwError "no antiderivative of {← renderTerm body} was found"
  let primitive ← mkLambdaFVars #[x] (← writeExpression coordinates certificate.candidate)
  let value ← mkAppM ``HSub.hSub
    #[primitive.beta #[interval.upper], primitive.beta #[interval.lower]]
  let volume ← mkAppOptM ``MeasureTheory.volume #[mkConst ``Real, none]
  let written ← Term.TermElabM.run' <| PrettyPrinter.delab primitive
  let equation ← mkEq (← mkAppM ``intervalIntegral #[function, interval.lower, interval.upper,
    volume]) value
  let some hvalue ← prove? equation (← `(tactic| first
      | cas [integrate primitive := $written]
      | cas))
    | throwError "the integral of {← renderTerm body} was not proved from the antiderivative \
        {← renderTerm (primitive.beta #[x])}"
  let integrable ← mkAppM ``IntervalIntegrable #[function, volume, interval.lower, interval.upper]
  let onInterval ← `(tactic| (
    rintro x ⟨h₁, h₂⟩
    first
      | positivity
      | exact ne_of_gt (by linarith)
      | exact ne_of_lt (by linarith)))
  let some hintegrable ← prove? integrable (← `(tactic| first
      | exact Continuous.intervalIntegrable (by fun_prop) _ _
      | (refine ContinuousOn.intervalIntegrable ?_
         rw [Set.uIcc_of_le (by assumption)]
         repeat' first
           | with_reducible refine ContinuousOn.mul ?_ ?_
           | with_reducible refine ContinuousOn.pow ?_ _
         all_goals fun_prop (disch := first | $onInterval:tactic | positivity))))
        #[interval.ordered]
    | throwError "{← renderTerm body} was not proved to be continuous on the interval"
  return (value, ← mkAppM ``ExpTrig.hasExpectation_of_eq #[interval.ordered, hintegrable, hvalue])

/-- The coefficients `c`, `d` of a term `c * x + d`, with the proof of the equation. -/
private def linearIn? (unmet : Unmet) (x u : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) u : AtomM _).run #[x]
  let N := atoms.size
  let some r := ratFun? (Ideal.overAtoms N reading) | return none
  let r := r.reduce
  let some i := (List.finRange N)[0]? | return none
  if atoms[1:].any x.occurs then return none
  unless Multivariate.degreeIn i r.den = 0 && Multivariate.degreeIn i r.num = 1 do return none
  let coefficient (k : ℕ) := do
    expandedTerm atoms (Algebra.RatFun.mk (Multivariate.coefficientIn i k r.num) r.den).reduce
  let c ← coefficient 1
  let d ← coefficient 0
  let line ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[c, x], d]
  return some (c, d, ← proveRational unmet u line)

/-- A proof that a polynomial of degree 1 in one natural number, with rational coefficients, is not
zero because its root is not a natural number. -/
private def withoutNaturalRoot? {N : ℕ} (atoms : Array Lean.Expr) (p : MvPoly N)
    (term : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let [i] := (List.finRange N).filter fun i ↦ p.any fun (_, m) ↦ m i ≠ 0 | return none
  let (``Nat.cast, #[_, _, n]) := atoms[i.val]!.getAppFnArgs | return none
  unless Multivariate.degreeIn i p = 1 do return none
  let some slope := Algebra.constValue? (Multivariate.coefficientIn i 1 p) | return none
  let some constant := Algebra.constValue? (Multivariate.coefficientIn i 0 p) | return none
  let root := -constant / slope
  if root.den = 1 && 0 ≤ root.num then return none
  let left ← mkAppM ``HMul.hMul #[toExpr (root.den : ℤ), ← mkAppOptM ``Nat.cast
    #[mkConst ``Int, none, n]]
  let right := toExpr root.num
  let real (e : Lean.Expr) := mkAppOptM ``Int.cast #[mkConst ``Real, none, e]
  let equation ← mkArrow (← mkEq term (← realNumeral 0)) (← mkEq (← real left) (← real right))
  let some h ← prove? equation (← `(tactic| (intro h; push_cast; linarith))) | return none
  let some different ← prove? (← mkAppM ``Ne #[left, right]) (← `(tactic| lia)) | return none
  return some (← mkAppM ``ne_zero_of_intCast #[h, different])

/-- A proof that `c` is not zero. The common factors of its numerator are taken apart, so that a
missing condition is about the other factor, such as `a - n ≠ 0` for `π * (a - n) / L`. It is
recorded in `unmet`, and then this is an error. -/
private def requireNonzero (unmet : Unmet) (c : Lean.Expr) : MetaM Lean.Expr := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) c : AtomM _).run #[]
  let N := atoms.size
  let some r := ratFun? (Ideal.overAtoms N reading) | throwError "the integrand divides by zero"
  let r := r.reduce
  let common : MvMonomial N := fun i ↦ (r.num.map fun (_, m) ↦ m i).min?.getD 0
  let (content, p) := Algebra.primitivePart (r.num.map fun (d, m) ↦ (d, fun i ↦ m i - common i))
  let nonzero (term : Lean.Expr) (p? : Option (MvPoly N)) : MetaM Lean.Expr := do
    if let some p := p? then
      if let some proof ← withoutNaturalRoot? atoms p term then return proof
    if let some proof ← RationalIdentity.nonzero? term then return proof
    unmet.modify (·.push (← mkAppM ``Ne #[term, ← realNumeral 0]))
    throwError "conditions are missing"
  if (Algebra.constValue? p).isSome then return ← nonzero c none
  let factor ← Stability.signedTerm atoms p
  let hfactor ← nonzero factor (some p)
  let rest ← ratFunTerm atoms (Algebra.RatFun.mk [(content, common)] r.den).reduce
  let hrest ← nonzero rest none
  let product ← mkAppM ``HMul.hMul #[rest, factor]
  let equation ← proveRational unmet c product
  mkAppM ``ne_of_eq_of_ne #[equation, ← mkAppM ``mul_ne_zero #[hrest, hfactor]]

/-- The integral of `x ^ k`, times an exponential and times a sine or cosine of linear functions of
`x`, by the recursion of `CAS.Calculus.ExpTrigIntegral`. The result is `none` when an argument is
not linear. -/
private def integralByParts? (unmet : Unmet) (interval : Interval) (x body : Lean.Expr) (k : ℕ)
    (exponent? : Option Lean.Expr) (trig? : Option (Bool × Lean.Expr)) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some exponential ← optional exponent? (linearIn? unmet x) | return none
  let some angle ← optional (trig?.map (·.2)) (linearIn? unmet x) | return none
  let isSin := (trig?.map (·.1)).getD false
  let require := requireNonzero unmet
  let ordered := interval.ordered
  let proof ← match exponential, angle with
    | none, none => mkAppM ``ExpTrig.hasExpectation_pow #[ordered, mkNatLit k]
    | some (a, c, _), none => do
        let ha ← require a
        (List.range k).foldlM (init := ← mkAppOptM ``ExpTrig.hasExpectation_exp
            #[none, c, none, none, ordered, ha]) fun proof _ ↦
          mkAppM ``ExpTrig.hasExpectation_pow_mul_exp #[ordered, ha, proof]
    | none, some (b, d, _) => do
        let hb ← require b
        -- The function of order `0` that leads to the wanted one.
        let start := isSin == (k % 2 = 0)
        let base := if start then ``ExpTrig.hasExpectation_sin else ``ExpTrig.hasExpectation_cos
        let (proof, _) ← (List.range k).foldlM
            (init := (← mkAppOptM base #[none, d, none, none, ordered, hb], start))
          fun (proof, sine) _ ↦ do
            let step := if sine then ``ExpTrig.hasExpectation_pow_mul_cos
              else ``ExpTrig.hasExpectation_pow_mul_sin
            return (← mkAppM step #[ordered, hb, proof], !sine)
        pure proof
    | some (a, c, _), some (b, d, _) => do
        let h ← match ← RationalIdentity.nonzero? b with
          | some hb => mkAppOptM ``ExpTrig.sq_add_sq_ne_zero_of_right #[a, none, hb]
          | none => mkAppOptM ``ExpTrig.sq_add_sq_ne_zero_of_left #[none, b, ← require a]
        let mut cosine ← mkAppOptM ``ExpTrig.CosIntegral.zero
          #[none, none, c, d, none, none, ordered, h]
        let mut sine ← mkAppOptM ``ExpTrig.SinIntegral.zero
          #[none, none, c, d, none, none, ordered, h]
        for _ in [0:k] do
          let next ← mkAppM ``ExpTrig.CosIntegral.succ #[ordered, h, cosine, sine]
          sine ← mkAppM ``ExpTrig.SinIntegral.succ #[ordered, h, cosine, sine]
          cosine := next
        pure (if isSin then sine else cosine)
  let #[_, _, _, function, value] := (← whnfR (← inferType proof)).getAppArgs
    | throwError "internal error: an integral"
  -- The function as it is given.
  let mut arguments := #[]
  if let (some u, some (_, _, h)) := (exponent?, exponential) then
    arguments := arguments.push (mkConst ``Real.exp, u, h)
  if let (some (_, u), some (_, _, h)) := (trig?, angle) then
    arguments := arguments.push (mkConst (if isSin then ``Real.sin else ``Real.cos), u, h)
  let equations ← arguments.mapM fun (f, u, h) ↦ do
    let some (_, _, line) := (← instantiateMVars (← inferType h)).eq?
      | throwError "internal error: a linear function"
    return (mkApp f u, mkApp f line, ← mkCongrArg f h)
  let (written, hwritten) ← replaceTerms equations body
  let some same ← prove? (← mkEq written (function.beta #[x])) (← `(tactic| ring1))
    | throwError "internal error: a product"
  return some (value, ← mkAppM ``Probability.HasExpectation.congr
    #[proof, ← mkLambdaFVars #[x] (← mkEqTrans hwritten same), ← mkEqRefl value])
where
  /-- `some none` without an argument, and `none` when the function fails. -/
  optional {α β : Type} (a? : Option α) (f : α → MetaM (Option β)) :
      MetaM (Option (Option β)) :=
    match a? with
    | none => return some none
    | some a => return (← f a).map some

/-- `integralByParts?` for a product of these factors, `none` when there are other ones. -/
private def integralOfFactors? (unmet : Unmet) (interval : Interval) (x body : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (reading, atoms) ← (RationalIdentity.readWithReciprocals body : AtomM _).run #[]
  let some [(1, m)] := RationalIdentity.polynomialOf? (N := atoms.size) reading | return none
  let mut degree := 0
  let mut exponents := #[]
  let mut angles := #[]
  for i in List.finRange atoms.size do
    if m i = 0 then continue
    let e := atoms[i.val]!
    if e == x then degree := m i
    else if m i = 1 && e.isAppOfArity ``Real.exp 1 then exponents := exponents.push e.appArg!
    else if m i = 1 && (e.isAppOfArity ``Real.sin 1 || e.isAppOfArity ``Real.cos 1) then
      angles := angles.push (e.isAppOf ``Real.sin, e.appArg!)
    else return none
  if 1 < exponents.size || 1 < angles.size then return none
  integralByParts? unmet interval x body degree exponents[0]? angles[0]?

/-- The integral of a product, by the recursion of `CAS.Calculus.ExpTrigIntegral` for
`x ^ k * exp u * cos v`, and otherwise by `integralOf`, where the arguments `c * x + d` of the
elementary functions with parameters or `π` in `c` or `d` are first integrated for all `c ≠ 0` and
`d`. The search and the proof then do not depend on the size of `c` and `d`. -/
private def integralOfPhases (unmet : Unmet) (interval : Interval) (x body : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  if let some found ← integralOfFactors? unmet interval x body then return found
  let applications := subterms body fun e ↦
    #[``Real.sin, ``Real.cos, ``Real.exp].any (e.isAppOfArity · 1) && x.occurs e
  let numeric (e : Lean.Expr) : Bool :=
    !(e.hasFVar || (e.find? (·.isConstOf ``Real.pi)).isSome)
  -- The slopes and the offsets, and the arguments with their indices.
  let mut slopes := #[]
  let mut offsets := #[]
  let mut arguments := #[]
  for application in applications do
    let u := application.appArg!
    if arguments.any (·.1 == application) then continue
    let some (c, d, proof) ← linearIn? unmet x u | continue
    if numeric c && numeric d then continue
    let some hc ← RationalIdentity.nonzero? c
      | unmet.modify (·.push (← mkAppM ``Ne #[c, ← realNumeral 0]))
        throwError "conditions are missing"
    unless slopes.any (·.1 == c) do slopes := slopes.push (c, hc)
    unless d.nat? == some 0 || offsets.contains d do offsets := offsets.push d
    arguments := arguments.push (application, slopes.findIdx (·.1 == c), offsets.idxOf? d, proof)
  if arguments.isEmpty then return ← integralOf interval x body
  let real := mkConst ``Real
  withLocalDeclsD (slopes.map fun _ ↦ (`c, fun _ ↦ pure real)) fun cs ↦ do
  withLocalDeclsD (offsets.map fun _ ↦ (`d, fun _ ↦ pure real)) fun ds ↦ do
  let zero ← realNumeral 0
  withLocalDeclsDND (← cs.mapM fun c ↦ do return (`hc, ← mkAppM ``Ne #[c, zero])) fun hcs ↦ do
    let line (c x : Lean.Expr) (d? : Option Lean.Expr) := do
      let product ← mkAppM ``HMul.hMul #[c, x]
      d?.elim (pure product) fun d ↦ mkAppM ``HAdd.hAdd #[product, d]
    let mut general := body
    let mut equations := #[]
    for (application, i, j?, proof) in arguments do
      let function := application.appFn!
      let next := mkApp function (← line cs[i]! x (j?.map (ds[·]!)))
      general := general.replace fun e ↦ if e == application then some next else none
      let value ← line slopes[i]!.1 x (j?.map (offsets[·]!))
      let proof ← if j?.isSome then pure proof else
        mkEqTrans proof (← mkAppM ``add_zero #[value])
      equations := equations.push
        (application, mkApp function value, ← mkCongrArg function proof)
    let (value, proof) ← integralOf interval x general
    let values := slopes.map (·.1) ++ offsets
    let proof ← instantiateMVars (← mkLambdaFVars (cs ++ ds ++ hcs) proof)
    let proof := proof.beta (values ++ slopes.map (·.2))
    let value := value.replaceFVars (cs ++ ds) values
    let (_, same) ← replaceTerms equations body
    return (value, ← mkAppM ``Probability.HasExpectation.congr
      #[proof, ← mkLambdaFVars #[x] same, ← mkEqRefl value])

/-- The integral of `√x ^ k * x ^ m` over an interval of nonnegative numbers. -/
private def integralOfRoot (unmet : Unmet) (interval : Interval) (k m : ℕ) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let some nonneg ← require? unmet (← mkAppM ``LE.le #[← realNumeral 0, interval.lower])
    | throwError "the lower endpoint may be negative"
  let r := k % 2
  let q := (k + 2 * m + 2) / 2
  let sum ← mkEqRefl (mkNatLit (k + 2 * m + 2))
  let proof ← mkAppOptM ``hasExpectation_sqrt_pow_mul_pow #[none, none, nonneg, interval.ordered,
    mkNatLit k, mkNatLit m, mkNatLit q, mkNatLit r, sum]
  return ((← inferType proof).appArg!, proof)

/-- A product of a weight and powers of sines and cosines. -/
private structure TrigProduct where
  /-- The factors that are not sines and cosines. -/
  weight : Lean.Expr
  /-- The functions with their arguments and exponents. -/
  powers : Array (Name × Lean.Expr × ℕ)

/-- The term of a product. -/
private def TrigProduct.term (p : TrigProduct) : MetaM Lean.Expr :=
  p.powers.foldlM (init := p.weight) fun product (f, u, k) ↦ do
    if k = 0 then return product
    let factor := mkApp (mkConst f) u
    let factor ← if k = 1 then pure factor else mkAppM ``HPow.hPow #[factor, mkNatLit k]
    mkAppM ``HMul.hMul #[product, factor]

/-- One factor of the power at an index less. -/
private def TrigProduct.lower (p : TrigProduct) (index : ℕ) : TrigProduct :=
  { p with powers := p.powers.modify index fun (f, u, k) ↦ (f, u, k - 1) }

/-- One factor more. -/
private def TrigProduct.raise (p : TrigProduct) (f : Name) (u : Lean.Expr) : TrigProduct :=
  match p.powers.findIdx? fun (g, v, _) ↦ g == f && v == u with
  | some index => { p with powers := p.powers.modify index fun (f, u, k) ↦ (f, u, k + 1) }
  | none => { p with powers := p.powers.push (f, u, 1) }

/-- The integral of a product of sines and cosines. Two factors with different arguments become a
sum of two sines or cosines, until one argument is left in every product. -/
private partial def integralOfTrig (unmet : Unmet) (interval : Interval) (x : Lean.Expr)
    (p : TrigProduct) : MetaM (Lean.Expr × Lean.Expr) := do
  let powers := p.powers.filter fun (_, _, k) ↦ k ≠ 0
  let p := { p with powers }
  let body ← p.term
  let some (f, u, _) := powers[0]? | integralOfPhases unmet interval x body
  let some j := powers.findIdx? fun (_, v, _) ↦ v != u | integralOfPhases unmet interval x body
  let (g, v, _) := powers[j]!
  -- The product of the two factors as a sum, with simplified arguments.
  let (rule, a, b, h, negative) := match f == ``Real.sin, g == ``Real.sin with
    | true, true => (``Real.two_mul_sin_mul_sin, u, v, ``Real.cos, true)
    | false, false => (``Real.two_mul_cos_mul_cos, u, v, ``Real.cos, false)
    | true, false => (``Real.two_mul_sin_mul_cos, u, v, ``Real.sin, false)
    | false, true => (``Real.two_mul_sin_mul_cos, v, u, ``Real.sin, false)
  let expansion ← mkAppM rule #[a, b]
  let (difference, hdifference) ← simplifyValue unmet (← mkAppM ``HSub.hSub #[a, b])
  let (sum, hsum) ← simplifyValue unmet (← mkAppM ``HAdd.hAdd #[a, b])
  let combine := if negative then ``HSub.hSub else ``HAdd.hAdd
  let expansion ← mkEqTrans expansion (← mkCongr
    (← mkCongrArg (← mkAppOptM combine #[mkConst ``Real, mkConst ``Real, mkConst ``Real, none])
      (← mkCongrArg (mkConst h) hdifference)) (← mkCongrArg (mkConst h) hsum))
  let rest := (p.lower 0).lower j
  let first := rest.raise h difference
  let second := rest.raise h sum
  let (value₁, proof₁) ← integralOfTrig unmet interval x first
  let (value₂, proof₂) ← integralOfTrig unmet interval x second
  let half ← mkAppM ``HDiv.hDiv #[← realNumeral 1, ← realNumeral 2]
  let other ← if negative then mkAppM ``Neg.neg #[half] else pure half
  let scaled (c e : Lean.Expr) := mkAppM ``HMul.hMul #[c, e]
  let total ← mkAppM ``HAdd.hAdd #[← scaled half (← first.term), ← scaled other (← second.term)]
  let some (_, left, right) := (← instantiateMVars (← inferType expansion)).eq?
    | throwError "internal error: the sum of two sines"
  let some identity ← prove? (← mkEq (← mkAppM ``HSub.hSub #[body, total])
      (← scaled (← mkAppM ``HSub.hSub #[left, right]) (← scaled half (← rest.term))))
      (← `(tactic| ring1))
    | throwError "internal error: a product of sines and cosines"
  let same ← mkAppM ``Analysis.eq_of_sub_eq_mul #[identity, expansion]
  let proof ← mkAppM ``Probability.HasExpectation.add
    #[← mkAppM ``Probability.HasExpectation.const_mul #[half, proof₁],
      ← mkAppM ``Probability.HasExpectation.const_mul #[other, proof₂]]
  let value ← mkAppM ``HAdd.hAdd #[← scaled half value₁, ← scaled other value₂]
  return (value, ← mkAppM ``Probability.HasExpectation.congr
    #[proof, ← mkLambdaFVars #[x] same, ← mkEqRefl value])

/-- The integral of a product of powers of atoms. -/
private def integralOfProduct {N : ℕ} (unmet : Unmet) (interval : Interval) (x : Lean.Expr)
    (atoms : Array Lean.Expr) (m : MvMonomial N) : MetaM (Lean.Expr × Lean.Expr) := do
  let mut powers := #[]
  let mut rest := m
  let mut root := 0
  let mut degree := 0
  let mut others := false
  for i in List.finRange N do
    if m i = 0 then continue
    let e := atoms[i.val]!
    if e == x then degree := m i
    else if e.isAppOfArity ``Real.sqrt 1 && e.appArg! == x then root := m i
    else
      others := true
      if e.isAppOfArity ``Real.sin 1 || e.isAppOfArity ``Real.cos 1 then
        powers := powers.push (e.getAppFn.constName!, e.appArg!, m i)
        rest := fun j ↦ if j = i then 0 else rest j
  if root ≠ 0 && !others then return ← integralOfRoot unmet interval root degree
  if powers.any fun (_, u, _) ↦ u != powers[0]!.2.1 then
    let weight ← Stability.signedTerm atoms [(1, rest)]
    integralOfTrig unmet interval x { weight, powers }
  else integralOfPhases unmet interval x (← Stability.signedTerm atoms [(1, m)])

/-- The integral of `body` over an interval in `x`: its value and a proof of
`HasExpectation (volume.restrict (Set.Ioc a b)) (fun x ↦ body) value`. -/
def definiteIntegral (unmet : Unmet) (interval : Interval) (x body : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let (reading, atoms) ← (RationalIdentity.readWithReciprocals body : AtomM _).run #[]
  let N := atoms.size
  let some p := RationalIdentity.polynomialOf? (N := N) reading
    | throwError "the integrand divides by zero"
  let moving (i : Fin N) : Bool := (atoms[i.val]?.map x.occurs).getD false
  -- The parts of the function with the same factors that depend on `x`.
  let mut groups : Array (MvMonomial N × MvPoly N) := #[]
  for (c, m) in p do
    let factor : MvMonomial N := fun i ↦ if moving i then m i else 0
    let rest : Rat × MvMonomial N := (c, fun i ↦ if moving i then 0 else m i)
    match groups.findIdx? fun (m, _) ↦ (List.finRange N).all fun i ↦ m i = factor i with
    | some k => groups := groups.modify k fun (m, q) ↦ (m, q ++ [rest])
    | none => groups := groups.push (factor, [rest])
  let real := mkConst ``Real
  let mut sum? := none
  for (factor, coefficient) in groups do
    let (value, proof) ← integralOfProduct unmet interval x atoms factor
    let (evaluated, hevaluated) ← valuesAt unmet value
    let (value, equation) ← simplifyValue unmet evaluated
    let equation ← mkEqTrans hevaluated equation
    let measure := (← whnfR (← inferType proof)).getAppArgs[2]!
    let function := (← whnfR (← inferType proof)).getAppArgs[3]!
    let motive ← withLocalDeclD `v real fun v ↦ do
      mkLambdaFVars #[v] (← mkAppM ``Probability.HasExpectation #[measure, function, v])
    let proof ← mkEqMP (← mkCongrArg motive equation) proof
    let c ← Stability.signedTerm atoms (mvNormalize coefficient)
    let scaled ← mkAppM ``Probability.HasExpectation.const_mul #[c, proof]
    let term ← mkAppM ``HMul.hMul #[c, function.beta #[x]]
    let part ← mkAppM ``HMul.hMul #[c, value]
    sum? := some <| ← match sum? with
      | none => pure (term, part, scaled)
      | some (e, v, h) => do
          pure (← mkAppM ``HAdd.hAdd #[e, term], ← mkAppM ``HAdd.hAdd #[v, part],
            ← mkAppM ``Probability.HasExpectation.add #[h, scaled])
  let function ← mkLambdaFVars #[x] body
  if sum?.isNone then
    -- The function is zero.
    let zero ← realNumeral 0
    let some same ← prove? (← mkEq body zero) (← RationalIdentity.reciprocalRing)
      | throwError "internal error: the integrand"
    let volume ← mkAppOptM ``MeasureTheory.volume #[real, none]
    let measure ← mkAppM ``MeasureTheory.Measure.restrict
      #[volume, ← mkAppM ``Set.Ioc #[interval.lower, interval.upper]]
    let proof ← mkAppOptM ``Probability.HasExpectation.zero #[none, none, measure]
    return (zero, ← mkAppM ``Probability.HasExpectation.congr
      #[proof, ← mkLambdaFVars #[x] same, ← mkEqRefl zero])
  let some (total, value, proof) := sum?
    | throwError "internal error: the parts of the integrand"
  let some same ← prove? (← mkEq body total) (← RationalIdentity.reciprocalRing)
    | throwError "internal error: the parts of the integrand"
  let (result, equation) ← simplifyValue unmet value
  let proof ← mkAppM ``Probability.HasExpectation.congr
    #[proof, ← mkLambdaFVars #[x] same, ← mkEqSymm equation]
  let volume ← mkAppOptM ``MeasureTheory.volume #[real, none]
  let measure ← mkAppM ``MeasureTheory.Measure.restrict
    #[volume, ← mkAppM ``Set.Ioc #[interval.lower, interval.upper]]
  return (result, ← mkExpectedTypeHint proof
    (← mkAppM ``Probability.HasExpectation #[measure, function, result]))

end CAS.Command.DefiniteIntegral
