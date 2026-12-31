/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.GeneratingFunctionRecurrence
public meta import CAS.Command.GeneratingFunctionRecurrence

/-!
# Generating functions from first-order differential equations

`solveDifferential` finds the generating function of a sequence that is given by a recurrence whose
coefficients are linear in the index, such as the recurrences of the Legendre, Hermite and Laguerre
polynomials. For `∑ (αᵢ n + βᵢ) a (n + i) = 0` with `α_d (n + d)` as its leading coefficient the
generating function `A` satisfies `p A' = q A + g` with polynomials `p`, `q` and `g`, where
`p = ∑ αᵢ x ^ (d - i)`, and `g` comes from the first values.

When `g = 0`, then `A = a 0 * exp (∫ q / p)`. The search looks for this function in the form
`exp (W / D) * ∏ fᵢ ^ γᵢ`, where the `fᵢ` are the factors of `p` and `D` is `p` with each exponent
less by one. The unknown `γᵢ` and the coefficients of `W` are the solution of a linear system. There
is none when the integral contains other functions. The proof uses `Solves.hasSum`: the product
satisfies the differential equation, and the recurrence gives the coefficients.
-/

@[expose] public section

namespace CAS.GeneratingFunction

/-- A power of a positive number in another form. -/
theorem rpow_eq_of_eq {b c γ δ v : ℝ} (hb : c = b) (hγ : γ = δ) (h : b ^ δ = v) : c ^ γ = v := by
  rw [hb, hγ, h]

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping
open CAS.Command.Algebra (RatFun)
open CAS.Command.Expectation (AtomM ratFunTerm)
open CAS.Elaboration.RealExpression (realNumeral realNatCast)

/-! ## The recurrence and the differential equation -/

/-- A recurrence `∑ (αᵢ n + βᵢ) a (n + i) = 0`. -/
structure LinearCoefficients (N : ℕ) where
  /-- The pairs `(αᵢ, βᵢ)`. -/
  pairs : Array (MvPoly N × MvPoly N)
  /-- The number by which the equation of the input is divided. -/
  lead : ℚ

/-- The order. -/
def LinearCoefficients.order {N : ℕ} (r : LinearCoefficients N) : ℕ := r.pairs.size - 1

/-- Collect the terms of `left - right` in a recurrence. -/
private def collectCoefficients {N : ℕ} (terms : Array (Reading N)) :
    MetaM (LinearCoefficients N) := do
  let mut pairs : Array (MvPoly N × MvPoly N) := #[]
  for t in terms do
    if t.coefficient.isEmpty then continue
    let some (_, i) := t.factor?
      | throwError "the coefficients of the recurrence depend on the index, and then every term \
          must contain the sequence"
    unless mvConstant? t.rate == some 1 && t.degree ≤ 1 do
      throwError "the coefficients of the recurrence are not linear in the index"
    while pairs.size ≤ i do pairs := pairs.push ([], [])
    pairs := pairs.modify i fun (α, β) ↦
      if t.degree = 1 then (pAdd α t.coefficient, β) else (α, pAdd β t.coefficient)
  while pairs.back?.any (fun (α, β) ↦ α.isEmpty && β.isEmpty) do pairs := pairs.pop
  let some (α, β) := pairs.back? | throwError "the recurrence does not contain the sequence"
  let d := pairs.size - 1
  let some lead := if α.isEmpty then some 0 else mvConstant? α
    | throwError "the leading coefficient of the recurrence contains a parameter"
  if lead = 0 then
    throwError "the leading coefficient of the recurrence does not contain the index and another \
      one does, so the power series may converge only at 0"
  unless d ≠ 0 && (pSub β (Sparse.scale (d : ℚ) α)).isEmpty do
    throwError "the leading coefficient of the recurrence is not a multiple of n + {d}"
  let divide (p : MvPoly N) := storeExponents (mvNormalize (Sparse.scale lead⁻¹ p))
  return { pairs := pairs.map fun (α, β) ↦ (divide α, divide β), lead }

/-- The polynomials `p` and `q` of `p A' = q A + g`, by their coefficients. -/
private def LinearCoefficients.equation {N : ℕ} (r : LinearCoefficients N) :
    List (MvPoly N) × List (MvPoly N) :=
  let descending := r.pairs.toList.zipIdx.reverse
  (descending.map (·.1.1),
    (descending.drop 1).map fun ((α, β), i) ↦ pSub (Sparse.scale (i : ℚ) α) β)

/-- The derivative in `x` of a polynomial. -/
private def derivativeIn {N : ℕ} [NeZero N] (p : MvPoly N) : MvPoly N :=
  polynomialIn <| ((coefficientsIn p).zipIdx.drop 1).map fun (c, i) ↦
    storeExponents (mvNormalize (Sparse.scale (i : ℚ) c))

/-- The function `exp (W / D) * ∏ fᵢ ^ γᵢ`. -/
structure Exponents (N : ℕ) where
  /-- The factors with their exponents. -/
  powers : List (Base N × MvPoly N)
  /-- The numerator in the exponential function. -/
  top : MvPoly N
  /-- The factors of the denominator in the exponential function. -/
  bottom : List (Base N × ℕ)

/-- Find `∫ q / p` as `W / D + ∑ γᵢ log fᵢ`. -/
private def integrate {N : ℕ} [NeZero N] (p q : MvPoly N) : MetaM (Exponents N) := do
  let bases := splitBase p
  let factors := bases.map fun (b, m) ↦ (polynomialIn b.coefficients, m)
  let line : MvPoly N := Multivariate.shiftIn 1 1 pOne
  -- `S = ∏ fᵢ`, `D = ∏ fᵢ ^ (mᵢ - 1)`, `Rᵢ = fᵢ' ∏_{j ≠ i} f_j`.
  let S := pProd (factors.map (·.1))
  let D := pProd (factors.flatMap fun (f, m) ↦ List.replicate (m - 1) f)
  let rest := factors.zipIdx.map fun ((f, _), i) ↦
    pMul (derivativeIn f) (pProd ((factors.eraseIdx i).map (·.1)))
  let T := (rest.zip factors).foldl (init := []) fun sum (R, _, m) ↦
    pAdd sum (Sparse.scale ((m : ℚ) - 1) R)
  let T := storeExponents (mvNormalize T)
  let degree := Multivariate.degreeIn 1
  let count := degree D + (degree q + 1 - degree p)
  let power (k : ℕ) := pProd (List.replicate k line)
  let columns := rest.map (pMul D ·) ++ (List.range count).map fun k : ℕ ↦
    pSub (storeExponents (mvNormalize (Sparse.scale (k + 1 : ℕ) (pMul S (power k)))))
      (pMul T (power (k + 1)))
  let height := ((q :: columns).map degree).foldl max 0
  let coefficient (r : ℕ) (c : MvPoly N) := RatFun.ofPoly (Multivariate.coefficientIn 1 r c)
  let rows := (List.range (height + 1)).map fun r ↦ (columns.map (coefficient r), coefficient r q)
  let some solution := RatFun.solveSystem rows columns.length
    | throwError "the generating function is not a product of powers of polynomials and \
        exponential functions of rational functions"
  let polynomials ← solution.mapM fun r ↦ do
    let some c := Algebra.constValue? r.den
      | throwError "an exponent in the generating function is not a polynomial in the parameters"
    return storeExponents (mvNormalize (Sparse.scale c⁻¹ r.num))
  let top := polynomialIn ([] :: polynomials.drop factors.length)
  let powers := ((bases.map (·.1)).zip polynomials).filter (!·.2.isEmpty)
  let bottom := if top.isEmpty then [] else
    (bases.map fun (b, m) ↦ (b, m - 1)).filter (0 < ·.2)
  return { powers, top, bottom }

/-! ## The solution -/

/-- A step of the proof: the lists `n` and `m` of `m E' = n E`, the value of `E` at `x`, and the
proof of `Solves n m value x`. -/
private structure Step (N : ℕ) where
  /-- The polynomial `n`. -/
  slope : MvPoly N
  /-- The polynomial `m`. -/
  weight : MvPoly N
  /-- The value. -/
  value : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr

/-- The factors of the value `b ^ γ` for the short form `b` of a polynomial, and the proof of
`c ^ γ = b ^ γ` in the notation with powers and square roots, where `same : c = b`. -/
private def powerValue {N : ℕ} (γ : MvPoly N) (exponent b same positive : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let known? : Option (Name × ℕ) := (mvConstant? γ).bind fun q ↦
    if q.den = 1 && q < 0 then some (``CAS.GeneratingFunction.rpow_neg_natCast, q.num.natAbs)
    else if q.den = 2 then
      if 0 < q then some (``CAS.GeneratingFunction.rpow_natCast_add_half, (q - 1 / 2).num.toNat)
      else some (``CAS.GeneratingFunction.rpow_neg_natCast_add_half, (-q - 1 / 2).num.toNat)
    else none
  let rule ← match known? with
    | some (rule, k) => mkAppM rule #[positive, mkNatLit k]
    | none => mkEqRefl (← mkAppM ``HPow.hPow #[b, exponent])
  let some (_, left, value) := (← instantiateMVars (← inferType rule)).eq?
    | throwError "internal error"
  let (``HPow.hPow, #[_, _, _, _, _, δ]) := left.getAppFnArgs | throwError "internal error"
  let equal ← if known?.isNone then mkEqRefl exponent else
    proveWith #[] (← mkEq exponent δ) (← `(tactic| norm_num))
  return (value, ← mkAppM ``CAS.GeneratingFunction.rpow_eq_of_eq #[same, equal, rule])

/-- The list of the coefficients of a polynomial in `x`. -/
private def Context.list (context : Context) (p : MvPoly context.dimension) : MetaM Lean.Expr := do
  mkListLit (mkConst ``Real) (← (coefficientsIn p).mapM context.term)

/-- A recurrence with coefficients linear in the index, read over the atoms of a context. -/
private structure Equation where
  /-- The context. -/
  context : Context
  /-- The recurrence. -/
  coefficients : LinearCoefficients context.dimension
  /-- The first values. -/
  firsts : Array (MvPoly context.dimension)

/-- Read the hypothesis `h : ∀ n, left = right`, a recurrence for `a`, and the first values. -/
private def readEquation (a h x : Lean.Expr) (initial : Array (ℕ × Lean.Expr × Lean.Expr)) :
    MetaM Equation := do
  let nat := mkConst ``Nat
  -- The atoms `n` and `x` come first, as in a `Context`.
  let ((terms, firsts), atoms) ← withLocalDeclD `n nat fun n ↦ do
    let equation ← Core.betaReduce (← instantiateForall (← inferType h) #[n])
    let some (_, left, right) := equation.eq? | throwError "internal error"
    let reader : RuleM (Array Monomial × Array (Verified.Expr ℕ)) := do
      let terms ← readMonomials { n, given? := some a } (← mkAppM ``HSub.hSub #[left, right])
      -- The rules are those of `cos n` and similar terms next to the sequence.
      if let some rule := (← getThe (Array Rule))[0]? then
        throwError "the coefficients of the recurrence contain the index, and then the term\
          {rule.source?.elim m!"" (m!" {·}")} is not read next to the sequence"
      let order := (terms.map fun t ↦ t.factor?.elim 0 (·.2)).foldl max 0
      let firsts ← (Array.range order).mapM fun i ↦ do
        let value := (initial.find? (·.1 = i)).elim (.app a (mkNatLit i)) (·.2.1)
        (RationalIdentity.readWithReciprocals value : AtomM _)
      return (terms, firsts)
    let (result, atoms) ← ((reader.run' #[]) : AtomM _).run #[← realNatCast n, x]
    for atom in atoms.toList.drop 1 do
      if atom.containsFVar n.fvarId! then
        throwError "the term{indentExpr atom}\nin the recurrence is not read"
    return (result, atoms.extract 1)
  let setting ← mkSetting ((atoms.extract 1).map fun value ↦ { value, natural? := none })
  let context : Context := { sequence := a, point := x, setting }
  let N := context.dimension
  let coefficients ← collectCoefficients (← terms.mapM (·.reading N))
  let firsts ← firsts.mapM (polynomialOf N ·)
  let d := coefficients.order
  for (i, _, _) in initial do
    unless i < d do
      throwError "the recurrence has the order {d}, so an initial value has an index below {d}"
  return { context, coefficients, firsts }

/-- Refuse first values for which the differential equation is not homogeneous: the first `d - 1`
coefficients of `p A' - q A` come from the first values. -/
private def checkFirstValues (context : Context) (d : ℕ) (p q : List (MvPoly context.dimension))
    (firsts : Array (MvPoly context.dimension)) : MetaM Unit := do
  let entry (l : List (MvPoly context.dimension)) (i : ℕ) := l.getD i []
  for n in [0:d - 1] do
    let mut sum : MvPoly context.dimension := []
    for i in [0:n + 1] do
      let k := n - i
      sum := pAdd sum (pMul (entry p i) (Sparse.scale ((k : ℚ) + 1) (firsts.getD (k + 1) [])))
      sum := pSub sum (pMul (entry q i) (firsts.getD k []))
    sum := mvNormalize sum
    if sum.isEmpty then continue
    if (mvConstant? sum).isSome then
      throwError "with these first values the generating function contains an integral that is not \
        read"
    let (positive, negative) := sum.partition (0 < ·.1)
    let left ← context.term (storeExponents positive)
    let right ← context.term (storeExponents (mvNeg negative))
    throwError "the generating function is read only for first values with \
      {← renderProp (← mkEq left right)}"

/-- The exponent as a natural number. -/
private def exponent? {N : ℕ} (γ : MvPoly N) : Option ℕ := (mvConstant? γ).bind fun q ↦
  if q.den = 1 && 0 ≤ q then some q.num.toNat else none

/-- The factors of a function `exp (W / D) * ∏ fᵢ ^ γᵢ` with their proofs, the function as a
product, and the divisors in it with proofs that they are not zero. -/
private structure Steps (N : ℕ) where
  /-- The proofs. -/
  steps : List (Step N) := []
  /-- The function. -/
  result : Product N := {}
  /-- The divisors. -/
  nonzero : Array (Lean.Expr × Lean.Expr) := #[]

/-- The proof that a factor has no value in `(-∞, 0]` in the disc of radius `|x|`. -/
private def Context.slit (context : Context) (b : Base context.dimension) : MetaM Lean.Expr := do
  return (← context.baseInSlitPlane b fun _ ↦ throwError "internal error").2

/-- The value of a polynomial at `x` in a short form, with the proof for its list `l`. -/
private def Context.atPoint (context : Context) (l : Lean.Expr) (p : MvPoly context.dimension) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let short ← context.ascending p
  let goal ← mkEq (← mkAppM ``CAS.GeneratingFunction.horner #[l, context.point]) short
  return (short, ← proveWith #[] goal (← `(tactic|
    (simp only [CAS.GeneratingFunction.horner]) <;> ring)))

/-- The powers in the function. -/
private def Context.powerSteps (context : Context) (answer : Exponents context.dimension) :
    MetaM (Steps context.dimension) := do
  let x := context.point
  let N := context.dimension
  let real := mkConst ``Real
  let zero ← realNumeral 0
  let list := context.list
  let horner (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.horner #[l, y]
  let slope (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.slope #[l, y]
  let times (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let mut { steps, result, nonzero } : Steps N := {}
  for (b, γ) in answer.powers do
    let f := polynomialIn b.coefficients
    let l ← list f
    let tail ← mkListLit real (← ((coefficientsIn f).drop 1).mapM context.term)
    let n := pMul γ (derivativeIn f)
    let nList ← list n
    let (short, same) ← context.atPoint l f
    if let some k := exponent? γ then
      let hn ← proveForReal fun y ↦ do
        mkEq (← horner nList y) (← times (← realNatCast (mkNatLit k)) (← slope l y))
      let proof ← mkAppOptM ``CAS.GeneratingFunction.Solves.pow
        #[nList, tail, mkNatLit k, x, hn]
      let value ← mkAppM ``HPow.hPow #[short, mkNatLit k]
      let power ← withLocalDeclD `b real fun b ↦ do
        mkLambdaFVars #[b] (← mkAppM ``HPow.hPow #[b, mkNatLit k])
      let proof ← mkAppM ``CAS.GeneratingFunction.Solves.value_eq
        #[proof, ← mkCongrArg power same]
      steps := steps ++ [{ slope := n, weight := f, value, proof }]
      result := { result with top := result.top ++ [(f, k)] }
      continue
    let inside ← context.slit b
    let exponent ← context.term γ
    let hn ← proveForReal fun y ↦ do
      mkEq (← horner nList y) (← times exponent (← slope l y))
    let proof ← mkAppOptM ``CAS.GeneratingFunction.Solves.rpow #[nList, tail, x, exponent,
      inside, hn]
    let positive ← mkAppM ``CAS.GeneratingFunction.InSlitPlane.pos #[inside]
    let positive ← mkExpectedTypeHint (← mkAppM ``lt_of_lt_of_eq #[positive, same])
      (← mkAppM ``LT.lt #[zero, short])
    let (value, equal) ← powerValue γ exponent short same positive
    let proof ← mkAppM ``CAS.GeneratingFunction.Solves.value_eq #[proof, equal]
    steps := steps ++ [{ slope := n, weight := f, value, proof }]
    nonzero := nonzero.push (short, ← mkAppM ``ne_of_gt #[positive])
    let root ← mkAppM ``Real.sqrt #[short]
    nonzero := nonzero.push (root,
      ← mkAppM ``ne_of_gt #[← mkAppM ``Real.sqrt_pos_of_pos #[positive]])
    result := match mvConstant? γ with
      | some q =>
          let k := (|q| - 1 / 2).num.toNat
          if q.den = 1 then { result with bottom := result.bottom ++ [(f, q.num.natAbs)] }
          else if q.den = 2 then
            let powers := if k = 0 then [] else [(f, k)]
            if 0 < q then { result with
              top := result.top ++ powers, topTerms := result.topTerms.push root }
            else { result with
              bottom := result.bottom ++ powers, bottomTerms := result.bottomTerms.push root }
          else { result with topTerms := result.topTerms.push value }
      | none => { result with topTerms := result.topTerms.push value }
  return { steps, result, nonzero }

/-- The exponential function, after the powers. -/
private def Context.exponentialStep (context : Context) (answer : Exponents context.dimension)
    (before : Steps context.dimension) : MetaM (Steps context.dimension) := do
  if answer.top.isEmpty then return before
  let x := context.point
  let N := context.dimension
  let zero ← realNumeral 0
  let list := context.list
  let horner (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.horner #[l, y]
  let slope (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.slope #[l, y]
  let times (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let mut nonzero := before.nonzero
  let W ← list answer.top
  let mut D : MvPoly N := pOne
  let mut noZero ← mkAppM ``CAS.GeneratingFunction.noZero_one
    #[← mkAppOptM ``abs #[none, none, none, x]]
  for (b, m) in answer.bottom do
    let inside ← mkAppM ``CAS.GeneratingFunction.InSlitPlane.noZero #[← context.slit b]
    for _ in [0:m] do
      let next := pMul D (polynomialIn b.coefficients)
      let (l, l₁, l₂) := (← list next, ← list D, ← list (polynomialIn b.coefficients))
      noZero ← mkAppM ``CAS.GeneratingFunction.NoZero.mul #[noZero, inside,
        ← proveForReal fun y ↦ do mkEq (← horner l y) (← times (← horner l₁ y) (← horner l₂ y))]
      D := next
  let DList ← list D
  let n := pSub (pMul (derivativeIn answer.top) D) (pMul answer.top (derivativeIn D))
  let m := pMul D D
  let (nList, mList) := (← list n, ← list m)
  let hn ← proveForReal fun y ↦ do
    mkEq (← horner nList y) (← mkAppM ``HSub.hSub #[← times (← slope W y) (← horner DList y),
      ← times (← horner W y) (← slope DList y)])
  let hm ← proveForReal fun y ↦ do
    mkEq (← horner mList y) (← times (← horner DList y) (← horner DList y))
  let start ← mkEqRefl zero
  let start ← mkExpectedTypeHint start (← mkEq (← mkAppM ``List.headD #[W, zero]) zero)
  let proof ← mkAppOptM ``CAS.GeneratingFunction.Solves.exp
    #[nList, mList, W, DList, x, noZero, start, hn, hm]
  -- The argument in a short form.
  let (constant, tops) := factors answer.top
  let mut scale := constant
  let mut bottoms := []
  for (b, k) in answer.bottom do
    let f := polynomialIn b.coefficients
    let (c, pieces) := factors f
    scale := scale / c ^ k
    bottoms := bottoms ++ pieces.map fun (f, m) ↦ (f, m * k)
    let l ← list f
    let (short, same) ← context.atPoint l f
    let h ← mkAppM ``CAS.GeneratingFunction.InSlitPlane.pos #[← context.slit b]
    let h ← mkExpectedTypeHint (← mkAppM ``lt_of_lt_of_eq #[h, same])
      (← mkAppM ``LT.lt #[zero, short])
    nonzero := nonzero.push (short, ← mkAppM ``ne_of_gt #[h])
  let argument ← if bottoms.isEmpty then
      context.ascending (storeExponents (mvNormalize (Sparse.scale (scale / constant)
        answer.top)))
    else context.product { scale, top := tops, bottom := bottoms }
  let unfolded ← mkAppM ``HDiv.hDiv #[← unfoldHorner x (← (coefficientsIn answer.top).mapM
    context.term), ← unfoldHorner x (← (coefficientsIn D).mapM context.term)]
  let divisor ← unfoldHorner x (← (coefficientsIn D).mapM context.term)
  let known := nonzero.push (divisor,
    ← mkAppM ``CAS.GeneratingFunction.NoZero.horner_ne_zero #[noZero])
  let some equal ← RationalIdentity.prove unfolded argument (divisorProof? known)
    | throwError "internal error: no proof of{indentExpr (← mkEq unfolded argument)}"
  let value := Lean.Expr.app (mkConst ``Real.exp) argument
  let proof ← mkAppM ``CAS.GeneratingFunction.Solves.value_eq
    #[proof, ← mkCongrArg (mkConst ``Real.exp) equal]
  return {
    nonzero
    steps := before.steps ++ [{ slope := n, weight := m, value, proof }]
    result := { before.result with topTerms := before.result.topTerms.push value } }

/-- The product of the factors. -/
private def Context.productStep (context : Context) (steps : List (Step context.dimension)) :
    MetaM (Step context.dimension) := do
  let x := context.point
  let N := context.dimension
  let list := context.list
  let horner (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.horner #[l, y]
  let times (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let mut total : Step N := {
    slope := [], weight := pOne, value := ← realNumeral 1
    proof := ← mkAppM ``CAS.GeneratingFunction.Solves.one #[x] }
  for (step, i) in steps.zipIdx do
    if i = 0 then total := step; continue
    let next := pAdd (pMul total.slope step.weight) (pMul step.slope total.weight)
    let weight := pMul total.weight step.weight
    let (n₁, m₁, n₂, m₂) := (← list total.slope, ← list total.weight, ← list step.slope,
      ← list step.weight)
    let (n, m) := (← list next, ← list weight)
    let hn ← proveForReal fun y ↦ do
      mkEq (← horner n y) (← mkAppM ``HAdd.hAdd #[← times (← horner n₁ y) (← horner m₂ y),
        ← times (← horner n₂ y) (← horner m₁ y)])
    let hm ← proveForReal fun y ↦ do
      mkEq (← horner m y) (← times (← horner m₁ y) (← horner m₂ y))
    total := {
      slope := next, weight, value := ← times total.value step.value
      proof := ← mkAppOptM ``CAS.GeneratingFunction.Solves.mul #[n, m, n₁, m₁, n₂, m₂,
        total.value, step.value, x, total.proof, step.proof, hn, hm] }
  return total

/-- The proof of `∀ n, convolve p (fun n ↦ (n + 1) * a (n + 1)) n = convolve q a n` from the
recurrence `h`. -/
private def Equation.coefficientsProof (equation : Equation) (h : Lean.Expr)
    (p q : List (MvPoly equation.context.dimension)) (values : Array Lean.Expr) :
    MetaM Lean.Expr := do
  let context := equation.context
  let a := context.sequence
  let N := context.dimension
  let d := equation.coefficients.order
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let one ← realNumeral 1
  let times (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let P ← p.mapM context.term
  let Q ← q.mapM context.term
  let (PList, QList) := (← mkListLit real P, ← mkListLit real Q)
  let derived ← withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (← times (← mkAppM ``HAdd.hAdd #[← realNatCast n, one])
      (.app a (← mkAppM ``HAdd.hAdd #[n, mkNatLit 1])))
  let statement ← withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (← mkEq
      (← mkAppM ``CAS.GeneratingFunction.convolve #[PList, derived, n])
      (← mkAppM ``CAS.GeneratingFunction.convolve #[QList, a, n]))
  let start := max P.length Q.length + 1
  let scale ← ratFunTerm (N := N) #[] (.ofPoly (constant equation.coefficients.lead⁻¹))
  let coefficient (n? : Option Lean.Expr) (offset : ℕ) : MetaM Lean.Expr := do
    let normal (e : Lean.Expr) : MetaM Lean.Expr := do
      -- The index `n + i + 1` is written as `n + (i + 1)`.
      let e ← Core.betaReduce e
      return e.replace fun e ↦ match e.getAppFnArgs with
        | (``HAdd.hAdd, #[_, _, _, _, b, k]) => do
            let k ← k.nat?
            if let some b := b.nat? then return mkNatLit (b + k)
            let (``HAdd.hAdd, #[_, _, _, _, n, i]) := b.getAppFnArgs | none
            guard (some n == n?)
            return mkApp2 e.appFn!.appFn! n (mkNatLit ((← i.nat?) + k))
        | _ => none
    let left ← normal (← unfoldConvolution derived n? P offset)
    let right ← normal (← unfoldConvolution a n? Q offset)
    let goal ← mkEq left right
    if offset + 1 < d then
      return ← proveWith values goal (← `(tactic|
        (try simp only [*, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]) <;> ring1))
    let k ← index n? (offset + 1 - d)
    let equation ← Core.betaReduce (← instantiateForall (← inferType h) #[k])
    let equation ← normal equation
    let some (_, l, r) := equation.eq? | throwError "internal error"
    let instance' ← mkExpectedTypeHint (.app h k) equation
    let identity ← proveEquation (← mkEq (← mkAppM ``HSub.hSub #[left, right])
      (← times (← mkAppM ``HSub.hSub #[l, r]) scale))
    mkAppM ``Analysis.eq_of_sub_eq_mul #[identity, instance']
  fromCases statement start (fun n ↦ coefficient (some n) start)
    (coefficient none)

/-- Find and prove the generating function of the sequence `a` with the hypothesis
`h : ∀ n, left = right`, a recurrence whose coefficients are linear in the index, and with first
values, given as indices with the values and their proofs. -/
def solveDifferential (a h x : Lean.Expr) (initial : Array (ℕ × Lean.Expr × Lean.Expr)) :
    MetaM Solution := do
  let equation ← readEquation a h x initial
  let context := equation.context
  let coefficients := equation.coefficients
  let firsts := equation.firsts
  let (p, q) := coefficients.equation
  let q := (q.reverse.dropWhile (·.isEmpty)).reverse
  checkFirstValues context coefficients.order p q firsts
  let answer ← integrate (polynomialIn p) (polynomialIn q)
  let bases := (answer.powers.filter fun (_, γ) ↦ (exponent? γ).isNone).map (·.1) ++
    answer.bottom.map (·.1)
  let conditions ← context.recurrentConditions bases
  withLocalDeclsDND (conditions.map (`h, ·)) fun hypotheses ↦ do
    let real := mkConst ``Real
    let zero ← realNumeral 0
    let list := context.list
    let horner (l y : Lean.Expr) := mkAppM ``CAS.GeneratingFunction.horner #[l, y]
    let times (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
    let { steps, result, nonzero } ← context.exponentialStep answer (← context.powerSteps answer)
    let total ← context.productStep steps
    let recurrence ← equation.coefficientsProof h p q (initial.map (·.2.2))
    let PList ← mkListLit real (← p.mapM context.term)
    let QList ← mkListLit real (← q.mapM context.term)
    let same ← do
      let (n, m) := (← list total.slope, ← list total.weight)
      proveForReal fun y ↦ do
        mkEq (← times (← horner QList y) (← horner m y)) (← times (← horner PList y) (← horner n y))
    let leading ← proveWith #[] (← mkAppM ``Ne #[← mkAppM ``List.headD #[PList, zero], zero])
      (← `(tactic| norm_num [List.headD]))
    let proof ← mkAppOptM ``CAS.GeneratingFunction.Solves.hasSum #[← list total.slope,
      ← list total.weight, PList, QList, total.value, x, a, total.proof, leading, same, recurrence]
    -- The first value.
    let first := Lean.Expr.app a (mkNatLit 0)
    let (first, proof) ← match initial.find? (·.1 = 0) with
      | none => pure (first, proof)
      | some (_, value, equal) => do
          let multiply ← withLocalDeclD `c real fun c ↦ do
            mkLambdaFVars #[c] (← times c total.value)
          pure (value, ← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq
            #[proof, ← mkCongrArg multiply equal])
    let long ← times first total.value
    let (constant, tops) := factors (firsts.getD 0 [])
    let short ← if (firsts.getD 0 []).isEmpty then pure zero else
      context.product { result with scale := constant, top := tops ++ result.top }
    finish context long short proof hypotheses conditions nonzero

end CAS.Command.GeneratingFunction
end
