/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.MarkovSolver
public import CAS.Command.ParameterSystem
public import CAS.Dynamics.LinearPart
public meta import CAS.Command.MarkovSolver
public meta import CAS.Command.ParameterSystem
public meta import CAS.Dynamics.LinearPart

/-!
# Stability by linearization

`Linearization.classify` takes a system `x' = f x`, or a map `f`, with parameters, and a point. It
finds the conditions on the parameters under which the point is stable, and conditions under which
it is unstable, and proves both.

## Main definitions

* `Linearization.linearPart`: the partial derivatives of a function at a point, with the proof.
* `Linearization.classify`: the two conditions with their proofs.

## Implementation notes

The entries of the matrix `J` of the partial derivatives at the point are rational functions of the
parameters, of square roots and of other real terms. The kernel checks the characteristic polynomial
of the matrix that has a variable for each of these entries (`charpolyCertified`), so the check does
not grow with the entries. The values of its coefficients, times a number that makes them
polynomials, go to the Routh table of `CAS.Command.Stability`. The table gives the condition for all
roots to lie in the open region, and a condition for one root beyond the closed region.
-/

@[expose] public section

namespace CAS.Command.Linearization

/-- Lists are equal when their parts are. -/
theorem cons_congr {a b : ℝ} {l m : List ℝ} (h : a = b) (h' : l = m) : a :: l = b :: m := by
  rw [h, h']

end CAS.Command.Linearization

end

public meta section

namespace CAS.Command.Linearization

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Tactic.RealExpression (finLiteral parameterVector)
open CAS.Command.Algebra (RatFun constPoly)
open CAS.Command.Expectation
open CAS.Command.ParameterSystem
open CAS.Dynamics
open CAS.Tactic.Explanation

/-- A condition on the parameters with the proof that it implies a statement. -/
structure Verdict where
  /-- The condition, `True` when the statement holds for all parameters. -/
  condition : Lean.Expr
  /-- The proof of `condition → statement`. -/
  proof : Lean.Expr
  deriving Inhabited

/-- What the linear part says about a point. -/
structure Classification where
  /-- The matrix of the partial derivatives. -/
  matrix : Array (Array Lean.Expr)
  /-- The condition for stability, which is exactly the one for all eigenvalues to lie in the open
  region, and `none` when it does not hold for any parameters. -/
  stable? : Option Verdict
  /-- A condition for instability, and `none` when the test finds none. -/
  unstable? : Option Verdict
  deriving Inhabited

/-! ## Partial derivatives -/

/-- Evaluate the entries of vector literals, the comparisons of indices and the differences of
numerals in exponents. The result is
the same term by definition. -/
def evaluateIndices (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← Core.betaReduce (← instantiateMVars e)
  Meta.transform e (post := fun e ↦ do
    if let (``HSub.hSub, #[.const ``Nat [], _, _, _, a, b]) := e.getAppFnArgs then
      if let (some a, some b) := (a.nat?, b.nat?) then return .done (mkNatLit (a - b))
    if e.isAppOfArity ``ite 5 then
      if let some (_, i, j) := (e.getArg! 1).eq? then
        if let (some i, some j) := (← getFinValue? i, ← getFinValue? j) then
          return .done (if i.2.val = j.2.val then e.getArg! 3 else e.getArg! 4)
    if e.isAppOfArity ``Matrix.vecCons 5 then
      if let some i ← getFinValue? e.appArg! then
        let mut vector := e.appFn!
        for _ in [0:i.2.val] do
          if vector.isAppOfArity ``Matrix.vecCons 4 then vector := vector.appArg!
        if vector.isAppOfArity ``Matrix.vecCons 4 then return .done (vector.getArg! 2)
    return .done e)

/-- Write the values of the standard functions at `0`, `1` and multiples of `π` as numbers. The
result has a proof of `e = result`. -/
def evaluateFunctions (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let names := #[``Real.sin_zero, ``Real.cos_zero, ``Real.tan_zero, ``Real.exp_zero, ``Real.log_one,
    ``Real.sqrt_zero, ``Real.sqrt_one, ``Real.arctan_zero, ``Real.sinh_zero, ``Real.cosh_zero,
    ``Real.tanh_zero, ``Real.sin_pi, ``Real.cos_pi, ``Real.tan_pi, ``Real.sin_neg, ``Real.cos_neg,
    ``Real.cos_two_pi, ``Real.sin_two_pi, ``Real.sin_pi_div_two, ``Real.cos_pi_div_two,
    ``Real.sin_nat_mul_pi, ``Real.sin_int_mul_pi, ``Real.one_rpow, ``abs_zero, ``neg_zero,
    ``mul_zero, ``zero_mul, ``add_zero, ``zero_add, ``sub_zero, ``sub_self, ``mul_one, ``one_mul]
  let mut theorems : SimpTheorems := {}
  for name in names do theorems ← theorems.addConst name
  let context ← Simp.mkContext (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp e context
  return (result.expr, ← result.getProof)

/-- A proof that a number is not zero, or the condition for its numerator is recorded. -/
private def nonzeroValue (unmet : Unmet) (e : Lean.Expr) : MetaM Lean.Expr := do
  if let some h ← Quadratic.nonzeroBySign? e then return h
  withField unmet #[e] fun field ↦ do
    let r := field.reduceValue (← field.read e)
    if r.isZero then
      throwError "{← renderTerm e} is zero at the point, and there the rules give no derivative"
    let value ← mkAppM ``HDiv.hDiv #[← field.term r.num, ← field.term r.den]
    let equation ← mkAppM ``eq_of_sub_eq_zero
      #[← field.vanishes unmet (← mkAppM ``HSub.hSub #[e, value])]
    let some h ← Quadratic.nonzero? unmet (← field.term r.num)
      | throwError "conditions are missing"
    let some h' ← Quadratic.nonzero? unmet (← field.term r.den)
      | throwError "conditions are missing"
    mkAppM ``ne_of_eq_of_ne #[equation, ← mkAppM ``div_ne_zero #[h, h']]

/-- The proof of `HasLinearPart (fun v ↦ e) a p` for the partial derivatives `p` that the rules of
differentiation give. A condition of a rule that the hypotheses do not give is recorded. An error
has the names `unknowns` for the coordinates of `v`. -/
partial def linearPart (unmet : Unmet) (unknowns : Array Lean.Expr) (v a e : Lean.Expr) :
    MetaM Lean.Expr := do
  let e := e.consumeMData
  unless e.containsFVar v.fvarId! do return ← mkAppM ``HasLinearPart.const #[e, a]
  if e.isApp && e.appFn! == v then return ← mkAppM ``HasLinearPart.coordinate #[e.appArg!, a]
  let value (e : Lean.Expr) := evaluateIndices (e.replaceFVar v a)
  let part (e : Lean.Expr) := linearPart unmet unknowns v a e
  let text (e : Lean.Expr) := do
    let coordinates ← unknowns.mapIdxM fun i _ ↦ return mkApp v (← finLiteral i unknowns.size)
    renderTerm <| e.replace fun t ↦ (coordinates.idxOf? t).bind (unknowns[·]?)
  let nonzero (e : Lean.Expr) := do nonzeroValue unmet (← value e)
  let finish (proof : Lean.Expr) := do
    mkExpectedTypeHint proof (← Core.betaReduce (← instantiateMVars (← inferType proof)))
  finish =<< match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, f, g]) => do mkAppM ``HasLinearPart.add #[← part f, ← part g]
  | (``HSub.hSub, #[_, _, _, _, f, g]) => do mkAppM ``HasLinearPart.sub #[← part f, ← part g]
  | (``HMul.hMul, #[_, _, _, _, f, g]) => do mkAppM ``HasLinearPart.mul #[← part f, ← part g]
  | (``Neg.neg, #[_, _, f]) => do mkAppM ``HasLinearPart.neg #[← part f]
  | (``Inv.inv, #[_, _, f]) => do mkAppM ``HasLinearPart.inv #[← part f, ← nonzero f]
  | (``HDiv.hDiv, #[_, _, _, _, f, g]) => do
      mkAppM ``HasLinearPart.div #[← part f, ← part g, ← nonzero g]
  | (``HPow.hPow, #[_, type, _, _, f, k]) => do
      if k.containsFVar v.fvarId! then
        throwError "the exponent of {← text e} depends on the unknowns"
      if type.isConstOf ``Nat then return ← mkAppM ``HasLinearPart.pow #[← part f, k]
      unless type.isConstOf ``Real do throwError "an exponent is a natural or a real number"
      let base ← value f
      let some h ← require? unmet (← mkAppM ``LT.lt #[← realNumeral 0, base])
        | throwError "conditions are missing"
      mkAppM ``HasLinearPart.rpow #[← part f, k, h]
  | (``Real.sin, #[f]) => do mkAppM ``HasLinearPart.sin #[← part f]
  | (``Real.cos, #[f]) => do mkAppM ``HasLinearPart.cos #[← part f]
  | (``Real.exp, #[f]) => do mkAppM ``HasLinearPart.exp #[← part f]
  | (``Real.arctan, #[f]) => do mkAppM ``HasLinearPart.arctan #[← part f]
  | (``Real.sinh, #[f]) => do mkAppM ``HasLinearPart.sinh #[← part f]
  | (``Real.cosh, #[f]) => do mkAppM ``HasLinearPart.cosh #[← part f]
  | (``Real.tanh, #[f]) => do mkAppM ``HasLinearPart.tanh #[← part f]
  | (``Real.log, #[f]) => do mkAppM ``HasLinearPart.log #[← part f, ← nonzero f]
  | (``Real.sqrt, #[f]) => do mkAppM ``HasLinearPart.sqrt #[← part f, ← nonzero f]
  | (``Real.tan, #[f]) => do
      let c := mkApp (mkConst ``Real.cos) (← value f)
      let (written, equation) ← evaluateFunctions c
      let h ← nonzeroValue unmet written
      let motive ← withLocalDeclD `c (mkConst ``Real) fun c ↦ do
        mkLambdaFVars #[c] (← mkAppM ``Ne #[c, ← realNumeral 0])
      mkAppM ``HasLinearPart.tan #[← part f, ← mkAppM ``Eq.mpr #[← mkCongrArg motive equation, h]]
  | _ => do throwError "there is no rule for the derivative of {← text e}"

/-! ## Polynomials over the parameters -/

variable {N : ℕ}

/-- The least common multiple of two polynomials. -/
private def lcm (p q : MvPoly N) : MvPoly N :=
  let g := Multivariate.gcd p q
  storeExponents (mvMulPoly p ((Multivariate.exactQuotient? q g).getD q))

/-- The proof that a list of numbers is another one, from the proofs for the elements. -/
private def listCongr (proofs : List Lean.Expr) : MetaM Lean.Expr := do
  let real := mkConst ``Real
  proofs.foldrM (fun h rest ↦ mkAppM ``cons_congr #[h, rest])
    (← mkEqRefl (mkApp (mkConst ``List.nil [.zero]) real))

/-- The hypotheses `a < b` between real numbers that do not contain the unknowns. -/
def strictHypotheses (unknowns : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut found := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let type ← instantiateMVars declaration.type
    let some (carrier, _, _) := type.lt? | continue
    if carrier.isConstOf ``Real && !unknowns.any (·.occurs type) then
      found := found.push declaration.toExpr
  return found

/-- The coefficients of a polynomial whose roots are the eigenvalues of a matrix. -/
private structure Characteristic where
  /-- The coefficients, the leading one first. -/
  coefficients : Array Lean.Expr
  /-- The proof of `∀ μ, descEval coefficients μ = 0 ↔ μ ∈ spectrum ℂ (J.map Complex.ofRealHom)`. -/
  proof : Lean.Expr
  /-- Proofs that factors of the coefficients are positive. -/
  signs : Array Lean.Expr

/-- The characteristic polynomial of a matrix over a field, times a number without which it has
denominators. -/
private def characteristic (unmet : Unmet) (field : Field N) (J : Lean.Expr)
    (values : Array (Array (RatFun N))) (terms : Array (Array Lean.Expr)) :
    MetaM Characteristic := do
  let n := values.size
  let one := constPoly N 1
  let multiply (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let zero (e : Lean.Expr) := field.vanishes unmet e
  let equal (a b : Lean.Expr) := do
    mkAppM ``eq_of_sub_eq_zero #[← zero (← mkAppM ``HSub.hSub #[a, b])]
  let nonzero (p : MvPoly N) := do
    let some h ← Quadratic.nonzero? unmet (← field.term p) | throwError "conditions are missing"
    return h
  -- The characteristic polynomial of the matrix with a variable for each value that is no number.
  let number? (r : RatFun N) : Option ℚ := do
    guard (r.num.all fun (_, m) ↦ (List.finRange N).all (m · = 0))
    guard (r.den.all fun (_, m) ↦ (List.finRange N).all (m · = 0))
    return (r.num.map (·.1)).sum / (r.den.map (·.1)).sum
  let symbols := ((values.flatten.zip terms.flatten).filter (number? ·.1 |>.isNone)).foldl
    (init := #[]) fun found (_, t) ↦ if found.contains t then found else found.push t
  let N' := symbols.size
  let entries ← (values.zip terms).mapM fun (row, row') ↦ (row.zip row').mapM fun (r, t) ↦ do
    if let some q := number? r then return constPoly N' q
    let some i := (List.finRange N').find? (symbols[·]! == t)
      | throwError "internal error: an entry"
    return [(1, fun j ↦ if j = i then 1 else 0)]
  let identity := (Array.range n).map fun i ↦ (Array.range n).map fun j ↦
    if i = j then mvPolyOne N' else []
  let steps ← LinearAlgebra.leVerrierSteps (checkSystem "the characteristic polynomial") entries n
    identity 1
  let cs := mvPolyOne N' :: steps.map (·.1)
  let (quotedEntries, checked) ← Stability.certifyCharpoly
    (entries.map (·.map Algebra.polyDisplayExpr)) steps
  let ρ ← parameterVector symbols
  let evaluated (value e : Lean.Expr) : MetaM Lean.Expr := do
    let left ← mkAppM ``Verified.Expr.eval #[ρ, e]
    Stability.proveFrom #[] (← mkEq left value)
      (← `(tactic| (simp only [Verified.Expr.eval, Fin.isValue, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Nat.cast_ofNat, Nat.cast_zero,
        Nat.cast_one, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] <;>
        push_cast <;> ring1)))
      "internal error: the value of a polynomial"
  let charpoly ← mkAppM ``LinearAlgebra.charpoly_eq_of_charpolyCertified #[checked, ρ]
  let some (_, matrixCharpoly, right) := (← inferType charpoly).eq?
    | throwError "internal error: a polynomial"
  let csTerms ← cs.mapM fun c ↦ ratFunTerm symbols (.ofPoly c)
  let list ← listCongr <| ← (cs.zip csTerms).mapM fun (c, t) ↦ do
    evaluated t (← quoteVerifiedExpr (Algebra.polyDisplayExpr c))
  let some (_, _, listValue) := (← inferType list).eq? | throwError "internal error: a list"
  let list ← mkExpectedTypeHint list (← mkEq right.appArg! listValue)
  let hM ← mkEqTrans charpoly (← mkCongrArg right.appFn! list)
  let M := matrixCharpoly.appArg!
  let index := mkApp (mkConst ``Fin) (mkNatLit n)
  let statement ← withLocalDeclD `i index fun i ↦ withLocalDeclD `j index fun j ↦ do
    mkForallFVars #[i, j] (← mkEq (mkApp2 M i j) (mkApp2 J i j))
  let .forallE _ _ inner _ := statement | throwError "internal error: the entries"
  let hJ ← MarkovChain.forallFin statement <| ← terms.mapIdxM fun i row ↦ do
    let inner := inner.instantiate1 (← finLiteral i n)
    MarkovChain.forallFin inner <| ← row.mapIdxM fun j t ↦ do
      evaluated t (mkApp2 quotedEntries (← finLiteral i n) (← finLiteral j n))
  -- The coefficients, and a common denominator of these.
  let quotients ← csTerms.mapM fun t ↦ return field.reduceValue (← field.read t)
  let mut e := quotients.foldl (fun e r ↦ lcm e r.den) one
  let mut signs := #[]
  let sign (p : MvPoly N) : MetaM (Option Lean.Expr) := do
    match ← Quadratic.signOf (← IO.mkRef #[]) field.atoms (.ofPoly p) with
    | .positive h => return some h
    | .negative h => return some (← mkAppM ``neg_pos_of_neg #[h])
    | .assumed => return none
  for (f, k) in (Telescoping.factored e).2 do
    if let some h ← sign f then signs := signs.push h
    else
      if k % 2 = 1 then e := storeExponents (mvMulPoly e f)
      signs := signs.push (← mkAppM ``sq_pos_of_ne_zero #[← nonzero f])
  let scaled (e : MvPoly N) := quotients.map fun r ↦
    (field.reducePoly (storeExponents (mvMulPoly r.num
      ((Multivariate.exactQuotient? e r.den).getD one)))).1
  let content := rationalContent (scaled e)
  e := storeExponents (Sparse.scale content⁻¹ e)
  let coefficients := scaled e
  for p in coefficients.tail do
    if p.isEmpty then continue
    for (f, k) in (Telescoping.factored p).2 do
      if let some h ← sign f then signs := signs.push h
      else if k > 1 then
        if let some h ← Quadratic.nonzeroBySign? (← field.term f) then
          signs := signs.push (← mkAppM ``sq_pos_of_ne_zero #[h])
  for radical in field.radicals do
    if let some h ← sign (radical.square) then
      let root := field.atoms[radical.index.val]!
      if let some h ← prove? (← mkAppM ``LT.lt #[← realNumeral 0, root])
          (← `(tactic| (apply Real.sqrt_pos.mpr
                        first | linarith | nlinarith | positivity))) #[h] then
        signs := signs.push h
  let E ← field.term e
  let numbers ← coefficients.mapM field.term
  let products ← (numbers.zip csTerms).mapM fun (L, c) ↦ do equal (← multiply E c) L
  let L ← mkListLit (mkConst ``Real) numbers
  let times ← withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    mkLambdaFVars #[x] (← multiply E x)
  let hL ← mkExpectedTypeHint (← listCongr products)
    (← mkEq (← mkAppM ``List.map #[times, listValue]) L)
  let proof ← mkAppOptM ``mem_spectrum_iff_of_mul
    #[none, none, none, M, J, E, listValue, L, ← nonzero e, hJ, hM, hL]
  return { coefficients := numbers.toArray, proof, signs }

/-! ## The classification -/

/-- The vector of functions with the unknowns as the coordinates of one variable, or the function
itself when there is one unknown. -/
def systemFunction (unknowns functions : Array Lean.Expr) : MetaM Lean.Expr := do
  if let (#[x], #[f]) := (unknowns, functions) then return ← mkLambdaFVars #[x] f
  let n := unknowns.size
  let type ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit n)) (mkConst ``Real)
  withLocalDeclD `v type fun v ↦ do
    let coordinates ← unknowns.mapIdxM fun i _ ↦ return mkApp v (← finLiteral i n)
    mkLambdaFVars #[v] (← parameterVector (functions.map (·.replaceFVars unknowns coordinates)))

/-- The point as an argument of `systemFunction`. -/
def systemPoint (point : Array Lean.Expr) : MetaM Lean.Expr :=
  if let #[a] := point then return a else parameterVector point

/-- Prove that the value of a function at the point is `target`. -/
private def valueProof (unmet : Unmet) (value target : Lean.Expr) : MetaM Lean.Expr := do
  let (written, equation) ← evaluateFunctions value
  let difference ← mkAppM ``HSub.hSub #[written, target]
  let saved ← saveState
  let rest ← try
      withField unmet #[difference] fun field ↦ do
        mkAppM ``eq_of_sub_eq_zero #[← field.vanishes unmet difference]
    catch error =>
      saved.restore
      let some proof ← prove? (← mkEq written target) (← `(tactic| first
          | assumption | linarith | (field_simp; linarith) | grind))
        | if (← unmet.get).isEmpty then
            throwError "the point does not solve the system: {← renderTerm value} is not \
              {← renderTerm target} for the given assumptions"
          throw error
      pure proof
  mkEqTrans equation rest

/-- The products of two proofs of `a < b`, as proofs of `0 < (b - a) * (d - c)`. -/
private def products (facts : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let positive ← facts.mapM fun h ↦ mkAppM ``sub_pos_of_lt #[h]
  let mut found := #[]
  for h : i in [0:positive.size] do
    for h' : j in [i:positive.size] do
      found := found.push (← mkAppM ``mul_pos #[positive[i], positive[j]])
  return found

/-- Leave out the conditions of a list that the others make unnecessary, the long ones first. In a
conjunction such a condition follows from the others, and in a disjunction (`all` is false) it
implies one of the others. -/
private def shorten (all : Bool) (conditions : List Lean.Expr) (facts : Array Lean.Expr) :
    MetaM (List Lean.Expr) := do
  if conditions.length ≤ 1 then return conditions
  let facts := facts ++ (← products (facts.extract 0 5))
  let mut kept := conditions
  let size (e : Lean.Expr) := e.foldConsts 0 (fun _ n ↦ n + 1) + (toString e).length
  for c in (conditions.toArray.qsort fun a b ↦ size a > size b) do
    let others := kept.filter (· != c)
    let follows (hypotheses : List Lean.Expr) (goal : Lean.Expr) : MetaM Bool :=
      withLocalDeclsDND (hypotheses.map (`h, ·)).toArray fun _ ↦ do
        return (← Quadratic.proveWithin? goal
          (← `(tactic| first | linarith | nlinarith)) facts).isSome
    let redundant ← if all then follows others c else others.anyM (follows [c])
    if redundant then kept := others
  return kept

/-- A condition without powers of square roots, with the proof that it implies the given one. -/
private def reducedCondition? (condition : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some (_, a, b) := condition.lt? | return none
  if (condition.find? (·.isAppOf ``Real.sqrt)).isNone then return none
  let ignored ← IO.mkRef #[]
  let difference ← mkAppM ``HSub.hSub #[b, a]
  withField ignored #[difference] fun field ↦ do
    let r ← field.read difference
    unless r.isPoly && !(field.reducePoly r.num).2.isEmpty do return none
    let term ← field.term (field.reduceValue r).num
    let equation ← mkAppM ``eq_of_sub_eq_zero
      #[← field.vanishes ignored (← mkAppM ``HSub.hSub #[difference, term])]
    let tidy ← tidyCondition (← mkAppM ``LT.lt #[← realNumeral 0, term])
    let proof? ← withLocalDeclD `h tidy fun h ↦ do
      let proof? ← prove? condition (← `(tactic| linarith)) #[h, equation]
      proof?.mapM (mkLambdaFVars #[h])
    return proof?.map (tidy, ·)

/-- For a bound `√q < c` or `c < √q` by a positive number `c`, the condition `q < c ^ 2` or
`c ^ 2 < q` as it is printed, with the proof that it implies the bound. -/
private def squaredBound? (condition : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some (_, a, b) := condition.lt? | return none
  let squared (root c : Lean.Expr) (less : Bool) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
    if c.hasFVar || c.isAppOf ``Real.sqrt then return none
    let q := root.appArg!
    let square ← mkAppM ``HPow.hPow #[c, mkNatLit 2]
    let plain ← if less then mkAppM ``LT.lt #[q, square] else mkAppM ``LT.lt #[square, q]
    let tidy ← tidyCondition plain
    let proof? ← withLocalDeclD `h tidy fun h ↦ do
      let some plain ← prove? plain (← `(tactic| linarith)) #[h] | return none
      let proof? ← prove? condition (← if less then
          `(tactic| (rw [Real.sqrt_lt' (by norm_num)]; assumption))
        else `(tactic| (apply Real.lt_sqrt_of_sq_lt; assumption))) #[plain]
      proof?.mapM (mkLambdaFVars #[h])
    return proof?.map (tidy, ·)
  if a.isAppOf ``Real.sqrt then squared a b true
  else if b.isAppOf ``Real.sqrt then squared b a false
  else return none

/-- A condition with fewer square roots, with the proof that it implies the given one. -/
private partial def simplerCondition? (condition : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let identity (c : Lean.Expr) := withLocalDeclD `h c fun h ↦ mkLambdaFVars #[h] h
  if let some (p, q) := condition.and? then
    let (p?, q?) := (← simplerCondition? p, ← simplerCondition? q)
    if p?.isNone && q?.isNone then return none
    let (p, hp) ← match p? with | some r => pure r | none => pure (p, ← identity p)
    let (q, hq) ← match q? with | some r => pure r | none => pure (q, ← identity q)
    return some (mkAnd p q, ← withLocalDeclD `h (mkAnd p q) fun h ↦ do
      mkLambdaFVars #[h] (← mkAppM ``And.imp #[hp, hq, h]))
  let some (reduced, implies) ← reducedCondition? condition | squaredBound? condition
  let some (squared, implies') ← squaredBound? reduced | return some (reduced, implies)
  return some (squared, ← withLocalDeclD `h squared fun h ↦
    mkLambdaFVars #[h] (implies.beta #[implies'.beta #[h]]))

/-- Simplify the square roots in the condition of a verdict. -/
private def Verdict.withoutRoots (verdict : Verdict) (all : Bool) : MetaM Verdict := do
  let split := if all then conjunctsOf verdict.condition else disjunctsOf verdict.condition
  let squared ← split.mapM simplerCondition?
  if squared.all (·.isNone) then return verdict
  let conditions := (split.zip squared).map fun (c, s?) ↦ s?.elim c (·.1)
  let implications ← (split.zip squared).mapM fun (c, s?) ↦ match s? with
    | some (_, h) => pure h
    | none => withLocalDeclD `h c fun h ↦ mkLambdaFVars #[h] h
  let condition := if all then mkAndN conditions
    else Quadratic.disjunction conditions
  let proof ← withLocalDeclD `h condition fun h ↦ do
    let result ← if all then
        let given ← Quadratic.parts h conditions.length
        mkAndIntroN <| (implications.zip given).map fun (i, h) ↦ i.beta #[h]
      else
        let rec cases (h : Lean.Expr) (k : ℕ) : List (Lean.Expr × Lean.Expr) → MetaM Lean.Expr
          | [] => return h
          | [(_, i)] => Quadratic.disjunctionProof split k (i.beta #[h])
          | (c, i) :: rest => do
              let q := Quadratic.disjunction (rest.map (·.1))
              let left ← withLocalDeclD `h c fun h ↦ do
                mkLambdaFVars #[h] (← Quadratic.disjunctionProof split k (i.beta #[h]))
              let right ← withLocalDeclD `h q fun h ↦ do
                mkLambdaFVars #[h] (← cases h (k + 1) rest)
              mkAppM ``Or.elim #[h, left, right]
        cases h 0 (conditions.zip implications)
    mkLambdaFVars #[h] (verdict.proof.beta #[result])
  return { condition, proof }

/-- The verdict with the shorter condition `shorten` gives. -/
private def Verdict.shorten (verdict : Verdict) (all : Bool) (facts : Array Lean.Expr) :
    MetaM Verdict := do
  let split := if all then conjunctsOf verdict.condition else disjunctsOf verdict.condition
  let kept ← Linearization.shorten all split facts
  if kept.length = split.length then return verdict
  let condition := if all then mkAndN kept else Quadratic.disjunction kept
  let facts := facts ++ (← products (facts.extract 0 5))
  let proof ← withLocalDeclD `h condition fun h ↦ do
    let result ← if all then
        let given ← Quadratic.parts h kept.length
        let proofs ← split.mapM fun c ↦ do
          if let some i := kept.idxOf? c then return given[i]!
          let some proof ← Quadratic.proveWithin? c (← `(tactic| first | linarith | nlinarith))
              (facts ++ given.toArray)
            | throwError "internal error: a redundant condition"
          return proof
        mkAndIntroN proofs
      else
        let rec cases (h : Lean.Expr) (rest : List Lean.Expr) : MetaM Lean.Expr := do
          match rest with
          | [] | [_] =>
              let some i := split.idxOf? (rest.headD condition) | throwError "internal error"
              Quadratic.disjunctionProof split i h
          | p :: rest => do
              let q := Quadratic.disjunction rest
              let some i := split.idxOf? p | throwError "internal error: a condition"
              let left ← withLocalDeclD `h p fun h ↦ do
                mkLambdaFVars #[h] (← Quadratic.disjunctionProof split i h)
              let right ← withLocalDeclD `h q fun h ↦ do mkLambdaFVars #[h] (← cases h rest)
              mkAppM ``Or.elim #[h, left, right]
        cases h kept
    mkLambdaFVars #[h] (verdict.proof.beta #[result])
  return { condition, proof }

/-- The function `s ↦ c₀ * s ^ n + … + cₙ + 0` on `ℂ` for real coefficients, which is `descEval` of
their list by definition. -/
private def complexPolynomial (coefficients : Array Lean.Expr) : MetaM Lean.Expr := do
  let complex := mkConst ``Complex
  withLocalDeclD `s complex fun s ↦ do
    let terms ← coefficients.mapIdxM fun k c ↦ do
      mkAppM ``HMul.hMul #[← mkAppM ``Complex.ofReal #[c],
        ← mkAppM ``HPow.hPow #[s, mkNatLit (coefficients.size - 1 - k)]]
    mkLambdaFVars #[s] (← terms.foldrM (fun t rest ↦ mkAppM ``HAdd.hAdd #[t, rest])
      (← mkNumeral complex 0))

/-- The quotient of a polynomial by `s - z`, for the real number `z = 0` or `z = 1` on the boundary
of the region, with the premise of `exists_root_of_quotient`. It is `none` when `z` is not a
root. -/
private def boundaryQuotient? (unmet : Unmet) (field : Field N) (region : StabilityRegion)
    (coefficients : Array Lean.Expr) : MetaM (Option (Array Lean.Expr × Lean.Expr)) := do
  let zero ← realNumeral 0
  let z ← realNumeral (match region with | .leftHalfPlane => 0 | .unitDisc => 1)
  let mut steps := #[zero]
  for c in coefficients do
    let next ← mkAppM ``HAdd.hAdd #[c, ← mkAppM ``HMul.hMul #[z, steps.back!]]
    steps := steps.push (← ratFunTerm field.atoms (field.reduceValue (← field.read next)))
  unless (field.reduceValue (← field.read steps.back!)).isZero do return none
  steps := steps.pop.push zero
  let equations ← coefficients.mapIdxM fun k c ↦ do
    let value ← mkAppM ``HSub.hSub
      #[steps[k + 1]!, ← mkAppM ``HMul.hMul #[z, steps[k]!]]
    mkAppM ``eq_of_sub_eq_zero #[← field.vanishes unmet (← mkAppM ``HSub.hSub #[c, value])]
  let quotient := steps.pop.eraseIdx! 0
  let real := mkConst ``Real
  let (l, m) := (← mkListLit real quotient.toList, ← mkListLit real coefficients.toList)
  let entry ← withLocalDeclsDND #[(`a, real), (`b, real)] fun x ↦ do
    mkLambdaFVars x (← mkAppM ``HSub.hSub #[x[0]!, ← mkAppM ``HMul.hMul #[z, x[1]!]])
  let product ← mkAppM ``List.zipWith #[entry,
    ← mkAppM ``HAppend.hAppend #[l, ← mkListLit real [zero]], ← mkAppM ``List.cons #[zero, l]]
  return some (quotient, ← mkExpectedTypeHint (← listCongr equations.toList) (← mkEq m product))

/-- A condition for a root beyond the closed region, with the proof that it implies
`∃ s, p s = 0 ∧ beyond s`. A root on the boundary makes a condition of the Routh table zero, and
the table says nothing about the rows below it. At a point that is not isolated `0`, or `1` for a
map, is such a root, so its factor is divided out first. -/
private partial def rootBeyond? (unmet : Unmet) (field : Field N) (region : StabilityRegion)
    (beyond : Lean.Expr) (facts coefficients : Array Lean.Expr)
    (known? : Option Stability.Solution) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if coefficients.size ≤ 1 then return none
  if let some (quotient, premise) ← boundaryQuotient? unmet field region coefficients then
    let some (condition, proof) ← rootBeyond? unmet field region beyond facts quotient none
      | return none
    return some (condition, ← withLocalDeclD `h condition fun h ↦ do
      mkLambdaFVars #[h] (← mkAppOptM ``exists_root_of_quotient
        #[none, none, none, beyond, premise, proof.beta #[h]]))
  if let some solution := known? then return solution.beyond?
  let p ← complexPolynomial coefficients
  let zero ← withLocalDeclD `s (mkConst ``Complex) fun s ↦ do
    mkLambdaFVars #[s] (← mkNumeral (mkConst ``Complex) 0)
  match ← Stability.solve region (.equation p zero) facts true with
  | .solved solution => return solution.beyond?
  | .leadingSign p => throwError "internal error: the sign of {← renderProp p}"

/-- Decide the stability of a point for the system `x' = f x`, or for the map `f` when `map` is
true. The coordinates of the point do not contain the unknowns; at a point of a line or a surface
of such points they contain parameters. The local context has the hypotheses about the
parameters. -/
def classify (unmet : Unmet) (map : Bool) (unknowns functions point : Array Lean.Expr) :
    MetaM Classification := do
  let n := unknowns.size
  let real := mkConst ``Real
  let zero ← realNumeral 0
  let a ← parameterVector point
  let index := mkApp (mkConst ``Fin) (mkNatLit n)
  withLocalDeclD `v (← mkArrow index real) fun v ↦ do
  let coordinates ← unknowns.mapIdxM fun i _ ↦ return mkApp v (← finLiteral i n)
  let bodies := functions.map (·.replaceFVars unknowns coordinates)
  let F ← mkLambdaFVars #[v] (← parameterVector bodies)
  let equations ← functions.mapIdxM fun i f ↦
    valueProof unmet (f.replaceFVars unknowns point) (if map then point[i]! else zero)
  let parts ← bodies.mapM (linearPart unmet unknowns v a)
  let raw ← parts.mapM fun h ↦ do
    let p := (← inferType h).appArg!
    (Array.range n).mapM fun j ↦ do evaluateIndices (p.beta #[← finLiteral j n])
  let written ← raw.mapM (·.mapM evaluateFunctions)
  withField unmet (written.flatten.map (·.1) ++ point) fun {N} field ↦ do
    let values : Array (Array (RatFun N)) ← written.mapM (·.mapM fun (e, _) ↦
      return field.reduceValue (← field.read e))
    let terms ← values.mapM (·.mapM (ratFunTerm field.atoms))
    let J ← MarkovChain.matrixLiteral terms n
    let linear ← parts.mapIdxM fun i h ↦ do
      let p := (← inferType h).appArg!
      let row := mkApp J (← finLiteral i n)
      let statement ← withLocalDeclD `j index fun j ↦ do
        mkForallFVars #[j] (← mkEq (p.beta #[j]) (mkApp row j))
      let proofs ← ((written[i]!).zip terms[i]!).mapM fun ((e, equation), term) ↦ do
        let difference ← mkAppM ``HSub.hSub #[e, term]
        mkEqTrans equation (← mkAppM ``eq_of_sub_eq_zero #[← field.vanishes unmet difference])
      mkAppM ``HasLinearPart.congr #[h, ← MarkovChain.forallFin statement proofs]
    let hlinear ← MarkovChain.forallFin (← withLocalDeclD `i index fun i ↦ do
      let component ← mkLambdaFVars #[v] (mkApp (F.beta #[v]) i)
      mkForallFVars #[i] (← mkAppM ``HasLinearPart #[component, a, mkApp J i])) linear
    let hzero ← MarkovChain.forallFin (← withLocalDeclD `i index fun i ↦ do
      mkForallFVars #[i] (← mkEq (mkApp (F.beta #[a]) i) (if map then mkApp a i else zero)))
      equations
    let polynomial ← characteristic unmet field J values terms
    unless (← unmet.get).isEmpty do throwError "conditions are missing"
    let complex := mkConst ``Complex
    let numeral (k : ℕ) := mkNumeral complex k
    let lhs ← complexPolynomial polynomial.coefficients
    let rhs ← withLocalDeclD `s complex fun s ↦ do mkLambdaFVars #[s] (← numeral 0)
    let facts := (← strictHypotheses unknowns) ++ polynomial.signs
    let region := if map then StabilityRegion.unitDisc else .leftHalfPlane
    let solution ← match ← Stability.solve region (.equation lhs rhs) facts true with
      | .solved solution => pure solution
      | .leadingSign p => throwError "internal error: the sign of {← renderProp p}"
    let isRoot ← withLocalDeclD `s complex fun s ↦ do
      mkLambdaFVars #[s] (← mkEq (lhs.beta #[s]) (← numeral 0))
    let inside ← withLocalDeclD `s complex fun s ↦ do
      mkLambdaFVars #[s] (← Stability.regionProp region true s)
    let beyond ← withLocalDeclD `s complex fun s ↦ do
      mkLambdaFVars #[s] <| ← if map then
          mkAppM ``LT.lt #[← mkNumeral real 1, ← mkAppM ``Norm.norm #[s]]
        else mkAppM ``LT.lt #[zero, ← mkAppM ``Complex.re #[s]]
    let f ← systemFunction unknowns functions
    let at_ ← systemPoint point
    -- The theorem for this point from a statement about the roots.
    let conclude (transfer theorem_ single structure_ : Name) (property roots : Lean.Expr) :
        MetaM Lean.Expr := do
      let eigenvalues ← mkAppOptM transfer #[isRoot, none, property, polynomial.proof, roots]
      let proof ← mkAppOptM theorem_
        #[none, none, F, a, J, none, hlinear, hzero, eigenvalues]
      let proof ← if n = 1 then mkAppOptM single #[f, at_, proof] else pure proof
      mkExpectedTypeHint proof (← mkAppM structure_ #[f, at_])
    let stable? : Option Verdict ← if solution.conditions.isNone then pure none else some <$> do
      let proof ← withLocalDeclD `h solution.condition fun h ↦ do
        let roots ← mkAppM ``Iff.mpr #[solution.proof, h]
        mkLambdaFVars #[h] (← if map then
            conclude ``forall_of_forall_root ``StableFixedPoint.of_linearPart
              ``StableFixedPoint.of_vec_one ``StableFixedPoint inside roots
          else
            conclude ``forall_of_forall_root ``StableEquilibrium.of_linearPart
              ``StableEquilibrium.of_vec_one ``StableEquilibrium inside roots)
      pure { condition := solution.condition, proof }
    let beyond? ← rootBeyond? unmet field region beyond facts polynomial.coefficients solution
    let unstable? : Option Verdict ← beyond?.mapM fun (condition, implies) ↦ do
      let proof ← withLocalDeclD `h condition fun h ↦ do
        let roots := implies.beta #[h]
        mkLambdaFVars #[h] (← if map then
            conclude ``exists_of_exists_root ``UnstableFixedPoint.of_linearPart
              ``UnstableFixedPoint.of_vec_one ``UnstableFixedPoint beyond roots
          else
            conclude ``exists_of_exists_root ``UnstableEquilibrium.of_linearPart
              ``UnstableEquilibrium.of_vec_one ``UnstableEquilibrium beyond roots)
      pure { condition, proof }
    return {
      matrix := terms
      stable? := ← stable?.mapM fun v ↦ do (← v.shorten true facts).withoutRoots true
      unstable? := ← unstable?.mapM fun v ↦ do
        (← v.shorten false facts).withoutRoots false }

end CAS.Command.Linearization
