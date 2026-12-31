/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ExpectationReader
public import CAS.Command.RationalIdentity
public meta import CAS.Command.ExpectationReader
public meta import CAS.Command.RationalIdentity

/-!
# Expectations of polynomials with weights

`expectation` finds and proves the expectation of a function of random variables with known laws.
The function is a polynomial in the variables times powers `x ^ s`, `(1 - x) ^ u` and exponentials
of linear forms, or a sum of such products, and the coefficients are any expressions in the
parameters.

## Main definitions

* `Source`: a law, or independent random variables with their laws.
* `solve`: an expression for the expectation, with a proof of `HasExpectation`.
* `simplifyValue`: the value as a sum of rational functions times exponentials, with a proof.

## Implementation notes

The monomials of the function are grouped by the exponents of the leaves. Each group is a weight
times a polynomial. For each variable a registered theorem gives the moments of its law with the
weight, and synthetic division by the nodes of the theorem writes the polynomial in its Newton
basis. `ring1` checks this identity from one equation for each weight, and `HasExpectation` is
closed under the rest.
-/

public meta section

namespace CAS.Command.Expectation

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Telescoping (realProduct sumTerms)
open CAS.Command.Algebra (RatFun constPoly)

/-! ## The variables -/

/-- Random variables with known laws. -/
inductive Source where
  /-- The identity under the law. -/
  | identity (law : Lean.Expr)
  /-- Independent random variables: the measure, the variables, a proof of `iIndepFun ![X, …] P`,
  the laws and the proofs of `HasLaw X law P`. -/
  | independent (measure : Lean.Expr) (randoms : Array Lean.Expr) (independence : Lean.Expr)
      (laws : Array Lean.Expr) (proofs : Array Lean.Expr)

/-- The laws of the variables. -/
def Source.laws : Source → Array Lean.Expr
  | .identity law => #[law]
  | .independent _ _ _ laws _ => laws

/-- The measure of the expectation. -/
def Source.measure : Source → Lean.Expr
  | .identity law => law
  | .independent measure .. => measure

/-- The values of the variables at a point. -/
def Source.values (source : Source) (ω : Lean.Expr) : Array Lean.Expr :=
  match source with
  | .identity _ => #[ω]
  | .independent _ randoms .. => randoms.map (mkApp · ω)

/-! ## The polynomials of a function -/

/-- The largest degree of a function in one of its variables. -/
def maxDegree : ℕ := 40

/-- The largest number of terms of a function in the basis of its laws. -/
def maxTerms : ℕ := 200

/-- The coefficients of a polynomial in the products `(xᵢ - c 0) ⋯ (xᵢ - c (k - 1))`, for the nodes
`c`, by synthetic division. -/
def newtonCoefficients {N : ℕ} (i : Fin N) (nodes : Array (MvPoly N)) (p : MvPoly N) :
    List (MvPoly N × ℕ) := Id.run do
  let degree := Sparse.Multivariate.degreeIn i p
  let mut coefficients := (Array.range (degree + 1)).map fun d ↦
    Sparse.Multivariate.coefficientIn i d p
  let mut result := []
  for k in [0:degree + 1] do
    -- Divide the coefficients from `k` on by `xᵢ - c k`; the remainder is the coefficient `k`.
    for j in (List.range (degree - k)).reverse do
      coefficients := coefficients.set! (k + j) <| mvNormalize <|
        mvAdd coefficients[k + j]! (mvMulPoly coefficients[k + j + 1]! (nodes.getD k []))
    result := result ++ [(coefficients[k]!, k)]
  return result.filter (!·.1.isEmpty)

/-- The monomials of a function with the same exponents of the leaves. -/
private structure Group (N : ℕ) where
  /-- The leaves with their positive exponents. -/
  leaves : List (Leaf × ℕ)
  /-- The polynomial without the leaves. -/
  polynomial : MvPoly N
  /-- The powers of the variables that the weight takes from the polynomial. -/
  shifts : Array ℕ

/-- The weights of a group and the logarithm of its constant. -/
private def Group.weights {N : ℕ} (group : Group N) : Array Weight × Verified.Expr ℕ :=
  let add (a b : Verified.Expr ℕ) (k : ℕ) := Verified.Expr.add a (.mul (.nat k) b)
  group.leaves.foldl (init := (group.shifts.map fun k ↦ { power := .nat k }, .nat 0))
    fun (weights, constant) (leaf, k) ↦
      (weights.zipWith (fun w v ↦ ⟨add w.power v.power k, add w.complement v.complement k,
        add w.slope v.slope k⟩) leaf.weights, add constant leaf.constant k)

/-- The rational function of a reading. -/
private def readingOver (N : ℕ) (reading : Verified.Expr ℕ) : MetaM (RatFun N) := do
  let some r := ratFun? (Ideal.overAtoms N reading) | throwError "the function divides by zero"
  return r

/-- A constant rational function. -/
private def rationalValue? {N : ℕ} (r : RatFun N) : Option ℚ :=
  return (← Algebra.constValue? r.num) / (← Algebra.constValue? r.den)

/-- The polynomial of a rational function with a constant denominator. -/
private def polynomialOf {N : ℕ} (r : RatFun N) : MetaM (MvPoly N) := do
  let some c := Algebra.constValue? r.den | throwError "expected a polynomial"
  return Algebra.scalePoly (1 / c) r.num

/-- The groups of a function of `n` variables. A negative power of a variable takes the common power
of the variable from the polynomial, so that `x / x` needs no moment of `x⁻¹`. -/
private def groupsOf {N : ℕ} (n : ℕ) (leaves : Array Leaf) (polynomial : MvPoly N) :
    MetaM (Array (Group N)) := do
  let mut keyed : Array (Array ℕ × MvPoly N) := #[]
  for (c, m) in polynomial do
    let key := leaves.map fun leaf ↦ if h : leaf.index < N then m ⟨leaf.index, h⟩ else 0
    let rest : Rat × MvMonomial N :=
      (c, fun i ↦ if leaves.any (·.index = i.val) then 0 else m i)
    match keyed.findIdx? (·.1 == key) with
    | some i => keyed := keyed.modify i fun (key, p) ↦ (key, p ++ [rest])
    | none => keyed := keyed.push (key, [rest])
  keyed.mapM fun (key, p) ↦ do
    let mut group : Group N := {
      leaves := (leaves.zip key).toList.filter (·.2 ≠ 0)
      polynomial := mvNormalize p
      shifts := Array.replicate n 0 }
    for (weight, i) in group.weights.1.zipIdx do
      let power ← readingOver N weight.power
      unless (rationalValue? power).any (· < 0) do continue
      if h : i < N then
        let common := (group.polynomial.map fun (_, m) ↦ m ⟨i, h⟩).min?.getD 0
        group := { group with
          shifts := group.shifts.set! i common
          polynomial := group.polynomial.map fun (c, m) ↦
            (c, fun j ↦ if j.val = i then m j - common else m j) }
    return group

/-- An exponent as a term, `none` for `0`. -/
private def exponentTerm? (atoms : Array Lean.Expr) (exponent : Verified.Expr ℕ) :
    MetaM (Option Lean.Expr) := do
  let r ← readingOver atoms.size exponent
  if r.num.isEmpty then return none
  if let some q := rationalValue? r then
    return some (← ratFunTerm atoms (.ofPoly (constPoly atoms.size q)))
  if r.isPoly then return some (← Stability.signedTerm atoms (← polynomialOf r))
  return some (← ratFunTerm atoms r)

/-- A weight as a function, `fun _ ↦ 1` for the trivial one. -/
private def Weight.toFunction (weight : Weight) (atoms : Array Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    let complement? ← exponentTerm? atoms weight.complement
    -- The theorems have a factor `x ^ s` in the weights with `(1 - x) ^ u`.
    let power? ← match ← exponentTerm? atoms weight.power with
      | none => if complement?.isSome then some <$> realNumeral 0 else pure none
      | some s => pure (some s)
    let power (base : Lean.Expr) (s : Lean.Expr) := mkAppM ``HPow.hPow #[base, s]
    let complement ← mkAppM ``HSub.hSub #[← realNumeral 1, x]
    let factors := (← power?.toArray.mapM (power x)) ++
      (← complement?.toArray.mapM (power complement)) ++
      (← (← exponentTerm? atoms weight.slope).toArray.mapM fun t ↦ do
        return mkApp (mkConst ``Real.exp) (← mkAppM ``HMul.hMul #[t, x]))
    mkLambdaFVars #[x] (← realProduct factors)

/-! ## The terms -/

/-- A function as a combination of terms whose expectations are known. -/
private structure Plan where
  /-- The moments of the laws with the weights. -/
  found : Array Moments := #[]
  /-- The coefficients, with an entry of `found` and an order for each variable. -/
  terms : Array (Lean.Expr × Array (ℕ × ℕ)) := #[]
  /-- For each weight the polynomial, and the equation between the leaves and the weight. -/
  equations : Array (Lean.Expr × Lean.Expr) := #[]
  /-- Whether the equations need the signs of the variables. -/
  signs : Bool := false

/-- The nodes of a theorem as polynomials in the atoms. New atoms are an error of the caller, which
reads them first. -/
private def nodesOf (atoms : Array Lean.Expr) (nodes : Lean.Expr) (degree : ℕ) :
    MetaM (Array (MvPoly atoms.size)) :=
  (Array.range degree).mapM fun k ↦ do
    let node ← evaluateValue (mkApp nodes (mkNatLit k)).headBeta
    let (reading, more) ← (readRational (fun _ ↦ return none) node.expr : AtomM _).run atoms
    unless more.size = atoms.size do
      throwError "the node{indentExpr node.expr}\nof the law is not a polynomial in its parameters"
    polynomialOf (← readingOver atoms.size reading)

/-- Add the terms of a group to a plan. The result is `none` when a condition was recorded. -/
private def Plan.push? (plan : Plan) (unmet : Unmet) (laws points atoms : Array Lean.Expr)
    (group : Group atoms.size) : MetaM (Option Plan) := do
  let (weights, constant) := group.weights
  let mut plan := plan
  let mut complete := true
  let mut pieces : List (MvPoly atoms.size × Array (ℕ × ℕ)) := [(group.polynomial, #[])]
  let mut functions := #[]
  for h : i in [0:laws.size] do
    let some i' := (List.finRange atoms.size)[i]? | throwError "internal error: variables"
    let degree := Sparse.Multivariate.degreeIn i' group.polynomial
    if degree > maxDegree then throwError "the function has degree over {maxDegree}"
    let weight ← weights[i]!.toFunction atoms
    functions := functions.push weight
    let some found ← moments unmet laws[i] weight degree | complete := false; continue
    let nodes ← nodesOf atoms found.nodes degree
    pieces := pieces.flatMap fun (p, ks) ↦
      (newtonCoefficients i' nodes p).map fun (q, k) ↦ (q, ks.push (plan.found.size, k))
    plan := { plan with found := plan.found.push found }
  unless complete do return none
  let factor? := (← exponentTerm? atoms constant).map (mkApp (mkConst ``Real.exp))
  let terms ← pieces.toArray.mapM fun (c, ks) ↦ do
    return (← realProduct (#[← Stability.signedTerm atoms c] ++ factor?.toArray), ks)
  plan := { plan with terms := plan.terms ++ terms }
  if plan.terms.size > maxTerms then
    throwError "the function has over {maxTerms} terms in the basis of its laws"
  if group.leaves.isEmpty then return some plan
  let leaves ← group.leaves.toArray.mapM fun (leaf, k) ↦ Telescoping.realPower leaf.term k
  let shifts ← ((group.shifts.zip points).filter (·.1 ≠ 0)).mapM fun (k, x) ↦
    Telescoping.realPower x k
  let right := factor?.toArray ++ functions.zipWith (fun w x ↦ (mkApp w x).headBeta) points
  let equation ← mkEq (← realProduct (leaves ++ shifts)) (← realProduct right)
  return some { plan with
    equations := plan.equations.push (← Stability.signedTerm atoms group.polynomial, equation)
    signs := plan.signs || group.leaves.any fun (leaf, _) ↦ !leaf.term.isAppOf ``Real.exp }

/-- The parameters of a law as real numbers, also those inside its arguments. -/
private partial def realParameters (law : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut found := #[]
  for argument in law.getAppArgs do
    let type ← inferType argument
    if type.isConstOf ``Real then found := found.push argument
    else if type.isSort || type.isForall || (← isClass? type).isSome then continue
    else if let .some cast ← coerceSimple? argument (mkConst ``Real) then
      found := found.push (← evaluateValue cast).expr
    else found := found ++ (← realParameters argument)
  return found

/-- The plan for `body`, a function of the variables `points` with the laws `laws`. -/
private def planOf (unmet : Unmet) (laws points : Array Lean.Expr) (body : Lean.Expr) :
    MetaM Plan := do
  -- The variables are the first atoms, and the parameters of the laws follow.
  let ((reading, leaves), atoms) ← ((do
      for law in laws do
        for argument in ← realParameters law do
          discard <| readRational (fun _ ↦ return none) argument
      (readFunction points body).run #[] : AtomM _).run points)
  let polynomial ← polynomialOf (← readingOver atoms.size reading)
  let mut plan : Plan := {}
  let mut complete := true
  for group in ← groupsOf points.size leaves polynomial do
    match ← plan.push? unmet laws points atoms group with
    | some next => plan := next
    | none => complete := false
  unless complete do throwError "conditions are missing"
  return plan

/-! ## The proofs -/

/-- The function `fun x ↦ newton nodes k x * weight x`. -/
private def Moments.function (m : Moments) (k : ℕ) : MetaM Lean.Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x ↦ do
    mkLambdaFVars #[x] (← mkAppM ``HMul.hMul
      #[← mkAppM ``Probability.newton #[m.nodes, mkNatLit k, x], (mkApp m.weight x).headBeta])

/-- The value of the moment of order `k`. -/
private def Moments.value (m : Moments) (k : ℕ) : Lean.Expr :=
  (mkApp m.values (mkNatLit k)).headBeta

/-- The proof of the expectation of `m.function k`. -/
private def Moments.expectation (m : Moments) (k : ℕ) : MetaM Lean.Expr := do
  let bound := (← inferType m.proof).getAppArgs.back!
  let proof := mkApp2 m.proof (mkNatLit k)
    (← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k, bound]))
  mkExpectedTypeHint proof
    (← mkAppM ``Probability.HasExpectation #[m.law, ← m.function k, m.value k])

/-- A proof of `∀ i, p i` for a statement about the entries of vectors, from the proofs for the
entries: `statement j i` is the statement for the vectors from their entry `j` on. -/
private def entrywise (rule : Name) (proofs : Array Lean.Expr)
    (statement : ℕ → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let all (j : ℕ) (body : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit (proofs.size - j))) body
  let mut proof ← all proofs.size fun i ↦ do
    mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[← statement proofs.size i, i])
  for j in (List.range proofs.size).reverse do
    proof ← mkExpectedTypeHint (← mkAppM rule #[proofs[j]!, proof])
      (← all j fun i ↦ do mkForallFVars #[i] (← statement j i))
  return proof

/-- The function of a term at the point `ω`, its expectation and the proof. -/
private def Source.term (source : Source) (plan : Plan) (orders : Array (ℕ × ℕ)) (ω : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let parts := orders.map fun (i, k) ↦ (plan.found[i]!, k)
  let functions ← parts.mapM fun (m, k) ↦ m.function k
  let values := parts.map fun (m, k) ↦ m.value k
  let proofs ← parts.mapM fun (m, k) ↦ m.expectation k
  let body ← realProduct (functions.zipWith (fun f x ↦ (mkApp f x).headBeta) (source.values ω))
  let value ← realProduct values
  match source with
  | .identity _ => return (body, value, proofs[0]!)
  | .independent measure randoms independence laws hlaws => do
      let real := mkConst ``Real
      let n := laws.size
      let entry (entries : Array Lean.Expr) (type : Lean.Expr) (j : ℕ) (i : Lean.Expr) :
          MetaM Lean.Expr :=
        return mkApp (← Tactic.RealExpression.vectorLiteral type (entries.extract j n)) i
      let measures ← inferType laws[0]!
      let hlaw ← entrywise ``Probability.hasLaw_cons hlaws fun j i ↦ do
        mkAppM ``ProbabilityTheory.HasLaw
          #[← entry randoms (← inferType randoms[0]!) j i, ← entry laws measures j i, measure]
      let hexp ← entrywise ``Probability.HasExpectation.cons proofs fun j i ↦ do
        mkAppM ``Probability.HasExpectation
          #[← entry laws measures j i, ← entry functions (← mkArrow real real) j i,
            ← entry values real j i]
      let product ← mkAppM ``Probability.HasExpectation.prod #[independence, hlaw, hexp]
      let type ← mkAppM ``Probability.HasExpectation #[measure, ← mkLambdaFVars #[ω] body, value]
      let some proof ← prove? type (← `(tactic|
          (rename_i h; simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
            Matrix.cons_val_zero, Matrix.cons_val_succ, mul_assoc] using h))) #[product]
        | throwError "internal error: the expectation of a product{indentExpr type}"
      return (body, value, proof)

/-- The proof of the equation between leaves and a weight, from the signs of the variables. -/
private def proveWeight (equation : Lean.Expr) (signs : Array Lean.Expr) : MetaM Lean.Expr := do
  let some proof ← prove? equation (← `(tactic| (try simp only [one_mul, mul_one]) <;> first
      | with_reducible rfl
      | exact (Real.rpow_neg_one _).symm
      | exact Real.sqrt_eq_rpow _
      | (refine congrArg Real.exp ?_; ring1)
      | ((try simp only [← Real.exp_add, ← Real.exp_neg, ← Real.exp_natCast_mul]) <;>
         (refine congrArg Real.exp ?_
          push_cast
          first | ring1 | (field_simp; done) | (field_simp; ring1)))
      | (simp only [Real.rpow_def_of_pos, inv_eq_exp_log, pow_eq_exp_log, sqrt_eq_exp_log, *] <;>
         (try simp only [← Real.exp_add, ← Real.exp_neg, ← Real.exp_natCast_mul]) <;>
         (refine congrArg Real.exp ?_
          push_cast
          first | ring1 | (field_simp; done) | (field_simp; ring1))))) signs
    | throwError "internal error: the weight{indentExpr equation}"
  return proof

/-- The proof that `body` is the combination `total` of the terms, from the signs of the
variables. -/
private def proveCombination (plan : Plan) (body total : Lean.Expr) (signs : Array Lean.Expr) :
    MetaM Lean.Expr := do
  let real := mkConst ``Real
  -- The combination of the equations for the weights with their polynomials.
  let mut combined := none
  for (coefficient, equation) in plan.equations do
    let proof ← proveWeight equation signs
    let some (_, a, b) := equation.eq? | throwError "internal error: expected an equation"
    let multiply ← mkAppOptM ``HMul.hMul #[real, real, real, none, coefficient]
    let scaled ← mkExpectedTypeHint (← mkCongrArg multiply proof)
      (← mkEq (mkApp multiply a) (mkApp multiply b))
    combined := some (← match combined with
      | none => pure scaled
      | some old => do
          mkCongr (← mkCongrArg (← mkAppOptM ``HAdd.hAdd #[real, real, real, none]) old) scaled)
  let equation ← mkEq body total
  let some proof ← prove? equation (← `(tactic|
      ((try rename_i h)
       simp only [Probability.newton_succ, Probability.newton_zero, NNReal.coe_mk, NNReal.coe_zero,
         NNReal.coe_one, NNReal.coe_ofNat] <;>
       first | ring1 | linear_combination h))) combined.toArray
    | throwError "internal error: the function in the basis of the laws{indentExpr equation}"
  return proof

/-- The signs of the variables, from a proof of a conjunction of the facts about them. -/
private partial def signsOf (h : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type := (← instantiateMVars (← inferType h)).headBeta
  match type.and? with
  | some _ => return (← signsOf (← mkAppM ``And.left #[h])) ++
      (← signsOf (← mkAppM ``And.right #[h]))
  | none =>
      let h ← mkExpectedTypeHint h type
      match type.getAppFnArgs with
      | (``LT.lt, #[_, _, _, b]) =>
          if b.nat? = some 1 then return #[← mkAppM ``sub_pos_of_lt #[h]] else return #[h]
      | _ => return #[h]

/-- An expectation: the function, the value and the proof of `HasExpectation`. -/
structure Solution where
  /-- The function. -/
  function : Lean.Expr
  /-- The value. -/
  value : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr
  /-- The registered theorems about the laws. -/
  theorems : Array Name
  deriving Inhabited

/-- The expectation of a function of the variables of `source`. -/
def solve (unmet : Unmet) (source : Source) (function : Array Lean.Expr → MetaM Lean.Expr) :
    MetaM Solution := do
  let measure := source.measure
  let some space := (← whnf (← inferType measure)).getAppArgs[0]? | throwError "expected a measure"
  let name := match source with
    | .identity _ => `x
    | .independent .. => `ω
  withLocalDeclD name space fun ω ↦ do
    let body ← function (source.values ω)
    let plan ← planOf unmet source.laws (source.values ω) body
    let mut signs := #[]
    if plan.signs then
      for h : i in [0:source.laws.size] do
        for fact in ← supports unmet source.laws[i] do
          signs := signs.push <| ← match source with
            | .identity _ => pure fact
            | .independent _ _ _ _ proofs => mkAppM ``Probability.ae_of_hasLaw #[proofs[i]!, fact]
    unless (← unmet.get).isEmpty do throwError "conditions are missing"
    -- The combination of the terms.
    let zero ← realNumeral 0
    let mut result := (zero, zero,
      ← mkAppOptM ``Probability.HasExpectation.zero #[none, none, measure])
    for ((coefficient, orders), i) in plan.terms.zipIdx.reverse do
      let (f, a, proof) ← source.term plan orders ω
      let part ← mkAppM ``HMul.hMul #[coefficient, f]
      let value ← mkAppM ``HMul.hMul #[coefficient, a]
      let proof ← mkAppM ``Probability.HasExpectation.const_mul #[coefficient, proof]
      let (total, sum, rest) := result
      result ← if i + 1 = plan.terms.size then pure (part, value, proof) else
        pure (← mkAppM ``HAdd.hAdd #[part, total], ← mkAppM ``HAdd.hAdd #[value, sum],
          ← mkAppM ``Probability.HasExpectation.add #[proof, rest])
    let (total, value, proof) := result
    let statement (f : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``Probability.HasExpectation #[measure, ← mkLambdaFVars #[ω] f, value]
    let proof ← mkExpectedTypeHint proof (← statement total)
    let proof ← if signs.isEmpty then do
        let pointwise ← mkLambdaFVars #[ω] (← proveCombination plan body total #[])
        mkAppM ``Probability.HasExpectation.congr #[proof, pointwise, ← mkEqRefl value]
      else do
        let all ← signs.pop.foldrM (fun a b ↦ mkAppM ``Filter.Eventually.and #[a, b]) signs.back!
        let some predicate := (← instantiateMVars (← inferType all)).getAppArgs[1]?
          | throwError "internal error: expected a fact that holds almost everywhere"
        let pointwise ← withLocalDeclD `h (mkApp predicate ω).headBeta fun h ↦ do
          mkLambdaFVars #[ω, h] (← proveCombination plan body total (← signsOf h))
        mkAppM ``Probability.HasExpectation.congr_ae
          #[proof, ← mkAppM ``Filter.Eventually.mono #[all, pointwise]]
    return { function := ← mkLambdaFVars #[ω] body, value,
             theorems := plan.found.map (·.theoremName)
             proof := ← mkExpectedTypeHint proof (← statement body) }

/-! ## The value -/

/-- An exponent as a term: a polynomial is expanded. -/
def expandedTerm {N : ℕ} (atoms : Array Lean.Expr) (r : RatFun N) : MetaM Lean.Expr := do
  if r.isPoly then
    sumTerms (← (← polynomialOf r).toArray.mapM fun term ↦ ratFunTerm atoms (.ofPoly [term]))
  else ratFunTerm atoms r

/-- The subterms of a term that satisfy `p`. -/
def subterms (e : Lean.Expr) (p : Lean.Expr → Bool) : Array Lean.Expr := Id.run do
  let mut found := #[]
  let mut pending := [e]
  while !pending.isEmpty do
    let e := pending.head!
    pending := e.getAppArgs.toList ++ pending.tail
    if p e && !found.contains e then found := found.push e
  return found

/-- Rewrite a real term with equations `(a, b, proof of a = b)`, one after the other. -/
def replaceTerms (equations : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let mut current := e
  let mut proof ← mkEqRefl e
  for (a, b, equation) in equations do
    let pattern ← withReducible <| kabstract current a
    unless pattern.hasLooseBVars do continue
    let motive := .lam `y (mkConst ``Real) pattern .default
    let next := pattern.instantiate1 b
    proof ← mkEqTrans proof
      (← mkExpectedTypeHint (← mkCongrArg motive equation) (← mkEq current next))
    current := next
  return (current, proof)

/-- The values of the gamma function and the powers with real exponents, by one value for all
arguments that differ by an integer: `Γ (x + k) = x (x + 1) ⋯ (x + k - 1) Γ x` for `0 < x`, and
`b ^ (x + k) = b ^ x b ^ k` for `0 < b`. The result is the new term, the proof that it is equal, and
proofs that the values are positive. Values whose conditions do not follow from the hypotheses are
left as they are. -/
private def shiftArguments (e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Array Lean.Expr) := do
  let real := mkConst ``Real
  let read (e : Lean.Expr) : Option (Option Lean.Expr × Lean.Expr) :=
    match e.getAppFnArgs with
    | (``Real.Gamma, #[a]) => some (none, a)
    | (``HPow.hPow, #[_, exponent, _, _, b, a]) => do
        guard (exponent.isConstOf ``Real)
        return (some b, a)
    | _ => none
  let values := (subterms e fun e ↦ (read e).isSome).filterMap fun e ↦ (e, ·) <$> read e
  let (readings, atoms) ← ((values.mapM fun (_, _, a) ↦
    readRational (fun _ ↦ return none) a) : AtomM _).run #[]
  let N := atoms.size
  let constant? (r : RatFun N) : Option ℚ :=
    return (← Algebra.constValue? r.num) / (← Algebra.constValue? r.den)
  let arguments := readings.map (ratFun? <| Ideal.overAtoms N ·)
  let mut equations := #[]
  let mut positive := #[]
  for h : i in [0:values.size] do
    let (value, base?, a) := values[i]
    let some r := (arguments[i]?).join | continue
    -- The distance to the least argument with the same class.
    let least := match constant? r with
      | some c => if base?.isSome then c - c.floor else c - c.ceil + 1
      | none => (List.range values.size).foldl (init := 0) fun least j ↦ Id.run do
          let some (_, other, _) := values[j]? | return least
          let some r' := (arguments[j]?).join | return least
          unless other == base? do return least
          let some d := constant? ((r'.add r.neg).reduce) | return least
          return if d.isInt then min least d else least
    let distance : ℤ := match constant? r with
      | some c => (c - least).floor
      | none => (-least).floor
    unless distance.natAbs ≤ Admission.maxPower do throwError "an exponent is over \
      {Admission.maxPower}"
    let x ← expandedTerm atoms (r.add (.ofPoly (constPoly N (-distance)))).reduce
    let zero ← realNumeral 0
    let some hpos ← prove? (← mkAppM ``LT.lt #[zero, base?.getD x]) (← signTactic) | continue
    let k := mkNatLit distance.natAbs
    let cast ← mkAppOptM ``Nat.cast #[real, none, k]
    let sum ← mkAppM (if distance < 0 then ``HSub.hSub else ``HAdd.hAdd) #[x, cast]
    let some split ← prove? (← mkEq a sum) (← `(tactic| (push_cast; ring1))) | continue
    let (function, step, sign) ← match base? with
      | none => pure (mkConst ``Real.Gamma, ← mkAppM ``Probability.gamma_add_natCast #[hpos, k],
          ← mkAppM ``Real.Gamma_pos_of_pos #[hpos])
      | some b => do
          let rule := if distance < 0 then ``Real.rpow_sub_natCast else ``Real.rpow_add_natCast
          pure (← withLocalDeclD `y real fun y ↦ do
              mkLambdaFVars #[y] (← mkAppM ``HPow.hPow #[b, y]),
            ← mkAppM rule #[← mkAppM ``LT.lt.ne' #[hpos], x, k],
            ← mkAppM ``Real.rpow_pos_of_pos #[hpos, x])
    let some (_, _, stepped) := (← inferType step).eq? | continue
    let first ← mkExpectedTypeHint (← mkCongrArg function split)
      (← mkEq value (mkApp function sum).headBeta)
    let evaluated ← evaluateValue stepped
    equations := equations.push
      (value, evaluated.expr, ← mkEqTrans first (← mkEqTrans step (← evaluated.getProof)))
    positive := positive.push sign
    -- A power with the exponent `1 / 2` is a square root.
    if let some b := base? then
      if constant? r = some (least + distance) && least = 1 / 2 then
        let power ← mkAppM ``HPow.hPow #[b, x]
        let root := mkApp (mkConst ``Real.sqrt) b
        if let some proof ← prove? (← mkEq power root)
            (← `(tactic| exact (Real.sqrt_eq_rpow _).symm)) then
          equations := equations.push (power, root, proof)
          positive := positive.push (← mkAppM ``Iff.mpr
            #[← mkAppOptM ``Real.sqrt_pos #[some b], hpos])
          let (``HDiv.hDiv, #[_, _, _, _, one, d]) := b.getAppFnArgs | continue
          unless one.nat? = some 1 && d.nat?.isSome do continue
          let inner := mkApp (mkConst ``Real.sqrt) d
          let quotient ← mkAppM ``HDiv.hDiv #[← realNumeral 1, inner]
          let some proof ← prove? (← mkEq root quotient) (← `(tactic| simp)) | continue
          let some sign ← prove? (← mkAppM ``LT.lt #[zero, inner]) (← `(tactic| positivity))
            | continue
          equations := equations.push (root, quotient, proof)
          positive := positive.push sign
  let (result, proof) ← replaceTerms equations e
  return (result, proof, positive)

/-- Prove an equation between rational functions of atoms, where the hypotheses give that the
divisors are not zero. A divisor for which they do not is recorded in `unmet` when the equation
needs it. `nonzero?` finds the proofs from the hypotheses and the proofs `positive`. -/
def proveRational (unmet : Unmet) (left right : Lean.Expr) (positive : Array Lean.Expr := #[])
    (nonzero? : Lean.Expr → Array Lean.Expr → MetaM (Option Lean.Expr) :=
      fun c facts ↦ RationalIdentity.nonzero? c facts) : MetaM Lean.Expr := do
  if ← withReducible <| isDefEq left right then return ← mkEqRefl left
  let missing ← IO.mkRef #[]
  let proof? ← RationalIdentity.prove left right fun divisor ↦ do
    let proof? ← nonzero? divisor positive
    if proof?.isNone then
      let condition ← mkAppM ``Ne #[divisor, ← realNumeral 0]
      missing.modify (·.push condition)
    return proof?
  if let some proof := proof? then return proof
  if (← missing.get).isEmpty then
    throwError "internal error: the value{indentExpr (← mkEq left right)}"
  -- A divisor with a quotient in it can be settled by the conditions for the other divisors.
  let missing ← missing.get
  let simple := missing.filter fun c ↦
    (c.find? fun e ↦ e.isConstOf ``HDiv.hDiv || e.isConstOf ``Inv.inv).isNone
  unmet.modify (· ++ if simple.isEmpty then missing else simple)
  throwError "conditions are missing"

/-- Equations that write exponentials as products of powers of `exp (u M / d)`, where `d` is the
denominator of an exponent, `M` a monomial of its numerator, and `u` the largest number for which
the powers are integers. Then the exponentials of the basis satisfy no relation. -/
private def exponentialsOverBasis {N : ℕ} (atoms : Array Lean.Expr)
    (exponentials : Array (Lean.Expr × RatFun N)) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let mut basis : Array (MvMonomial N × MvPoly N × List ℚ) := #[]
  let index (basis : Array (MvMonomial N × MvPoly N × List ℚ)) (m : MvMonomial N)
      (den : MvPoly N) :=
    basis.findIdx? fun (m', den', _) ↦
      (List.finRange N).all (fun i ↦ m i = m' i) && (mvAdd den (mvNeg den')).isEmpty
  for (_, r) in exponentials do
    for (c, m) in r.num do
      basis := match index basis m r.den with
        | some i => basis.modify i fun (m, den, cs) ↦ (m, den, c :: cs)
        | none => basis.push (m, r.den, [c])
  let units := basis.map fun (_, _, cs) ↦ ratGcd cs
  let mut equations := #[]
  for (e, r) in exponentials do
    let powers : List (ℤ × Lean.Expr) ← r.num.mapM fun (c, m) ↦ do
      let some i := index basis m r.den | throwError "internal error: the basis"
      return ((c / units[i]!).num, ← ratFunTerm atoms (.mk [(units[i]!, m)] r.den))
    if let [(1, a)] := powers then
      if e.appArg! == a then continue
    let (negative, positive) := powers.toArray.partition (·.1 < 0)
    let factor := fun ((k, a) : ℤ × Lean.Expr) ↦
      Telescoping.realPower (mkApp (mkConst ``Real.exp) a) k.natAbs
    let quotient ← Telescoping.Quotient.toTerm ⟨← positive.mapM factor, ← negative.mapM factor⟩
    let equation ← mkEq e quotient
    let some proof ← prove? equation (← `(tactic|
        ((try simp only [div_eq_mul_inv, one_mul, mul_inv, ← Real.exp_neg,
           ← Real.exp_natCast_mul, ← Real.exp_add]) <;>
         (refine congrArg Real.exp ?_
          push_cast
          first | ring1 | (field_simp; done) | (field_simp; ring1)))))
      | throwError "internal error: the exponential{indentExpr equation}"
    equations := equations.push (e, quotient, proof)
  return equations
where
  /-- The largest rational number whose integer multiples contain all of a list. -/
  ratGcd (cs : List ℚ) : ℚ :=
    ((cs.foldl (fun g c ↦ Nat.gcd g c.num.natAbs) 0 : ℕ) : ℚ) /
      (cs.foldl (fun l c ↦ Nat.lcm l c.den) 1 : ℕ)

/-- Equations `√b ^ (2 q) = b ^ q` and `√b ^ (2 q + 1) = b ^ q * √b` for the powers of square roots
in a term, for the `b` that are nonnegative. -/
private def rootPowers (e : Lean.Expr) (positive : Array Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let mut equations := #[]
  for power in subterms e (·.isAppOf ``HPow.hPow) do
    let #[_, _, _, _, root, k] := power.getAppArgs | continue
    let (``Real.sqrt, #[b]) := root.getAppFnArgs | continue
    let some k := k.nat? | continue
    if k < 2 then continue
    let some proof ← prove? (← mkAppM ``LE.le #[← realNumeral 0, b])
      (← `(tactic| first | positivity | linarith)) positive | continue
    let square ← mkAppM ``Real.sq_sqrt #[proof]
    let half ← Telescoping.realPower b (k / 2)
    let value ← realProduct (#[half] ++ if k % 2 = 1 then #[root] else #[])
    let some proof ← prove? (← mkEq power value) (← `(tactic|
        (rename_i h; first
          | exact h
          | (rw [← h]; ring1)
          | (generalize √_ = y at h ⊢; subst h; ring1)))) #[square] | continue
    equations := equations.push (power, value, proof)
  return equations

/-- Write a value as a sum of rational functions times exponentials, with the exponentials of each
term in one, and prove the equation `value = result`. A divisor that the hypotheses do not show to
be different from zero is recorded in `unmet` when the equation needs it. The terms of `order` come
first in the products, in this order. -/
partial def simplifyValue (unmet : Unmet) (value : Lean.Expr) (order : Array Lean.Expr := #[]) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let evaluated ← evaluateValue value
  let (source, hsource, positive) ← shiftArguments evaluated.expr
  -- The exponentials are atoms after their exponents are simplified.
  let rewriting ← IO.mkRef #[]
  let exponential (e : Lean.Expr) : AtomM (Option (Verified.Expr ℕ)) := do
    let (``Real.exp, #[a]) := e.getAppFnArgs | return none
    let (a', proof) ← exponent a
    let e' := mkApp (mkConst ``Real.exp) a'
    unless a == a' do
      rewriting.modify (·.push (e, e', ← mkCongrArg (mkConst ``Real.exp) proof))
    return some (← atom e')
  let ((reading, exponents), atoms) ← ((do
      let reading ← readRational exponential source
      let mut exponents := #[]
      for e in ← get do
        if let (``Real.exp, #[a]) := e.getAppFnArgs then
          let .var i ← atom e | throwError "internal error: atom"
          exponents := exponents.push (i, ← readRational (fun _ ↦ return none) a)
      return (reading, exponents) : AtomM _).run order)
  let N := atoms.size
  let some r := ratFun? (Ideal.overAtoms N reading) | throwError "the value divides by zero"
  let r := r.reduce
  -- The exponentials that are only factors of the denominator can join those of the numerator.
  let common (i : Fin N) : ℕ := (r.den.map fun (_, m) ↦ m i).min?.getD 0
  let free := exponents.filterMap fun (i, reading) ↦ do
    let i ← (List.finRange N)[i]?
    guard (r.den.all fun (_, m) ↦ m i = common i)
    return (i, ← ratFun? (Ideal.overAtoms N reading))
  let isFree (i : Fin N) : Bool := free.any (·.1 = i)
  let den := mvNormalize <| r.den.map fun (c, m) ↦ (c, fun i ↦ if isFree i then 0 else m i)
  let mut parts : List (RatFun N × MvPoly N) := []
  for (c, m) in r.num do
    let exponent := free.foldl (init := RatFun.ofPoly []) fun sum (i, reading) ↦
      sum.add ((RatFun.ofPoly (constPoly N ((m i : ℚ) - common i))).mul reading)
    let rest : Rat × MvMonomial N := (c, fun i ↦ if isFree i then 0 else m i)
    match parts.findIdx? fun (other, _) ↦ (exponent.add other.neg).num.isEmpty with
    | some i => parts := parts.modify i fun (other, p) ↦ (other, p ++ [rest])
    | none => parts := parts ++ [(exponent, [rest])]
  let mut terms := #[]
  let mut written := exponents.filterMap fun (i, reading) ↦ do
    return (← atoms[i]?, ← ratFun? (Ideal.overAtoms N reading))
  parts := parts.filter fun (_, p) ↦ !(mvNormalize p).isEmpty
  let ratios := parts.map fun (_, p) ↦ (RatFun.mk (mvNormalize p) den).reduce
  -- Several terms with one denominator are written over it.
  let shared? := ratios.head?.bind fun first ↦
    if 1 < ratios.length && !first.isPoly && ratios.all fun ratio ↦
      (mvAdd ratio.den (mvNeg first.den)).isEmpty then some first.den else none
  for (exponent, _) in parts, ratio in ratios do
    let ratio := if shared?.isSome then RatFun.ofPoly ratio.num else ratio
    if exponent.num.isEmpty then
      terms := terms.push (← ratFunTerm atoms ratio)
      continue
    let e := mkApp (mkConst ``Real.exp) (← expandedTerm atoms exponent)
    terms := terms.push (← ratFunTerm atoms ratio #[e])
    unless written.any (·.1 == e) do written := written.push (e, exponent)
  let result ← sumTerms terms
  let result ← match shared? with
    | some den => mkAppM ``HDiv.hDiv #[result, ← ratFunTerm atoms (.ofPoly den)]
    | none => pure result
  -- Replace the exponentials on both sides, and compare the rational functions.
  let overBasis ← exponentialsOverBasis atoms written
  rewriting.modify (· ++ overBasis)
  let replace := replaceTerms (← rewriting.get)
  let (left, hleft) ← replace source
  let (right, hright) ← replace result
  let middle ← proveRational unmet left right positive
  let proof ← mkEqTrans (← mkEqTrans (← evaluated.getProof) hsource)
    (← mkEqTrans hleft (← mkEqTrans middle (← mkEqSymm hright)))
  let roots ← rootPowers result positive
  if roots.isEmpty then return (result, proof)
  let (simpler, hsimpler) ← replaceTerms roots result
  let (last, hlast) ← simplifyValue unmet simpler order
  return (last, ← mkEqTrans proof (← mkEqTrans hsimpler hlast))
where
  /-- An exponent in its expanded form. -/
  exponent (a : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let nested := (a.find? (·.isConstOf ``Real.exp)).isSome
    let (inner, hinner) ← if nested then simplifyValue unmet a order
      else pure (a, ← mkEqRefl a)
    let (reading, atoms) ← (readRational (fun _ ↦ return none) inner : AtomM _).run #[]
    let some r := ratFun? (Ideal.overAtoms atoms.size reading)
      | throwError "an exponent divides by zero"
    let expanded ← expandedTerm atoms r
    return (expanded, ← mkEqTrans hinner (← proveRational unmet inner expanded))

end CAS.Command.Expectation
