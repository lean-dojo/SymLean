/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.QuadraticSolver
public meta import CAS.Command.QuadraticSolver

/-!
# Polynomial systems with parameters

`ParameterSystem.solve` finds all real solutions of a system `f₁ = 0 ∧ … ∧ fₖ = 0` of rational
functions of unknowns, with parameters in the coefficients, and proves that the system holds exactly
for them. The values are rational functions of the parameters and of square roots.

## Main definitions

* `ParameterSystem.Leaf`: values of the unknowns with the conditions under which they are real.
* `ParameterSystem.solve`: the solutions of a system, with the proof of the equivalence.

## Implementation notes

The search is a tree. A node has equations `p = 0` with proofs from the equations of the system, and
unknowns that are already determined by equations `A * u + B = 0` with `A ≠ 0`. A step splits a
product, determines an unknown from an equation that is linear in it, takes a square root when the
discriminant of a quadratic equation has no unknowns, or replaces `q` by its pseudo-remainder modulo
`p`. A step that divides by `A` needs `A ≠ 0`. When `A` depends on the parameters only and the
hypotheses do not give this, it becomes a condition of the whole result, and when `A` depends on
unknowns, the tree has a branch for `A = 0`. Every step is an equivalence, so the leaves are all
solutions. `ring1` checks the identities. An equation of higher degree that has no factor of degree
one or two is an error, which names it.
-/

@[expose] public section

namespace CAS.Command.ParameterSystem

variable {a b p q r s u A B C k e : ℝ}

/-- A combination of two zeros is zero. -/
theorem zero_of_combination (h : r = a * q + b * p) (hq : q = 0) (hp : p = 0) : r = 0 := by
  rw [h, hq, hp, mul_zero, mul_zero, add_zero]

/-- A sum of two zeros is zero. -/
theorem zero_of_add (hp : p = 0) (hq : q = 0) : p + q = 0 := by rw [hp, hq, add_zero]

/-- A factor of a product that is zero is zero. -/
theorem zero_or_zero {n : ℕ} (h : p = a ^ n * b) (hp : p = 0) : a = 0 ∨ b = 0 :=
  (mul_eq_zero.mp (h.symm.trans hp)).imp_left eq_zero_of_pow_eq_zero

/-- The numerator of a quotient that is zero is zero. -/
theorem zero_of_eq_mul (h : r = a * b) (ha : a = 0) : r = 0 := by rw [h, ha, zero_mul]

/-- A linear equation has one solution. -/
theorem eq_of_linear (hA : A ≠ 0) (h : A * u + B = 0) (he : A * e + B = 0) : u = e :=
  mul_left_cancel₀ hA (add_right_cancel (h.trans he.symm))

/-- The square that the quadratic formula takes the root of. -/
theorem sq_of_quadratic (h : p = A * u ^ 2 + B * u + C) (hD : B ^ 2 - 4 * A * C = k ^ 2 * q)
    (hp : p = 0) : (2 * A * u + B) ^ 2 = k ^ 2 * q := by
  linear_combination hD - 4 * A * h + 4 * A * hp

/-- A quadratic equation with a real solution has a nonnegative discriminant. -/
theorem nonneg_of_quadratic (h : p = A * u ^ 2 + B * u + C)
    (hD : B ^ 2 - 4 * A * C = k ^ 2 * q) (hk : k ≠ 0) (hp : p = 0) : 0 ≤ q :=
  nonneg_of_mul_nonneg_right ((sq_of_quadratic h hD hp) ▸ sq_nonneg _) (by positivity)

/-- The two solutions of a quadratic equation, as linear equations. -/
theorem linear_of_quadratic (h : p = A * u ^ 2 + B * u + C)
    (hD : B ^ 2 - 4 * A * C = k ^ 2 * q) (hs : s ^ 2 = q) (hp : p = 0) :
    2 * A * u + (B - k * s) = 0 ∨ 2 * A * u + (B + k * s) = 0 := by
  apply mul_eq_zero.mp
  linear_combination sq_of_quadratic h hD hp - k ^ 2 * hs

end CAS.Command.ParameterSystem

end

public meta section

namespace CAS.Command.ParameterSystem

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Algebra (RatFun constPoly varPoly)
open CAS.Command.Expectation
open CAS.Command.Quadratic (disjunction disjunctionProof parts
  readTerms proveIdentity)
open CAS.Tactic.Explanation

/-! ## Rational functions of parameters and square roots -/

variable {N : ℕ}

/-- A square root, which is a coordinate of its own. -/
structure Radical (N : ℕ) where
  /-- The coordinate of the root. -/
  index : Fin N
  /-- The polynomial under the root. -/
  square : MvPoly N
  /-- The proof of `√q ^ 2 - q = 0`. -/
  proof : Lean.Expr

/-- The numbers that are rational functions of the atoms, some of which are square roots. -/
structure Field (N : ℕ) where
  /-- The terms of the coordinates, `0` for those that are not in use. -/
  atoms : Array Lean.Expr
  /-- The square roots, the last one first. -/
  radicals : List (Radical N) := []

/-- The term of a polynomial. -/
def Field.term (field : Field N) (p : MvPoly N) : MetaM Lean.Expr :=
  expandedTerm field.atoms (.ofPoly p)

/-- The proof of a polynomial identity. -/
def byRing (left right : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← mkEq left right
  let some proof ← prove? goal (← `(tactic| ring1))
    | throwError "internal error: the identity{indentExpr goal}"
  return proof

/-- The numbers `a` and `b` with `r = a * q + b * p`, where `r` has a smaller degree than `p` in the
coordinate `i`. The number `a` is a power of the leading coefficient of `p`. -/
def remainder (i : Fin N) (p q : MvPoly N) : MvPoly N × MvPoly N × MvPoly N := Id.run do
  let degree := Multivariate.degreeIn i p
  let lead := Multivariate.leadingCoefficientIn i p
  let mut (r, a, b) := (q, constPoly N 1, ([] : MvPoly N))
  for _ in [0:Multivariate.degreeIn i q + 1 - degree] do
    let d := Multivariate.degreeIn i r
    if d < degree || r.isEmpty then break
    let c := mvNeg (Multivariate.shiftIn i (d - degree) (Multivariate.leadingCoefficientIn i r))
    r := storeExponents (mvAdd (mvMulPoly lead r) (mvMulPoly c p))
    a := storeExponents (mvMulPoly lead a)
    b := storeExponents (mvAdd (mvMulPoly lead b) c)
  return (r, a, b)

/-- The polynomial `s ^ 2 - q` for a square root `s`. -/
def Radical.equationPoly (radical : Radical N) : MvPoly N :=
  mvAdd (mvPowPoly (varPoly radical.index) 2) (mvNeg radical.square)

/-- Write the powers of the square roots in a polynomial as polynomials of degree one in them. The
second part has the multiples of the relations that were added. -/
def Field.reducePoly (field : Field N) (p : MvPoly N) :
    MvPoly N × List (Radical N × MvPoly N) :=
  field.radicals.foldl (init := (mvNormalize p, [])) fun (p, multiples) r ↦
    let (p, _, b) := ParameterSystem.remainder r.index r.equationPoly p
    (p, if b.isEmpty then multiples else (r, mvNeg b) :: multiples)

/-- A quotient without square roots in the denominator. -/
def Field.reduceValue (field : Field N) (r : RatFun N) : RatFun N := Id.run do
  let mut result := r
  for radical in field.radicals do
    let (num, den) := ((field.reducePoly result.num).1, (field.reducePoly result.den).1)
    let q := Multivariate.coefficientIn radical.index 1 den
    result := .mk num den
    if q.isEmpty then continue
    let conjugate := mvAdd (Multivariate.coefficientIn radical.index 0 den)
      (mvNeg (mvMulPoly q (varPoly radical.index)))
    let den := (field.reducePoly (mvMulPoly den conjugate)).1
    if den.isEmpty then continue
    result := .mk (field.reducePoly (mvMulPoly num conjugate)).1 den
  return (RatFun.mk (field.reducePoly result.num).1 result.den).reduce

/-- Read a term over the atoms of a field. -/
def Field.read (field : Field N) (e : Lean.Expr) : MetaM (RatFun N) := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run field.atoms
  if atoms.size > N then throwError "internal error: a new atom in{indentExpr e}"
  let some r := ratFun? (Ideal.overAtoms N reading)
    | throwError "the system divides by zero at a solution"
  return r.reduce

/-- Prove that a term is zero from the relations of the square roots. -/
def Field.vanishes (field : Field N) (unmet : Unmet) (e : Lean.Expr) : MetaM Lean.Expr := do
  let r ← field.read e
  let (rest, multiples) := field.reducePoly r.num
  unless rest.isEmpty do throwError "internal error: {← renderTerm e} is not zero"
  let zero ← realNumeral 0
  let mut sum? : Option (Lean.Expr × Lean.Expr) := none
  for (radical, c) in multiples do
    let factor ← ratFunTerm field.atoms (.mk c r.den)
    let proof ← mkAppM ``mul_eq_zero_of_right #[factor, radical.proof]
    let some (_, term, _) := (← inferType proof).eq? | throwError "internal error: a product"
    sum? := some <| ← match sum? with
      | none => pure (term, proof)
      | some (s, h) => do
          pure (← mkAppM ``HAdd.hAdd #[s, term], ← mkAppM ``zero_of_add #[h, proof])
  match sum? with
  | none => proveIdentity unmet e zero
  | some (s, h) => mkEqTrans (← proveIdentity unmet e s) h

/-- The field that contains the given real terms. The square roots in them are its square roots,
and `last` has further atoms. A condition that the number under a root is not negative is recorded
in `unmet` when the hypotheses do not give it. -/
def withField {α : Type} (unmet : Unmet) (terms : Array Lean.Expr)
    (k : {N : ℕ} → Field N → MetaM α) : MetaM α := do
  -- The inner square roots first.
  let roots := (terms.flatMap (subterms · (·.isAppOf ``Real.sqrt))).foldl (init := #[])
    fun found r ↦ if found.contains r then found else found.push r
  let depth (r : Lean.Expr) := (subterms r (·.isAppOf ``Real.sqrt)).size
  let roots := roots.qsort fun a b ↦ depth a < depth b
  let (_, atoms) ← readTerms #[] (terms ++ roots.map (·.appArg!))
  let atoms := atoms.filter (!roots.contains ·) ++ roots
  let N := atoms.size
  let mut field : Field N := { atoms }
  for h : i in [0:roots.size] do
    let some index := (List.finRange N)[N - roots.size + i]? | continue
    let q := roots[i].appArg!
    let square ← field.read q
    unless square.isPoly do continue
    let square := (Sparse.scale ((mvConstant? square.den).getD 1)⁻¹ square.num)
    let some nonneg ← Quadratic.nonnegative? unmet false q | throwError "conditions are missing"
    let relation := (Radical.mk index square q).equationPoly
    let left ← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[roots[i], mkNatLit 2], q]
    let proof ← mkEqTrans (← byRing (← field.term relation) left)
      (← mkAppM ``sub_eq_zero_of_eq #[← mkAppM ``Real.sq_sqrt #[nonneg]])
    field := { field with radicals := { index, square, proof } :: field.radicals }
  k field

/-! ## The search -/

/-- A solution of the system. -/
structure Leaf where
  /-- The values of the unknowns, `none` for an unknown that is arbitrary. -/
  values : Array (Option Lean.Expr)
  /-- The conditions under which the values solve the system. -/
  conditions : Array Lean.Expr
  /-- The conjunction of the equations `u = value` and the conditions. -/
  proposition : Lean.Expr
  /-- A variable for the proof that this leaf implies the disjunction of all leaves. -/
  intro : Lean.Expr
  deriving Inhabited

/-- The solutions of a system. -/
structure Solution where
  /-- The solutions. -/
  leaves : Array Leaf
  /-- The system, a conjunction of equations. -/
  system : Lean.Expr
  /-- The disjunction of the leaves, `False` for none. -/
  condition : Lean.Expr
  /-- The proof of `system ↔ condition`. -/
  proof : Lean.Expr
  deriving Inhabited

/-- The equation `p = 0`, with its proof. -/
private structure Equation (N : ℕ) where
  /-- The polynomial. -/
  poly : MvPoly N
  /-- The proof that its term is zero. -/
  proof : Lean.Expr

/-- An unknown with an equation `A * u + B = 0`. -/
private structure Solved (N : ℕ) where
  /-- The coordinate of the unknown. -/
  index : Fin N
  /-- The coefficient `A`. -/
  slope : MvPoly N
  /-- The rest `B`, which does not depend on the unknown. -/
  rest : MvPoly N
  /-- The proof of `A ≠ 0`. -/
  nonzero : Lean.Expr
  /-- The proof of `A * u + B = 0`. -/
  proof : Lean.Expr

/-- A node of the search. -/
private structure Node (N : ℕ) extends Field N where
  /-- The equations that are left. -/
  pending : List (Equation N)
  /-- The unknowns that are determined, the last one first. -/
  solved : List (Solved N) := []
  /-- The conditions of the square roots, with proofs. -/
  conditions : Array (Lean.Expr × Lean.Expr) := #[]

/-- What does not change during the search. -/
private structure Setting (N : ℕ) where
  /-- The coordinates of the unknowns. -/
  unknowns : List (Fin N)
  /-- The hypotheses about unknowns. -/
  domain : Array Lean.Expr
  /-- The conditions of the whole result. -/
  unmet : Unmet
  /-- The disjunction of the leaves, a variable until the search ends. -/
  goal : Lean.Expr
  /-- The local context of the theorem. -/
  outer : LocalContext
  /-- The local instances of the theorem. -/
  instances : LocalInstances
  /-- The leaves. -/
  leaves : IO.Ref (Array Leaf)

/-- Whether a polynomial has one of the unknowns. -/
private def Setting.hasUnknown (setting : Setting N) (p : MvPoly N) : Bool :=
  setting.unknowns.any (Multivariate.degreeIn · p > 0)

/-- Replace `q` by its remainder modulo `p`, divided by its content. -/
private def Node.remainder (node : Node N) (i : Fin N) (p q : Equation N) :
    MetaM (Equation N) := do
  if Multivariate.degreeIn i q.poly < Multivariate.degreeIn i p.poly then return q
  let (r, a, b) := ParameterSystem.remainder i p.poly q.poly
  let content := if r.isEmpty then 1 else (rationalContent [r])⁻¹
  let r := storeExponents (Sparse.scale content r)
  let term (p : MvPoly N) := node.term p
  let right ← mkAppM ``HAdd.hAdd
    #[← mkAppM ``HMul.hMul #[← term (Sparse.scale content a), ← term q.poly],
      ← mkAppM ``HMul.hMul #[← term (Sparse.scale content b), ← term p.poly]]
  let identity ← byRing (← term r) right
  return { poly := r, proof := ← mkAppM ``zero_of_combination #[identity, q.proof, p.proof] }

/-- Write the powers of the square roots in an equation as polynomials of degree one in them. -/
private def Node.reduceRoots (node : Node N) (q : Equation N) : MetaM (Equation N) :=
  node.radicals.foldlM (fun q r ↦ node.remainder r.index
    { poly := r.equationPoly, proof := r.proof } q) q

/-- Rewrite a proof of a proposition with equations `u = e` or `e = u`, one after the other. -/
private def transport (proof : Lean.Expr) (equations : Array Lean.Expr) : MetaM Lean.Expr := do
  let mut proof := proof
  for equation in equations do
    let type ← instantiateMVars (← inferType proof)
    let some (_, u, _) := (← inferType equation).eq? | throwError "internal error: an equation"
    unless u.isFVar && type.containsFVar u.fvarId! do continue
    let motive ← mkLambdaFVars #[u] type
    let result ← mkAppM ``Eq.mp #[← mkCongrArg motive equation, proof]
    proof ← mkExpectedTypeHint result (motive.beta #[(← inferType equation).appArg!])
  return proof

/-- A proof of a proposition from the proof of what it becomes with the equations `u = e`. -/
private def transportBack (proposition : Lean.Expr) (equations : Array Lean.Expr)
    (prove : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let mut current := proposition
  let mut steps := #[]
  for equation in equations do
    let some (_, u, e) := (← inferType equation).eq? | throwError "internal error: an equation"
    unless current.containsFVar u.fvarId! do continue
    let motive ← mkLambdaFVars #[u] current
    steps := steps.push (← mkCongrArg motive equation, current)
    current := motive.beta #[e]
  let mut proof ← prove current
  for (step, statement) in steps.reverse do
    proof ← mkExpectedTypeHint (← mkAppM ``Eq.mpr #[step, proof]) statement
  return proof

/-- Close a branch by a proof of `False`. -/
private def Setting.close (setting : Setting N) (h : Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM ``False.elim #[setting.goal, h]

/-- A term for the proof of a branch that is missing a condition; the search runs again with it. -/
private def Setting.missing (setting : Setting N) : MetaM Lean.Expr :=
  mkFreshExprMVar setting.goal

/-- Run a search for a proof in the context of the theorem, with the propositions of `facts` as
hypotheses. The equations of the branch are not visible to it, so that it is fast and finds only
what holds for all parameters. -/
private def Setting.outside (setting : Setting N) (facts : Array Lean.Expr)
    (search : Array Lean.Expr → MetaM (Option Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let types ← facts.mapM fun h ↦ do instantiateMVars (← inferType h)
  let proof? ← withLCtx setting.outer setting.instances <|
    withLocalDeclsDND (types.map (`h, ·)) fun hypotheses ↦ do
      (← search hypotheses).mapM (mkLambdaFVars hypotheses)
  return proof?.map (·.beta facts)

/-- A proof that a polynomial is not zero. For a polynomial without unknowns and `record` true, the
condition is recorded when there is no proof. -/
private def Setting.nonzero? (setting : Setting N) (node : Node N) (p : MvPoly N)
    (record : Bool := false) : MetaM (Option Lean.Expr) := do
  let c ← node.term p
  if setting.hasUnknown p then
    if let some proof ← RationalIdentity.fromHypothesis? c false then return some proof
    setting.outside #[] fun _ ↦ do
      if setting.domain.isEmpty then
        prove? (← mkAppM ``Ne #[c, ← realNumeral 0]) (← `(tactic| positivity))
      else Quadratic.nonzeroBySign? c
  else setting.outside #[] fun _ ↦
    if record then Quadratic.nonzero? setting.unmet c else Quadratic.nonzeroBySign? c

/-- The square factors of a discriminant: `k` and `q` with `p = k ^ 2 * q`, where the factors of `k`
are known not to be zero, and `q` has no square factor other than those. -/
private def Setting.squareFactors (setting : Setting N) (node : Node N) (p : MvPoly N) :
    MetaM (MvPoly N × MvPoly N) := do
  let (c, factors) := Telescoping.factored p
  let mut k := constPoly N 1
  let mut q := constPoly N 1
  for (f, n) in factors do
    let inside ← if n = 1 then pure n
      else if (← setting.nonzero? node f).isSome then pure (n % 2) else pure n
    k := mvMulPoly k (mvPowPoly f ((n - inside) / 2))
    q := mvMulPoly q (mvPowPoly f inside)
  let mut root := 1
  let mut inside := 1
  for (prime, n) in Telescoping.smallPrimes (c.num.natAbs * c.den) do
    root := root * prime ^ (n / 2)
    inside := inside * prime ^ (n % 2)
  -- A large rest that is a square.
  let rest := Nat.sqrt inside
  if rest * rest = inside then
    root := root * rest
    inside := 1
  let sign : ℚ := if c < 0 then -1 else 1
  return (storeExponents (mvNormalize (Sparse.scale ((root : ℚ) / c.den) k)),
    storeExponents (mvNormalize (Sparse.scale (sign * inside) q)))

/-- What the hypotheses say about the root of `q`. -/
private inductive RootSign where
  /-- The number `q` is negative, and the proof is one of `False`. -/
  | negative (proof : Lean.Expr)
  /-- The number `q` is not negative for all parameters. -/
  | always
  /-- The condition for `0 ≤ q` as it is printed, with its proof. -/
  | when (condition proof : Lean.Expr)

/-- The condition for `0 ≤ q`, where `hq` is a proof of it in this branch. -/
private def Setting.rootSign (setting : Setting N) (node : Node N) (q : MvPoly N)
    (hq : Lean.Expr) : MetaM RootSign := do
  let term := (← inferType hq).appArg!
  let expanded ← node.term q
  let hq ← mkAppM ``le_of_le_of_eq #[hq, ← byRing term expanded]
  -- The proof of `q < 0`, in a context without `hq`.
  let negative? : MetaM (Option Lean.Expr) := do
    match ← Quadratic.signOf (← IO.mkRef #[]) node.atoms (.ofPoly q) with
    | .negative h => return some h
    | _ => return none
  if let some h ← setting.outside #[] fun _ ↦ negative? then
    return .negative (← mkAppM ``not_lt_of_ge #[hq, h])
  let unmet ← IO.mkRef #[]
  if (← setting.outside #[] fun _ ↦ Quadratic.nonnegative? unmet false term).isSome then
    return .always
  let some condition := (← unmet.get)[0]? | throwError "internal error: a square root"
  let some (_, _, n) := condition.le? | throwError "internal error: a square root"
  let zero ← realNumeral 0
  let tidy ← tidyCondition condition
  let below ← mkAppM ``LT.lt #[n, zero]
  let implies? ← setting.outside #[] fun _ ↦ withLocalDeclD `h below fun h ↦ do
    (← negative?).mapM (mkLambdaFVars #[h])
  let some implies := implies? | throwError "internal error: the condition of a square root"
  let proof ← withLocalDeclD `h below fun h ↦ do
    mkLambdaFVars #[h] (← mkAppM ``not_lt_of_ge #[hq, implies.beta #[h]])
  let proof ← mkAppM ``le_of_not_gt #[proof]
  let some proof ← setting.outside #[proof] fun hypotheses ↦ do
      prove? tidy (← `(tactic| linarith)) hypotheses
    | throwError "internal error: the condition of a square root"
  return .when tidy proof

/-- The limit for the number of square roots. -/
private def maxRoots : ℕ := 4

/-- The limit for the number of leaves. -/
private def maxLeaves : ℕ := 32

/-- The values of the unknowns at a leaf, with the equations `u = value`. The result is a proof of
`False` when a coefficient that is not zero is zero for these values. -/
private def Setting.values (setting : Setting N) (node : Node N) :
    MetaM (Array (Fin N × RatFun N × Lean.Expr) ⊕ Lean.Expr) := do
  let mut found : Array (Fin N × RatFun N × Lean.Expr) := #[]
  for step in node.solved do
    let at_ (p : MvPoly N) : RatFun N := node.reduceValue <|
      found.foldl (init := .ofPoly p) fun r (i, value, _) ↦ Quadratic.substituteIn i value r
    let equations := found.map (·.2.2)
    let nonzero ← transport step.nonzero equations
    let slope := at_ step.slope
    if slope.isZero then
      let some (_, c, _) := (← inferType nonzero).ne? | throwError "internal error: a slope"
      return .inr (mkApp nonzero (← node.vanishes setting.unmet c))
    let value := node.reduceValue ((at_ step.rest).neg.div slope)
    let u := node.atoms[step.index.val]!
    let e ← ratFunTerm node.atoms value
    let linear ← transport step.proof equations
    let some (_, left, _) := (← inferType linear).eq? | throwError "internal error: a line"
    let motive ← mkLambdaFVars #[u] left
    let equation ← mkAppM ``eq_of_linear
      #[nonzero, linear, ← node.vanishes setting.unmet (motive.beta #[e])]
    found := found.push (step.index, value,
      ← mkExpectedTypeHint equation (← mkEq u e))
  return .inl found

/-- The proof of a branch without equations: its values are a leaf. -/
private def Setting.leaf (setting : Setting N) (node : Node N) : MetaM Lean.Expr := do
  let found ← match ← setting.values node with
    | .inl found => pure found
    | .inr h => return ← setting.close h
  let equations := found.map (·.2.2)
  -- A hypothesis about the unknowns that is false for these values.
  let roots ← node.radicals.toArray.mapM fun r ↦ do
    mkAppM ``Real.sqrt_nonneg #[node.atoms[r.index.val]!.appArg!]
  for h in setting.domain do
    let h ← transport h equations
    let facts := node.conditions.map (·.2) ++ roots.push h
    if let some proof ← setting.outside facts fun _ ↦ do
        prove? (mkConst ``False) (← `(tactic| first
          | contradiction
          | linarith
          | (rename_i h; revert h; norm_num; done)
          | nlinarith)) then
      return ← setting.close proof
  let mut values := #[]
  let mut propositions := #[]
  let mut proofs := #[]
  for i in setting.unknowns do
    match found.find? (·.1 = i) with
    | none => values := values.push none
    | some (_, _, h) =>
        let proposition ← inferType h
        values := values.push (some proposition.appArg!)
        propositions := propositions.push proposition
        proofs := proofs.push h
  -- A coefficient that is not zero, when it depends on an arbitrary unknown.
  let mut conditions := node.conditions
  for step in node.solved do
    let h ← transport step.nonzero equations
    let condition ← inferType h
    if setting.unknowns.any fun i ↦ condition.containsFVar node.atoms[i.val]!.fvarId! then
      conditions := conditions.push (condition, h)
  let proposition := mkAndN (propositions ++ conditions.map (·.1)).toList
  let proof ← mkAndIntroN (proofs ++ conditions.map (·.2)).toList
  for leaf in ← setting.leaves.get do
    if leaf.proposition == proposition then return mkApp leaf.intro proof
  let intro ← withLCtx setting.outer setting.instances do
    mkFreshExprSyntheticOpaqueMVar (← mkArrow proposition setting.goal)
  setting.leaves.modify (·.push { values, conditions := conditions.map (·.1), proposition, intro })
  if (← setting.leaves.get).size > maxLeaves then
    throwError "the system has more than {maxLeaves} solutions"
  return mkApp intro proof

/-- Split a branch by a proof of a disjunction. -/
private def Setting.split (setting : Setting N) (h : Lean.Expr)
    (left right : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let some (p, q) := (← instantiateMVars (← inferType h)).app2? ``Or
    | throwError "internal error: a disjunction"
  let left ← withLocalDeclD `h p fun h ↦ do mkLambdaFVars #[h] (← left h)
  let right ← withLocalDeclD `h q fun h ↦ do mkLambdaFVars #[h] (← right h)
  mkAppOptM ``Or.elim #[none, none, setting.goal, h, left, right]

/-- How good an equation is for the elimination of an unknown from it. -/
private structure Pivot (N : ℕ) where
  /-- The position of the equation. -/
  position : ℕ
  /-- The unknown. -/
  index : Fin N
  /-- The coefficient of the unknown. -/
  slope : MvPoly N
  /-- `0` for a number, `1` for a coefficient that is not zero, `2` for one that depends on the
  parameters and `3` for one that depends on unknowns. -/
  rank : ℕ

/-- The equations that are linear in an unknown, the best first. -/
private def Setting.pivots (setting : Setting N) (node : Node N) : MetaM (Array (Pivot N)) := do
  let mut found := #[]
  for (equation, position) in node.pending.zipIdx do
    for index in setting.unknowns do
      if Multivariate.degreeIn index equation.poly ≠ 1 then continue
      let slope := Multivariate.coefficientIn index 1 equation.poly
      let rank ← if (mvConstant? slope).isSome then pure 0
        else if (← setting.nonzero? node slope).isSome then pure 1
        else pure (if setting.hasUnknown slope then 3 else 2)
      found := found.push (equation.poly.length, ({ position, index, slope, rank } : Pivot N))
  return (found.qsort fun (m, a) (n, b) ↦ a.rank < b.rank || a.rank = b.rank && m < n).map (·.2)

/-- The equations other than the one at a position. -/
private def Node.others (node : Node N) (position : ℕ) : List (Equation N) :=
  node.pending.eraseIdx position

/-- Determine the unknown of a pivot, whose coefficient is not zero. -/
private def Node.determine (node : Node N) (pivot : Pivot N) (nonzero : Lean.Expr) :
    MetaM (Node N) := do
  let some equation := node.pending[pivot.position]? | throwError "internal error: a pivot"
  let rest := Multivariate.coefficientIn pivot.index 0 equation.poly
  let line ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul
    #[← node.term pivot.slope, node.atoms[pivot.index.val]!], ← node.term rest]
  let proof ← mkEqTrans (← byRing line (← node.term equation.poly)) equation.proof
  let pending ← (node.others pivot.position).mapM fun other ↦
    if Multivariate.degreeIn pivot.index other.poly = 0 then return other
    else node.remainder pivot.index equation other
  return { node with
    pending
    solved := { index := pivot.index, slope := pivot.slope, rest, nonzero, proof } :: node.solved }

/-- The text of an equation for an error. -/
private def Node.text (node : Node N) (p : MvPoly N) : MetaM String :=
  return s!"{← renderTerm (← node.term p)} = 0"

mutual

/-- The proof of the goal at a node. -/
private partial def Setting.visit (setting : Setting N) (node : Node N) (fuel : ℕ) :
    MetaM Lean.Expr := do
  let fuel + 1 := fuel | throwError "the search for the solutions did not end"
  let zero ← realNumeral 0
  let pending ← node.pending.mapM node.reduceRoots
  let node := { node with pending := pending.filter (!·.poly.isEmpty) }
  -- An equation without unknowns, or whose left side is not zero for the hypotheses.
  for equation in node.pending do
    let free := !setting.hasUnknown equation.poly
    if let some proof ← setting.nonzero? node equation.poly true then
      return ← setting.close (mkApp proof equation.proof)
    if free then return ← setting.missing
  if node.pending.isEmpty then return ← setting.leaf node
  -- A product.
  for (equation, position) in node.pending.zipIdx do
    let (_, factors) := Telescoping.factored equation.poly
    let some (f, k) := factors.head? | continue
    if factors.length = 1 && k = 1 then continue
    let some rest := Multivariate.exactQuotient? equation.poly (mvPowPoly f k) | continue
    let rest := storeExponents rest
    let product ← mkAppM ``HMul.hMul #[← mkAppM ``HPow.hPow #[← node.term f, mkNatLit k],
      ← node.term rest]
    let identity ← byRing (← node.term equation.poly) product
    let next (poly : MvPoly N) (proof : Lean.Expr) :=
      setting.visit { node with pending := { poly, proof } :: node.others position } fuel
    return ← setting.split (← mkAppM ``zero_or_zero #[identity, equation.proof]) (next f)
      (next rest)
  let pivots ← setting.pivots node
  if let some pivot := pivots[0]? then
    if pivot.rank < 3 then
      let some nonzero ← setting.nonzero? node pivot.slope true | return ← setting.missing
      return ← setting.visit (← node.determine pivot nonzero) fuel
  -- Two equations for one unknown, and a quadratic equation without other unknowns.
  if let some proof ← setting.eliminate? node true fuel then return proof
  for (equation, position) in node.pending.zipIdx do
    for i in setting.unknowns do
      if let some proof ← setting.quadratic? node equation position i fuel then return proof
  if let some pivot := pivots[0]? then
    let slope ← node.term pivot.slope
    let either ← mkAppM ``eq_or_ne #[slope, zero]
    return ← setting.split either
      (fun h ↦ do
        let some equation := node.pending[pivot.position]? | throwError "internal error: a pivot"
        let line : Equation N := { poly := pivot.slope, proof := h }
        let poly := Multivariate.coefficientIn pivot.index 0 equation.poly
        let minus ← mkAppM ``Neg.neg #[node.atoms[pivot.index.val]!]
        let identity ← byRing (← node.term poly) (← mkAppM ``HAdd.hAdd
          #[← mkAppM ``HMul.hMul #[← realNumeral 1, ← node.term equation.poly],
            ← mkAppM ``HMul.hMul #[minus, slope]])
        let rest : Equation N :=
          { poly, proof := ← mkAppM ``zero_of_combination #[identity, equation.proof, h] }
        setting.visit { node with pending := line :: rest :: node.others pivot.position } fuel)
      (fun h ↦ do setting.visit (← node.determine pivot h) fuel)
  if let some proof ← setting.eliminate? node false fuel then return proof
  let texts ← node.pending.mapM (node.text ·.poly)
  throwError "the solutions of {" ∧ ".intercalate texts} are not rational functions of the \
    parameters and of square roots that this search finds"

/-- Replace one of two equations by its remainder modulo the other one. When `single` is true, only
equations with one unknown are taken. -/
private partial def Setting.eliminate? (setting : Setting N) (node : Node N) (single : Bool)
    (fuel : ℕ) : MetaM (Option Lean.Expr) := do
  for i in setting.unknowns do
    let degree (e : Equation N) := Multivariate.degreeIn i e.poly
    let candidates := node.pending.zipIdx.filter fun (e, _) ↦ degree e > 0 &&
      (!single || setting.unknowns.all fun j ↦ j = i || Multivariate.degreeIn j e.poly = 0)
    let sorted := candidates.toArray.qsort fun a b ↦ degree a.1 < degree b.1
    let (some (p, _), some (q, position)) := (sorted[0]?, sorted[1]?) | continue
    let lead := Multivariate.leadingCoefficientIn i p.poly
    let c ← node.term lead
    let step := do
      let r ← node.remainder i p q
      setting.visit { node with pending := node.others position ++ [r] } fuel
    if let some _ ← setting.nonzero? node lead true then return some (← step)
    unless setting.hasUnknown lead do return some (← setting.missing)
    return some (← setting.split (← mkAppM ``eq_or_ne #[c, ← realNumeral 0])
      (fun h ↦ setting.visit
        { node with pending := { poly := lead, proof := h } :: node.pending } fuel)
      fun _ ↦ step)
  return none

/-- Take the square root in a quadratic equation whose discriminant has no unknowns. -/
private partial def Setting.quadratic? (setting : Setting N) (node : Node N)
    (equation : Equation N) (position : ℕ) (i : Fin N) (fuel : ℕ) :
    MetaM (Option Lean.Expr) := do
  let p := equation.poly
  -- The equation is quadratic in the power `u ^ j`.
  let j := Multivariate.degreeIn i p / 2
  if j = 0 || p.any fun t ↦ t.2 i ≠ 0 && t.2 i ≠ j && t.2 i ≠ 2 * j then return none
  let coefficient (k : ℕ) := Multivariate.coefficientIn i (j * k) p
  let (a, b, c) := (coefficient 2, coefficient 1, coefficient 0)
  let discriminant := (node.reducePoly <| storeExponents <| mvAdd (mvPowPoly b 2)
    (mvNeg (mvMulPoly (constPoly N 4) (mvMulPoly a c)))).1
  if setting.hasUnknown a || setting.hasUnknown discriminant then return none
  let some _ ← setting.nonzero? node a true | return some (← setting.missing)
  let u ← if j = 1 then pure node.atoms[i.val]!
    else mkAppM ``HPow.hPow #[node.atoms[i.val]!, mkNatLit j]
  let multiply (x y : Lean.Expr) := mkAppM ``HMul.hMul #[x, y]
  let plus (x y : Lean.Expr) := mkAppM ``HAdd.hAdd #[x, y]
  let minus (x y : Lean.Expr) := mkAppM ``HSub.hSub #[x, y]
  let square (x : Lean.Expr) := mkAppM ``HPow.hPow #[x, mkNatLit 2]
  let (A, B, C) := (← node.term a, ← node.term b, ← node.term c)
  let quadratic ← byRing (← node.term p)
    (← plus (← plus (← multiply A (← square u)) (← multiply B u)) C)
  let (k, q) ← if discriminant.isEmpty then pure (constPoly N 1, [])
    else setting.squareFactors node discriminant
  let (K, Q) := (← node.term k, ← ratFunTerm node.atoms (.ofPoly q))
  let difference ← minus (← square B) (← multiply (← multiply (← realNumeral 4) A) C)
  let value ← multiply (← square K) Q
  let expanded := storeExponents <| mvAdd (mvPowPoly b 2)
    (mvNeg (mvMulPoly (constPoly N 4) (mvMulPoly a c)))
  let formula ← if polyEq expanded discriminant then byRing difference value
    else
      mkAppM ``eq_of_sub_eq_zero #[← node.vanishes setting.unmet (← minus difference value)]
  let some nonzero ← setting.nonzero? node k | throwError "internal error: a square factor"
  let nonneg ← mkAppM ``nonneg_of_quadratic #[quadratic, formula, nonzero, equation.proof]
  let mut conditions := node.conditions
  unless q.isEmpty || mvConstant? q = some 1 || node.radicals.any (polyEq ·.square q) do
    match ← setting.rootSign node q nonneg with
    | .negative h => return some (← setting.close h)
    | .always => pure ()
    | .when condition proof => conditions := conditions.push (condition, proof)
  -- The root, its term and the equation `s ^ 2 = q`.
  let (node, s, hs) ← do
    if q.isEmpty || mvConstant? q = some 1 then
      let some proof ← prove? (← mkEq (← square Q) Q) (← `(tactic| norm_num))
        | throwError "internal error: a square"
      pure (node, q, proof)
    else
      let root := mkApp (mkConst ``Real.sqrt) Q
      let hs ← mkAppM ``Real.sq_sqrt #[nonneg]
      match node.radicals.find? fun r ↦ polyEq r.square q with
      | some r => pure (node, varPoly r.index, hs)
      | none =>
          let start := N - maxRoots
          let some index := (List.finRange N)[start + node.radicals.length]?
            | throwError "the solutions need more than {maxRoots} square roots"
          let atoms := node.atoms.set! index.val root
          let bare := { node with atoms, conditions }
          let polynomial := (Radical.mk index q root).equationPoly
          let difference ← minus (← square root) Q
          let proof ← mkEqTrans (← byRing (← bare.term polynomial) difference)
            (← mkAppM ``sub_eq_zero_of_eq #[hs])
          pure ({ bare with radicals := { index, square := q, proof } :: node.radicals },
            varPoly index, hs)
  let either ← mkAppM ``linear_of_quadratic #[quadratic, formula, hs, equation.proof]
  let next (sign : ℚ) (h : Lean.Expr) : MetaM Lean.Expr := do
    let poly := storeExponents <| mvAdd (mvMulPoly (Sparse.scale 2 a)
      (mvPowPoly (varPoly i) j))
      (mvAdd b (Sparse.scale sign (mvMulPoly k s)))
    let some (_, left, _) := (← inferType h).eq? | throwError "internal error: a line"
    let proof ← mkEqTrans (← byRing (← node.term poly) left) h
    setting.visit { node with pending := { poly, proof } :: node.others position } fuel
  return some (← setting.split either (next (-1)) (next 1))

end

/-! ## The solutions -/

/-- The system from one of its leaves. -/
private def Leaf.converse (leaf : Leaf) (unmet : Unmet) (unknowns domain system : Array Lean.Expr) :
    MetaM Lean.Expr := do
  let equations ← (unknowns.zip leaf.values).filterMapM fun (u, value?) ↦ value?.mapM (mkEq u)
  withLocalDeclD `h leaf.proposition fun h ↦ do
  withLocalDeclsDND (equations.map (`h, ·)) fun equationProofs ↦ do
  withLocalDeclsDND (leaf.conditions.map (`h, ·)) fun conditionProofs ↦ do
    let moved ← domain.mapM (transport · equationProofs)
    withLocalDeclsDND (← moved.mapM fun h ↦ return (`h, ← inferType h)) fun facts ↦ do
      let proofs ← system.mapM fun proposition ↦
        transportBack proposition equationProofs fun proposition ↦ do
          let some (_, left, right) := proposition.eq? | throwError "internal error: an equation"
          let difference ← mkAppM ``HSub.hSub #[left, right]
          withField unmet #[left, right] fun field ↦ do
            mkAppM ``eq_of_sub_eq_zero #[← field.vanishes unmet difference]
      let proof ← mkLambdaFVars (equationProofs ++ conditionProofs ++ facts)
        (← mkAndIntroN proofs.toList)
      let given ← parts h (equations.size + leaf.conditions.size)
      let equationParts := (given.take equations.size).toArray
      let moved ← domain.mapM (transport · equationParts)
      mkLambdaFVars #[h] (proof.beta (given.toArray ++ moved))

/-- The parts of a conjunction. -/
partial def conjunctsOf (proposition : Lean.Expr) : List Lean.Expr :=
  match proposition.and? with
  | some (p, q) => p :: conjunctsOf q
  | none => [proposition]

/-- The parts of a disjunction. -/
partial def disjunctsOf (proposition : Lean.Expr) : List Lean.Expr :=
  match proposition.app2? ``Or with
  | some (p, q) => p :: disjunctsOf q
  | none => [proposition]

/-- All real solutions of the system `left = right` for the pairs in `equations`, whose sides are
rational functions of the unknowns, which are local variables. The inequalities in the local context
are assumptions on the parameters and on the unknowns, and the equations with unknowns there are
used like those of the system. Conditions under which the result holds are
recorded in `unmet`. -/
def solve (unmet : Unmet) (unknowns : Array Lean.Expr)
    (equations : Array (Lean.Expr × Lean.Expr)) : MetaM Solution := do
  let domain ← (← getLocalHyps).filterM fun h ↦ do
    let type ← instantiateMVars (← inferType h)
    return [``LT.lt, ``LE.le, ``Ne].any type.isAppOf && unknowns.any (·.occurs type)
  let assumed ← (← getLocalHyps).filterMapM fun h ↦ do
    let type ← instantiateMVars (← inferType h)
    let some (carrier, a, b) := type.eq? | return none
    return if carrier.isConstOf ``Real && unknowns.any (·.occurs type) then some ((a, b), h)
      else none
  let zero ← realNumeral 0
  let system ← equations.mapM fun (a, b) ↦ mkEq a b
  let whole := mkAndN system.toList
  let used := equations ++ assumed.map (·.1)
  let differences ← used.mapM fun (a, b) ↦
    if b == zero then return a else mkAppM ``HSub.hSub #[a, b]
  let (_, atoms) ← readTerms unknowns differences
  let N := atoms.size + maxRoots
  let atoms := atoms ++ Array.replicate maxRoots zero
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkSort .zero)
  let leaves ← IO.mkRef #[]
  let setting : Setting N := {
    unknowns := (List.finRange N).take unknowns.size
    domain, unmet, goal, leaves
    outer := ← getLCtx, instances := ← getLocalInstances }
  let forward ← withLocalDeclD `h whole fun h ↦ do
    let given := (← parts h system.size) ++ (assumed.map (·.2)).toList
    let start : Node N := { atoms, pending := [] }
    let pending ← (differences.toList.zip (used.toList.zip given)).mapM
      fun (difference, (_, b), h) ↦ do
        let h ← if b == zero then pure h else mkAppM ``sub_eq_zero_of_eq #[h]
        let r ← start.read difference
        let content := if r.num.isEmpty then 1 else (rationalContent [r.num])⁻¹
        let poly := storeExponents (Sparse.scale content r.num)
        let right ← mkAppM ``HMul.hMul
          #[difference, ← start.term (Sparse.scale content r.den)]
        let identity ← proveIdentity unmet (← start.term poly) right
        return { poly, proof := ← mkAppM ``zero_of_eq_mul #[identity, h] : Equation N }
    mkLambdaFVars #[h] (← setting.visit { start with pending } 80)
  -- A leaf that says more than another one follows from it.
  let mut kept := #[]
  let all ← leaves.get
  let conjuncts (leaf : Leaf) := conjunctsOf leaf.proposition
  for (leaf, k) in all.zipIdx do
    let (own, position) := (conjuncts leaf, k)
    let general? := all.zipIdx.find? fun (other, k) ↦ k ≠ position &&
      (conjuncts other).all own.contains && ((conjuncts other).length < own.length)
    match general? with
    | none => kept := kept.push leaf
    | some (other, _) =>
        let proof ← withLocalDeclD `h leaf.proposition fun h ↦ do
          let proofs ← parts h own.length
          let chosen := (conjuncts other).filterMap fun c ↦ do proofs[← own.idxOf? c]?
          mkLambdaFVars #[h] (mkApp other.intro (← mkAndIntroN chosen))
        leaf.intro.mvarId!.assign proof
  let leaves := kept
  let propositions := leaves.toList.map (·.proposition)
  let condition := disjunction propositions
  goal.mvarId!.assign condition
  for (leaf, k) in leaves.zipIdx do
    leaf.intro.mvarId!.assign <| ← withLocalDeclD `h leaf.proposition fun h ↦ do
      mkLambdaFVars #[h] (← disjunctionProof propositions k h)
  let forward ← instantiateMVars forward
  let mut converse? := none
  for leaf in leaves.reverse do
    let proof ← leaf.converse unmet unknowns domain system
    converse? := some <| ← match converse? with
      | none => pure proof
      | some other => do
          let (p, q) := (leaf.proposition, (← inferType other).bindingDomain!)
          withLocalDeclD `h (mkOr p q) fun h ↦ do
            mkLambdaFVars #[h] (← mkAppM ``Or.elim #[h, proof, other])
  let converse ← match converse? with
    | some proof => pure proof
    | none => withLocalDeclD `h (mkConst ``False) fun h ↦ do
        mkLambdaFVars #[h] (← mkAppOptM ``False.elim #[whole, h])
  let proof ← mkExpectedTypeHint (← mkAppM ``Iff.intro #[forward, converse])
    (mkIff whole condition)
  return { leaves, system := whole, condition, proof }

end CAS.Command.ParameterSystem
