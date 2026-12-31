/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.QuadraticMinimum
public import CAS.Command.ExpectationSolver
public meta import CAS.Command.ExpectationSolver
public meta import CAS.Tactic.Syntax

/-!
# Minima of quadratic functions of several unknowns

`minimize` finds the minimum of a quadratic function of several real unknowns under linear
equations between them, with all minimizers, and proves it by completing squares. The coefficients
are rational functions of parameters and of constants such as `π`, and the signs that the search
needs are proved or recorded as conditions. When a square has a negative coefficient, or a linear
part is left, the function is unbounded below on a line, and `minimize` gives this line with a
proof.

## Main definitions

* `Outcome`: a minimum with its minimizers, or a line on which the function is unbounded below.
* `minimize`: the search with its proof.
* `signOf`, `nonzeroBySign?`, `nonnegative?`: proofs of signs of rational functions of the
  parameters, also of quadratic ones by their discriminant, `CAS.Analysis.pos_of_discriminant`.

## Implementation notes

The function is read as a rational function over the unknowns, the parameters and the other terms,
the unknowns first. Each constraint determines one unknown, `CAS.Analysis.AttainedWhen.substitute`,
and each square another one, `CAS.Analysis.AttainedWhen.square`. The equations between the functions
before and after a step are identities of rational functions, which `ring1` proves, after
`field_simp` when a parameter is in a denominator.

A problem needs the same signs many times, so the results of the searches are kept (`remembered`).
-/

public meta section

namespace CAS.Command.Quadratic

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Algebra (RatFun constPoly)
open CAS.Command.Expectation

/-! ## Rational functions in the unknowns -/

/-- The coefficient of `xᵢ ^ k` in a rational function whose denominator does not depend on `xᵢ`. -/
def coefficient {N : ℕ} (i : Fin N) (k : ℕ) (r : RatFun N) : RatFun N :=
  (RatFun.mk (Multivariate.coefficientIn i k (mvNormalize r.num)) r.den).reduce

/-- A rational function with `xᵢ` replaced by `value`. -/
def substituteIn {N : ℕ} (i : Fin N) (value r : RatFun N) : RatFun N := Id.run do
  let mut result : RatFun N := .ofPoly []
  for k in (List.range (Multivariate.degreeIn i r.num + 1)).reverse do
    result := ((result.mul value).add (coefficient i k r)).reduce
  return result

/-- Whether a rational function depends on a coordinate. -/
def dependsOn {N : ℕ} (r : RatFun N) (i : Fin N) : Bool :=
  r.num.any (·.2 i != 0) || r.den.any (·.2 i != 0)

/-- The degree of a polynomial in the coordinates `unknowns` together. -/
def degreeInAll {N : ℕ} (unknowns : List (Fin N)) (p : MvPoly N) : ℕ :=
  p.foldl (fun d (_, m) ↦ max d ((unknowns.map m).foldl (· + ·) 0)) 0

/-! ## Reading -/

/-- Read real terms as rational functions of the unknowns, which are the first atoms, of the other
free variables, in the order of the local context, and of the other terms. The order makes equal
functions the same term, which `remembered` needs. -/
def readTerms (unknowns terms : Array Lean.Expr) :
    MetaM (Array (Verified.Expr ℕ) × Array Lean.Expr) := do
  let free := (terms.foldl collectFVars {}).fvarSet
  let mut parameters := #[]
  for declaration in ← getLCtx do
    let x := declaration.toExpr
    if free.contains declaration.fvarId && !unknowns.contains x &&
        declaration.type.isConstOf ``Real then
      parameters := parameters.push x
  let (readings, atoms) ←
    (terms.mapM (readRational fun _ ↦ return none) : AtomM _).run (unknowns ++ parameters)
  for atom in atoms[unknowns.size:] do
    if let some x := unknowns.find? (·.occurs atom) then
      throwError "the term {← renderTerm atom} is not a polynomial in {← renderTerm x}"
  return (readings, atoms)

/-- The rational function of a reading, which does not divide by an unknown. -/
def overAtoms {N : ℕ} (unknowns : List (Fin N)) (reading : Verified.Expr ℕ) :
    MetaM (RatFun N) := do
  let some r := ratFun? (Ideal.overAtoms N reading) | throwError "the input divides by zero"
  let r := r.reduce
  if degreeInAll unknowns r.den > 0 then throwError "the input divides by an unknown"
  return r

/-! ## Signs -/

/-- The heartbeats, in thousands, of a decision about a sign by `nlinarith` or `cas`. -/
private def signBudget : ℕ := 20000

/-- What a search for a proof of a sign gave. For a proof, `context` has the free variables of the
proof with their types, and for a search without a result it has the hypotheses. -/
private structure Attempt where
  /-- The proof, if there is one. -/
  proof? : Option Lean.Expr
  /-- The free variables that the result depends on, with their types. -/
  context : Array (FVarId × Lean.Expr)

/-- The searches for proofs of signs, by the statement and the method. The proofs of a statement
have the method `0`. An entry is used only where its `context` agrees with the local context
(`remembered`), so an entry of another command does no harm. -/
private initialize attempts : IO.Ref (Std.HashMap (Lean.Expr × ℕ) Attempt) ← IO.mkRef {}

/-- The number of searches that are kept. -/
private def maxAttempts : ℕ := 512

/-- Keep the result of a search. A proof is kept only when all of its constants are imported, since
an auxiliary lemma can be lost when the state is restored. -/
private def remember (condition : Lean.Expr) (method : ℕ) (proof? : Option Lean.Expr) :
    MetaM Unit := do
  let proof? ← proof?.mapM instantiateMVars
  let mut context := #[]
  match proof? with
  | some proof =>
      let environment ← getEnv
      if proof.hasMVar || proof.getUsedConstants.any
          (fun name ↦ (environment.getModuleIdxFor? name).isNone) then return
      for x in (collectFVars {} proof).fvarIds do
        let declaration ← x.getDecl
        if declaration.isLet then return
        context := context.push (x, declaration.type)
  | none =>
      for declaration in ← getLCtx do
        unless declaration.isImplementationDetail do
          if ← isProp declaration.type then
            context := context.push (declaration.fvarId, declaration.type)
  let method := if proof?.isSome then 0 else method
  attempts.modify fun kept ↦
    (if maxAttempts ≤ kept.size then {} else kept).insert (condition, method) { proof?, context }

/-- The proof of `condition` that an earlier search gave, or the result of `search`. A search
without a result is not repeated with the same `method` under the same or fewer hypotheses. -/
private def remembered (condition : Lean.Expr) (method : ℕ)
    (search : MetaM (Option Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let kept ← attempts.get
  let localContext ← getLCtx
  if let some attempt := kept[(condition, 0)]? then
    if attempt.context.all fun (x, type) ↦
        (localContext.find? x).any fun declaration ↦
          !declaration.isLet && declaration.type == type
    then return attempt.proof?
  if let some attempt := kept[(condition, method)]? then
    let mut known := true
    for declaration in localContext do
      unless declaration.isImplementationDetail do
        if ← isProp declaration.type then
          known := known && attempt.context.contains (declaration.fvarId, declaration.type)
    if known then return none
  let proof? ← search
  remember condition method proof?
  return proof?

/-- A proof of `goal` by a tactic that can take long, within the budget `signBudget`. -/
def proveWithin? (goal : Lean.Expr) (tactic : TSyntax `tactic) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context ↦
        { context with maxHeartbeats := signBudget * 1000 }) <| withCurrHeartbeats do
      prove? goal tactic facts)
    fun error ↦ do
      if error.isInterrupt then throw error
      saved.restore
      return none

/-- A proof of `0 < c` from the hypotheses, or of `c < 0` when `negative` is true, by linear
arithmetic or, when `linear` is false, also by `nlinarith` within a small budget. For a number
without parameters, `cas` decides the sign. -/
private def signProof? (c : Lean.Expr) (negative : Bool) (linear : Bool := false) :
    MetaM (Option Lean.Expr) := do
  let zero ← realNumeral 0
  let condition ← mkAppM ``LT.lt (if negative then #[c, zero] else #[zero, c])
  remembered condition (if linear then 1 else 2) do
  if negative then
    if let some proof ← RationalIdentity.fromHypothesis? (← mkAppM ``Neg.neg #[c]) true then
      return some (← mkAppM ``Iff.mp #[← mkAppOptM ``neg_pos #[none, none, none, none, c], proof])
  else if let some proof ← RationalIdentity.fromHypothesis? c true then return some proof
  if let some proof ← prove? condition (← linearSignTactic) then return some proof
  if linear && condition.hasFVar then return none
  proveWithin? condition <| ← if condition.hasFVar then `(tactic| nlinarith) else `(tactic| cas)

/-- The sign of a coefficient that is not zero. -/
inductive Sign where
  /-- A proof of `0 < c`. -/
  | positive (proof : Lean.Expr)
  /-- A proof of `c < 0`. -/
  | negative (proof : Lean.Expr)
  /-- The condition that `c` is positive was recorded. -/
  | assumed

/-- A proof of `0 < p` for `p` a product of powers, given as the powers with their proofs. -/
private def productPositive (powers : Array (Lean.Expr × Lean.Expr)) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let some (first, proof) := powers[0]? | throwError "internal error: an empty product"
  powers[1:].foldlM (init := (first, proof)) fun (product, proof) (p, h) ↦ do
    return (← mkAppM ``HMul.hMul #[product, p], ← mkAppM ``mul_pos #[proof, h])

mutual

/-- The part of a product of powers `p ^ k` that is known to be positive, as powers with their
proofs, and the polynomial `n` times the other factors. A factor with a known sign belongs to it,
and so does an even power of a factor that is not zero, which is recorded as a condition when it is
not known. For the factors of a denominator, `complete` is true, and the odd power of a factor
without a known sign is completed to an even one. -/
private partial def positivePart {N : ℕ} (unmet : Unmet) (atoms : Array Lean.Expr) (complete : Bool)
    (factors : List (MvPoly N × ℕ)) (n : MvPoly N) (fuel : ℕ) :
    MetaM (Option (MvPoly N × Array (Lean.Expr × Lean.Expr) × Array Lean.Expr)) := do
  let mut n := n
  let mut powers := #[]
  let mut facts := #[]
  let positiveProof? (base : Lean.Expr) (p : MvPoly N) : MetaM (Option Lean.Expr) := do
    if let some h ← signProof? base false true then return some h
    if 0 < fuel then
      if let some h ← discriminantProof? atoms (fuel - 1) p then return some h
    signProof? base false
  for (p, k) in factors do
    let base ← expandedTerm atoms (.ofPoly p)
    let power (base h : Lean.Expr) := do
      return (← mkAppM ``HPow.hPow #[base, mkNatLit k], ← mkAppM ``pow_pos #[h, mkNatLit k])
    if k % 2 = 1 then
      if let some h ← positiveProof? base p then
        powers := powers.push (← power base h)
        facts := facts.push h
        continue
      if let some h ← signProof? base true then
        powers := powers.push
          (← power (← mkAppM ``Neg.neg #[base]) (← mkAppM ``neg_pos_of_neg #[h]))
        facts := facts.push h
        n := mvNeg n
        continue
      n := mvNormalize (mvMulPoly n p)
    let k := if k % 2 = 0 then k else if complete then k + 1 else k - 1
    if k = 0 then continue
    let some h ← RationalIdentity.nonzero? base
      | unmet.modify (·.push (← mkAppM ``Ne #[base, ← realNumeral 0]))
        return none
    let some even ← prove? (← mkAppM ``Even #[mkNatLit k]) (← `(tactic| decide))
      | throwError "internal error: an even number"
    powers := powers.push (← mkAppM ``HPow.hPow #[base, mkNatLit k],
      ← mkAppM ``Even.pow_pos #[even, h])
    facts := facts.push h
  return some (n, powers, facts)

/-- A coefficient `c = n * p / q` with positive `p` and `q`: the term `n` and its polynomial, a
proof of the equation, and the proofs of `0 < p` and `0 < q`. The factors with a known sign and the
even powers are in `p` and `q`. The result is `none` when a condition for this was recorded. -/
private partial def splitSign {N : ℕ} (unmet : Unmet) (atoms : Array Lean.Expr) (r : RatFun N)
    (c : Lean.Expr) (fuel : ℕ) :
    MetaM (Option (Lean.Expr × MvPoly N × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let (constant, below) := Telescoping.factored r.den
  let (content, above) := Telescoping.factored (mvNormalize r.num)
  let scale := constPoly N (content / constant)
  let some (n, q, facts) ← positivePart unmet atoms true below scale fuel | return none
  let some (n, p, facts') ← positivePart unmet atoms false above n fuel | return none
  let one := (← realNumeral 1, ← mkAppOptM ``Real.zero_lt_one #[])
  let (p, hp) ← productPositive (p.push one)
  let (q, hq) ← productPositive (q.push one)
  let term ← expandedTerm atoms (.ofPoly n)
  let equation ← proveRational unmet c
    (← mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[term, p], q]) (facts ++ facts')
  return some (term, n, equation, hp, hq)

/-- A proof of `0 < p` for a polynomial that is quadratic in one of the atoms, from the signs of its
leading coefficient and its discriminant. At most `fuel` such steps are nested. -/
private partial def discriminantProof? {N : ℕ} (atoms : Array Lean.Expr) (fuel : ℕ)
    (p : MvPoly N) : MetaM (Option Lean.Expr) := do
  let r := RatFun.ofPoly p
  let c ← expandedTerm atoms r
  remembered (← mkAppM ``LT.lt #[← realNumeral 0, c]) (3 + fuel) do
  for i in List.finRange N do
    unless Multivariate.degreeIn i p = 2 do continue
    let A := coefficient i 2 r
    let B := coefficient i 1 r
    let C := coefficient i 0 r
    let ignored ← IO.mkRef #[]
    let discriminant := ((A.mul C).mul (.ofPoly (constPoly N 4))).add (B.mul B).neg
    let .positive hA ← signOf ignored atoms A (fuel := fuel) | continue
    let .positive hD ← signOf ignored atoms discriminant.reduce (fuel := fuel) | continue
    let (A, B, C) := (← expandedTerm atoms A, ← expandedTerm atoms B, ← expandedTerm atoms C)
    let x := atoms[i.val]!
    let written ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd
      #[← mkAppM ``HMul.hMul #[A, ← mkAppM ``HPow.hPow #[x, mkNatLit 2]],
        ← mkAppM ``HMul.hMul #[B, x]], C]
    let some equation ← prove? (← mkEq c written) (← `(tactic| ring1)) | continue
    let product ← mkAppM ``HMul.hMul #[← mkAppM ``HMul.hMul #[← realNumeral 4, A], C]
    let difference ← mkAppM ``HSub.hSub #[product, ← mkAppM ``HPow.hPow #[B, mkNatLit 2]]
    let some equal ← prove? (← mkEq (← expandedTerm atoms discriminant.reduce) difference)
        (← `(tactic| ring1)) | continue
    return some (← mkAppM ``Analysis.pos_of_discriminant
      #[equation, hA, ← mkAppM ``lt_of_lt_of_eq #[hD, equal]])
  return none

/-- Decide the sign of a coefficient, or record a condition: that it is positive, or, when
`isNegative` is true, that it is negative. The factors with a known sign and the even powers are
left out of the condition. -/
partial def signOf {N : ℕ} (unmet : Unmet) (atoms : Array Lean.Expr) (r : RatFun N)
    (isNegative : Bool := false) (fuel : ℕ := 2) : MetaM Sign := do
  let c ← expandedTerm atoms r
  if let some proof ← signProof? c false true then return .positive proof
  if let some proof ← signProof? c true true then return .negative proof
  unless c.hasFVar do
    if let some proof ← signProof? c false then return .positive proof
    if let some proof ← signProof? c true then return .negative proof
    throwError "the sign of {← renderTerm c} was not decided"
  let some (n, p, equation, hp, hq) ← splitSign unmet atoms r c fuel | return .assumed
  let sign? (negative : Bool) : MetaM (Option Lean.Expr) := do
    if let some h ← signProof? n negative true then return some h
    if 0 < fuel && !negative then
      if let some h ← discriminantProof? atoms (fuel - 1) p then return some h
    signProof? n negative
  if let some h ← sign? false then
    let proof ← mkAppM ``Analysis.pos_of_eq_div #[equation, ← mkAppM ``mul_pos #[h, hp], hq]
    remember (← inferType proof) 0 proof
    return .positive proof
  if let some h ← sign? true then
    let proof ← mkAppM ``Analysis.neg_of_eq_div
      #[equation, ← mkAppM ``mul_neg_of_neg_of_pos #[h, hp], hq]
    remember (← inferType proof) 0 proof
    return .negative proof
  let positive ← if isNegative then expandedTerm atoms (.ofPoly (mvNeg p)) else pure n
  unmet.modify (·.push (← mkAppM ``LT.lt #[← realNumeral 0, positive]))
  return .assumed

end

/-- A proof that a rational function of the atoms is not zero, from one of the `facts`, by linear
arithmetic, or from its sign. -/
partial def nonzeroBySign? (c : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  unless c.hasFVar do return ← RationalIdentity.nonzero? c facts
  if let some proof ← RationalIdentity.fromHypothesis? c false then return some proof
  let condition ← mkAppM ``Ne #[c, ← realNumeral 0]
  if let some proof ← prove? condition (← linearSignTactic) facts then return some proof
  let (readings, atoms) ← readTerms #[] #[c]
  let r : RatFun atoms.size ← overAtoms [] readings[0]!
  let ignored ← IO.mkRef #[]
  let written ← expandedTerm atoms r
  let equal? ← match ← prove? (← mkEq c written) (← `(tactic| ring1)) with
    | some equal => pure (some equal)
    | none => RationalIdentity.prove c written (nonzeroBySign? · facts)
  let some equal := equal? | return none
  match ← signOf ignored atoms r with
  | .positive proof => return some (← mkAppM ``ne_of_gt #[← mkAppM ``lt_of_lt_of_eq
      #[proof, ← mkEqSymm equal]])
  | .negative proof => return some (← mkAppM ``ne_of_lt
      #[← mkAppM ``lt_of_eq_of_lt #[equal, proof]])
  | .assumed =>
      -- A quotient of numbers that are not zero.
      if r.isPoly then return none
      let numerator ← expandedTerm atoms (.ofPoly r.num)
      let denominator ← expandedTerm atoms (.ofPoly r.den)
      let some h ← nonzeroBySign? numerator facts | return none
      let some h' ← nonzeroBySign? denominator facts | return none
      let some equation ← RationalIdentity.prove c
          (← mkAppM ``HDiv.hDiv #[numerator, denominator]) (nonzeroBySign? · facts) | return none
      return some (← mkAppM ``ne_of_eq_of_ne #[equation, ← mkAppM ``div_ne_zero #[h, h']])

/-- Prove an equation between rational functions, as `proveRational` does, with the divisors that
are not zero because of their signs. -/
def proveIdentity (unmet : Unmet) (left right : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    MetaM Lean.Expr :=
  proveRational unmet left right facts fun c facts ↦ nonzeroBySign? c facts

/-- Prove an equation between rational functions of the parameters, an identity or a consequence of
the equations among the hypotheses. -/
def proveEquation (unmet : Unmet) (left right : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    MetaM Lean.Expr := do
  try proveIdentity unmet left right facts
  catch error =>
    let some proof ← prove? (← mkEq left right)
        (← `(tactic| first | linarith | (field_simp; linarith))) facts | throw error
    return proof

/-- A proof of `0 < e`, or of `0 ≤ e` when `strict` is false, for a rational function `e` of the
parameters. When the hypotheses do not give it, a condition is recorded, and the result is `none`. A
number with the other sign is an error. -/
def nonnegative? (unmet : Unmet) (strict : Bool) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let zero ← realNumeral 0
  let (readings, atoms) ← readTerms #[] #[e]
  let r : RatFun atoms.size ← overAtoms [] readings[0]!
  let c ← expandedTerm atoms r
  let equation ← proveIdentity unmet e c
  if r.isZero && !strict then return some (← mkAppM ``le_of_eq #[← mkEqSymm equation])
  let transfer (proof : Lean.Expr) : MetaM Lean.Expr := do
    mkAppM (if strict then ``lt_of_lt_of_eq else ``le_of_le_of_eq) #[proof, ← mkEqSymm equation]
  if strict || !c.hasFVar then
    match ← signOf unmet atoms r with
    | .positive proof =>
        let proof ← if strict then pure proof else mkAppM ``le_of_lt #[proof]
        return some (← transfer proof)
    | .assumed => return none
    | .negative _ => throwError "{← renderTerm c} is negative here"
  if let some proof ← prove? (← mkAppM ``LE.le #[zero, c]) (← linearSignTactic) then
    return some (← transfer proof)
  let some (n, p, equation', hp, hq) ← splitSign unmet atoms r c 2 | return none
  let condition ← mkAppM ``LE.le #[zero, n]
  let proof? ← match ← prove? condition (← linearSignTactic) with
    | some proof => pure (some proof)
    | none => match ← discriminantProof? atoms 1 p with
        | some proof => some <$> mkAppM ``le_of_lt #[proof]
        | none =>
            if (← signProof? n true true).isSome then throwError "{← renderTerm c} is negative here"
            prove? condition (← signTactic)
  if let some proof := proof? then
    let proof ← mkAppM ``mul_nonneg #[proof, ← mkAppM ``le_of_lt #[hp]]
    let proof ← mkAppM ``div_nonneg #[proof, ← mkAppM ``le_of_lt #[hq]]
    return some (← transfer (← mkAppM ``le_of_le_of_eq #[proof, ← mkEqSymm equation']))
  unmet.modify (·.push condition)
  return none

/-- A proof of `c ≠ 0`, or the condition is recorded. -/
def nonzero? (unmet : Unmet) (c : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let some proof ← nonzeroBySign? c then return some proof
  let condition ← mkAppM ``Ne #[c, ← realNumeral 0]
  unless c.hasFVar do
    throwError "it was not decided whether {← renderTerm c} is zero"
  unmet.modify (·.push condition)
  return none

/-! ## The search -/

/-- An unknown that is determined by the others, with the way in which it was found. -/
structure Step (N : ℕ) where
  /-- The coordinate of the unknown. -/
  index : Fin N
  /-- Its value in terms of the unknowns that are left. -/
  value : RatFun N
  /-- The coefficient of the square with its proof of `0 < d`, or `none` for a constraint. -/
  square? : Option (RatFun N × Lean.Expr)
  /-- The function of the unknowns that are left. -/
  rest : RatFun N

/-- What the search found. -/
inductive Outcome where
  /-- The minimum, the determined unknowns with their values, and a proof of
  `AttainedWhen J m p`, where `p` is the conjunction of the equations. For a maximum it is a proof
  of `J ≤ m ∧ (J = m ↔ p)`. -/
  | minimum (value : Lean.Expr) (solution : Array (Lean.Expr × Lean.Expr)) (proof : Lean.Expr)
  /-- The values of the unknowns on a line, as functions of the parameter of the line, and a proof
  of `∀ B, ∃ x …, constraints ∧ J < B`, or of `B < J` for a maximum. -/
  | unbounded (line : Array Lean.Expr) (proposition proof : Lean.Expr)
  /-- A proof of `False` from the constraints. -/
  | infeasible (proof : Lean.Expr)
  deriving Inhabited

/-- The proofs of the `count` parts of a conjunction. -/
def parts (proof : Lean.Expr) (count : ℕ) : MetaM (List Lean.Expr) := do
  match count with
  | 0 => return []
  | 1 => return [proof]
  | count + 1 =>
      return (← mkAppM ``And.left #[proof]) :: (← parts (← mkAppM ``And.right #[proof]) count)

/-- The disjunction of propositions, `False` for none. -/
def disjunction : List Lean.Expr → Lean.Expr
  | [] => mkConst ``False
  | [p] => p
  | p :: rest => mkOr p (disjunction rest)

/-- A proof of a disjunction from the proof of its part with the number `k`. -/
def disjunctionProof (propositions : List Lean.Expr) (k : ℕ) (proof : Lean.Expr) :
    MetaM Lean.Expr :=
  match propositions, k with
  | _ :: [], _ | [], _ => return proof
  | _ :: rest, 0 => mkAppOptM ``Or.inl #[none, disjunction rest, proof]
  | p :: rest, k + 1 => do mkAppOptM ``Or.inr #[p, none, ← disjunctionProof rest k proof]

/-- The problem: a function of unknowns, and constraints `left = right` with their proofs. -/
structure Problem where
  /-- The unknowns, which are local variables. -/
  unknowns : Array Lean.Expr
  /-- The function. -/
  objective : Lean.Expr
  /-- The proofs of the constraints, equations between affine functions of the unknowns. -/
  constraints : Array Lean.Expr := #[]
  /-- Whether the maximum of the function is asked for, from the minimum of its negative. -/
  maximize : Bool := false

/-- Run `k` without the hypotheses about the unknowns, so that its proofs hold for the parameters.
-/
def withoutConstraints {α : Type} (unknowns : Array Lean.Expr) (k : MetaM α) : MetaM α := do
  let mut context ← getLCtx
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    if unknowns.any (·.occurs type) then context := context.erase decl.fvarId
  withLCtx' context k

/-- The name of what is asked for. -/
def Problem.extremum (problem : Problem) : String :=
  if problem.maximize then "maximum" else "minimum"

/-- The function whose minimum is found. -/
def Problem.toMinimize (problem : Problem) : MetaM Lean.Expr :=
  if problem.maximize then mkAppM ``Neg.neg #[problem.objective] else return problem.objective

/-- The sides of a constraint `a = b`, given by its proof. -/
def sidesOf (h : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let some (_, a, b) := (← instantiateMVars (← inferType h)).eq?
    | throwError "a constraint on the unknowns is an equation"
  return (a, b)

/-- An objective of degree at most 2 in the unknowns. -/
def requireQuadratic {N : ℕ} (unknowns : List (Fin N)) (r : RatFun N) : MetaM Unit := do
  let degree := degreeInAll unknowns r.num
  if degree > 2 then
    throwError "the function has the degree {degree} in the unknowns, and only quadratic functions \
      are read"

/-- Whether a term is a polynomial of degree at most 1 in the unknowns, which are local variables.
-/
def isLinearIn (unknowns : Array Lean.Expr) (e : Lean.Expr) : MetaM Bool := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run unknowns
  if atoms[unknowns.size:].any fun atom ↦ unknowns.any (·.occurs atom) then return false
  let some r := ratFun? (Ideal.overAtoms atoms.size reading) | return false
  let r := r.reduce
  let coordinates := (List.finRange atoms.size).filter (·.val < unknowns.size)
  return degreeInAll coordinates r.den = 0 && degreeInAll coordinates r.num ≤ 1

/-- A line through the origin of the unknowns that are left on which their function is unbounded
below. -/
structure Descent (N : ℕ) where
  /-- The slopes of the unknowns, `0` for those without one. -/
  slopes : List (Fin N × RatFun N)
  /-- The second coefficient of the function on the line, as a term as well, or `none` when it is
  `0`. -/
  second? : Option (Lean.Expr × RatFun N)
  /-- The proof that the second coefficient is negative, or that the first one is not zero. -/
  sign : Lean.Expr

/-- The result of the elimination: the determined unknowns, and what is left of the function. -/
structure Elimination (N : ℕ) where
  /-- The unknowns in the order in which they were determined. -/
  steps : Array (Step N) := #[]
  /-- The equations `x = l` with their proofs for the unknowns that the constraints determine. -/
  equations : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  /-- The function of the unknowns that are left. -/
  current : RatFun N
  /-- The proofs of the signs. -/
  facts : Array Lean.Expr := #[]
  /-- A direction in which the function is unbounded below. -/
  descent? : Option (Descent N) := none
  /-- A proof of `False` from the constraints. -/
  contradiction? : Option Lean.Expr := none

/-- The coordinates and the terms of a problem that is read. -/
structure Context (N : ℕ) where
  /-- The atoms, the unknowns first. -/
  atoms : Array Lean.Expr
  /-- The coordinates of the unknowns. -/
  unknowns : List (Fin N)
  /-- The recorded conditions. -/
  unmet : Unmet
  /-- Whether a coefficient whose sign does not follow from the hypotheses is taken to be
  negative. -/
  isNegative : RatFun N → Bool := fun _ ↦ false

/-- The term of a rational function. -/
def Context.term {N : ℕ} (context : Context N) (r : RatFun N) : MetaM Lean.Expr :=
  expandedTerm context.atoms r.reduce

/-- Whether a rational function is a number. -/
private def isNumber {N : ℕ} (r : RatFun N) : Bool := r.isPoly && Algebra.isConstant r.num

/-- Decide an equation between the parameters that follows from the constraints. The result is a
proof of `False` when the hypotheses about the parameters refute it. An equation that is left open
is a condition. -/
private def parameterEquation? (unmet : Unmet) (unknowns : Array Lean.Expr) (proof : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let equation ← instantiateMVars (← inferType proof)
  withoutConstraints unknowns do
  if (← prove? equation (← `(tactic| linarith))).isSome then return none
  let refuted? ← prove? (mkNot equation) (← `(tactic| first
    | assumption
    | (norm_num; done)
    | (intro h; linarith)
    | (intro h; apply_assumption <;> linarith)))
  if let some refuted := refuted? then return some (mkApp refuted proof)
  unmet.modify (·.push equation)
  throwError "conditions are missing"

/-- Determine unknowns from the constraints, whose left sides minus right sides are `readings`. What
is left of a constraint without unknowns is an equation between the parameters. -/
def eliminateConstraints {N : ℕ} (context : Context N) (constraints : Array Lean.Expr)
    (readings : Array (RatFun N)) (start : Elimination N) : MetaM (Elimination N) := do
  let mut state := start
  for reading in readings, h in constraints do
    let r := (state.steps.foldl (fun r step ↦ substituteIn step.index step.value r) reading).reduce
    if degreeInAll context.unknowns r.num > 1 then
      throwError "the constraint {← renderProp (← inferType h)} is not linear in the unknowns"
    if r.isZero then continue
    -- `a - b = 0`, after the replacement of the known unknowns in `a = b`.
    let (a, b) ← sidesOf h
    let (a', ha) ← replaceTerms state.equations a
    let (b', hb) ← replaceTerms state.equations b
    let h' ← mkEqTrans (← mkEqSymm ha) (← mkEqTrans h hb)
    let difference ← mkAppM ``HSub.hSub #[a', b']
    let free := context.unknowns.filter (dependsOn r)
    let some first := free.head?
      | do
        let left ← context.term { r with den := constPoly N 1 }
        let right ← realNumeral 0
        let factor ← context.term { r with num := r.den, den := constPoly N 1 }
        let equation ← proveIdentity context.unmet (← mkAppM ``HSub.hSub #[left, right])
          (← mkAppM ``HMul.hMul #[difference, factor]) state.facts
        let some proof ← parameterEquation? context.unmet
            (context.unknowns.toArray.map (context.atoms[·.val]!))
            (← mkAppM ``Analysis.eq_of_sub_eq_mul #[equation, h']) | continue
        return { state with contradiction? := some proof }
    let i := (free.find? fun i ↦ isNumber (coefficient i 1 r)).getD first
    let c := coefficient i 1 r
    let some hc ← nonzero? context.unmet (← context.term c) | throwError "conditions are missing"
    let facts := state.facts.push hc
    let value := ((coefficient i 0 r).neg.div c).reduce
    let x := context.atoms[i.val]!
    let l ← context.term value
    let factor ← mkAppM ``HDiv.hDiv #[← realNumeral 1, ← context.term c]
    let equation ← proveIdentity context.unmet (← mkAppM ``HSub.hSub #[x, l])
      (← mkAppM ``HMul.hMul #[difference, factor]) facts
    let proof ← mkAppM ``Analysis.eq_of_sub_eq_mul #[equation, h']
    let current := substituteIn i value state.current
    state := { state with
      steps := state.steps.push { index := i, value, square? := none, rest := current }
      equations := state.equations.push (x, l, proof)
      current, facts }
  return state

/-- Complete squares until no unknown is left in a square, or until the function is seen to be
unbounded below. -/
def completeSquares {N : ℕ} (context : Context N) (start : Elimination N) :
    MetaM (Elimination N) := do
  let mut state := start
  let one := RatFun.ofPoly (constPoly N 1)
  for _ in context.unknowns do
    let current := state.current
    let free := context.unknowns.filter fun i ↦ state.steps.all (·.index != i)
    let candidates := free.filter fun i ↦ !(coefficient i 2 current).isZero
    let some first := candidates.head? | break
    let i := (candidates.find? fun i ↦ isNumber (coefficient i 2 current)).getD first
    let d := coefficient i 2 current
    match ← signOf context.unmet context.atoms d (context.isNegative d) with
    | .assumed => throwError "conditions are missing"
    | .negative proof =>
        let second? := some (← context.term d, d)
        return { state with descent? := some { slopes := [(i, one)], second?, sign := proof } }
    | .positive proof =>
        let value := ((coefficient i 1 current).neg.div
          ((RatFun.ofPoly (constPoly N 2)).mul d)).reduce
        let rest := ((coefficient i 0 current).add (d.mul (value.mul value)).neg).reduce
        state := { state with
          steps := state.steps.push { index := i, value, square? := some (d, proof), rest }
          current := rest, facts := state.facts.push proof }
  -- A product of two unknowns, or a linear part, is unbounded.
  let current := state.current
  let some i := context.unknowns.find? (dependsOn current) | return state
  let slope := coefficient i 1 current
  match context.unknowns.find? (dependsOn slope) with
  | some j =>
      let c := coefficient j 1 slope
      let product ← context.term c
      let some hc ← nonzero? context.unmet product | throwError "conditions are missing"
      let square ← mkAppM ``Neg.neg #[← mkAppM ``HMul.hMul #[product, product]]
      let sign ← mkAppM ``Analysis.neg_mul_self_neg #[hc]
      return { state with descent? := some {
        slopes := [(i, one), (j, c.neg)], second? := some (square, (c.mul c).neg), sign } }
  | none =>
      let some hb ← nonzero? context.unmet (← context.term slope)
        | throwError "conditions are missing"
      return { state with descent? := some { slopes := [(i, one)], second? := none, sign := hb } }

/-- The minimum from an elimination that ends with a constant. -/
private def minimumOf {N : ℕ} (context : Context N) (state : Elimination N)
    (objective : Lean.Expr) : MetaM Outcome := do
  let unknownOf (i : Fin N) : Lean.Expr := context.atoms[i.val]!
  let raw ← context.term state.current
  let mut proof ← mkAppM ``Analysis.AttainedWhen.const #[← mkEqRefl raw]
  -- The determined unknowns, from the last one to the first one, with their values.
  let mut solved : List (Fin N × RatFun N × Lean.Expr × Lean.Expr) := []
  for k in (List.range state.steps.size).reverse do
    let some step := state.steps[k]? | continue
    let before ← match k with
      | 0 => pure objective
      | k + 1 => match state.steps[k]? with
          | some previous => context.term previous.rest
          | none => throwError "internal error: a step"
    let after ← context.term step.rest
    let x := unknownOf step.index
    let l ← context.term step.value
    let value := solved.foldl (fun r (j, s, _) ↦ substituteIn j s r) step.value
    let s ← context.term value
    let conditions := solved.map (·.2.2.2)
    let equal ← withLocalDeclD `hp (conditions.foldr mkAnd (mkConst ``True)) fun hp ↦ do
      let mut rest := hp
      let mut equations := #[]
      for (j, _, s, _) in solved do
        equations := equations.push (unknownOf j, s, ← mkAppM ``And.left #[rest])
        rest ← mkAppM ``And.right #[rest]
      let (l', hl) ← replaceTerms equations l
      mkLambdaFVars #[hp] (← mkEqTrans hl (← proveIdentity context.unmet l' s state.facts))
    proof ← match step.square? with
      | some (d, hd) => do
          let two := mkNatLit 2
          let square ← mkAppM ``HPow.hPow #[← mkAppM ``HSub.hSub #[x, l], two]
          let sum ← mkAppM ``HAdd.hAdd
            #[← mkAppM ``HMul.hMul #[← context.term d, square], after]
          let step ← proveIdentity context.unmet before sum state.facts
          mkAppM ``Analysis.AttainedWhen.square #[hd, step, proof, equal]
      | none => do
          let some equation := state.equations.find? (·.1 == x)
            | throwError "internal error: a constraint"
          let (replaced, h) ← replaceTerms #[equation] before
          let step ← mkEqTrans h (← proveIdentity context.unmet replaced after state.facts)
          mkAppM ``Analysis.AttainedWhen.substitute #[equation.2.2, step, proof, equal]
    solved := (step.index, value, s, ← mkEq x s) :: solved
  if state.steps.isEmpty then
    proof ← mkAppM ``Analysis.AttainedWhen.const
      #[← proveIdentity context.unmet objective raw state.facts]
  -- The values in their final form, and the equations in the order of the unknowns.
  let (value, hvalue) ← simplifyValue context.unmet raw context.atoms
  let simplified ← solved.mapM fun (i, _, s, _) ↦ do
    return (i, ← simplifyValue context.unmet s context.atoms)
  let ordered := simplified.mergeSort fun (i, _) (j, _) ↦ i ≤ j
  let equations ← ordered.mapM fun (i, s, _) ↦ mkEq (unknownOf i) s
  let source := solved.foldr (fun (_, _, _, equation) p ↦ mkAnd equation p) (mkConst ``True)
  let target := mkAndN equations
  let forward ← withLocalDeclD `h source fun h ↦ do
    let mut rest := h
    let mut found := []
    for (i, _, equation) in simplified do
      found := found ++ [(i, ← mkEqTrans (← mkAppM ``And.left #[rest]) equation)]
      rest ← mkAppM ``And.right #[rest]
    let proofs ← ordered.mapM fun (i, _) ↦ do
      let some (_, h) := found.find? (·.1 = i) | throwError "internal error: an unknown"
      return h
    mkLambdaFVars #[h] (← mkAndIntroN proofs)
  let backward ← withLocalDeclD `h target fun h ↦ do
    let found := (ordered.map (·.1)).zip (← parts h ordered.length)
    let proofs ← simplified.mapM fun (i, _, equation) ↦ do
      let some (_, h) := found.find? (·.1 = i) | throwError "internal error: an unknown"
      mkEqTrans h (← mkEqSymm equation)
    mkLambdaFVars #[h]
      (← proofs.foldrM (fun a b ↦ mkAppM ``And.intro #[a, b]) (mkConst ``True.intro))
  let equivalence ← mkAppM ``Iff.intro #[forward, backward]
  proof ← mkAppM ``Analysis.AttainedWhen.congr
    #[proof, ← mkEqRefl objective, hvalue, equivalence]
  return .minimum value (ordered.toArray.map fun (i, s, _) ↦ (unknownOf i, s)) proof

/-- The function `t ↦ base + slope * t`, without the parts that are zero. -/
def affineTerm (t base slope : Lean.Expr) : MetaM Lean.Expr := do
  let product ← if slope.nat? = some 1 then pure t
    else if slope.isAppOfArity ``Neg.neg 3 && slope.appArg!.nat? = some 1 then
      mkAppM ``Neg.neg #[t]
    else mkAppM ``HMul.hMul #[slope, t]
  if slope.nat? = some 0 then return base
  if base.nat? = some 0 then return product
  mkAppM ``HAdd.hAdd #[base, product]

/-- The statement `∃ x₁ …, body` for the unknowns `x₁ …` and its proof from values for them and a
proof of `body` for these values. -/
def existsValues (unknowns values : Array Lean.Expr) (body proof : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  -- `∃ xₖ …, body` for the unknowns from the `k`-th one on.
  let statement (k : ℕ) : MetaM Lean.Expr :=
    unknowns[k:].toArray.foldrM (init := body) fun x p ↦ do
      mkAppM ``Exists #[← mkLambdaFVars #[x] p]
  let mut proof := proof
  for k in (List.range values.size).reverse do
    let predicate := (← mkLambdaFVars #[unknowns[k]!] (← statement (k + 1))).replaceFVars
      unknowns[:k].toArray values[:k].toArray
    proof ← mkAppOptM ``Exists.intro #[mkConst ``Real, predicate, values[k]!, proof]
  return (← statement 0, proof)

/-- The result for a function that is unbounded below on a line. The points of the line are given
by a point and a direction, `existence` proves for all `B` that the function on the line, a
polynomial in its parameter `t`, has values below `B`, with `0 ≤ t` in the conjunction for a
half-line, and `constraintsAt` proves the constraints at the point with a parameter `t` from the
values of the unknowns there and, on a half-line, a proof of `0 ≤ t`. The `constraints` are
statements. -/
def Problem.unboundedOn (problem : Problem) (unmet : Unmet)
    (points : Array (Lean.Expr × Lean.Expr)) (existence : Lean.Expr) (constraints : Array Lean.Expr)
    (constraintsAt : Array Lean.Expr → Option Lean.Expr → MetaM (Array Lean.Expr))
    (facts : Array Lean.Expr) : MetaM Outcome := do
  let real := mkConst ``Real
  let line ← withLocalDeclD `t real fun t ↦ points.mapM fun (base, slope) ↦ do
    mkLambdaFVars #[t] (← affineTerm t base slope)
  withLocalDeclD `B real fun B ↦ do
    let (J, B') ← if problem.maximize then
        pure (← mkAppM ``Neg.neg #[problem.objective], ← mkAppM ``Neg.neg #[B])
      else pure (problem.objective, B)
    let below ← if problem.maximize then mkAppM ``LT.lt #[B, problem.objective]
      else mkAppM ``LT.lt #[J, B]
    let body := mkAndN (constraints.toList ++ [below])
    let existence := mkApp existence B'
    let some predicate := (← whnfR (← inferType existence)).getAppArgs[1]?
      | throwError "internal error: a line"
    let statement := (← existsValues problem.unknowns #[] body body).1
    let proof ← withLocalDeclD `t real fun t ↦ do
      withLocalDeclD `ht (predicate.beta #[t]) fun ht ↦ do
        let (positive?, ht') ← if (← inferType ht).isAppOf ``And then
            pure (some (← mkAppM ``And.left #[ht]), ← mkAppM ``And.right #[ht])
          else pure (none, ht)
        let values := line.map (·.beta #[t])
        let (``LT.lt, #[_, _, polynomial, _]) := (← inferType ht').getAppFnArgs
          | throwError "internal error: a line"
        let equal ← proveIdentity unmet (J.replaceFVars problem.unknowns values) polynomial facts
        let mut last ← mkAppM ``lt_of_eq_of_lt #[equal, ht']
        if problem.maximize then last ← mkAppM ``lt_of_neg_lt_neg #[last]
        let proofs := (← constraintsAt values positive?).push last
        let (_, proof) ← existsValues problem.unknowns values body
          (← mkAndIntroN proofs.toList)
        mkLambdaFVars #[t, ht] proof
    let whole ← mkAppM ``Exists.elim #[existence, proof]
    return .unbounded line (← mkForallFVars #[B] statement) (← mkLambdaFVars #[B] whole)

/-- The line on which the function is unbounded below. -/
private def lineOf {N : ℕ} (context : Context N) (state : Elimination N) (problem : Problem)
    (descent : Descent N) : MetaM Outcome := do
  let zero := RatFun.ofPoly []
  let free := context.unknowns.filter fun i ↦ state.steps.all (·.index != i)
  let at' (values : Fin N → RatFun N) (r : RatFun N) : RatFun N :=
    free.foldl (fun r i ↦ substituteIn i (values i) r) r
  let direction (i : Fin N) : RatFun N :=
    ((descent.slopes.find? (·.1 = i)).map (·.2)).getD zero
  -- The values of the determined unknowns in terms of the others.
  let mut solved : List (Fin N × RatFun N) := []
  for step in state.steps.reverse do
    solved := (step.index, solved.foldl (fun r (j, s) ↦ substituteIn j s r) step.value) :: solved
  let points ← context.unknowns.toArray.mapM fun i ↦ do
    match solved.find? (·.1 = i) with
    | some (_, s) =>
        let base := at' (fun _ ↦ zero) s
        return (← context.term base, ← context.term ((at' direction s).add base.neg))
    | none => return (← context.term zero, ← context.term (direction i))
  let constant := at' (fun _ ↦ zero) state.current
  let first := (at' direction state.current).add constant.neg
  let c ← context.term constant
  let unbounded ← match descent.second? with
    | some (a, second) => do
        mkAppOptM ``Analysis.forall_exists_lt_of_neg
          #[a, ← context.term (first.add second.neg), c, descent.sign]
    | none => do
        mkAppOptM ``Analysis.forall_exists_lt_of_ne #[← context.term first, c, descent.sign]
  let equations (values : Array Lean.Expr) : MetaM (Array Lean.Expr) :=
    problem.constraints.mapM fun h ↦ do
      let (left, right) ← sidesOf h
      let at' (e : Lean.Expr) := e.replaceFVars problem.unknowns values
      withoutConstraints problem.unknowns <|
        proveEquation context.unmet (at' left) (at' right) state.facts
  let constraints ← problem.constraints.mapM fun h ↦ do instantiateMVars (← inferType h)
  problem.unboundedOn context.unmet points unbounded constraints
    (fun values _ ↦ equations values) state.facts

/-- Find the minimum of a problem. The conditions on the parameters that do not follow from the
hypotheses are recorded in `unmet`. -/
def minimize (unmet : Unmet) (problem : Problem) : MetaM Outcome := do
  let differences ← problem.constraints.mapM fun h ↦ do
    let (a, b) ← sidesOf h
    mkAppM ``HSub.hSub #[a, b]
  let (readings, atoms) ← readTerms problem.unknowns (#[← problem.toMinimize] ++ differences)
  let N := atoms.size
  let unknowns := (List.finRange N).filter (·.val < problem.unknowns.size)
  let readings ← readings.mapM (overAtoms unknowns)
  let some current := readings[0]? | throwError "internal error: the function"
  requireQuadratic unknowns current
  let context : Context N := { atoms, unknowns, unmet }
  let state ← eliminateConstraints context problem.constraints readings[1:].toArray
    { current }
  if let some proof := state.contradiction? then return .infeasible proof
  let state ← completeSquares context state
  match state.descent? with
  | some descent => lineOf context state problem descent
  | none =>
      let .minimum value solution proof ← minimumOf context state (← problem.toMinimize)
        | throwError "internal error: a minimum"
      unless problem.maximize do return .minimum value solution proof
      let (value', equation) ← simplifyValue unmet (← mkAppM ``Neg.neg #[value]) atoms
      let equivalence ← mkAppOptM ``neg_eq_iff_eq_neg #[none, none, value, value']
      return .minimum value' solution (← mkAppM ``Analysis.AttainedWhen.of_neg_eq
        #[proof, ← mkAppM ``Iff.mp #[equivalence, equation]])

end CAS.Command.Quadratic
