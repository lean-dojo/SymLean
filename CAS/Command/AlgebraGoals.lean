/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Algebra.PolynomialAlgebra
public import CAS.Command.Gamma
public import CAS.Command.LinearAlgebra.Decomposition
public import CAS.Command.LinearAlgebra.Eigen
public import CAS.Command.NumberTheory.Modular
public import CAS.Command.Product
public import CAS.NumberTheory.Jacobi
public meta import CAS.NumberTheory.Jacobi
public meta import CAS.Tactic.CommandShapes
public meta import CAS.Tactic.Classify
public meta import CAS.Tactic.KernelReadBack

/-!
# Closing goals with the algebra, matrix and number theory commands

The `command` route of bare `cas` (`CAS.Command.Goals`) hands the goals that
`CAS.Tactic.CommandShapes.isAlgebraStatement` recognizes to `close`, which reads the goal's own
terms, computes as the corresponding `#cas` command does, and builds the same proof against the
goal:

* in `ℚ[X]`: `gcd p q = g`, `lcm p q = l`, `p / q = s`, `p % q = r`, `p.coeff k = c`,
  `p.natDegree = d`, with `p`, `q` written with `X`, `C`, numerals and ring operations;
* for matrix literals with rational entries, read in the entry ring of the goal: `A⁻¹ = B` over a
  commutative ring, from `B * A = 1`, or for `B = 0` from a determinant that is not a unit;
  `A.rank = r` over a field; `A.charpoly = p` over `ℚ`; and equations between closed matrix
  expressions (transposes, traces, powers, products), by kernel evaluation over `ℤ`, `ℚ` and
  `ZMod n` and entry by entry with `norm_num` over other rings;
* LU and PLU factorizations of a literal matrix over `ℚ`, as `#cas [luDecomposition]` and
  `#cas [pluDecomposition]` state them, or with `∃ L U` or `∃ σ L U` in front (`closeLU`);
* for natural numbers: `a ^ b % m = r` (repeated squaring, whose cost grows with the number of
  digits of the exponent);
* `a⁻¹ = b` in `ZMod m` for a unit `a`, from `a * b = 1` evaluated by the kernel, and
  `jacobiSym a n = j` for odd `n`, by one run of the reciprocity loop in the kernel, as
  `#cas (modularInverse a m)` and `#cas (jacobiSymbol a n)` prove them;
* finite sums and products `∑ k ∈ Finset.range n, f k = F n` and `∏ k ∈ Finset.Icc 1 n, f k = F n`
  (also under `∀ n`), by induction on `n`;
* `Real.Gamma q = v` at integers and half-integers, as `#cas (gamma q)` proves it.

## Implementation notes

The proofs are those of the commands, applied to the goal's own terms: `Algebra.gcdProof`,
`Algebra.lcmProof` and `Algebra.divisionProof` of `CAS/Command/Algebra/PolynomialAlgebra.lean`,
`LinearAlgebra.inverseTactic` of `CAS/Command/LinearAlgebra/Basic.lean`,
`LinearAlgebra.rankProof` of `CAS/Command/LinearAlgebra/RowReduce.lean`,
`LinearAlgebra.charpolyTactic` of `CAS/Command/LinearAlgebra/Eigen.lean`,
`NumberTheory.powModProof` of `CAS/Command/NumberTheory/Basic.lean` (Mathlib's `evalNatPowMod`)
through `CAS.NumberTheory.pow_mod_eq_of_eq`, `CAS.NumberTheory.Jacobi.jacobiSym_eq_of_loop` of
`CAS/NumberTheory/Jacobi.lean`, and `Gamma.value?` and `Gamma.factScript` of
`CAS/Command/Gamma.lean`. We read a coefficient or a degree after rewriting `p` to its expanded
form by `polynomialIdentityTactic`, and we build the induction for sums and products here.

We compute the value first. When the goal `lhs = rhs` states another one, `refuteValue` proves
`lhs = v` for the computed `v` by the same script and `v ≠ rhs`, and the goal is refused as false
with the statement `lhs = v` (`CommandShapes.refute`), after which bare `cas` tries no other route.
When one of the two proofs fails, or the context has a hypothesis, which may prove the goal, the
route fails as any other does. So the value never decides anything by itself. The matrix
arithmetic, for instance, runs on rational numbers, or on residues for `ZMod p` (`reduction`),
and the value it gives over a ring in which it means nothing has no proof. An LU factorization with
a false clause is refused in the same way, once the kernel evaluates its negation (`refuteFactors`).

Each proof is an ordinary term, and the caller of the route validates the proof assigned to the
goal (`ProofCarrier.attemptClosingMainGoal`); nothing computed here is trusted.
-/

public meta section

namespace CAS.Command.AlgebraGoals

open Lean Elab Lean.Elab.Tactic Meta
open CAS.Command.Algebra (Dense qPolyTerm polynomialIdentityTactic natTerm)
open CAS.Command.LinearAlgebra (QMatrix matrixTermOver ratTerm)
open CAS.Command.NumberTheory (raw)
open CAS.Tactic.CommandShapes (conjuncts isAlgebraSide isFactorizationStatement refute)

/-! ## Reading the goal -/

/-- A polynomial of `ℚ[X]` written with `X`, `C q`, numerals, `+`, `-`, `*`, `^` (numeral
exponents) and negation. -/
partial def qPolynomial? (e : Expr) : MetaM (Option Dense) := do
  let e := e.consumeMData
  if e.isAppOf ``Polynomial.X then return some #[0, 1]
  if e.isAppOfArity ``Polynomial.C 3 || (e.isAppOfArity ``DFunLike.coe 6 &&
      (e.getArg! 4).getAppFn.consumeMData.isConstOf ``Polynomial.C) then
    let some q ← Tactic.Classify.rationalLiteral? e.appArg! | return none
    return some (Dense.trim #[q])
  if let some n := e.nat? then return some (Dense.trim #[(n : ℚ)])
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return Dense.add <$> (← qPolynomial? a) <*> (← qPolynomial? b)
  | HSub.hSub _ _ _ _ a b => return Dense.sub <$> (← qPolynomial? a) <*> (← qPolynomial? b)
  | HMul.hMul _ _ _ _ a b => return Dense.mul <$> (← qPolynomial? a) <*> (← qPolynomial? b)
  | Neg.neg _ _ a => return (Dense.scale (-1)) <$> (← qPolynomial? a)
  | HPow.hPow _ _ _ _ a k =>
      let some k := k.consumeMData.nat? | return none
      return (fun p ↦ Dense.pow p k) <$> (← qPolynomial? a)
  | _ => return none

/-- Whether `type` is `Polynomial ℚ`, which unfolds to `AddMonoidAlgebra ℚ ℕ`. -/
def isRatPolynomial (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  unless type.isAppOfArity ``AddMonoidAlgebra 3 do return false
  Elaboration.DefEq.agree (type.getArg! 0) (mkConst ``Rat) <&&>
    Elaboration.DefEq.agree (type.getArg! 1) (mkConst ``Nat)

/-- The entry ring `K` of a type `Matrix m n K`. A function type `m → n → K`, whose inverse and
products are those of functions, is not one. -/
def entryRing? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  return if type.isAppOfArity ``Matrix 3 then some type.appArg! else none

/-- The map from a rational number to the representative of its value in the ring `K`, with which
`QMatrix.rowReduce` computes: the residue for `ZMod p`, and the number itself for any other ring,
as fits a field of characteristic zero. -/
def reduction (K : Expr) : ℚ → ℚ :=
  let K := K.consumeMData
  match if K.isAppOfArity ``ZMod 1 then K.appArg!.consumeMData.nat? else none with
  | some p => if p < 2 then id else QMatrix.residue p
  | none => id

/-- The rows of a matrix literal `!![…]` whose entries are rational numerals. The numerals are read
without the entry ring. -/
def matrixLiteral? (e : Expr) : MetaM (Option QMatrix) := do
  let e := e.consumeMData
  -- `Matrix.of v` is a coercion of the equivalence `Matrix.of` applied to `v`.
  let v := if e.isAppOfArity ``DFunLike.coe 6 then e.appArg! else e
  let some rows := Tactic.RealExpression.vectorEntries? v | return none
  let mut out : QMatrix := #[]
  for row in rows do
    let some entries := Tactic.RealExpression.vectorEntries? row | return none
    let mut values : Array ℚ := #[]
    for entry in entries do
      let some q ← Tactic.Classify.rationalLiteral? entry | return none
      values := values.push q
    out := out.push values
  if out.isEmpty || !(out.all (·.size == out[0]!.size)) then return none
  return some out

/-- As `matrixLiteral?`, also for a numeral `k`, such as `0` or `1`, which is the matrix of size `n`
with `k` on the diagonal. -/
def matrixValue? (n : Nat) (e : Expr) : MetaM (Option QMatrix) :=
  match e.consumeMData.nat? with
  | some k => pure (some ((QMatrix.identity n).map (·.map (k * ·))))
  | none => matrixLiteral? e

/-- The value of a closed natural-number term built from numerals with `+`, `-`, `*`, `/`, `%`
and `^` (powers below `2 ^ 100000`). -/
partial def natValue? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := e.nat? then return some n
  if let some n := e.rawNatLit? then return some n
  let binary (a b : Expr) (f : Nat → Nat → Option Nat) : MetaM (Option Nat) := do
    let (some x, some y) := (← natValue? a, ← natValue? b) | return none
    return f x y
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => binary a b fun x y ↦ some (x + y)
  | HSub.hSub _ _ _ _ a b => binary a b fun x y ↦ some (x - y)
  | HMul.hMul _ _ _ _ a b => binary a b fun x y ↦ some (x * y)
  | HDiv.hDiv _ _ _ _ a b => binary a b fun x y ↦ some (x / y)
  | HMod.hMod _ _ _ _ a b => binary a b fun x y ↦ some (x % y)
  | HPow.hPow _ _ _ _ a b => binary a b fun x y ↦
      if x ≤ 1 || y * (Nat.log2 x + 1) < 100000 then some (x ^ y) else none
  | _ => return none

/-- The value of an integer literal of any type: a numeral, a negation, or the cast of an integer
literal or of a closed natural-number term as `natValue?` reads it. -/
partial def intLiteral? (e : Expr) : MetaM (Option Int) := do
  let e := e.consumeMData
  if let some n := e.nat? then return some n
  match_expr e with
  | Neg.neg _ _ a => return (← intLiteral? a).map (- ·)
  | Int.cast _ _ a => intLiteral? a
  | IntCast.intCast _ _ a => intLiteral? a
  | Nat.cast _ _ a => return (← natValue? a).map fun n ↦ (n : Int)
  | NatCast.natCast _ _ a => return (← natValue? a).map fun n ↦ (n : Int)
  | _ => return none

/-! ## Closing -/

/-- Run `tactic` on the main goal, which it must close. -/
def closeWith (description : String) (tactic : TSyntax `tactic) : TacticM Unit := do
  let goal ← getMainGoal
  let remaining ←
    try
      CAS.Tactic.KernelReadBack.withSuppressedMessagesMeta <|
        CAS.Tactic.KernelReadBack.runTacticOnGoal goal tactic
    catch error => throwError "cas {description}: {error.toMessageData}"
  unless remaining.isEmpty do throwError "cas {description}: goals remain"
  replaceMainGoal []

/-- Close the main goal with a proof term. -/
def closeWithTerm (proof : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  unless ← Elaboration.DefEq.agree (← goal.getType) (← inferType proof) do
    throwError "cas: internal error: the proof does not have the goal's type"
  goal.assign proof
  replaceMainGoal []

/-- The tactic proving `v ≠ w` for closed numerals. -/
def distinctNumbers : TermElabM (TSyntax `tactic) :=
  `(tactic| first | decide +kernel | norm_num)

/-- The tactic proving `v ≠ w` for the different polynomials `p`, `q` of `ℚ[X]` that `v` and `w`
denote, by their values at a natural number where they differ. -/
def distinctPolynomials (p q : Dense) : TermElabM (TSyntax `tactic) := do
  let difference := Dense.sub p q
  let points := List.range (difference.size + 1)
  let point := (points.find? fun k : Nat ↦ difference.eval k != 0).getD 0
  `(tactic| (intro h; have h := congrArg (Polynomial.eval $(natTerm point)) h; norm_num at h))

/-- The tactic proving `v ≠ w` for the matrix literals `A`, `B` that `v` and `w` denote, by kernel
evaluation or at an entry where they differ. -/
def distinctMatrices (A B : QMatrix) : TermElabM (TSyntax `tactic) := do
  let entries := (List.range A.rows).flatMap fun i ↦ (List.range A.cols).map fun j ↦ (i, j)
  let (i, j) := (entries.find? fun (i, j) ↦ A.get i j != B.get i j).getD (0, 0)
  `(tactic| first
    | decide +kernel
    | (intro h
       have h := congrFun (congrFun h $(natTerm i)) $(natTerm j)
       norm_num at h
       done))

/-- Refute the goal `lhs = rhs` with the computed value `value` of `lhs`: `script` proves
`lhs = value` and `distinct` proves `value ≠ rhs`. When either proof fails, so does the route. -/
def refuteValue (description : String) (lhs rhs : Expr) (value : TSyntax `term)
    (script distinct : TSyntax `tactic) : TacticM Unit := do
  let (computed, different) ← try
      CAS.Tactic.KernelReadBack.withSuppressedMessagesMeta <| Term.TermElabM.run' do
        let L ← Term.exprToSyntax lhs
        let R ← Term.exprToSyntax rhs
        let computed ← elabCheckedProof description (← `($L = $value)) (← `(by $script:tactic))
        let different ← elabCheckedProof description (← `($value ≠ $R)) (← `(by $distinct:tactic))
        return (computed, different)
    catch error => throwError "cas {description}: a computation gives another value than the \
      stated one, without a proof that the goal is false\n{error.toMessageData}"
  refute description (← getMainTarget) (← mkAppM ``ne_of_eq_of_ne #[computed, different]) computed

/-- Polynomial goals in `ℚ[X]`. -/
def closePolynomial (lhs rhs : Expr) : TacticM Bool := do
  let identity ← polynomialIdentityTactic
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``GCDMonoid.gcd 5 || lhs.isAppOfArity ``GCDMonoid.lcm 5 then
    let P := lhs.getArg! 3
    let Q := lhs.getArg! 4
    unless ← isRatPolynomial (← inferType P) do return false
    let (some p, some q) := (← qPolynomial? P, ← qPolynomial? Q) | return false
    let PT ← Term.exprToSyntax P
    let QT ← Term.exprToSyntax Q
    let isGcd := lhs.isAppOfArity ``GCDMonoid.gcd 5
    if isGcd && Dense.isZero p && Dense.isZero q then return false
    if !isGcd && (Dense.isZero p || Dense.isZero q) then return false
    let (value, G, script) ← if isGcd then Algebra.gcdProof PT QT p q
      else Algebra.lcmProof PT QT p q
    if let some stated ← qPolynomial? rhs then
      unless Dense.trim stated == Dense.trim value do
        refuteValue "polynomial gcd" lhs rhs G script (← distinctPolynomials value stated)
    let statement ← if isGcd then `(gcd $PT $QT = $G) else `(lcm $PT $QT = $G)
    closeWith "polynomial gcd" (← `(tactic| (
      obtain h : $statement := by $script:tactic
      exact h.trans (by $identity:tactic))))
    return true
  if lhs.isAppOfArity ``HDiv.hDiv 6 || lhs.isAppOfArity ``HMod.hMod 6 then
    let P := lhs.getArg! 4
    let Q := lhs.getArg! 5
    unless ← isRatPolynomial (← inferType P) do return false
    let (some p, some q) := (← qPolynomial? P, ← qPolynomial? Q) | return false
    if Dense.isZero q then return false
    let PT ← Term.exprToSyntax P
    let QT ← Term.exprToSyntax Q
    let (s, r, S, R, script) ← Algebra.divisionProof PT QT p q
    let (value, V, part) ← if lhs.isAppOfArity ``HDiv.hDiv 6 then pure (s, S, ← `(term| h.1))
      else pure (r, R, ← `(term| h.2))
    let fact ← `(tactic| obtain h : $PT / $QT = $S ∧ $PT % $QT = $R := by $script:tactic)
    if let some stated ← qPolynomial? rhs then
      unless Dense.trim stated == Dense.trim value do
        refuteValue "polynomial division" lhs rhs V (← `(tactic| ($fact:tactic; exact $part)))
          (← distinctPolynomials value stated)
    closeWith "polynomial division" (← `(tactic| (
      $fact:tactic
      exact ($part).trans (by $identity:tactic))))
    return true
  let isCoeff := CAS.Tactic.CommandShapes.isPolynomialCoeff lhs
  if isCoeff || lhs.isAppOfArity ``Polynomial.natDegree 3 then
    let P := if isCoeff then (lhs.getArg! 4).consumeMData.appArg! else lhs.getArg! 2
    unless ← isRatPolynomial (← inferType P) do return false
    let some p ← qPolynomial? P | return false
    let p := Dense.trim p
    let PT ← Term.exprToSyntax P
    let E ← Algebra.expandedPolynomialTerm (n := 1) (fun _ ↦ ⟨mkIdent `X⟩) false 0
      (Algebra.ofDense (0 : Fin 1) p)
    let rewrite ← `(tactic| rw [show $PT = $E by $identity:tactic])
    let finish ← if isCoeff then
        `(tactic| first
          | (simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_zero]; norm_num)
          | simp)
      else `(tactic| compute_degree!)
    let script ← `(tactic| ($rewrite:tactic; $finish:tactic))
    if isCoeff then
      if let (some k, some stated) := (← natValue? lhs.appArg!,
          ← Tactic.Classify.rationalLiteral? rhs) then
        let value := p.getD k 0
        unless value = stated do
          refuteValue "polynomial coefficient" lhs rhs (← ratTerm value) script
            (← distinctNumbers)
    else if let some stated ← natValue? rhs then
      let value := p.size - 1
      unless value = stated do
        refuteValue "polynomial degree" lhs rhs (natTerm value) script (← distinctNumbers)
    closeWith "polynomial coefficient" script
    return true
  return false

/-- Goals `A⁻¹ = B` for matrix literals over a commutative ring `K`. We try the stated `B` first,
and then refute it with the inverse that the elimination gives, or with `0`, Mathlib's inverse of a
matrix whose determinant is not a unit. -/
def closeInverse (K lhs rhs : Expr) (A B : QMatrix) : TacticM Unit := do
  let reduce := reduction K
  let zero : QMatrix := A.map (·.map fun _ ↦ 0)
  let stated : QMatrix := B.map (·.map reduce)
  let failure ← try
      closeWith "matrix inverse" (← LinearAlgebra.inverseTactic (singular := stated == zero))
      return
    catch error => pure error
  let KT ← Term.exprToSyntax K
  for (value, singular) in ((A.inverse? reduce).map (·, false)).toArray.push (zero, true) do
    if value == stated then continue
    let saved ← Tactic.saveState
    try
      refuteValue "matrix inverse" lhs rhs (← matrixTermOver value KT)
        (← LinearAlgebra.inverseTactic singular) (← distinctMatrices value stated)
    catch error =>
      if CAS.Tactic.CommandShapes.isRefutation error then throw error
      saved.restore
  throw failure

/-- Goals `A⁻¹ = B`, `A.rank = r` and `A.charpoly = p` for matrix literals with rational entries. -/
def closeMatrix (lhs rhs : Expr) : TacticM Bool := do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``Inv.inv 3 then
    let some K ← entryRing? (lhs.getArg! 0) | return false
    let some A ← matrixLiteral? lhs.appArg! | return false
    unless A.rows = A.cols do return false
    let some B ← matrixValue? A.rows rhs | return false
    closeInverse K lhs rhs A B
    return true
  if lhs.isAppOf ``Matrix.rank then
    let At := lhs.appArg!
    let some K ← entryRing? (← inferType At) | return false
    let some A ← matrixLiteral? At | return false
    let some stated ← natValue? rhs | return false
    let (r, script) ← LinearAlgebra.rankProof A (← Term.exprToSyntax K) (reduction K)
    unless r = stated do
      refuteValue "matrix rank" lhs rhs (natTerm r) script (← distinctNumbers)
    closeWith "matrix rank" script
    return true
  if lhs.isAppOf ``Matrix.charpoly then
    let At := lhs.appArg!
    let some K ← entryRing? (← inferType At) | return false
    unless ← Elaboration.DefEq.agree K (mkConst ``Rat) do return false
    let some A ← matrixLiteral? At | return false
    unless A.rows = A.cols do return false
    let script ← LinearAlgebra.charpolyTactic A (some (← Term.exprToSyntax At))
    if let some stated ← qPolynomial? rhs then
      let p := A.charpoly
      unless Dense.trim stated == Dense.trim p do
        refuteValue "characteristic polynomial" lhs rhs (← qPolyTerm p) script
          (← distinctPolynomials p stated)
    closeWith "characteristic polynomial" script
    return true
  return false

/-- Refute the factorization `body` with factors written out by a proof of its negation, which the
kernel evaluates. The message states the negation of the first false clause, or when that is the
equation `equation`, that the product `product` of the factors is `value?`. Returns when `body` is
not refuted. -/
def refuteFactors (body equation product : Expr) (value? : Option QMatrix) : TacticM Unit := do
  let prove? (statement : TSyntax `term) : TacticM (Option Expr) := do
    try CAS.Tactic.KernelReadBack.withSuppressedMessagesMeta <| Term.TermElabM.run' do
      some <$> elabCheckedProof "LU factorization" statement (← `(by decide +kernel))
    catch _ => return none
  let some negation ← prove? (← `(¬ $(← Term.exprToSyntax body))) | return
  for clause in conjuncts body do
    let some falsity ← prove? (← `(¬ $(← Term.exprToSyntax clause))) | continue
    let some value := if clause == equation then value? else none
      | refute "LU factorization" body negation falsity
    let computed? ← prove? (← `($(← Term.exprToSyntax product) =
      $(← LinearAlgebra.matrixTerm value value.rows value.cols)))
    refute "LU factorization" body negation (computed?.getD falsity)

/-- The LU and PLU factorizations of a matrix `A` over `ℚ` that
`CAS.Tactic.CommandShapes.isFactorizationStatement` recognizes, by kernel evaluation:
`A = L * U` or `σ.permMatrix ℚ * A = L * U`, either way round, with the conditions on `L` and `U`
that `#cas [luDecomposition]` states or some of them. Factors written out are checked, and refuted
by `refuteFactors`. When the permutation and both factors are quantified by `∃`, in any order, they
are those that the `#cas` modes find (`QMatrix.lu`, `QMatrix.plu`). -/
def closeLU (target : Expr) : TacticM Bool := do
  unless isFactorizationStatement target do return false
  let mut body := target
  let mut witnesses := #[]
  while body.isAppOfArity ``Exists 2 do
    witnesses := witnesses.push (← mkFreshExprMVar (body.getArg! 0))
    body := ((body.getArg! 1).beta #[witnesses.back!]).consumeMData
  let isPermuted (e : Expr) := e.isAppOfArity ``HMul.hMul 6 &&
    (e.getArg! 4).consumeMData.isAppOf ``Equiv.Perm.permMatrix
  let isFactors (e : Expr) := e.isAppOfArity ``HMul.hMul 6 && !isPermuted e
  let equation? ← (conjuncts body).findSomeM? fun e ↦ do
    let some (type, lhs, rhs) := e.eq? | return none
    let (lhs, rhs) := (lhs.consumeMData, rhs.consumeMData)
    let (left, product) := if isFactors rhs then (lhs, rhs) else (rhs, lhs)
    unless isFactors product do return none
    let_expr Matrix m _ K := ← whnfR type | return none
    unless ← Elaboration.DefEq.agree K (mkConst ``Rat) do return none
    let some n ← CAS.Tactic.KernelReadBack.finBound? m | return none
    return (← natValue? (← whnfD n)).map ((e, left, product, ·))
  let some (equation, left, product, n) := equation?
    | throwError "cas LU factorization: expected `A = L * U` or `σ.permMatrix ℚ * A = L * U` \
        for matrices over `ℚ`"
  let L := (product.getArg! 4).consumeMData
  let U := (product.getArg! 5).consumeMData
  let script ← `(tactic| first
    | decide +kernel
    | fail "evaluation did not prove the statement: a clause is false for these factors, or an \
        entry is not a rational number")
  if witnesses.isEmpty then
    let (Lv?, Uv?) := (← matrixValue? n L, ← matrixValue? n U)
    try closeWith "LU factorization" script
    catch error =>
      refuteFactors body equation product (do return (← Lv?).mul (← Uv?))
      throw error
    return true
  let pivoting := isPermuted left
  let some A ← matrixValue? n (if pivoting then left.appArg! else left)
    | throwError "cas LU factorization: the matrix is not a literal with rational entries"
  unless A.rows = A.cols do throwError "cas LU factorization: the matrix must be square"
  let (swaps, Lv, Uv) ← if pivoting then pure A.plu else match A.lu with
    | .ok factors => pure (#[], factors)
    | .error reason => throwError "cas LU factorization: {reason}"
  let mut values :=
    [(L, ← LinearAlgebra.matrixTerm Lv n n), (U, ← LinearAlgebra.matrixTerm Uv n n)]
  if pivoting then
    let σ := ((left.getArg! 4).consumeMData.getArg! 3).consumeMData
    values := (σ, ← LinearAlgebra.permTerm swaps n) :: values
  -- The quantified variables have to be exactly the permutation and the factors.
  let some terms := if values.all (witnesses.contains ·.1) then witnesses.mapM (values.lookup ·)
      else none
    | throwError "cas LU factorization: quantify the permutation, if there is one, and both \
        factors by `∃`, and nothing else, or write all of them out"
  closeWith "LU factorization" (← `(tactic| (refine ⟨$terms,*, ?_⟩; $script:tactic)))
  return true

/-- `a ^ b % m = r` for natural numbers, by repeated squaring; `a⁻¹ = b` in `ZMod m` for a unit
`a`, by `ZMod.inv_eq_of_mul_eq_one` with `a * b = 1` decided by the kernel; and `jacobiSym a n = j`
for odd `n`, by `CAS.NumberTheory.Jacobi.jacobiSym_eq_of_loop`. -/
def closeNumber (target : Expr) : TacticM Bool := do
  let target := target.consumeMData
  let some (_, lhs, rhs) := target.eq? | return false
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``Inv.inv 3 && (lhs.getArg! 0).consumeMData.isAppOfArity ``ZMod 1 then
    let (some m, some a, some b) := (← natValue? (lhs.getArg! 0).consumeMData.appArg!,
        ← intLiteral? lhs.appArg!, ← intLiteral? rhs)
      | return false
    let (g, s, _) := NumberTheory.extendedGcd (a % m).toNat m
    -- Mathlib's inverse of a non-unit is not `0` in general; such goals are left to other routes.
    if m < 2 ∨ g ≠ 1 then return false
    let r := (s % m).toNat
    let script ← `(tactic| exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide +kernel))
    unless (b % m).toNat = r do
      refuteValue "modular inverse" lhs rhs (natTerm r) script (← distinctNumbers)
    closeWith "modular inverse" script
    return true
  if lhs.isAppOfArity ``jacobiSym 2 then
    let (some a, some n, some stated) := (← intLiteral? (lhs.getArg! 0),
        ← natValue? (lhs.getArg! 1), ← intLiteral? rhs)
      | return false
    unless n % 2 = 1 do return false
    -- The fuel `2 (log₂ (a % n) + log₂ n) + 4` is more than the loop uses, as for the call.
    let residue := (a % n).toNat
    let fuel := 2 * (Nat.log2 residue + Nat.log2 n) + 4
    let some j := CAS.NumberTheory.Jacobi.loop fuel residue n | return false
    let script ← `(tactic|
      exact CAS.NumberTheory.Jacobi.jacobiSym_eq_of_loop $(natTerm fuel) (by decide +kernel)
        (by decide +kernel))
    unless j = stated do
      refuteValue "Jacobi symbol" lhs rhs (← ratSyntax j) script (← distinctNumbers)
    closeWith "Jacobi symbol" script
    return true
  if CAS.Tactic.CommandShapes.isModularPower lhs &&
      (← Elaboration.DefEq.agree (← inferType lhs) (mkConst ``Nat)) then
    let power := (lhs.getArg! 4).consumeMData
    let (some a, some b, some m, some r) := (← natValue? (power.getArg! 4),
        ← natValue? (power.getArg! 5), ← natValue? (lhs.getArg! 5), ← natValue? rhs)
      | return false
    if m = 0 then return false
    let (value, proof) := NumberTheory.powModProof a b m
    -- The proof that the power is `result`, which denotes `value`.
    let equal (n : Nat) : MetaM Expr := mkEqRefl (raw n)
    let term (result : Expr) : MetaM Expr := do
      return mkAppN (mkConst ``CAS.NumberTheory.pow_mod_eq_of_eq)
        #[power.getArg! 4, power.getArg! 5, lhs.getArg! 5, result, raw a, raw b, raw m, raw value,
          ← equal a, ← equal b, ← equal m, ← equal value, proof]
    unless value = r do
      let script ← `(tactic| exact $(← Term.exprToSyntax (← term (mkNatLit value))))
      refuteValue "modular power" lhs rhs (natTerm value) script (← distinctNumbers)
    closeWithTerm (← term rhs)
    return true
  return false

/-- Finite sums and products of `Finset.range n` or `Finset.Icc a n`, `a ≤ 1`, by induction on a
variable upper bound `n`. -/
def closeSumOrProduct (target : Expr) : TacticM Bool := do
  let target := target.consumeMData
  let (quantified, body) := match target with
    | .forallE _ _ body _ => (true, body)
    | _ => (false, target)
  let some (_, lhs, _) := body.eq? | return false
  let lhs := lhs.consumeMData
  unless lhs.isAppOfArity ``Finset.sum 5 || lhs.isAppOfArity ``Finset.prod 5 do return false
  let set := (lhs.getArg! 3).consumeMData
  let isRange := set.isAppOfArity ``Finset.range 1
  let isIcc := set.isAppOfArity ``Finset.Icc 5
  unless isRange || isIcc do return false
  let n := mkIdent `n
  let m := mkIdent `m
  let ih := mkIdent `ih
  -- The bound is `n` or `n + c` for a numeral `c`, where `n` is the quantified variable or a
  -- local variable, on which the induction runs.
  let bound := set.appArg!.consumeMData
  let base := match_expr bound with
    | HAdd.hAdd _ _ _ _ a c => if c.nat?.isSome then a.consumeMData else bound
    | _ => bound
  let intro ← if quantified then
      unless base == mkBVar 0 do return false
      `(tactic| intro $n:ident)
    else match base with
      | .fvar id => do
          let name := (← id.getDecl).userName
          `(tactic| (revert $(mkIdent name):ident; intro $n:ident))
      | _ => return false
  let isSum := lhs.isAppOfArity ``Finset.sum 5
  let stepLemma ← if isSum then
      (if isRange then `(Lean.Parser.Tactic.rwRule| Finset.sum_range_succ)
        else `(Lean.Parser.Tactic.rwRule| Finset.sum_Icc_succ_top (by omega)))
    else
      (if isRange then `(Lean.Parser.Tactic.rwRule| Finset.prod_range_succ)
        else `(Lean.Parser.Tactic.rwRule| Finset.prod_Icc_succ_top (by omega)))
  closeWith "finite sum or product by induction" (← `(tactic| (
    $intro:tactic
    induction $n:ident with
    | zero => first | simp | norm_num [Finset.Icc_self] | cas_rfl
    | succ $m:ident $ih:ident =>
        rw [$stepLemma, $ih:ident]
        (try simp only [Nat.factorial_succ])
        push_cast
        first | ring1 | (field_simp; done) | (field_simp; ring1))))
  return true

/-- `Real.Gamma q = v` at an integer or half-integer `q`, with the value in any form that `ring1`,
`norm_num` or `linarith` identifies with the computed `v` or `v * √π`. -/
def closeGamma (lhs : Expr) : TacticM Bool := do
  let lhs := lhs.consumeMData
  unless lhs.isAppOfArity ``Real.Gamma 1 do return false
  let some q ← Tactic.Classify.rationalLiteral? lhs.appArg! | return false
  let fact := mkIdent `hΓ
  let pole := q.den = 1 && q ≤ 0
  let (value, script) ← if pole then
      let n : TSyntax `term := ⟨Syntax.mkNumLit (toString q.num.natAbs)⟩
      pure ("0", ← `(tactic|
        (have $fact:ident := Real.Gamma_neg_nat_eq_zero $n; norm_num at $fact:ident)))
    else
      let some (v, radical) := Gamma.value? q | return false
      let some script ← Gamma.factScript q fact | return false
      pure (Gamma.valueText v radical, script)
  try
    closeWith "Gamma value" (← `(tactic| (
      $script:tactic
      first
        | cas_staged exact $fact:ident
        | (rw [$fact:ident]; ring1)
        | (rw [$fact:ident]; norm_num)
        | linarith [$fact:ident])))
  catch _ =>
    throwError "cas: Γ({q}) is {value}{if pole then " in Mathlib (a pole)" else ""}; the stated \
      value is not identified with it"
  return true

/-- Close a goal of the algebra fragment with its computed side on the left. -/
def closeOriented : TacticM Unit := withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if ← closeNumber target then return
  if ← closeSumOrProduct target then return
  if ← closeLU target then return
  let some (_, lhs, rhs) := target.eq? | throwError "cas: no algebra command states this goal"
  if ← closePolynomial lhs rhs then return
  if ← closeMatrix lhs rhs then return
  if ← closeGamma lhs then return
  -- Other equations between closed matrix expressions.
  let type ← inferType lhs
  if !target.hasFVar && !target.hasMVar && (type.isAppOf ``Matrix ||
      (← whnfR type).isForall) then
    closeWith "matrix equation" (← LinearAlgebra.literalEquation)
    return
  throwError "cas: no algebra command states this goal"

/-- Close a goal recognized by `CAS.Tactic.CommandShapes.isAlgebraStatement`; an equation stated
with the computed side on the right is reversed first. -/
def close : TacticM Unit := do
  let target ← withMainContext do return (← instantiateMVars (← getMainTarget)).consumeMData
  if let some (_, lhs, rhs) := target.eq? then
    if !isAlgebraSide lhs && isAlgebraSide rhs then
      let reversed ← withMainContext do
        (← getMainGoal).apply (← mkAppOptM ``Eq.symm #[none, some rhs, some lhs])
      let [goal] := reversed | throwError "cas: could not reverse the equation"
      replaceMainGoal [goal]
  closeOriented

end CAS.Command.AlgebraGoals
