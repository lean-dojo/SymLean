/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.Matrix.LeVerrier
public import CAS.Command.Admission
public import CAS.Command.Headline
public import CAS.Command.Ideal
public import CAS.Command.LinearAlgebra.NumericSolve
public import CAS.Command.ParamEquations
public import CAS.Polynomial.RouthTable
public import CAS.Polynomial.Sparse.Combination
public meta import CAS.Analysis.Matrix.LeVerrier
public meta import CAS.Command.Admission
public meta import CAS.Command.Ideal
public meta import CAS.Command.LinearAlgebra.NumericSolve
public meta import CAS.Polynomial.RouthTable
public meta import CAS.Polynomial.Sparse.MultivariateGcd
public meta import CAS.Expr.Substitution

/-!
# Stability of polynomials and matrices: `#cas [stable s]` and `#cas [schurStable z]`

`#cas [stable s] (p)` decides when every complex root of a polynomial `p` in `s` has negative real
part, by Routh's table, and `#cas [schurStable z] (p)` when every root lies in the open unit disc.
Without a variable, `#cas [stable] A` and `#cas [schurStable] A` do the same for the eigenvalues of
a square matrix `A`, from its characteristic polynomial (`CAS.LinearAlgebra.LeVerrier`).
The coefficients are polynomials in real parameters with rational coefficients, or in any other
real terms, such as `cos θ` or `π`, and the answer is an equivalent condition on them:

`∀ K : ℝ, (∀ s : ℂ, s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0 → s.re < 0) ↔ 0 < K ∧ K < 6`.

Without parameters the answer is a yes or a no: every root is in the region, or some root is not.
Assumptions `0 < m` on the parameters follow the variable, as in `#cas [stable s, m > 0]`. When
the sign of the leading coefficient is not known, the theorem assumes that it is positive, and the
report says so.

## Main definitions

* `Roots`: an equation or the spectrum of a matrix.
* `solve`: the condition for all roots to be in a region and its proof, from positive facts. The
  command and the route of `cas` (`CAS.Command.StabilityGoals`) both call it.
* `simplifyConditions`: the conditions of the table as bounds on single parameters where they are
  affine in one, the strongest of each kind.

## Implementation notes

`readPolynomial` reads the sides of the equation, or each entry of the matrix, as a polynomial in
the variable and in atoms, the maximal real subterms that are not sums, products, numeric
quotients or powers. The atoms that
`positivity` proves positive join the assumptions, and the search divides the rows of the table by
all of them. The search (`routhSteps`, `schurSteps`) runs in compiled code and the kernel evaluates
`stabilityCertified` once on its steps. `ring1` identifies the polynomial with the coefficients of
the certificate, and `linarith` the printed conditions with those of the table, since each is an
affine consequence of the others and of the assumptions.

## References

* Edward J. Routh, *A Treatise on the Stability of a Given State of Motion*, Macmillan (1877),
  <https://archive.org/details/treatiseonstabil00routuoft>. The table; the theorem and further
  references are in `CAS/Polynomial/Hurwitz.lean`.
-/

@[expose] public section

namespace CAS.Command.Stability

/-- A root condition from an identity: when `d = c * (l - r)` with `c ≠ 0`, `d = 0` says `l = r`. -/
theorem eq_zero_iff_of_eq_mul_sub {d c l r : ℂ} (hc : c ≠ 0) (h : d = c * (l - r)) :
    d = 0 ↔ l = r := by
  rw [h, mul_eq_zero, or_iff_right hc, sub_eq_zero]

end CAS.Command.Stability

end

public meta section

namespace CAS.Command.Stability

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Tactic CAS.Tactic.Explanation
open CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)

/-! ## Reading the polynomial -/

/-- Read `e`, of type `ℂ` or `ℝ`, as a polynomial in the variable `s`, the coordinate `0`, and in
real atoms, the coordinates `i + 1` for the positions `i` in the state. Sums, differences, products,
negations, natural powers, quotients and the cast of a real number to `ℂ` are read, any other real
term is an atom, and a complex term that is none of these is refused. -/
partial def readPolynomial (s : Lean.Expr) (e : Lean.Expr) :
    StateRefT (Array Lean.Expr) MetaM (Verified.Expr Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if e == s then return .var 0
  if let some k := e.nat? then return .nat k
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return .add (← readPolynomial s a) (← readPolynomial s b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return .sub (← readPolynomial s a) (← readPolynomial s b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return .mul (← readPolynomial s a) (← readPolynomial s b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      return .div (← readPolynomial s a) (← readPolynomial s b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← readPolynomial s a)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some k := k.nat? then return .pow (← readPolynomial s a) k
  | (``Complex.ofReal, #[a]) => return ← readPolynomial s a
  | (``Nat.cast, #[_, _, k]) => if let some k := k.nat? then return .nat k
  | (``OfScientific.ofScientific, #[_, _, mantissa, sign, exponent]) =>
      if let (some m, some k) := (mantissa.rawNatLit? <|> mantissa.nat?,
          exponent.rawNatLit? <|> exponent.nat?) then
        return if sign.isConstOf ``Bool.true then .rat m (10 ^ k) else .nat (m * 10 ^ k)
  | _ => pure ()
  unless ← isDefEq (← inferType e) (mkConst ``Real) do
    throwError "the coefficients must be real, and {indentExpr e}\nis not a polynomial in {s} \
      with real coefficients"
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducible <| isDefEq atoms[i] e then return .var (i + 1)
  set (atoms.push e)
  return .var (atoms.size + 1)

/-! ## The certificate -/

/-- The data of a stability certificate, found by the search. -/
structure Certificate (n : Nat) where
  /-- Whether the coefficients are those of the negated polynomial. -/
  negated : Bool
  /-- The coefficients, the leading one first. -/
  coefficients : List (MvPoly n)
  /-- The leading coefficient as a positive factor of the assumptions. -/
  leading : PositiveFactor
  /-- The steps of the table. -/
  steps : List (RouthStep (MvPoly n))

/-- Search for a certificate of the polynomial with the coefficients `coefficients`, the leading one
first, where the expressions `positive` are positive. When these do not give the sign of the leading
coefficient, the failure is the polynomial that has this sign, up to a positive factor. The search
stops at the limit `maxHeartbeats`. -/
def findCertificate {n : Nat} (region : StabilityRegion) (positive : List (Verified.Expr (Fin n)))
    (coefficients : List (MvPoly n)) : MetaM (Except (MvPoly n) (Certificate n)) := do
  let known := positive.map fun expr ↦ (mvPolyOf? expr).getD []
  let (quotients, leading) := dividePositive known [coefficients.headD []]
  let quotient := quotients.headD []
  let some sign := mvConstant? quotient | return .error quotient
  let negated := decide (sign < 0)
  let coefficients := if negated then coefficients.map mvNeg else coefficients
  let check := checkSystem "the stability test"
  let steps ← match region with
    | .leftHalfPlane =>
        routhSteps check coefficients.length known (coefficients.headD []) coefficients.tail
    | .unitDisc => schurSteps check known coefficients
  return .ok { negated, coefficients, leading, steps }

/-- The type of the expressions in `n` variables. -/
def expressionType (n : Nat) : Lean.Expr :=
  mkApp (mkConst ``Verified.Expr [.zero]) (quotedVariableType n)

/-- The test `fun f ↦ vanishesAt f es` as a closed term, with exponents for which every identity of
`check` passes it. The error names `what`, the subject of the check. -/
def quoteZeroTest {n : Nat} (what : String) (check : (Verified.Expr (Fin n) → Bool) → Bool) :
    MetaM Lean.Expr := do
  let some es := commonExponents check | throwError "internal error: no integer point for {what}"
  withLocalDeclD `f (expressionType n) fun f ↦ do
    mkLambdaFVars #[f] (mkApp3 (mkConst ``vanishesAt) (mkNatLit n) f (toExpr es))

/-- A positive factor as a closed term. -/
def quoteFactor (f : PositiveFactor) : Lean.Expr :=
  mkApp2 (mkConst ``PositiveFactor.mk) (toExpr f.scale) (toExpr f.positions)

/-- A step of the table as a closed term. -/
def quoteStep {n : Nat} (step : RouthStep (Verified.Expr (Fin n))) : MetaM Lean.Expr := do
  return mkApp5 (mkConst ``RouthStep.mk) (expressionType n) (← quoteVerifiedExpr step.condition)
    (quoteFactor step.conditionFactor) (← quoteVerifiedList n step.row)
    (quoteFactor step.rowFactor)

/-- The name of a region as a constant. -/
def quoteRegion : StabilityRegion → Lean.Expr
  | .leftHalfPlane => mkConst ``StabilityRegion.leftHalfPlane
  | .unitDisc => mkConst ``StabilityRegion.unitDisc

/-! ## The printed conditions -/

/-- A condition on the atoms, as it is printed. -/
inductive Condition (n : Nat) where
  /-- The lower bound `value < xᵢ`. -/
  | lower (i : Fin n) (value : ℚ)
  /-- The upper bound `xᵢ < value`. -/
  | upper (i : Fin n) (value : ℚ)
  /-- `0 < p`, printed with the negative terms of `p` moved to the left. -/
  | positive (p : MvPoly n)

/-- `0 < p` as a bound on one coordinate, when `p` is affine in one coordinate. -/
def Condition.ofPoly {n : Nat} (p : MvPoly n) : Condition n :=
  let p := mvNormalize p
  let linear := p.filter fun t ↦ mvTotalDegree t.2 != 0
  match linear with
  | [(c, m)] =>
      if mvTotalDegree m = 1 then
        match (List.finRange n).find? (m · = 1) with
        | some i =>
            let constant := (p.find? fun t ↦ mvTotalDegree t.2 == 0).elim 0 (·.1)
            if 0 < c then .lower i (-constant / c) else .upper i (constant / -c)
        | none => .positive p
      else .positive p
  | _ => .positive p

/-- The conditions `0 < p` for the polynomials `ps`, where the polynomials `known` are positive, or
`none` when they cannot hold together. A constant and a condition that is one of the assumptions
are dropped, and of the bounds on one coordinate the strongest of each side is kept, unless an
assumption is as strong. The result is not trusted: `linarith` proves the equivalence. -/
def simplifyConditions {n : Nat} (known ps : List (MvPoly n)) : Option (List (Condition n)) := do
  if ps.any isNonpositive then none
  let ps := ps.filter fun p ↦ (mvConstant? (mvNormalize p)).isNone
  let bounds := ps.map Condition.ofPoly
  let assumed := known.map Condition.ofPoly
  let lower (i : Fin n) (cs : List (Condition n)) : Option ℚ :=
    (cs.filterMap fun | .lower j q => if i = j then some q else none | _ => none).max?
  let upper (i : Fin n) (cs : List (Condition n)) : Option ℚ :=
    (cs.filterMap fun | .upper j q => if i = j then some q else none | _ => none).min?
  let mut result : List (Condition n) := []
  for i in List.finRange n do
    let all := bounds ++ assumed
    if let (some lo, some hi) := (lower i all, upper i all) then
      if hi ≤ lo then none
    if let some lo := lower i bounds then
      unless (lower i assumed).any (lo ≤ ·) do result := result ++ [.lower i lo]
    if let some hi := upper i bounds then
      unless (upper i assumed).any (· ≤ hi) do result := result ++ [.upper i hi]
  let mut seen := known
  for p in ps do
    if let .positive p := Condition.ofPoly p then
      unless seen.any (polyEq p) do
        seen := p :: seen
        result := result ++ [.positive p]
  return result

/-- A rational number as a real term. -/
def rationalTerm (q : ℚ) : MetaM Lean.Expr := do
  let numerator ← realNumeral q.num.natAbs
  let magnitude ← if q.den = 1 then pure numerator
    else mkAppM ``HDiv.hDiv #[numerator, ← realNumeral q.den]
  if q < 0 then mkAppM ``Neg.neg #[magnitude] else pure magnitude

/-- A sum of terms with positive coefficients as a real term over `values`, `0` for none. The
coordinate `0` is the last factor of a term. -/
def sumTerm {n : Nat} (values : Array Lean.Expr) (p : MvPoly n) : MetaM Lean.Expr := do
  let terms ← p.mapM fun (c, m) ↦ do
    let factors ← ((List.finRange n).rotateLeft 1).filterMapM fun i ↦ do
      if m i = 0 then return none
      if m i = 1 then return some values[i.val]!
      return some (← mkAppM ``HPow.hPow #[values[i.val]!, mkNatLit (m i)])
    let factors ← if c = 1 && !factors.isEmpty then pure factors
      else pure ((← rationalTerm c) :: factors)
    factors.tail.foldlM (fun product factor ↦ mkAppM ``HMul.hMul #[product, factor])
      factors.head!
  match terms with
  | [] => realNumeral 0
  | first :: rest => rest.foldlM (fun sum term ↦ mkAppM ``HAdd.hAdd #[sum, term]) first

/-- A polynomial as a real term over `values`, with its terms in their order. -/
def signedTerm {n : Nat} (values : Array Lean.Expr) (p : MvPoly n) : MetaM Lean.Expr := do
  match mvNormalize p with
  | [] => realNumeral 0
  | (c, m) :: rest => do
      let term (c : ℚ) (m : MvMonomial n) := sumTerm values [(|c|, m)]
      let first ← term c m
      let first ← if c < 0 then mkAppM ``Neg.neg #[first] else pure first
      rest.foldlM (init := first) fun sum (c, m) ↦ do
        mkAppM (if c < 0 then ``HSub.hSub else ``HAdd.hAdd) #[sum, ← term c m]

/-- A condition as a proposition about `values`, the real terms of the coordinates. -/
def Condition.toProp {n : Nat} (values : Array Lean.Expr) : Condition n → MetaM Lean.Expr
  | .lower i q => do mkAppM ``LT.lt #[← rationalTerm q, values[i.val]!]
  | .upper i q => do mkAppM ``LT.lt #[values[i.val]!, ← rationalTerm q]
  | .positive p => do
      let p := mvNormalize p
      mkAppM ``LT.lt #[← sumTerm values (mvNeg (p.filter (·.1 < 0))),
        ← sumTerm values (p.filter (0 < ·.1))]

/-! ## The solution -/

/-- Unfold the evaluation of reflected polynomials at a vector literal. -/
private def unfoldEvaluation : MetaM (TSyntax `tactic) :=
  `(tactic| simp only [List.Forall, List.map, List.length, CAS.Polynomial.descEval,
    Verified.Expr.eval, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_neg,
    Int.cast_zero, Int.cast_one])

/-- Prove `goal` with the propositions `facts`, given by their proofs, as hypotheses. A proof with
unassigned metavariables is a failure. -/
def proveFrom (facts : Array Lean.Expr) (goal : Lean.Expr) (tactic : TSyntax `tactic)
    (failure : MessageData) : MetaM Lean.Expr := do
  let proof ← mkFreshExprSyntheticOpaqueMVar goal
  let mut mvarId := proof.mvarId!
  for fact in facts do
    let (_, next) ← (← mvarId.assert `h (← inferType fact) fact).intro1
    mvarId := next
  let remaining ← try KernelReadBack.withSuppressedMessagesMeta <|
      KernelReadBack.runTacticOnGoal mvarId tactic
    catch error => throwError "{failure}{indentD error.toMessageData}"
  let proof ← instantiateMVars proof
  unless remaining.isEmpty && !proof.hasExprMVar do throwError failure
  return proof

/-- The proof of `goal` that `tactic` finds from the local context and `facts`, or `none`. -/
def prove? (goal : Lean.Expr) (tactic : TSyntax `tactic) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  let saved ← saveState
  try some <$> proveFrom facts goal tactic "a tactic step failed"
  catch _ =>
    saved.restore
    return none

/-- Whether an arithmetic check finds a contradiction in the hypotheses of the local context, by
linear and some nonlinear arithmetic, or from `a ≠ b` with a proof of `a = b`. It does not find
every contradiction: `1 < r` and `r < sin r` need a bound of the sine. -/
def hypothesesContradict : MetaM Bool := do
  let hypotheses ← (← getLocalHyps).filterM fun h ↦ do isProp (← inferType h)
  if hypotheses.isEmpty then return false
  -- The last tactic is for casts of natural numbers.
  if (← prove? (mkConst ``False) (← `(tactic|
      first | linarith | nlinarith | (norm_cast at *; omega)))).isSome then
    return true
  hypotheses.anyM fun h ↦ do
    let (``Ne, #[_, a, b]) := (← instantiateMVars (← inferType h)).getAppFnArgs | return false
    return (← prove? (← mkEq a b) (← `(tactic| first | (norm_num; done) | linarith))).isSome

/-- Refuse hypotheses in which `hypothesesContradict` finds a contradiction. A theorem with
contradictory hypotheses says nothing. -/
def refuseContradiction : MetaM Unit := do
  if ← hypothesesContradict then
    let hypotheses ← (← getLocalHyps).filterM fun h ↦ do isProp (← inferType h)
    let texts ← hypotheses.mapM fun h ↦ do renderProp (← inferType h)
    throwError "the conditions contradict each other: {", ".intercalate texts.toList}"

/-- What the roots are those of. -/
inductive Roots where
  /-- The equation `lhs s = rhs s`, with its sides given as functions `ℂ → ℂ`. -/
  | equation (lhs rhs : Lean.Expr)
  /-- The spectrum of a matrix of size `size` over `ℂ`. -/
  | spectrum (matrix : Lean.Expr) (size : Nat)

/-- The name of the root in the theorem. -/
def Roots.name : Roots → Name
  | .equation lhs _ => lhs.bindingName!
  | .spectrum .. => `μ

/-- The proposition that `s` is a root. -/
def Roots.contains (roots : Roots) (s : Lean.Expr) : MetaM Lean.Expr :=
  match roots with
  | .equation lhs rhs => mkEq (lhs.beta #[s]) (rhs.beta #[s])
  | .spectrum matrix _ => do
      mkAppM ``Membership.mem #[← mkAppM ``_root_.spectrum #[mkConst ``Complex, matrix], s]

/-- The rules that give an entry of a matrix literal, or of its image under a map. -/
private def entryRules : List Name :=
  [``Matrix.of_apply, ``Matrix.map_apply, ``Matrix.cons_val', ``Matrix.cons_val_zero,
    ``Matrix.cons_val_one, ``Matrix.cons_val_fin_one, ``Complex.ofRealHom_eq_coe]

/-- The entries of a square matrix over `ℂ`, each simplified to a term without the matrix. -/
private def matrixEntries (matrix : Lean.Expr) (size : Nat) :
    MetaM (Array (Array Lean.Expr)) := do
  let theorems ← entryRules.foldlM (fun (theorems : SimpTheorems) name ↦ theorems.addConst name) {}
  let context ← Simp.mkContext (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let simprocs := #[← Simp.getSimprocs]
  let index (k : Nat) : MetaM Lean.Expr := do
    mkNumeral (mkApp (mkConst ``Fin) (mkNatLit size)) k
  (Array.range size).mapM fun i ↦ (Array.range size).mapM fun j ↦ do
    let entry := (mkApp2 matrix (← index i) (← index j)).headBeta
    return (← simp entry context simprocs).1.expr

/-- The condition for every root to be in the region, with its proof. -/
structure Solution where
  /-- The conditions, whose conjunction is equivalent, or `none` when they cannot hold. -/
  conditions : Option (List Lean.Expr)
  /-- The conjunction of the conditions, `True` for none, and `False` when they cannot hold. -/
  condition : Lean.Expr
  /-- A proof of `(∀ s, s is a root → region.Contains s) ↔ condition`. -/
  proof : Lean.Expr
  /-- The degree of the polynomial. -/
  degree : Nat
  /-- The polynomial in expanded form, as a function of a real variable, for the report. -/
  polynomial : Lean.Expr
  /-- The conditions of the table before their simplification. -/
  table : List Lean.Expr
  /-- A sufficient condition for a root beyond the closed region, `none` when there is none, and a
  proof that it implies `∃ s, s is a root ∧ region.Beyond s`. It is found only on request. -/
  beyond? : Option (Lean.Expr × Lean.Expr) := none

/-- The outcome of `solve`. -/
inductive Outcome where
  /-- The answer. -/
  | solved (solution : Solution)
  /-- The sign of the leading coefficient is that of this real term, which the assumptions do not
  give, up to a positive factor. The proposition says that it is positive. -/
  | leadingSign (positive : Lean.Expr)

/-- The input as reflected polynomials: the coordinate `0` is the variable of an equation. -/
private inductive Reading where
  /-- The difference of the sides of an equation. -/
  | equation (difference : Verified.Expr Nat)
  /-- The entries of a matrix. -/
  | spectrum (entries : Array (Array (Verified.Expr Nat)))

/-- The largest total degree of an equation, or of an entry of a matrix, before it is expanded. -/
def maxDegree : Nat := 32

/-- The polynomial of an expression over the first `n` coordinates, after the bounds of
`CAS.Command.Admission` on its powers, its degree and its constants. -/
private def expand (n : Nat) (expr : Verified.Expr Nat) : MetaM (Option (MvPoly n)) := do
  let expr := Ideal.overAtoms n expr
  unless Admission.powersBounded expr && (Admission.degreeBounds maxDegree expr).2.2 do
    throwError "the input has degree over {maxDegree} before it is expanded"
  unless (Admission.bitBounds expr).2 do
    throwError "the constants of the input may need more than {Admission.maxBits} bits"
  return (mvPolyOf? expr).map storeExponents

/-- The coefficients of the polynomial with the roots of the input, the leading one first, with the
steps of the characteristic polynomial for a matrix. -/
private def Reading.coefficients {n : Nat} [NeZero n] (s : Lean.Expr) : Reading →
    MetaM (List (MvPoly n) × List (MvPoly n × Array (Array (MvPoly n))))
  | .equation difference => do
      let some p ← expand n difference
        | throwError "the equation is not polynomial in {s} and its parameters: a divisor must be \
            a number, so multiply the equation by its denominators first"
      let p := mvNormalize p
      let degree := Multivariate.degreeIn 0 p
      if degree = 0 then throwError "{s} does not occur in the equation once it is expanded"
      return ((List.range (degree + 1)).reverse.map fun k ↦
        storeExponents (Multivariate.coefficientIn 0 k p), [])
  | .spectrum entries => do
      let polys? ← entries.mapM (·.mapM (expand n))
      let some polys := polys?.mapM (·.mapM id)
        | throwError "the entries must be polynomials in the parameters: a divisor must be a number"
      let check := checkSystem "the characteristic polynomial"
      let steps ← LinearAlgebra.leVerrierSteps check polys entries.size
        ((Array.range entries.size).map fun i ↦ (Array.range entries.size).map fun j ↦
          if i = j then mvPolyOne n else []) 1
      return (mvPolyOne n :: steps.map (·.1), steps)

/-- The check of the characteristic polynomial of a square matrix of polynomials. The results are
the entries as a function of the indices, and the proof of `charpolyCertified`. The coefficients are
those of the steps by `Algebra.polyDisplayExpr`. -/
def certifyCharpoly {n : Nat} (entries : Array (Array (Verified.Expr (Fin n))))
    (steps : List (MvPoly n × Array (Array (MvPoly n)))) : MetaM (Lean.Expr × Lean.Expr) := do
  let size := entries.size
  let quoteMatrix (rows : Array (Array (Verified.Expr (Fin n)))) :=
    return LinearAlgebra.matrixOf (expressionType n) size
      (← rows.mapM (·.mapM quoteVerifiedExpr))
  let function (rows : Array (Array (Verified.Expr (Fin n)))) (i j : Fin size) :=
    (rows[i]?.bind (·[j]?)).getD (.nat 0)
  let steps := steps.map fun (c, next) ↦
    (Algebra.polyDisplayExpr c, next.map (·.map Algebra.polyDisplayExpr))
  let zero ← quoteZeroTest "the characteristic polynomial" fun zero ↦
    LinearAlgebra.charpolyCertified zero (function entries)
      (steps.map fun (c, next) ↦ ⟨c, function next⟩)
  let quotedEntries ← quoteMatrix entries
  let stepType := mkApp2 (mkConst ``LinearAlgebra.LeVerrierStep) (mkNatLit size) (mkNatLit n)
  let quotedSteps ← mkListLit stepType (← steps.mapM fun (c, next) ↦ do
    return mkApp4 (mkConst ``LinearAlgebra.LeVerrierStep.mk) (mkNatLit size) (mkNatLit n)
      (← quoteVerifiedExpr c) (← quoteMatrix next))
  let checked ← KernelReadBack.decideByKernel "the characteristic polynomial" <|
    ← mkEq (mkApp5 (mkConst ``LinearAlgebra.charpolyCertified) (mkNatLit size) (mkNatLit n) zero
      quotedEntries quotedSteps) (mkConst ``Bool.true)
  return (quotedEntries, checked)

/-- A proof that `descEval` of the coefficients vanishes exactly at the roots. The variable `s` is
that of the equation. -/
private def rootsProof {n : Nat} (roots : Roots) (reading : Reading) (s ρ : Lean.Expr)
    (certificate : Certificate n) (steps : List (MvPoly n × Array (Array (MvPoly n))))
    (unfoldTactic : TSyntax `tactic) : MetaM Lean.Expr := do
  let quotedCoefficients ← quoteVerifiedList n
    (certificate.coefficients.map Algebra.polyDisplayExpr)
  match roots, reading with
  | .equation lhs rhs, _ => do
      let complex := mkConst ``Complex
      let left := (lhs.beta #[s]).headBeta
      let right := (rhs.beta #[s]).headBeta
      let sign ← if certificate.negated then
          mkAppM ``Neg.neg #[← mkAppOptM ``One.one #[complex, none]]
        else mkAppOptM ``One.one #[complex, none]
      let evaluation ← withLocalDeclD `c (expressionType n) fun c ↦ do
        mkLambdaFVars #[c] (← mkAppM ``Verified.Expr.eval #[ρ, c])
      let value ← mkAppM ``descEval #[← mkAppM ``List.map #[evaluation, quotedCoefficients], s]
      let identity ← proveFrom #[]
        (← mkEq value (← mkAppM ``HMul.hMul #[sign, ← mkAppM ``HSub.hSub #[left, right]]))
        (← `(tactic| ($unfoldTactic:tactic; push_cast; ring1)))
        "the polynomial was not identified with its coefficients"
      let nonzero ← proveFrom #[] (← mkAppM ``Ne #[sign, ← mkAppOptM ``Zero.zero #[complex, none]])
        (← `(tactic| norm_num)) "internal error"
      mkLambdaFVars #[s] (← mkAppM ``eq_zero_iff_of_eq_mul_sub #[nonzero, identity])
  | .spectrum matrix size, .spectrum entries => do
      let (quotedEntries, checked) ← certifyCharpoly
        (entries.map (·.map (Ideal.overAtoms n))) steps
      let index := mkApp (mkConst ``Fin) (mkNatLit size)
      let entriesHold ← withLocalDeclD `i index fun i ↦ withLocalDeclD `j index fun j ↦ do
        mkForallFVars #[i, j] (← mkEq (mkApp2 matrix i j) (← mkAppM ``Complex.ofReal
          #[← mkAppM ``Verified.Expr.eval #[ρ, mkApp2 quotedEntries i j]]))
      let entryTactic ← `(tactic| simp only [Matrix.of_apply, Matrix.map_apply, Matrix.cons_val',
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofRealHom_eq_coe, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])
      let same ← proveFrom #[] entriesHold
        (← `(tactic| (intro i j; fin_cases i <;> fin_cases j <;>
          (($entryTactic:tactic) <;> ($unfoldTactic:tactic) <;> push_cast <;> ring1))))
        "the entries of the matrix were not identified with their reflections"
      mkAppM ``LinearAlgebra.mem_spectrum_iff_of_charpolyCertified #[checked, ρ, same]
  | _, _ => throwError "internal error: the input was read as another kind"

/-- A positive factor as a term with a proof that it is positive. -/
private def positiveFactor {n : Nat} (values : Array Lean.Expr)
    (known : List (MvPoly n × Lean.Expr)) (f : PositiveFactor) : MetaM (Lean.Expr × Lean.Expr) := do
  let zero ← realNumeral 0
  let scale ← rationalTerm f.scale
  let mut term := scale
  let mut proof ← proveFrom #[] (← mkAppM ``LT.lt #[zero, scale]) (← `(tactic| norm_num))
    "internal error: a positive factor"
  for i in f.positions do
    let some (p, h) := known[i]? | continue
    let q ← signedTerm values p
    let h ← proveFrom #[h] (← mkAppM ``LT.lt #[zero, q]) (← `(tactic| linarith))
      "internal error: a known sign"
    term ← mkAppM ``HMul.hMul #[term, q]
    proof ← mkAppM ``mul_pos #[proof, h]
  return (term, proof)

/-- What the search for a root beyond the closed region needs from a checked table. -/
private structure Table (n : Nat) where
  /-- The region. -/
  region : StabilityRegion
  /-- The terms of the coordinates. -/
  values : Array Lean.Expr
  /-- The proofs of the strict inequalities, and of the signs that `positivity` found. -/
  facts : Array Lean.Expr
  /-- The polynomials that are positive, with their proofs. -/
  known : List (MvPoly n × Lean.Expr)
  /-- The coefficients of the polynomial with a positive leading one. -/
  coefficients : List (MvPoly n)
  /-- The conditions. -/
  conditions : List (MvPoly n)
  /-- The proof that a coefficient list has a positive leading coefficient, from a proof that the
  coefficient `i` of the region is negative. -/
  ofCoefficient : Nat → Lean.Expr → MetaM Lean.Expr
  /-- The proof of `∃ s, …` from a proof that the first condition that is not positive is
  negative. -/
  ofConditions : Lean.Expr → MetaM Lean.Expr
  /-- The propositions `coefficient i < 0` of the region and `FirstNegative conditions`. -/
  coefficientNegative : Nat → MetaM Lean.Expr
  /-- The proposition `FirstNegative conditions`. -/
  firstNegative : Lean.Expr

/-- For each condition `0 < c` of the table that can fail, a proposition with `c < 0` that puts a
root beyond the closed region, with the proof. When a coefficient of the region is a positive
multiple of `c`, the proposition is `c < 0`. Otherwise the conditions before it must not be zero,
and those for which this does not follow are part of the proposition. -/
private def Table.beyond {n : Nat} (t : Table n) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let zero ← realNumeral 0
  let coefficients := match t.region with
    | .leftHalfPlane => t.coefficients
    | .unitDisc => (schurTransformWith mvAdd mvSub [] t.coefficients).map storeExponents
  let known := t.known.map (·.1)
  let unfoldTactic ← unfoldEvaluation
  let mut found : Array (Lean.Expr × Lean.Expr) := #[]
  -- A table with a zero condition says nothing about the rows below it, the coefficients do.
  let candidates := if t.conditions.any isZero then
      coefficients.map fun p ↦ (dividePositive known [p]).1.headD [] else t.conditions
  for (c, j) in candidates.zipIdx do
    if (mvConstant? (mvNormalize c)).any (0 < ·) then continue
    let term ← signedTerm t.values c
    if (← observing? (proveFrom t.facts (← mkAppM ``LE.le #[zero, term])
        (← `(tactic| first | positivity | linarith)) "")).isSome then continue
    if (mvNormalize c).isEmpty then continue
    let certain? ← observing? (proveFrom t.facts (← mkAppM ``LT.lt #[term, zero])
      (← `(tactic| first | (norm_num; done) | linarith | (rw [← neg_pos]; ring_nf; positivity))) "")
    let negative ← if certain?.isSome then pure (mkConst ``True)
      else (Condition.ofPoly (mvNeg c)).toProp t.values
    -- A coefficient of the region that is a positive multiple of the condition.
    let multiple? := coefficients.zipIdx.findSome? fun (p, i) ↦ do
      let (quotients, factor) := dividePositive known [p]
      let (cs, factor') := dividePositive known [c]
      guard (!isZero p && polyEq (quotients.headD []) (cs.headD []) && factor'.positions.isEmpty)
      return (i, { factor with scale := factor.scale / factor'.scale })
    let direct : (Lean.Expr × Lean.Expr) ⊕ Array Lean.Expr ← withLocalDeclD `h negative fun h ↦ do
      if let some (i, factor) := multiple? then
        let (_, hfactor) ← positiveFactor t.values t.known factor
        let hc ← match certain? with
          | some proof => pure proof
          | none =>
            proveFrom #[h] (← mkAppM ``LT.lt #[term, zero]) (← `(tactic| linarith))
              "internal error: a condition"
        let product ← mkAppM ``mul_neg_of_neg_of_pos #[hc, hfactor]
        let goal ← t.coefficientNegative i
        let proof ← proveFrom #[product] goal
          (← `(tactic| (simp only [List.map_cons, List.map_nil, StabilityRegion.coefficients,
            schurTransform, schurTransformWith, binomialRow, List.zipWith, List.append,
            List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            List.getD_cons_zero, List.getD_cons_succ] <;> ($unfoldTactic:tactic) <;> linarith)))
          "a coefficient was not identified with a condition of the table"
        return .inl (negative, ← mkLambdaFVars #[h] (← t.ofCoefficient i proof))
      -- The conditions before this one, each with a sign or not zero.
      let mut needed := #[]
      for c in t.conditions.take j do
        let term ← signedTerm t.values c
        let decided ← #[(zero, term), (term, zero)].anyM fun (a, b) ↦ do
          return (← observing? (proveFrom (t.facts.push h) (← mkAppM ``LT.lt #[a, b])
            (← `(tactic| first | positivity | linarith)) "")).isSome
        unless decided do needed := needed.push (← mkAppM ``Ne #[term, zero])
      return .inr needed
    let entry? ← match direct with
      | .inl entry => pure (some entry)
      | .inr needed =>
        let whole := mkAndN (needed.toList ++ [negative])
        withLocalDeclD `h whole fun h ↦ do
          let proof? ← observing? <| proveFrom (t.facts.push h) t.firstNegative
            (← `(tactic| (
              simp only [List.map_cons, List.map_nil, FirstNegative]
              ($unfoldTactic:tactic)
              (try casesm* _ ∧ _)
              (try simp only [ne_iff_lt_or_gt] at *)
              (try casesm* _ ∨ _)
              repeat' first
                | (refine Or.inl ?_; first | linarith | (norm_num; done))
                | (refine Or.inr (And.intro ?_ ?_); focus first | positivity | linarith)
                | fail)))
            "the first condition that fails was not identified"
          let some proof := proof? | return none
          return some (whole, ← mkLambdaFVars #[h] (← t.ofConditions proof))
    if let some entry := entry? then found := found.push entry
  -- Leave out a proposition that implies another one.
  let mut kept := found
  for (p, _) in found do
    let others := kept.filter (·.1 != p)
    let implied ← others.anyM fun (q, _) ↦ withLocalDeclD `h p fun h ↦ do
      return (← observing? (proveFrom (t.facts.push h) q (← `(tactic| first
        | trivial | linarith | (constructor <;> linarith))) "")).isSome
    if implied then kept := others
  let some (last, lastProof) := kept.back? | return none
  let mut proof := lastProof
  let mut proposition := last
  for (p, h) in kept.pop.reverse do
    proposition := mkOr p proposition
    proof ← withLocalDeclD `h proposition fun x ↦ do
      mkLambdaFVars #[x] (← mkAppM ``Or.elim #[x, h, proof])
  return some (proposition, proof)

/-- Solve `∀ s, s is a root → s ∈ region`, where `facts` are proofs of strict inequalities `a < b`
between real terms. A fact whose sides are not polynomials in the atoms contributes nothing. When
`beyond` is true, the solution also has a condition for a root beyond the closed region. -/
def solve (region : StabilityRegion) (roots : Roots) (facts : Array Lean.Expr)
    (beyond : Bool := false) : MetaM Outcome := do
  let complex := mkConst ``Complex
  let zero ← realNumeral 0
  withLocalDeclD roots.name complex fun s ↦ do
    let read : StateRefT (Array Lean.Expr) MetaM
        (Reading × Array (Verified.Expr Nat × Lean.Expr)) := do
      let reading ← match roots with
        | .equation lhs rhs => do
            let left ← readPolynomial s (lhs.beta #[s]).headBeta
            let right ← readPolynomial s (rhs.beta #[s]).headBeta
            pure (Reading.equation (.sub left right))
        | .spectrum matrix size => do
            let entries ← matrixEntries matrix size
            pure (Reading.spectrum (← entries.mapM (·.mapM (readPolynomial s))))
      let sides ← facts.mapM fun fact ↦ do
        let some (_, a, b) := (← instantiateMVars (← inferType fact)).lt?
          | throwError "internal error: a fact is not a strict inequality"
        return (Verified.Expr.sub (← readPolynomial s b) (← readPolynomial s a), fact)
      return (reading, sides)
    let ((reading, sides), atoms) ← read.run #[]
    -- The atoms that `positivity` proves positive.
    let mut positive : Array (Verified.Expr Nat × Lean.Expr) := #[]
    for (side, fact) in sides do
      positive := positive.push (side, ← mkAppM ``sub_pos_of_lt #[fact])
    for h : i in [0:atoms.size] do
      if atoms[i].isFVar then continue
      let goal ← mkAppM ``LT.lt #[zero, atoms[i]]
      if let some proof ← observing? (proveFrom facts goal (← `(tactic| positivity)) "") then
        positive := positive.push (.var (i + 1), proof)
    let n := atoms.size + 1
    positive := positive.filter fun (side, _) ↦ (mvPolyOf? (Ideal.overAtoms n side)).isSome
    let values := #[zero] ++ atoms
    let known := positive.toList.map fun (side, _) ↦ Ideal.overAtoms n side
    let (coefficients, characteristic) ← reading.coefficients (n := atoms.size + 1) s
    match ← findCertificate (n := atoms.size + 1) region known coefficients with
    | .error factor => return .leadingSign (← (Condition.ofPoly factor).toProp values)
    | .ok certificate =>
      let table := certificate.steps.map (·.condition)
      let coefficientExprs := certificate.coefficients.map Algebra.polyDisplayExpr
      let steps := certificate.steps.map (·.map Algebra.polyDisplayExpr)
      let quotedKnown ← quoteVerifiedList n known
      let quotedCoefficients ← quoteVerifiedList n coefficientExprs
      let quotedConditions ← quoteVerifiedList n (steps.map (·.condition))
      let expression := expressionType n
      let stepType := mkApp (mkConst ``RouthStep) expression
      let zeroTest ← quoteZeroTest "the stability test" fun zero ↦
        stabilityCertified zero region known coefficientExprs certificate.leading steps
      let check ← mkEq (mkAppN (mkConst ``stabilityCertified) #[mkNatLit n, zeroTest,
        quoteRegion region, quotedKnown, quotedCoefficients, quoteFactor certificate.leading,
        ← mkListLit stepType (← steps.mapM quoteStep)]) (mkConst ``Bool.true)
      let checked ← KernelReadBack.decideByKernel "the stability test" check
      let ρ ← RealExpression.parameterVector values
      let unfoldTactic ← unfoldEvaluation
      -- The assumptions of the certificate.
      let evaluated (list : Lean.Expr) : MetaM Lean.Expr := do
        let predicate ← withLocalDeclD `c expression fun c ↦ do
          mkLambdaFVars #[c] (← mkAppM ``LT.lt #[zero, ← mkAppM ``Verified.Expr.eval #[ρ, c]])
        mkAppM ``List.Forall #[predicate, list]
      let positiveFacts := positive.map (·.2)
      let hpositive ← proveFrom positiveFacts (← evaluated quotedKnown)
        (← `(tactic| ($unfoldTactic:tactic) <;> (try constructorm* _ ∧ _) <;>
          first | exact True.intro | linarith | trivial))
        "the assumptions were not identified with their reflections"
      let hroots ← rootsProof roots reading s ρ certificate characteristic unfoldTactic
      let predicate ← mkLambdaFVars #[s] (← roots.contains s)
      let main ← mkAppOptM ``forall_contains_iff_of_stabilityCertified
        #[none, none, none, none, none, none, none, some checked, some ρ, some hpositive,
          some predicate, some hroots]
      -- The printed conditions, and the signs that `positivity` finds.
      let knownPolys := known.filterMap mvPolyOf?
      let mut signs : Array Lean.Expr := #[]
      let mut conditions : Option (List Lean.Expr) := none
      if let some simplified := simplifyConditions knownPolys table then
        let mut kept : List Lean.Expr := []
        let mut possible := true
        for condition in simplified do
          let prop ← condition.toProp values
          if let .positive p := condition then
            let sign ← if p.all (0 < ·.1) then pure (some prop)
              else if p.all (·.1 < 0) then
                some <$> mkAppM ``LE.le #[zero, ← sumTerm values (mvNeg p)]
              else pure none
            if let some sign := sign then
              if let some proof ← observing? (proveFrom positiveFacts sign
                  (← `(tactic| positivity)) "") then
                signs := signs.push (← mkExpectedTypeHint proof sign)
                unless p.all (0 < ·.1) do possible := false
                continue
          kept := kept ++ [prop]
        if possible then conditions := some kept
      let condition := match conditions with
        | some conditions => mkAndN conditions
        | none => mkConst ``False
      let equivalence ← proveFrom (positiveFacts ++ signs)
        (← mkAppM ``Iff #[← evaluated quotedConditions, condition])
        (← `(tactic| ($unfoldTactic:tactic) <;> constructor <;> intro h <;>
          (try casesm* _ ∧ _) <;> (try constructorm* _ ∧ _) <;>
          first | exact True.intro | linarith | trivial | contradiction))
        "the printed conditions were not identified with those of the table"
      let proof ← mkAppM ``Iff.trans #[main, equivalence]
      let tableProps ← table.mapM fun p ↦ Condition.toProp values (.positive p)
      let beyond? ← if !beyond then pure none else do
        let evaluation ← withLocalDeclD `c expression fun c ↦ do
          mkLambdaFVars #[c] (← mkAppM ``Verified.Expr.eval #[ρ, c])
        let list ← mkAppM ``List.map #[evaluation, quotedCoefficients]
        let known := (known.zip positiveFacts.toList).filterMap fun (c, h) ↦
          (mvPolyOf? c).map (·, h)
        let (_, positiveLeading) ← positiveFactor values known certificate.leading
        let leading ← proveFrom #[positiveLeading]
          (← mkAppM ``LT.lt #[zero, ← mkAppM ``List.headD #[list, zero]])
          (← `(tactic| (simp only [List.headD, List.map] <;> ($unfoldTactic:tactic) <;>
            linarith)))
          "the sign of the leading coefficient was not proved"
        Table.beyond {
          region, values, known
          facts := positiveFacts ++ signs
          coefficients := certificate.coefficients
          conditions := table
          firstNegative := ← mkAppM ``FirstNegative
            #[← mkAppM ``List.map #[evaluation, quotedConditions]]
          coefficientNegative := fun i ↦ do mkAppM ``LT.lt #[← mkAppM ``List.getD
            #[← mkAppM ``StabilityRegion.coefficients #[quoteRegion region, list], mkNatLit i,
              zero], zero]
          ofCoefficient := fun i h ↦ mkAppOptM ``exists_beyond_of_coefficient_neg
            #[quoteRegion region, list, leading, mkNatLit i, h, predicate, hroots]
          ofConditions := fun h ↦ mkAppOptM ``exists_beyond_of_stabilityCertified
            #[none, none, none, none, none, none, none, some checked, some ρ, some hpositive,
              some predicate, some hroots, some h] }
      return .solved {
        beyond?
        conditions, condition, proof
        degree := certificate.coefficients.length - 1
        polynomial := ← withLocalDeclD roots.name (mkConst ``Real) fun x ↦ do
          let expanded := coefficients.reverse.zipIdx.foldl (init := []) fun p (c, k) ↦
            mvAdd p (mvMulPoly c [(1, fun i ↦ if i.val = 0 then k else 0)])
          mkLambdaFVars #[x] (← signedTerm (values.set! 0 x) expanded)
        table := tableProps }

/-- The proposition `s ∈ region`, or `s ∉ region`, as the theorem states it. -/
def regionProp (region : StabilityRegion) (inside : Bool) (s : Lean.Expr) : MetaM Lean.Expr := do
  let value ← match region with
    | .leftHalfPlane => mkAppM ``Complex.re #[s]
    | .unitDisc => mkAppM ``Norm.norm #[s]
  let bound ← realNumeral (match region with | .leftHalfPlane => 0 | .unitDisc => 1)
  if inside then mkAppM ``LT.lt #[value, bound] else mkAppM ``LE.le #[bound, value]

/-- The statement of a solution and its proof: every root lies in the region, some root does not,
or the equivalence with the condition. -/
def Solution.statement (solution : Solution) (region : StabilityRegion) (roots : Roots) :
    MetaM (Lean.Expr × Lean.Expr) := do
  withLocalDeclD roots.name (mkConst ``Complex) fun s ↦ do
    let contained ← roots.contains s
    let all ← mkForallFVars #[s] (← mkArrow contained (← regionProp region true s))
    let (statement, proof) ← match solution.conditions with
      | some [] => pure (all, ← mkAppM ``Iff.mpr #[solution.proof, mkConst ``True.intro])
      | none =>
          let outside ← mkLambdaFVars #[s] (mkAnd contained (← regionProp region false s))
          pure (← mkAppM ``Exists #[outside],
            ← mkAppM ``exists_excludes_of_forall_contains_iff #[solution.proof])
      | some _ => pure (mkIff all solution.condition, solution.proof)
    return (statement, ← mkExpectedTypeHint proof statement)

/-! ## The command -/

/-- The two sides of an equation, or a polynomial and `0`. -/
private partial def equationSides (input : TSyntax `term) :
    CommandElabM (TSyntax `term × TSyntax `term) := do
  match input with
  | `(($inner:term)) => equationSides inner
  | `($lhs:term = $rhs:term) => return (lhs, rhs)
  | _ => return (input, ← `(0))

/-- The sides `a`, `b` of an assumption `a < b` or `b > a`. -/
private partial def assumptionSides (input : TSyntax `term) :
    CommandElabM (TSyntax `term × TSyntax `term) := do
  match input with
  | `(($inner:term)) => assumptionSides inner
  | `($a:term < $b:term) => return (a, b)
  | `($b:term > $a:term) => return (a, b)
  | _ => throwErrorAt input "an assumption on the parameters is a strict inequality, such as m > 0"

/-- The name of the region's test in the reports. -/
private def insideText (region : StabilityRegion) (s : String) : String :=
  match region with
  | .leftHalfPlane => s!"Re {s} < 0"
  | .unitDisc => s!"|{s}| < 1"

private def outsideText (region : StabilityRegion) (s : String) : String :=
  match region with
  | .leftHalfPlane => s!"Re {s} ≥ 0"
  | .unitDisc => s!"|{s}| ≥ 1"

/-- The input of the command, read by the parser of `#cas`. -/
private structure Input where
  /-- The names of the parameters. -/
  parameters : List Name
  /-- The names of the root, the variable or `μ`, and of the parameters. -/
  names : List Name
  /-- The roots, over local variables with the names of the parameters. -/
  roots : TermElabM Roots
  /-- The kind of the input for the report, from the degree. -/
  kind : Nat → String

/-- The term of a side or an entry in the coordinates `names`. -/
private def readTerm (names : List Name) (side : TSyntax `term) :
    CommandElabM (TermElabM (TSyntax `term)) := do
  let reified ← parseExact side names
  return reified.inputTerm (coordinateIdents reified).2

/-- Elaborate a term of the type `type`. -/
private def elabTyped (type : Lean.Expr) (term : TermElabM (TSyntax `term)) :
    TermElabM Lean.Expr := do
  let value ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← term) (some type)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- Read an equation, or a polynomial, in the variable `s`. -/
private def readEquation (mode : String) (s : Name) (input : TSyntax `term) :
    CommandElabM Input := do
  let (lhs, rhs) ← equationSides input
  -- The parser of `#cas` reads every side over the variable and the parameters of the equation.
  let whole ← parseWithLeading (← `($lhs - $rhs)) [s]
  let names := whole.names
  let coordinate ← coordinateAt input whole s
  if let some function := whole.surface.tree?.bind (ParamEquations.functionWith? coordinate) then
    throwErrorAt input "{mode}: {renderName s} occurs inside {function}, and the equation must be \
      polynomial in {renderName s}"
  let left ← readTerm names lhs
  let right ← readTerm names rhs
  let complex := mkConst ``Complex
  let overVariable (term : TermElabM (TSyntax `term)) : TermElabM Lean.Expr :=
    withLocalDeclD s complex fun x ↦ do mkLambdaFVars #[x] (← elabTyped complex term)
  return {
    parameters := names.drop 1, names
    roots := return .equation (← overVariable left) (← overVariable right)
    kind := fun degree ↦ s!"equation of degree {degree} in {renderName s}" }

/-- Read a square matrix. -/
private def readMatrix (mode : String) (input : TSyntax `term) : CommandElabM Input := do
  let rows ← LinearAlgebra.matrixRows input
  let size := rows.size
  unless rows.all (·.size == size) do
    throwErrorAt input "{mode}: the matrix is {size} × {rows[0]!.size}, and it must be square"
  let rows := rows.map (·.map fun entry ↦ (⟨entry⟩ : TSyntax `term))
  let whole ← rows.flatten.foldlM (fun sum entry ↦ `($sum + $entry)) (← `(0))
  -- The name of the eigenvalue is the first one.
  let eigenvalue := (Roots.spectrum default size).name
  let whole ← parseWithLeading whole [eigenvalue]
  if whole.expr.containsVar (← coordinateAt input whole eigenvalue) then
    throwErrorAt input "{mode}: {eigenvalue} is the name of the eigenvalue; rename the parameter"
  let names := whole.names
  let entries ← rows.mapM (·.mapM (readTerm names))
  return {
    parameters := names.drop 1, names
    roots := do
      let entries ← entries.mapM (·.mapM id)
      let sizeTerm := Syntax.mkNatLit size
      let type ← Term.elabType (← `(Matrix (Fin $sizeTerm) (Fin $sizeTerm) ℂ))
      return .spectrum (← elabTyped type `(!![$[$[$entries],*];*])) size
    kind := fun _ ↦ s!"{size} × {size} matrix" }

/-- Run `#cas [stable s, …] input` or `#cas [schurStable z, …] input`, or the same modes without a
variable on a matrix. -/
def logStability (ref : Syntax) (region : StabilityRegion) (unknown? : Option (TSyntax `ident))
    (assumptions : Array (TSyntax `term)) (input : TSyntax `term) : CommandElabM Unit := do
  let mode := match region with | .leftHalfPlane => "stable" | .unitDisc => "schurStable"
  let isMatrix := match LinearAlgebra.unparen input with
    | `(!![$[$[$_],*];*]) => true
    | `([$_,*]) => true
    | _ => false
  let read ← match unknown?, isMatrix with
    | some s, false => readEquation mode s.getId input
    | none, true => readMatrix mode input
    | some s, true => throwErrorAt s "{mode}: a matrix takes no variable; write #cas [{mode}]"
    | none, false => throwErrorAt input "{mode}: name the variable of the equation, as in \
        #cas [{mode} {match region with | .leftHalfPlane => "s" | .unitDisc => "z"}]"
  let parameters := read.parameters
  let sides ← assumptions.mapM fun assumption ↦ do
    let (a, b) ← assumptionSides assumption
    for side in [a, b] do
      if (← parseWithLeading side read.names).names.length > read.names.length then
        throwErrorAt side "{mode}: the assumption has a symbol that is not in the input"
      let root := read.names.headD .anonymous
      let reified ← parseExact side read.names
      if reified.expr.containsVar (← coordinateAt side reified root) then
        throwErrorAt side "{mode}: an assumption is about the parameters, not about {root}"
    return (← readTerm read.names a, ← readTerm read.names b)
  let (summary, details, statement) ← liftTermElabM do
    let real := mkConst ``Real
    let declarations := parameters.toArray.map fun name ↦
      (name, fun _ ↦ (pure real : TermElabM Lean.Expr))
    withLocalDeclsD declarations fun locals ↦ do
      let roots ← read.roots
      let given ← sides.mapM fun (a, b) ↦ do
        mkAppM ``LT.lt #[← elabTyped real a, ← elabTyped real b]
      let hypotheses (props : Array Lean.Expr) := props.map fun prop ↦ (`h, prop)
      let solve (facts : Array Lean.Expr) : TermElabM Outcome := do
        try solve region roots facts
        catch error => throwErrorAt input "{mode}: {error.toMessageData}"
      -- A leading coefficient of unknown sign is assumed positive.
      let props ← withLocalDeclsDND (hypotheses given) fun facts ↦ do
        match ← solve facts with
        | .leadingSign positive => pure (given.push positive)
        | .solved _ => pure given
      withLocalDeclsDND (hypotheses props) fun facts ↦ do
        try refuseContradiction catch error => throwError "{mode}: {error.toMessageData}"
        let .solved solution ← solve facts
          | throwError "{mode}: the sign of the leading coefficient is not known"
        let (statement, proof) ← solution.statement region roots
        let statement ← mkForallFVars (locals ++ facts) statement
        let proof ← mkLambdaFVars (locals ++ facts) proof
        let root := if isMatrix then "eigenvalue" else "root"
        let label := match solution.conditions with
          | some [] => s!"Every {root} in the region"
          | none => s!"Some {root} outside the region"
          | some _ => s!"Condition for every {root} to be in the region"
        let step : UncheckedExplanationStep := {
          label
          proposition := statement
          proof := ← mkExpectedTypeHint proof statement
          theoremName? := some ``forall_contains_iff_of_stabilityCertified }
        let report ← evidenceReportMessage #[step]
        let name := renderName roots.name
        let whenText := if parameters.isEmpty then "" else
          s!" for all values of the parameters{if props.isEmpty then "" else
            " that meet the conditions"}"
        let (output, outputType) ← match solution.conditions with
          | some [] => pure (s!"stable: every {root} has {insideText region name}{whenText}",
              "stability")
          | none => pure (s!"not stable: some {root} has {outsideText region name}{whenText}",
              "stability")
          | some _ => pure (← renderProp solution.condition,
              s!"equivalent to {insideText region name} for every {root}")
        let conditions ← props.toList.mapM fun prop ↦ do
          let some (_, a, b) := prop.lt? | renderProp prop
          if a.nat? == some 0 then return s!"{← renderTerm b} > 0" else renderProp prop
        let table ← solution.table.toArray.mapM fun prop ↦ return m!"{← renderProp prop}"
        let summary : ReportSummary := {
          domain := if parameters.isEmpty then s!"{name} ∈ ℂ"
            else s!"{name} ∈ ℂ, {renderRealDomain parameters}"
          input := surfaceText input
          inputType := read.kind solution.degree
          output, outputType
          conditions? := if conditions.isEmpty then none else some (", ".intercalate conditions) }
        let table := if table.isEmpty then #[m!"none"] else table
        let title := match region with
          | .leftHalfPlane => "First column of Routh's table, without positive factors"
          | .unitDisc =>
              s!"First column of Routh's table for {name} = (1 + w)/(1 - w), without positive \
                factors"
        let characteristic ← if isMatrix then
            withLocalDeclD roots.name real fun x ↦ do
              let polynomial ← renderTerm (solution.polynomial.beta #[x])
              pure #[computationNode "Characteristic polynomial" #[m!"{polynomial}"]]
          else pure #[]
        let details := characteristic ++ #[computationNode title table, report]
        return (summary, details, statement)
  logReport ref summary details
  offerExample (some statement)

end CAS.Command.Stability

namespace CAS.Command

open Lean Elab Command

/-- `#cas [stable s] (p)` decides when every complex root `s` of the polynomial `p`, or of an
equation `p = q`, has negative real part, and `#cas [stable] A` when every complex eigenvalue of
the square matrix `A` has. The coefficients and the entries may contain real parameters, and the
answer is an equivalent condition on them. Assumptions `a < b` on the parameters follow, as in
`#cas [stable s, m > 0] (p)`.

## Theorem
For all values of the parameters that meet the assumptions, the report proves
`(∀ s : ℂ, p = q → s.re < 0) ↔ C` for the printed condition `C`, and
`(∀ μ ∈ spectrum ℂ A, μ.re < 0) ↔ C` for a matrix. When the condition always holds, it proves
`∀ s : ℂ, p = q → s.re < 0`, and when it never holds `∃ s : ℂ, p = q ∧ 0 ≤ s.re`. The theorem used
is `CAS.Polynomial.forall_contains_iff_of_stabilityCertified`, from Routh's criterion
(`CAS.Polynomial.HurwitzStable.routh_step`).

## Conditions and limits
The equation is polynomial in `s`, and its coefficients are polynomials with rational coefficients
in the parameters and in other real terms without `s`, such as `cos θ` or `π`. A divisor is a
number. The leading coefficient has a known sign: when the assumptions do not give it, the theorem
assumes that it is positive, and the report prints this under `Conditions`. The conditions are the
first column of Routh's table without the factors that are known to be positive. They are
equivalent to stability, but one of them may follow from the others. The input has degree at most 32
in all its variables together, and the kernel checks the table within the limits `maxRecDepth` and
`maxHeartbeats`.

## Options
None.

## Examples
```lean
#cas [stable s] (s^3 + 2*s^2 + 3*s + K = 0)
```
```output
Output (equivalent to Re s < 0 for every root): 0 < K ∧ K < 6
```
```lean
#cas [stable s, m > 0, k > 0] (m*s^2 + b*s + k = 0)
```
```output
Output (equivalent to Re s < 0 for every root): 0 < b
```
```lean
#cas [stable] !![0, 1; -k, -b]
```
```output
Output (equivalent to Re μ < 0 for every eigenvalue): 0 < k ∧ 0 < b
```

## In a proof
```lean
theorem stable_cubic (K : ℝ) (h₀ : 0 < K) (h₁ : K < 6) (s : ℂ)
    (hs : s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0) : s.re < 0 := by
  cas
```
`cas` proves the three forms of the theorem, and `s.re < 0` from an equation for `s` or from
`s ∈ spectrum ℂ A`, when the hypotheses give the conditions (`CAS.Command.StabilityGoals`).

## See also
The mode `schurStable` for the unit disc, and `roots`, `eigenvalues` and `dsolve`. SymPy
`TransferFunction.is_stable`, MATLAB `isstable`. For the solutions of the
differential equation, `CAS.Polynomial.hurwitzStable_iff_forall_tendsto` and
`CAS.Polynomial.forall_spectrum_re_neg_iff_forall_tendsto`.

## Possible issues
```lean
#cas [stable s] (s + 1/K)
```
```output
stable: the equation is not polynomial in s and its parameters: a divisor must be a number, so
multiply the equation by its denominators first
```
Multiplying by `K` changes the sign of the inequality for a negative `K`, so that you choose the
sign in an assumption.
```lean
#cas [stable s] (s^2 + exp (-s))
```
```output
stable: s occurs inside exp, and the equation must be polynomial in s
```
A delay gives an equation that is not polynomial and has infinitely many roots.
-/
syntax (name := casStableCommand)
  "#cas" "[" &"stable" (ppSpace ident)? (", " term)* "]" term : command

/-- `#cas [schurStable z] (p)` decides when every complex root `z` of the polynomial `p`, or of an
equation `p = q`, has absolute value less than `1`, and `#cas [schurStable] A` when every complex
eigenvalue of the square matrix `A` has. The coefficients and the entries may contain real
parameters, and the answer is an equivalent condition on them. Assumptions `a < b` on the
parameters follow, as in `#cas [schurStable z, a > 0] (p)`.

## Theorem
For all values of the parameters that meet the assumptions, the report proves
`(∀ z : ℂ, p = q → ‖z‖ < 1) ↔ C` for the printed condition `C`, and
`(∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) ↔ C` for a matrix. When the condition always holds, it proves
`∀ z : ℂ, p = q → ‖z‖ < 1`, and when it never holds `∃ z : ℂ, p = q ∧ 1 ≤ ‖z‖`. The substitution
`z = (1 + w) / (1 - w)` maps the open left half-plane to the open unit disc
(`CAS.Polynomial.schurStable_iff`), and Routh's criterion applies to the polynomial in `w`.

## Conditions and limits
Those of `#cas [stable s]`.

## Options
None.

## Examples
```lean
#cas [schurStable z] (z^2 + a*z + b = 0)
```
```output
Output (equivalent to |z| < 1 for every root): b < 1 ∧ a < b + 1 ∧ 0 < a + b + 1
```
```lean
#cas [schurStable z] (z^2 = z/2 + 1/4)
```
```output
Output (stability): stable: every root has |z| < 1
```

## In a proof
```lean
theorem schurStable_triangle (a b : ℝ) :
    (∀ z : ℂ, z ^ 2 + a * z + b = 0 → ‖z‖ < 1) ↔ |a| < 1 + b ∧ b < 1 := by
  cas
```
The condition may be written in any form that `linarith`, `nlinarith` or `grind` identifies with
the printed one.

## See also
The mode `stable` for the left half-plane, and `rsolve`, `roots` and `eigenvalues`. For the
solutions of the recurrence, `CAS.Polynomial.schurStable_iff_forall_tendsto` and
`CAS.Polynomial.forall_spectrum_norm_lt_one_iff_forall_tendsto`.

## Possible issues
```lean
#cas [schurStable] !![1/2, a, 0; 0, 1/3, 1]
```
```output
schurStable: the matrix is 2 × 3, and it must be square
```
Only a square matrix has eigenvalues.
-/
syntax (name := casSchurStableCommand)
  "#cas" "[" &"schurStable" (ppSpace ident)? (", " term)* "]" term : command

elab_rules : command
  | `(#cas [stable $[$s:ident]? $[, $assumptions:term]*] $input:term) =>
      Stability.logStability input .leftHalfPlane s assumptions input
  | `(#cas [schurStable $[$z:ident]? $[, $assumptions:term]*] $input:term) =>
      Stability.logStability input .unitDisc z assumptions input

end CAS.Command
