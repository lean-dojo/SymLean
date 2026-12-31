/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ClosedFormSearch
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.NatFactorial
public meta import CAS.Command.ClosedFormSearch
public meta import Mathlib.Tactic.NormNum.BigOperators
public meta import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Proofs about definite hypergeometric sums

A `Problem` is a sum `S(n) = ∑ k ∈ I(n), f(n, k)` over an interval of `u n + v` natural numbers,
where `f` is a real expression with factorials, binomial coefficients and powers. `findRecurrence`
reads `f` as a sum of hypergeometric terms and searches for a recurrence of `S`, `findClosedForm`
solves the recurrence, and `proveClosedForm` proves `S(n) = g(n)` for `n ≥ s`, for a closed form
from the search or from a goal. `proveRecurrence` proves the recurrence itself. The kernel checks
the certificates (`Telescoper.checksClosedForm` and `Telescoper.checksRecurrence`), and tactics
prove that the leading coefficient of the recurrence has no zero `n ≥ s`.
-/

public meta section

namespace CAS.Command.Telescoping

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse CAS.ClosedForm
open CAS.Verified.Expr.Alg
open CAS.Elaboration CAS.Tactic
open CAS.Command.Stability (prove?)

/-! ## Problems and their readings -/

/-- A sum `∑ k ∈ I(n), f(n, k)`, where `I(n)` is an interval of `u n + v` natural numbers from `a`
on, and is empty for `u n + v ≤ 0`. -/
structure Problem where
  /-- The function `fun n : ℕ ↦ I(n)`. -/
  interval : Lean.Expr
  /-- The function `fun n : ℕ ↦ a + (u n + v)`, the first number above the interval. -/
  above : Lean.Expr
  /-- The first number `a`. -/
  first : ℕ
  /-- The number `u`. -/
  slope : ℕ
  /-- The number `v`. -/
  offset : ℤ
  /-- The function `fun n k : ℕ ↦ f(n, k)`. -/
  summand : Lean.Expr
  /-- The name of the variable `n` in the statements. -/
  name : Name := `n

/-- The number `(u n + v).toNat` as the theorems write it. -/
def Problem.count (problem : Problem) (n : Lean.Expr) : MetaM Lean.Expr := do
  let int := mkConst ``Int
  let product ← mkAppM ``HMul.hMul #[← mkAppOptM ``Nat.cast #[int, none, mkNatLit problem.slope],
    ← mkAppOptM ``Nat.cast #[int, none, n]]
  mkAppM ``Int.toNat #[← mkAppM ``HAdd.hAdd #[product, toExpr problem.offset]]

/-- The function `fun n k ↦ f(n, a + k) * d`, or without `d`, where `a + k` is `k` for `a = 0`. -/
def Problem.shifted (problem : Problem) (divisor? : Option Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ withLocalDeclD `k (mkConst ``Nat) fun k ↦ do
    let index ← if problem.first = 0 then pure k
      else mkAppM ``HAdd.hAdd #[mkNatLit problem.first, k]
    let value := problem.summand.beta #[n, index]
    let value ← match divisor? with
      | none => pure value
      | some d => mkAppM ``HMul.hMul #[value, d]
    mkLambdaFVars #[n, k] value

/-- Push the casts to the variables, with a proof. -/
def pushCasts (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let context ← Simp.mkContext {} (simpTheorems := #[← NormCast.pushCastExt.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp e context
  return (result.expr, ← result.getProof)

/-- The parameters of a sum with the facts about them. -/
structure Setting where
  /-- The parameters. -/
  parameters : Array Parameter
  /-- The number of parameters. -/
  m : ℕ
  /-- The parameters as a vector. -/
  vector : Lean.Expr
  /-- The parameters that are nonnegative or positive. -/
  facts : List (Bound (m + 2))
  /-- The proof of `∀ n k, ∀ f ∈ facts, f.Holds (point n k y)`. -/
  factsProof : Lean.Expr

/-- The list `L` of a proposition `∀ f ∈ L, …`. -/
private def listOf (proof : Lean.Expr) : MetaM Lean.Expr := do
  let type ← instantiateMVars (← inferType proof)
  let type := if type.isForall && type.bindingDomain!.isConstOf ``Real then
    type.bindingBody!.bindingBody! else type
  let (``Membership.mem, #[_, _, _, list, _]) := type.bindingBody!.bindingDomain!.getAppFnArgs
    | throwError "internal error"
  return list

/-- The setting for `parameters`: natural parameters are nonnegative, and the hypotheses may give
this for real parameters. -/
def mkSetting (parameters : Array Parameter) : MetaM Setting := do
  let m := parameters.size
  let vector ← CAS.Tactic.RealExpression.parameterVector (parameters.map (·.value))
  let zero ← RealExpression.realNumeral 0
  let mut facts : List (Bound (m + 2)) := []
  let mut proof ← mkAppOptM ``facts_nil #[mkNatLit m, vector]
  for ({ value, natural? }, i) in parameters.toList.zipIdx do
    let index ← RealExpression.finLiteral i m
    if let some natural := natural? then
      let same ← mkExpectedTypeHint (← mkEqRefl value) (← mkEq (mkApp vector index) value)
      facts := (Affine.coord (Fin.ofNat _ (i + 2))).natural :: facts
      proof ← mkAppM ``facts_cons_natural #[index, natural, same, proof]
      continue
    for (strict, relation, rule) in [(true, ``LT.lt, ``facts_cons_pos),
        (false, ``LE.le, ``facts_cons_nonneg)] do
      let known? ← prove? (← mkAppM relation #[zero, value]) (← `(tactic| first
        | assumption | positivity | (apply le_of_lt; assumption) | linarith))
      let some known := known? | continue
      let known ← mkExpectedTypeHint known (← mkAppM relation #[zero, mkApp vector index])
      facts := ⟨.coord (Fin.ofNat _ (i + 2)), strict, false⟩ :: facts
      proof ← mkAppM rule #[index, known, proof]
      break
  -- The list is a literal from here on.
  let list ← mkListLit (boundType m) (facts.map quoteBound)
  let real := mkConst ``Real
  let type ← withLocalDeclD `n real fun n ↦ withLocalDeclD `k real fun k ↦ do
    let point ← mkAppM ``point #[n, k, vector]
    let body ← withLocalDeclD `f (boundType m) fun f ↦ do
      let contained ← mkAppM ``Membership.mem #[list, f]
      mkForallFVars #[f] (← mkArrow contained (← mkAppM ``Bound.Holds #[point, f]))
    mkForallFVars #[n, k] body
  return { parameters, m, vector, facts, factsProof := ← mkExpectedTypeHint proof type }

/-- The point `(n, k)` of the range of a sum, for a proof `hk` that `k` is in it. -/
def Setting.rangeFrame (setting : Setting) (problem : Problem) (n k hk : Lean.Expr) :
    MetaM Frame := do
  let factsProof ← mkAppOptM ``facts_range #[none, none, none, mkNatLit problem.slope, n, k,
    toExpr problem.offset, hk, setting.factsProof]
  return {
    m := setting.m
    point := ← mkAppM ``point #[← RealExpression.realNatCast n, ← RealExpression.realNatCast k,
      setting.vector]
    facts := rangeBound problem.slope problem.offset ::
      (setting.facts ++ [(Affine.coord 1).natural, (Affine.coord 0).natural])
    quotedFacts := ← listOf factsProof
    factsProof }

/-- The point `(n, 0)`, for a proof `hn` of `s ≤ n`. -/
def Setting.firstFrame (setting : Setting) (s : ℕ) (n hn : Lean.Expr) : MetaM Frame := do
  let factsProof ← mkAppM ``facts_first #[hn, setting.factsProof]
  return {
    m := setting.m
    point := ← mkAppM ``point #[← RealExpression.realNatCast n, ← RealExpression.realNumeral 0,
      setting.vector]
    facts := setting.facts ++ [Telescoper.start s]
    quotedFacts := ← listOf factsProof
    factsProof }

/-- The terms of the coordinates. -/
def Setting.coordinates (setting : Setting) (n : Lean.Expr) : MetaM Coordinates := do
  return {
    values := #[← RealExpression.realNatCast n, ← RealExpression.realNumeral 0] ++
      setting.parameters.map (·.value)
    naturals := #[some n, none] ++ setting.parameters.map (·.natural?) }

/-- A continuation with variables `n`, `k` and a proof that `k` is in the range. -/
private def withRange {α : Type} (problem : Problem) (action : (n k hk : Lean.Expr) → MetaM α) :
    MetaM α :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ withLocalDeclD `k (mkConst ``Nat) fun k ↦ do
    withLocalDeclD `hk (← mkAppM ``LT.lt #[k, ← problem.count n]) fun hk ↦ action n k hk

/-- A continuation with a variable `n` and a proof of `s ≤ n`. -/
private def withFirst {α : Type} (s : ℕ) (action : (n hn : Lean.Expr) → MetaM α) : MetaM α :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    withLocalDeclD `hn (← mkAppM ``LE.le #[mkNatLit s, n]) fun hn ↦ action n hn

/-- The parameters of the functions `f(n, k)` and `gᵢ(n)`. -/
def readParameters (problem : Problem) (f : Lean.Expr) (gs : List Lean.Expr) :
    MetaM (Array Parameter) := do
  let known ← withRange problem fun n k _ ↦ do
    let (e, _) ← pushCasts (f.beta #[n, k])
    return (← ((readValue e).run { first := n, second? := k }).run #[]).2
  -- At a large `n` no difference such as `n - 1` is truncated.
  gs.foldlM (init := known) fun known g ↦ withFirst 1000 fun n _ ↦ do
    let (e, _) ← pushCasts (g.beta #[n])
    return (← ((readValue e).run { first := n, second? := none }).run known).2

/-- The value of `e` at the point of a frame, with a proof. -/
private def readAt (setting : Setting) (names : Variables) (frame : Frame) (e : Lean.Expr) :
    MetaM (List (ClosedForm.Term (frame.m + 2)) × Lean.Expr) := do
  let (pushed, pushes) ← pushCasts e
  let (value, known) ← ((readValue pushed).run names).run setting.parameters
  unless known.size = setting.parameters.size do
    throwError "the expression {e} has a parameter that is not in the sum"
  let (terms, proof) ← evaluate value frame
  return (terms, ← mkExpectedTypeHint (← mkEqTrans pushes proof)
    (← mkEq e (← instantiateMVars (← inferType proof)).appArg!))

/-- The terms of `f(n, k)` with the proof of
`∀ n k, k < (u n + v).toNat → f n k = Term.evalSum (point n k y) F`. -/
def Setting.readSummand (setting : Setting) (problem : Problem) (f : Lean.Expr) :
    MetaM (List (ClosedForm.Term (setting.m + 2)) × Lean.Expr) :=
  withRange problem fun n k hk ↦ do
    let frame ← setting.rangeFrame problem n k hk
    let (terms, proof) ← readAt setting { first := n, second? := k } frame (f.beta #[n, k])
    if h : frame.m = setting.m then
      let proof ← mkExpectedTypeHint proof
        (← mkEq (mkApp2 f n k) (← instantiateMVars (← inferType proof)).appArg!)
      return (h ▸ terms, ← mkLambdaFVars #[n, k, hk] proof)
    else throwError "internal error"

/-- The terms of `g(n)` with the proof of `∀ n, s ≤ n → g n = Term.evalSum (point n 0 y) C`. -/
def Setting.readFunction (setting : Setting) (s : ℕ) (g : Lean.Expr) :
    MetaM (List (ClosedForm.Term (setting.m + 2)) × Lean.Expr) :=
  withFirst s fun n hn ↦ do
    let frame ← setting.firstFrame s n hn
    let (terms, proof) ← readAt setting { first := n, second? := none } frame (g.beta #[n])
    if h : frame.m = setting.m then
      let proof ← mkExpectedTypeHint proof
        (← mkEq (mkApp g n) (← instantiateMVars (← inferType proof)).appArg!)
      return (h ▸ terms, ← mkLambdaFVars #[n, hn] proof)
    else throwError "internal error"

/-! ## The recurrence -/

/-- A recurrence `∑ j, cⱼ(n) S(n + j) = R(n)` for `n ≥ s`, and its search data. -/
structure Recurrence (m : ℕ) where
  /-- The terms of the summand. -/
  summand : List (ClosedForm.Term (m + 2))
  /-- The first `n`. -/
  start : ℕ
  /-- The coefficients `c₀, …, c_J`. -/
  coefficients : List (MvPoly (m + 2))
  /-- The terms of `G` in the telescoping. -/
  primitive : List (ClosedForm.Term (m + 2))
  /-- The factors of `c_J` without `n` that may vanish. -/
  conditions : List (MvPoly (m + 2))

/-- Run a search, whose failure is an error. -/
def runSearch {α : Type} (action : SearchM α) : MetaM α := do
  match ← action.run with
  | .ok result => return result
  | .error reason => throwError reason

/-- The largest start index that the search tries, from the first one on. -/
def maxStart : ℕ := 100

/-- The first `s ≥ first` such that `p(s + j)`, a polynomial in `j` and the parameters, has
nonnegative coefficients and a positive constant term, and the polynomial `p(s + j)`. -/
def positiveFrom? {m : ℕ} (nonneg : List (Fin (m + 2))) (p : MvPoly (m + 2)) (first : ℕ) :
    Option (ℕ × MvPoly (m + 2)) :=
  (List.range maxStart).findSome? fun l ↦
    let q := shiftPoly 0 ((first + l : ℕ) : ℚ) p
    let fine := q.all (fun (c, e) ↦
        0 < c && (List.finRange (m + 2)).all fun i ↦ i = 0 || nonneg.contains i || e i % 2 = 0) &&
      q.any fun (_, e) ↦ (List.finRange (m + 2)).all fun i ↦ e i = 0
    if fine then some (first + l, q) else none

/-- The coordinates that the facts say to be nonnegative. -/
def Setting.nonnegative (setting : Setting) : List (Fin (setting.m + 2)) :=
  (List.finRange _).filter fun i ↦ (Affine.coord i).isNonneg setting.facts

/-- The factor of a polynomial without `n`, up to a constant, and the quotient. -/
def splitContent {N : ℕ} [NeZero N] (p : MvPoly N) : MvPoly N × MvPoly N :=
  let content := pGcd (Sparse.Multivariate.coefficientsIn 0 p)
  if (mvConstant? content).isSome then (pOne, p)
  else (content, storeExponents ((Sparse.Multivariate.exactQuotient? p content).getD p))

/-- The factors of a polynomial without `n`, up to constants and multiplicity, that are not positive
by their form. -/
def Setting.vanishing (setting : Setting) (p : MvPoly (setting.m + 2)) :
    List (MvPoly (setting.m + 2)) :=
  ((factored p).2.map (storeExponents ∘ mvNormalize ∘ (·.1))).filter fun q ↦
    (positiveFrom? setting.nonnegative q 0).isNone

/-- Search for the recurrence of least order of the sum. -/
def Setting.findRecurrence (setting : Setting) (problem : Problem)
    (F : List (ClosedForm.Term (setting.m + 2))) : MetaM (Recurrence setting.m) := do
  -- The first `n` with a range that is not empty.
  let some start := (List.range maxStart).find? fun s : ℕ ↦
      (1 : ℤ) ≤ problem.slope * s + problem.offset
    | throwError "the range of the sum is empty for all n < {maxStart}, where the search looks for \
        its first value"
  let facts := Telescoper.insideFacts setting.facts problem.slope problem.offset start
  for order in [0:maxOrder + 1] do
    let shifts := (List.range (order + 1)).map fun j ↦
      substSum (Telescoper.shifted j) (.coord 1) F
    let some found ← runSearch (telescope 1 facts shifts) | continue
    let some leading := found.coefficients.getLast? | continue
    let (content, rest) := splitContent leading
    let (rest, sign) := match positiveFrom? setting.nonnegative rest start with
      | some _ => (rest, (1 : ℚ))
      | none => (storeExponents (mvNeg rest), -1)
    let start := (positiveFrom? setting.nonnegative rest start).elim start (·.1)
    let sign := sign / rationalContent found.coefficients
    return {
      summand := F, start
      coefficients := found.coefficients.map fun c ↦ storeExponents (Sparse.scale sign c)
      primitive := [found.primitive.scale (Factor.ratExpr sign)]
      conditions := setting.vanishing content }
  throwError "creative telescoping finds no recurrence of order at most {maxOrder} for this sum"

/-- The number of later starts that the search tries. -/
def laterStarts : ℕ := 5

/-- The untrusted data as a `Telescoper` without groups. -/
def Recurrence.telescoper {m : ℕ} (recurrence : Recurrence m) : Telescoper m where
  lower := recurrence.coefficients.dropLast.map mvPolyExpr
  leading := mvPolyExpr (recurrence.coefficients.getLast?.getD [])
  primitive := recurrence.primitive
  groups := []
  boundary := []
  poles := false

/-- The right side `R(n)`. -/
def Setting.rightSide (setting : Setting) (problem : Problem) (recurrence : Recurrence setting.m) :
    MetaM (List (MvPoly (setting.m + 2) × List (Factor (setting.m + 2)))) :=
  runSearch <| combine (setting.facts ++ [Telescoper.start recurrence.start])
    (recurrence.telescoper.endTerms problem.slope problem.offset recurrence.summand)

/-- The recurrence from a later start on when its right side is `0` there: terms with a factor
`1 / Γ(L)` vanish when `L` is an integer that is not positive. -/
def Setting.advance (setting : Setting) (problem : Problem) (recurrence : Recurrence setting.m) :
    MetaM (Recurrence setting.m) := do
  for later in [0:laterStarts] do
    let shifted := { recurrence with start := recurrence.start + later }
    if (← setting.rightSide problem shifted).isEmpty then return shifted
  return recurrence

/-! ## Proofs -/

/-- The telescoper with the groups for the check of the recurrence with the right side `R`, where
`initial` are the terms of the checks of the first values. -/
def Setting.certified (setting : Setting) (problem : Problem) (recurrence : Recurrence setting.m)
    (R : Telescoper setting.m → List (ClosedForm.Term (setting.m + 2)))
    (initial : List (List (ClosedForm.Term (setting.m + 2))) := []) :
    MetaM (Telescoper setting.m) := do
  let T := recurrence.telescoper
  let s := recurrence.start
  let inside := T.insideTerms recurrence.summand
  let insideFacts := Telescoper.insideFacts setting.facts problem.slope problem.offset s
  let ends := T.endTerms problem.slope problem.offset recurrence.summand ++ negSum (R T)
  let endFacts := setting.facts ++ [Telescoper.start s]
  return { T with
    groups := ← runSearch (certificate insideFacts inside)
    boundary := ← runSearch (certificate endFacts ends)
    poles := hasPole insideFacts inside || hasPole endFacts ends ||
      initial.any (hasPole setting.facts) }

/-- The proposition `p ≠ q` for a polynomial `p - q`, where `p` and `q` have positive
coefficients or `q` is a number. -/
def nonzeroProp {N : ℕ} (c : Coordinates) (p : MvPoly N) : MetaM Lean.Expr := do
  let p := mvNormalize p
  if p.all (0 < ·.1) then
    let (constant, terms) := p.partition fun (_, e) ↦ (List.finRange N).all fun i ↦ e i = 0
    return ← mkAppM ``Ne #[← Stability.sumTerm c.values terms,
      ← Stability.signedTerm c.values (mvNeg constant)]
  mkAppM ``Ne #[← Stability.sumTerm c.values (p.filter (0 < ·.1)),
    ← Stability.sumTerm c.values (mvNeg (p.filter (·.1 < 0)))]

/-- Prove that a term without `n` is not zero, from the hypotheses. -/
def proveNonzero (e : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← mkAppM ``Ne #[e, ← RealExpression.realNumeral 0]
  let some proof ← prove? goal (← `(tactic| first
      | assumption
      | positivity
      | (simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
          div_eq_zero_iff, not_or, sub_eq_zero]
         first
          | assumption
          | (norm_cast <;> assumption)
          | (refine ⟨?_, ?_⟩ <;> grind)
          | (intro h; subst h; norm_num at *))
      | grind))
    | throwError "the hypotheses do not give{indentExpr goal}"
  return proof

/-- The proof of `∀ n, s ≤ n → T.leading.eval (point n 0 y) ≠ 0`. -/
def Setting.proveLeading (setting : Setting) (recurrence : Recurrence setting.m) (T : Lean.Expr) :
    MetaM Lean.Expr := do
  let some leading := recurrence.coefficients.getLast? | throwError "internal error"
  let (content, rest) := splitContent leading
  let some (_, shifted) := (positiveFrom? setting.nonnegative rest recurrence.start).filter
      (·.1 = recurrence.start)
    | throwError "the leading coefficient of the recurrence may vanish"
  let c ← setting.coordinates (mkConst ``Nat.zero)
  let factor ← factoredTerm c content
  let nonzero ← if (mvConstant? content).isSome then pure none
    else some <$> proveNonzero factor
  withFirst recurrence.start fun n hn ↦ do
    let point ← mkAppM ``point #[← RealExpression.realNatCast n, ← RealExpression.realNumeral 0,
      setting.vector]
    let value ← mkAppM ``Verified.Expr.eval #[point, ← mkAppM ``Telescoper.leading #[T]]
    let quoted ← mkAppM ``Verified.Expr.eval #[point, ← quoteVerifiedExpr (mvPolyExpr leading)]
    let shiftedTerm ← withLocalDeclD `j (mkConst ``Nat) fun j ↦ do
      mkLambdaFVars #[j] (← Stability.signedTerm (← setting.coordinates j).values shifted)
    let same ← withLocalDeclD `j (mkConst ``Nat) fun j ↦ do
      let index ← mkAppM ``HAdd.hAdd #[mkNatLit recurrence.start, j]
      let product ← mkAppM ``HMul.hMul #[factor, shiftedTerm.beta #[j]]
      let goal ← mkEq (quoted.replaceFVar n index) product
      let some proof ← prove? goal (← `(tactic|
          (simp only [Verified.Expr.eval, point, Fin.isValue, Matrix.cons_val,
            Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Int.cast_ofNat,
            Int.cast_neg, Int.cast_one, Nat.cast_one] <;> push_cast <;> ring)))
        | throwError "internal error: the leading coefficient of the recurrence was not \
            evaluated:{indentExpr goal}"
      let some positive ← prove? (← mkAppM ``LT.lt #[← RealExpression.realNumeral 0,
          shiftedTerm.beta #[j]]) (← `(tactic| positivity))
        | throwError "internal error: the leading coefficient of the recurrence is not positive"
      let ne ← mkAppM ``mul_ne_zero #[← match nonzero with
        | some proof => pure proof
        | none => mkAppM ``ne_of_gt #[← provePositive factor], ← mkAppM ``ne_of_gt #[positive]]
      mkLambdaFVars #[j] (← mkAppM ``ne_of_eq_of_ne #[proof, ne])
    -- `n = s + (n - s)`.
    let difference ← mkAppM ``HSub.hSub #[n, mkNatLit recurrence.start]
    let split ← mkAppM ``Nat.add_sub_cancel' #[hn]
    let motive ← withLocalDeclD `x (mkConst ``Nat) fun x ↦ do
      mkLambdaFVars #[x] (← mkAppM ``Ne #[quoted.replaceFVar n x, ← RealExpression.realNumeral 0])
    let proof ← mkEqMP (← mkCongrArg motive split) (mkApp same difference).headBeta
    let goal ← mkAppM ``Ne #[value, ← RealExpression.realNumeral 0]
    mkLambdaFVars #[n, hn] (← mkExpectedTypeHint proof goal)
where
  /-- A positive numeral. -/
  provePositive (e : Lean.Expr) : MetaM Lean.Expr := do
    let some proof ← prove? (← mkAppM ``LT.lt #[← RealExpression.realNumeral 0, e])
        (← `(tactic| positivity))
      | throwError "internal error: {e} is not positive"
    return proof

/-- The proof of `∑ k ∈ I(n), f(n, k) = ∑ k ∈ Finset.range (u n + v).toNat, f(n, a + k)`. -/
def Problem.reindex (problem : Problem) (n : Lean.Expr) : MetaM Lean.Expr := do
  let first := mkNatLit problem.first
  let above := problem.above.beta #[n]
  let set := problem.interval.beta #[n]
  let interval ← mkEq set (← mkAppM ``Finset.Ico #[first, above])
  let some same ← prove? interval (← `(tactic| first
      | exact Finset.range_eq_Ico _
      | rfl
      | (ext; simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_range, Finset.mem_Iic,
          Finset.mem_Iio, Finset.mem_Ioc, Finset.mem_Ioo]; omega)))
    | throwError "the range of the sum is not an interval of natural numbers"
  let goal ← mkEq (← mkAppM ``HSub.hSub #[above, first]) (← problem.count n)
  let some count ← prove? goal (← `(tactic| omega))
    | throwError "the bounds of the sum are not linear in the variable of the upper bound"
  let rule := if problem.first = 0 then ``sum_eq_sum_range_zero else ``sum_eq_sum_range
  mkAppM rule #[problem.summand.beta #[n], same, count]

/-- The sum `∑ k ∈ I(n), f(n, k)`. -/
def Problem.sum (problem : Problem) (n : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``Finset.sum #[problem.interval.beta #[n], problem.summand.beta #[n]]

/-- The sum with the values of a closed form. -/
structure ClosedFormProof where
  /-- The function `fun n ↦ g(n)`. -/
  value : Lean.Expr
  /-- The first `n`. -/
  start : ℕ
  /-- The proof of `∀ n, start ≤ n → ∑ k ∈ I(n), f(n, k) = g(n)`. -/
  proof : Lean.Expr

/-- Prove `∑ k ∈ I(n), f(n, k) = g(n) / d` for `n ≥ s`, where `d` is without `n` and is absent for
`1`, from the recurrence for the sum of `f(n, k)`. -/
def Setting.proveClosedForm (setting : Setting) (problem : Problem)
    (recurrence : Recurrence setting.m) (g : Lean.Expr) (divisor? : Option (Lean.Expr)) :
    MetaM ClosedFormProof := do
  let s := recurrence.start
  let f ← problem.shifted divisor?
  let (F, summandProof) ← setting.readSummand problem f
  let recurrence ← match divisor? with
    | none => pure { recurrence with summand := F }
    | some d => do
        let (terms, _) ← setting.readFunction s (.lam `n (mkConst ``Nat) d .default)
        pure { recurrence with
          summand := F
          primitive := recurrence.primitive.flatMap fun G ↦ terms.map G.mul }
  let (C, valueProof) ← setting.readFunction s g
  let wrong {α : Type} : MetaM α := withLocalDeclD problem.name (mkConst ``Nat) fun n ↦
    throwError "the value{indentExpr (g.beta #[n])}\nis not confirmed by the recurrence of the sum \
      and its first values"
  let initialTerms := (List.range (recurrence.coefficients.length - 1)).map fun j ↦
    Telescoper.initialTerms problem.slope problem.offset recurrence.summand C (s + j)
  for terms in initialTerms do
    unless (← runSearch (combine setting.facts terms)).isEmpty do wrong
  let T ← setting.certified problem recurrence (initial := initialTerms) fun T ↦
    T.combination fun j ↦ substSum (Telescoper.shifted j) (.ofRat 0) C
  let initial ← initialTerms.mapM fun terms ↦ runSearch (certificate setting.facts terms)
  let quotedT ← quoteTelescoper T
  let groupType ← inferType (← quoteGroups (m := setting.m) [])
  let check ← mkAppM ``Telescoper.checksClosedForm #[quotedT,
    ← mkListLit (boundType setting.m) (setting.facts.map quoteBound), mkNatLit problem.slope,
    toExpr problem.offset, mkNatLit s, ← quoteTerms recurrence.summand, ← quoteTerms C,
    ← mkListLit groupType (← initial.mapM quoteGroups)]
  let checked ← try KernelReadBack.decideByKernel "sum" (← mkEq check (mkConst ``Bool.true))
    catch _ => wrong
  let leading ← setting.proveLeading recurrence quotedT
  let core ← mkAppOptM ``sum_range_eq_of_checksClosedForm #[none, setting.vector, none, none, none,
    none, none, none, none, none, checked, setting.factsProof, leading, f, g, summandProof,
    valueProof]
  let nonzero? ← divisor?.mapM proveNonzero
  withFirst s fun n hn ↦ do
    let reindexed ← problem.reindex n
    let value := mkApp2 core n hn
    let (value, right) ← match divisor?, nonzero? with
      | some d, some nonzero => do
          let some (_, sum, right) := (← instantiateMVars (← inferType value)).eq?
            | throwError "internal error"
          let multiplied ← mkAppM ``Finset.sum #[sum.appFn!.appArg!, .lam `k (mkConst ``Nat)
            (f.beta #[n, .bvar 0]) .default]
          let value ← mkExpectedTypeHint value (← mkEq multiplied (right.headBeta))
          pure (← mkAppM ``sum_eq_div_of_sum_mul_eq #[nonzero, value],
            ← mkAppM ``HDiv.hDiv #[g.beta #[n], d])
      | _, _ => pure (value, g.beta #[n])
    let value ← mkExpectedTypeHint (← mkEqTrans reindexed value) (← mkEq (← problem.sum n) right)
    return {
      value := ← mkLambdaFVars #[n] right
      start := s
      proof := ← mkLambdaFVars #[n, hn] value }

/-- Extend a proof of `∀ n, s ≤ n → motive n` to smaller `n`, as far as `norm_num` proves the
statement about sums there. -/
def extendDown (motive proof : Lean.Expr) (start : ℕ) : MetaM (Lean.Expr × ℕ) := do
  let mut start := start
  let mut proof := proof
  while 0 < start do
    let s := mkNatLit (start - 1)
    let some value ← prove? (motive.beta #[s]) (← `(tactic|
        (norm_num [*, Finset.sum_Icc_succ_top, Finset.sum_range_succ, Nat.choose, Nat.factorial]
         try field_simp
         try ring)))
      <||> prove? (motive.beta #[s]) (← `(tactic|
        norm_num [*, Finset.sum_Icc_succ_top, Finset.sum_range_succ, Nat.choose, Nat.factorial]))
      | break
    proof ← mkAppOptM ``forall_le_of_succ #[motive, s, value, proof]
    start := start - 1
  return (proof, start)

/-- The recurrence of the sum as a statement: for every `S` with `S n = ∑ k ∈ I(n), f(n, k)`,
`c₀(n) * S n + ⋯ + c_J(n) * S (n + J) = R(n)` for `n ≥ s`. -/
structure RecurrenceProof where
  /-- The function `fun S n ↦ (c₀(n) * S n + ⋯ = R(n))`. -/
  equation : Lean.Expr
  /-- The proof of the statement. -/
  proof : Lean.Expr

/-- Prove the recurrence. -/
def Setting.proveRecurrence (setting : Setting) (problem : Problem)
    (recurrence : Recurrence setting.m) : MetaM RecurrenceProof := do
  let s := recurrence.start
  let real := mkConst ``Real
  let nat := mkConst ``Nat
  let f ← problem.shifted none
  let (_, summandProof) ← setting.readSummand problem f
  let right ← setting.rightSide problem recurrence
  let r ← withLocalDeclD `n nat fun n ↦ do
    let c ← setting.coordinates n
    let some terms ← runSearch (termsOf? c setting.facts s right pOne)
      | throwError "the sum satisfies a recurrence of order {recurrence.coefficients.length - 1} \
          whose right side has no expression in factorials, binomial coefficients and powers"
    mkLambdaFVars #[n] (← sumTerms terms)
  let (R, valueProof) ← setting.readFunction s r
  let T ← setting.certified problem recurrence fun _ ↦ R
  let quotedT ← quoteTelescoper T
  let check ← mkAppM ``Telescoper.checksRecurrence #[quotedT,
    ← mkListLit (boundType setting.m) (setting.facts.map quoteBound), mkNatLit problem.slope,
    toExpr problem.offset, mkNatLit s, ← quoteTerms recurrence.summand, ← quoteTerms R]
  let checked ← KernelReadBack.decideByKernel "sum" (← mkEq check (mkConst ``Bool.true))
  let core ← mkAppM ``recurrence_of_checksRecurrence #[checked, setting.factsProof, summandProof]
  withLocalDeclD `S (← mkArrow nat real) fun S ↦ do
    let definition ← withLocalDeclD `n nat fun n ↦ do
      mkForallFVars #[n] (← mkEq (mkApp S n) (← problem.sum n))
    withLocalDeclD `hS definition fun hS ↦ withFirst s fun n hn ↦ do
      let c ← setting.coordinates n
      -- The terms in descending order, the first one with a positive coefficient.
      let mut left? : Option Lean.Expr := none
      for (p, j) in recurrence.coefficients.zipIdx.reverse do
        if p.isEmpty then continue
        let index ← if j = 0 then pure n else mkAppM ``HAdd.hAdd #[n, mkNatLit j]
        let coefficient ← factoredTerm c p
        let negative := coefficient.isAppOf ``Neg.neg
        let coefficient := if negative then coefficient.appArg! else coefficient
        let term ← if coefficient.nat? = some 1 then pure (mkApp S index)
          else mkAppM ``HMul.hMul #[coefficient, mkApp S index]
        left? ← some <$> match left? with
          | none => if negative then mkAppM ``Neg.neg #[term] else pure term
          | some left => mkAppM (if negative then ``HSub.hSub else ``HAdd.hAdd) #[left, term]
      let some left := left? | throwError "internal error"
      let same ← withLocalDeclD `n nat fun n ↦ do
        mkLambdaFVars #[n] (← mkEqTrans (mkApp hS n) (← problem.reindex n))
      let value := mkApp2 core n hn
      let some (_, applied, _) := (← instantiateMVars (← inferType value)).eq?
        | throwError "internal error"
      let transported ← mkCongrArg (applied.appFn!.appFn!) (← mkFunExt same)
      let goal ← mkEq left (mkApp2 applied.appFn!.appFn! S n)
      let some unfolded ← prove? goal (← `(tactic|
          (simp only [Telescoper.apply, Telescoper.coefficients, List.nil_append, List.cons_append,
            List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Verified.Expr.eval, point, Fin.isValue, Matrix.cons_val,
            Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Int.cast_ofNat,
            Int.cast_neg, Int.cast_one, Nat.cast_one, zero_add, add_zero, Nat.reduceAdd] <;>
            push_cast <;> ring)))
        | throwError "internal error: the recurrence was not evaluated:{indentExpr goal}"
      let value ← mkEqTrans value (← mkEqSymm (mkApp2 valueProof n hn))
      let proof ← mkEqTrans (← mkEqTrans unfolded (← mkCongrFun transported n)) value
      let equation ← mkEq left (r.beta #[n])
      return {
        equation := ← mkLambdaFVars #[S, n] equation
        proof := ← mkLambdaFVars #[S, hS, n, hn] (← mkExpectedTypeHint proof equation) }

/-! ## Results -/

/-- What `solve` finds, with statements `∀ n, s ≤ n → …`, or `∀ n, …` for `s = 0`. -/
inductive Outcome where
  /-- The sum is `value n`, under the conditions, which are hypotheses of the statement. -/
  | closedForm (value : Lean.Expr) (conditions : Array Lean.Expr) (start : ℕ)
      (statement proof : Lean.Expr)
  /-- The sum `S` satisfies `equation S n`. -/
  | recurrence (equation : Lean.Expr) (start : ℕ) (statement proof : Lean.Expr)

/-- The statement `∀ n, s ≤ n → body n` with its proof, without `s ≤ n` for `s = 0`. -/
private def closeOver (name : Name) (s : ℕ) (body proof : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  withLocalDeclD name (mkConst ``Nat) fun n ↦ do
    let equation := body.beta #[n]
    if s = 0 then
      let trivial ← mkAppM ``Nat.zero_le #[n]
      return (← mkForallFVars #[n] equation, ← mkLambdaFVars #[n] (mkApp2 proof n trivial))
    withLocalDeclD (← mkFreshUserName `hn) (← mkAppM ``LE.le #[mkNatLit s, n]) fun hn ↦
      return (← mkForallFVars #[n, hn] equation, ← mkLambdaFVars #[n, hn] (mkApp2 proof n hn))

/-- The closed form of the sum with its proof, when the recurrence has one. The hypotheses `facts`
give that the factors of the leading coefficient do not vanish. -/
def Setting.findClosedForm (setting : Setting) (problem : Problem)
    (recurrence : Recurrence setting.m) : MetaM (Option ClosedFormProof) := do
  unless recurrence.coefficients.length ≤ 2 do return none
  -- A later start may remove the zeros of factors that the solution divides by.
  for later in [0:laterStarts] do
    let recurrence := { recurrence with start := recurrence.start + later }
    let s := recurrence.start
    let right ← setting.rightSide problem recurrence
    let initial ← runSearch <| fraction? setting.facts
      (Telescoper.initialTerms problem.slope problem.offset recurrence.summand [] s)
    let solution ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
      let c ← setting.coordinates n
      let .ok (some solution) ← (closedForm? c setting.facts s recurrence.coefficients right
          initial).run | return none
      let divisor? ← solution.divisor?.mapM fun d ↦ factoredTerm c d
      return some (← mkLambdaFVars #[n] solution.numerator, divisor?)
    let some (numerator, divisor?) := solution | continue
    if let some result ← observing? (setting.proveClosedForm problem recurrence numerator divisor?)
      then
      let motive ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
        mkLambdaFVars #[n] (← mkEq (← problem.sum n) (result.value.beta #[n]))
      let (proof, start) ← extendDown motive result.proof result.start
      return some { result with start, proof }
  return none

/-- Find a closed form of the sum, or else a recurrence. -/
def solve (problem : Problem) : MetaM Outcome := do
  let f ← problem.shifted none
  let setting ← mkSetting (← readParameters problem f [])
  let (F, _) ← setting.readSummand problem f
  let recurrence ← setting.advance problem (← setting.findRecurrence problem F)
  let c ← setting.coordinates (mkConst ``Nat.zero)
  let mut conditions := #[]
  for p in recurrence.conditions do
    if (← observing? (proveNonzero (← Stability.signedTerm c.values p))).isNone then
      conditions := conditions.push (← nonzeroProp c p)
  let closed? ← withLocalDeclsDND (conditions.map (`h, ·)) fun hypotheses ↦ do
    let some result ← setting.findClosedForm problem recurrence | return none
    let body ← withLocalDeclD problem.name (mkConst ``Nat) fun n ↦ do
      mkLambdaFVars #[n] (← mkEq (← problem.sum n) (result.value.beta #[n]))
    let (statement, proof) ← closeOver problem.name result.start body result.proof
    return some (Outcome.closedForm result.value conditions result.start
      (← mkForallFVars hypotheses statement) (← mkLambdaFVars hypotheses proof))
  if let some closed := closed? then return closed
  let result ← setting.proveRecurrence problem recurrence
  let nat := mkConst ``Nat
  withLocalDeclD (← getUnusedUserName `S) (← mkArrow nat (mkConst ``Real)) fun S ↦ do
    let definition ← withLocalDeclD problem.name nat fun n ↦ do
      mkForallFVars #[n] (← mkEq (mkApp S n) (← problem.sum n))
    withLocalDeclD (← mkFreshUserName `hS) definition fun hS ↦ do
      let motive := result.equation.beta #[S]
      let (proof, start) ← extendDown motive (mkApp2 result.proof S hS) recurrence.start
      let (statement, proof) ← closeOver problem.name start motive proof
      return .recurrence result.equation start
        (← mkForallFVars #[S, hS] statement) (← mkLambdaFVars #[S, hS] proof)

end CAS.Command.Telescoping
