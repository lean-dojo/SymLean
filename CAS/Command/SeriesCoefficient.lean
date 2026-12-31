/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ZTransform
public meta import CAS.Command.ZTransform

/-!
# Coefficients of power series: `#cas [seriesCoefficient x n]`, `#cas [inverseZTransform z n]`

`#cas [seriesCoefficient x n] f` gives the coefficient `a(n)` of `x ^ n` in the power series of a
rational function `f`, for every `n`, and proves `HasSum (fun n ↦ a n * x ^ n) (f x)` for the `x`
that satisfy the printed conditions. `#cas [inverseZTransform z n] F` gives the sequence with the
Z-transform `F`, that is `HasSum (fun n ↦ a n / z ^ n) (F z)`.

The denominator is a product of powers of factors `1 - rᵢ x`, which come from its factorization,
from the linear sums in the input and from a square root of the discriminant of a quadratic factor.
Then `a(n) = ∑ pᵢ(n) rᵢ ^ n` with polynomials `pᵢ` of a degree below the exponent of the factor.
Their coefficients are the solution of a linear system for the first values of `a`. When the
numerator does not have a lower degree than the denominator, finitely many values are different, and
the sequence is given by cases. The proof is the one of the generating function of `∑ pᵢ(n) rᵢ ^ n`,
with a correction for these values.
-/

@[expose] public section

namespace CAS.GeneratingFunction

/-- A power series with one coefficient replaced. -/
theorem hasSum_ite {t : ℕ → ℝ} {x v : ℝ} (h : HasSum (fun n ↦ t n * x ^ n) v) (k : ℕ) (e : ℝ) :
    HasSum (fun n ↦ (if n = k then e else t n) * x ^ n) (v + (e - t k) * x ^ k) := by
  convert h.add (hasSum_ite_eq k ((e - t k) * x ^ k)) using 2 with n
  split_ifs with hn
  · subst hn; ring
  · ring

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Tactic.Explanation
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping
open CAS.Command.Algebra (RatFun)
open CAS.Command.Expectation (ratFunTerm)
open CAS.Elaboration.RealExpression (realNumeral realNatCast)

/-- A closed form of the coefficients of a power series. -/
structure Coefficients where
  /-- The function `fun n ↦ ∑ pᵢ(n) rᵢ ^ n`. -/
  general : Lean.Expr
  /-- The indices with other values. -/
  exceptions : List (ℕ × Lean.Expr)
  /-- The conditions on the parameters: the divisors in the closed form are not zero. -/
  conditions : Array Lean.Expr

/-- The coefficients as one function of the index, by cases for the exceptions. -/
def Coefficients.sequence (coefficients : Coefficients) (name : Name) : MetaM Lean.Expr := do
  let nat := mkConst ``Nat
  coefficients.exceptions.foldrM (init := coefficients.general) fun (k, e) t ↦
    withLocalDeclD name nat fun n ↦ do
      mkLambdaFVars #[n] (← mkAppM ``ite #[← mkEq n (mkNatLit k), e, t.beta #[n]])

/-- Read a sequence that is given by cases for some indices. -/
partial def Coefficients.of (sequence : Lean.Expr) : MetaM Coefficients :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let body ← Core.betaReduce (sequence.beta #[n])
    if let (``ite, #[_, condition, _, e, t]) := body.getAppFnArgs then
      if let some (_, i, k) := condition.eq? then
        if let some k := k.nat? then
          if i == n && !e.containsFVar n.fvarId! then
            let rest ← Coefficients.of (← mkLambdaFVars #[n] t)
            return { rest with exceptions := (k, e) :: rest.exceptions }
    return { general := sequence, exceptions := [], conditions := #[] }

/-- The coefficients of the powers of `x`, the first atom, as rational functions. -/
private def ascendingCoefficients {N : ℕ} [NeZero N] (p : MvPoly N) : Array (RatFun N) :=
  ((List.range (Multivariate.degreeIn 0 p + 1)).map fun k ↦
    RatFun.ofPoly (Multivariate.coefficientIn 0 k p)).toArray

/-- Whether a rational function is zero. -/
private def isZero {N : ℕ} (r : RatFun N) : Bool := (mvNormalize r.num).isEmpty

/-- The difference `a - b * c`. -/
private def subMul {N : ℕ} (a b c : RatFun N) : RatFun N := (a.add (b.mul c).neg).reduce

/-- The square root of a polynomial that is a square. -/
private def squareRoot? {N : ℕ} (p : MvPoly N) : Option (MvPoly N) := do
  let p := mvNormalize p
  if p.isEmpty then return []
  let (constant, factors) := factored p
  guard (0 < constant && factors.all (·.2 % 2 = 0))
  let (a, b) := (constant.num.toNat, constant.den)
  guard (a.sqrt ^ 2 = a && b.sqrt ^ 2 = b)
  return Sparse.scale ((a.sqrt : ℚ) / b.sqrt)
    (pProd (factors.flatMap fun (f, m) ↦ List.replicate (m / 2) f))

/-- Factors with exponents, where the polynomials `known` are taken out of each factor. -/
private def splitFactors {N : ℕ} [NeZero N] (known : List (MvPoly N))
    (factors : List (MvPoly N × ℕ)) : List (MvPoly N × ℕ) := Id.run do
  let mut result := []
  for (f, m) in factors do
    let mut rest := f
    for g in known do
      let mut count := 0
      for _ in [0:Multivariate.degreeIn 0 rest] do
        let some quotient := Multivariate.exactQuotient? rest g | break
        rest := storeExponents quotient
        count := count + 1
      if 0 < count then result := result ++ [(g, m * count)]
    if (mvConstant? rest).isNone then result := result ++ [(rest, m)]
  return result

/-- The closed form of the coefficients of `p / q` over the atoms, where the first atom is `x`. The
polynomials `known` are possible factors of `q`. -/
private def closedForm {N : ℕ} [NeZero N] (atoms : Array Lean.Expr) (p q : MvPoly N)
    (known : List (MvPoly N)) (reciprocal : Bool) : MetaM Coefficients := do
  let top := ascendingCoefficients p
  let bottom := ascendingCoefficients q
  let zero : RatFun N := .ofPoly []
  let one : RatFun N := .ofPoly pOne
  let some first := bottom[0]? | throwError "internal error"
  if isZero first then
    throwError if reciprocal then "the function is not bounded at infinity, so it is not a \
      Z-transform" else "the function has a pole at 0, so it has no power series there"
  let unread {α : Type} (f : MvPoly N) : MetaM α := do
    throwError "the factor {← renderTerm (← Stability.signedTerm atoms f)} of the denominator has \
      no rational roots. The coefficients satisfy a linear recurrence, see generatingFunction"
  -- The factors `1 - r x` with their exponents.
  let mut rates : List (RatFun N × ℕ) := []
  for (f, m) in splitFactors known (factored q).2 do
    match (ascendingCoefficients f).toList with
    | [_] => continue
    | [a, b] => rates := rates ++ [((b.div a).neg.reduce, m)]
    | [a, b, c] =>
        -- The rates are the roots of `a r ^ 2 + b r + c`.
        let discriminant := subMul (b.mul b) (.ofPoly (Algebra.constPoly N 4)) (a.mul c)
        let some root := squareRoot? discriminant.num | unread f
        let double := a.mul (.ofPoly (Algebra.constPoly N 2))
        let root := RatFun.ofPoly root
        if isZero root then rates := rates ++ [((b.neg.div double).reduce, 2 * m)] else
        rates := rates ++ [(((b.neg.add root).div double).reduce, m),
          (((b.neg.add root.neg).div double).reduce, m)]
    | _ => unread f
  let count := (rates.map (·.2)).sum
  let start := top.size + 1 - bottom.size
  -- The first values.
  let mut values : Array (RatFun N) := #[]
  for k in [0:start + count] do
    let mut value := top.getD k zero
    for i in [1:min bottom.size (k + 1)] do
      value := subMul value (bottom.getD i zero) (values.getD (k - i) zero)
    values := values.push (value.div first).reduce
  let monomials := rates.flatMap fun (r, m) ↦ (List.range m).map fun j ↦ (r, j)
  let entry (k : ℕ) (r : RatFun N) (j : ℕ) : RatFun N :=
    ((r.pow k).mul (.ofPoly (Algebra.constPoly N ((k : ℚ) ^ j)))).reduce
  let rows := (List.range count).map fun i ↦
    (monomials.map fun (r, j) ↦ entry (start + i) r j, values.getD (start + i) zero)
  let some solution := RatFun.solveSystem rows count | throwError "internal error"
  let at' (k : ℕ) : RatFun N := (monomials.zip solution).foldl (init := zero)
    fun sum ((r, j), c) ↦ (sum.add ((entry k r j).mul c)).reduce
  let mut exceptions := []
  for k in [0:start] do
    let value := values.getD k zero
    unless isZero (subMul value one (at' k)) do
      exceptions := exceptions ++ [(k, ← ratFunTerm atoms value)]
  -- The closed form.
  let general ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let index ← realNatCast n
    let mut terms := #[]
    for (r, _) in rates do
      let mut sum := #[]
      for ((r', j), c) in monomials.zip solution do
        if isZero (subMul r one r') && !isZero c then
          let c ← ratFunTerm atoms c
          sum := sum.push (← if j = 0 then pure c else
            mkAppM ``HMul.hMul #[c, ← realPower index j])
      if sum.isEmpty then continue
      let some ⟨_, atoms', polynomial⟩ ← rationalFunction? #[index] (← sumTerms sum)
        | throwError "internal error"
      let rate ← ratFunTerm atoms r
      let inverse := ((RatFun.ofPoly pOne).div r).reduce
      if rate.nat? == some 1 then
        terms := terms.push (← ratFunTerm atoms' polynomial)
      else if inverse.isPoly && (!r.isPoly || (Algebra.constValue? inverse.num).any fun q ↦
          q.den = 1 && 0 < q) then
        -- A power of a reciprocal is written as a divisor.
        let power ← mkAppM ``HPow.hPow #[← ratFunTerm atoms inverse, n]
        let content := rationalContent [polynomial.num]
        let divisor := storeExponents (Sparse.scale content.den polynomial.den)
        let top ← ratFunTerm atoms' (.ofPoly (Sparse.scale content.den polynomial.num))
        let bottom ← if Algebra.constValue? divisor == some 1 then pure power else
          mkAppM ``HMul.hMul #[← ratFunTerm atoms' (.ofPoly divisor), power]
        terms := terms.push (← mkAppM ``HDiv.hDiv #[top, bottom])
      else
        let power ← mkAppM ``HPow.hPow #[rate, n]
        terms := terms.push (← ratFunTerm atoms' polynomial #[power])
    mkLambdaFVars #[n] (← sumTerms terms)
  -- The divisors.
  let mut conditions := #[]
  for r in first :: (rates.map (·.1) ++ solution).map (fun r ↦ RatFun.ofPoly r.den) do
    for (f, _) in (factored r.num).2 do
      let condition ← Expectation.tidyCondition
        (← mkAppM ``Ne #[← Stability.signedTerm atoms f, ← realNumeral 0])
      if conditions.contains condition then continue
      if (← Expectation.prove? condition (← Expectation.signTactic)).isNone then
        conditions := conditions.push condition
  return { general, exceptions, conditions }

/-- Read a rational function of `x` as a quotient of polynomials. With `reciprocal` its variable is
`1 / x`. The first atom is `x`. The last component has the linear factors of the sums in `f`, which
the expanded denominator does not show. -/
private partial def readQuotient (x f : Lean.Expr) (reciprocal : Bool) :
    MetaM ((N : ℕ) × Array Lean.Expr × MvPoly (N + 1) × MvPoly (N + 1) ×
      List (MvPoly (N + 1))) := do
  let some ⟨N, atoms, r⟩ ← rationalFunction? #[x] f
    | throwError "the function contains a division by 0"
  for atom in atoms.toList.drop 1 do
    if atom.containsFVar x.fvarId! then
      throwError "the function{indentExpr f}\nis not a rational function of {x}, since it \
        contains{indentExpr atom}"
  match N, r with
  | 0, _ => throwError "internal error"
  | N + 1, r => do
      let degree := max (Multivariate.degreeIn 0 r.num) (Multivariate.degreeIn 0 r.den)
      let turn (degree : ℕ) (p : MvPoly (N + 1)) : MvPoly (N + 1) :=
        if reciprocal then storeExponents <| mvNormalize <| p.map fun (c, e) ↦
          (c, fun i ↦ if i = 0 then degree - e 0 else e i)
        else p
      let mut linear := []
      for e in sums f do
        let some ⟨M, _, s⟩ ← rationalFunction? atoms e | continue
        if h : M = N + 1 then
          for (g, _) in (factored (h ▸ s.num)).2 do
            let g := turn (Multivariate.degreeIn 0 g) g
            if Multivariate.degreeIn 0 g = 1 && !linear.contains g then linear := linear ++ [g]
      return ⟨N, atoms, turn degree r.num, turn degree r.den, linear⟩
where
  /-- The sums and differences in an expression. -/
  sums (e : Lean.Expr) : List Lean.Expr :=
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
        e :: (sums a ++ sums b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HDiv.hDiv, #[_, _, _, _, a, b]) => sums a ++ sums b
    | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) | (``HPow.hPow, #[_, _, _, _, a, _]) =>
        sums a
    | _ => []

/-- The power series of a sequence that is given by cases, from the one of its general term, which
`solve` finds. The divisors are those of the general term. -/
def Coefficients.solve (coefficients : Coefficients) (name : Name)
    (solve : (sequence x : Lean.Expr) → MetaM Solution) (x : Lean.Expr) : MetaM Solution := do
  let nat := mkConst ``Nat
  withLocalDeclsDND (coefficients.conditions.map (`h, ·)) fun hypotheses ↦ do
    let general ← solve coefficients.general x
    withLocalDeclsDND (general.conditions.map (`h, ·)) fun hypotheses' ↦ do
      let mut proof := general.proof.beta hypotheses'
      let mut value := general.value
      let mut current := coefficients.general
      for (k, e) in coefficients.exceptions.reverse do
        proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_ite
          #[current, x, value, proof, mkNatLit k, e]
        let before ← Core.betaReduce (coefficients.general.beta #[mkNatLit k])
        value ← mkAppM ``HAdd.hAdd #[value, ← mkAppM ``HMul.hMul #[
          ← mkAppM ``HSub.hSub #[e, before], ← mkAppM ``HPow.hPow #[x, mkNatLit k]]]
        let some series := (← instantiateMVars (← inferType proof)).getAppArgs[4]?
          | throwError "internal error"
        proof ← mkExpectedTypeHint proof (← mkHasSum series value)
        let previous := current
        current ← withLocalDeclD name nat fun n ↦ do
          mkLambdaFVars #[n] (← mkAppM ``ite #[← mkEq n (mkNatLit k), e, previous.beta #[n]])
      let series ← withLocalDeclD name nat fun n ↦ do
        mkLambdaFVars #[n] (← mkAppM ``HMul.hMul #[← Core.betaReduce (current.beta #[n]),
          ← mkAppM ``HPow.hPow #[x, n]])
      proof ← mkExpectedTypeHint proof (← mkHasSum series value)
      let all := hypotheses ++ hypotheses'
      return {
        value, conditions := coefficients.conditions ++ general.conditions
        proof := ← mkLambdaFVars all proof
        divisors := ← general.divisors.mapM fun (d, h) ↦
          return (d, ← mkLambdaFVars all (h.beta hypotheses')) }

/-- Run `#cas [seriesCoefficient x n, h, …] f`, or `#cas [inverseZTransform x n, h, …] f` with
`reciprocal`. -/
def logCoefficient (reciprocal : Bool) (ref : Syntax) (x n : Ident)
    (assumptions : Array (TSyntax `term)) (stx : TSyntax `term) : CommandElabM Unit := do
  let mode := if reciprocal then "inverseZTransform" else "seriesCoefficient"
  let #[xName, nName] ← declareVariables mode #[x, n] | throwError "internal error: two names"
  let declarations ← DefiniteSum.readDeclarations mode [xName] assumptions [stx]
  if declarations.names.contains nName then
    throwErrorAt stx "{mode}: the function contains {renderName nName}, the index of the \
      coefficients"
  let (statement, summary, details) ← liftTermElabM <|
    declarations.run mode fun known locals hypotheses ↦ do
      withLocalDeclD xName (mkConst ``Real) fun x ↦ do
        let f ← DefiniteSum.realTerm mode ((xName, x) :: known) stx
        let (coefficients, solution) ← try
            let ⟨_, atoms, p, q, linear⟩ ← readQuotient x f reciprocal
            let coefficients ← closedForm atoms p q linear reciprocal
            let sequence ← coefficients.sequence nName
            let general (sequence x : Lean.Expr) := solveRecurrent sequence x none
            let solution ← if reciprocal then
                atReciprocal sequence x (coefficients.solve nName general) (some f)
              else do (← coefficients.solve nName general x).withValue f
            pure (coefficients, solution)
          catch error => throwErrorAt stx "{mode}: {error.toMessageData}"
        let given ← hypotheses.mapM fun h ↦ inferType h
        let conditions? ← DefiniteSum.conditionsText? mode given solution.conditions
        let all := locals ++ hypotheses ++ #[x]
        let proof ← mkLambdaFVars all solution.proof
        let statement ← mkForallFVars all (← inferType solution.proof)
        let proof ← mkExpectedTypeHint proof statement
        let general ← withLocalDeclD nName (mkConst ``Nat) fun n ↦ do
          renderTerm (coefficients.general.beta #[n])
        let exceptions ← coefficients.exceptions.mapM fun (k, e) ↦ do
          return s!"{← renderTerm e} for {renderName nName} = {k}"
        let output := if exceptions.isEmpty then general else
          ", ".intercalate (exceptions ++ [s!"{general} otherwise"])
        let summary : ReportSummary := {
          domain := s!"{renderName nName} ∈ ℕ, {renderName xName} ∈ ℝ"
          input := surfaceText stx
          inputType := if reciprocal then "Z-transform" else "function"
          output
          outputType := if reciprocal then "sequence" else "coefficient"
          conditions? }
        let label := if reciprocal then "Sum of the series in the powers of 1/z" else
          "Sum of the power series"
        let report ← evidenceReportMessage #[{
          label, proposition := statement, proof
          theoremName? := some ``CAS.GeneratingFunction.hasSum_rational_of_mul }]
        return (statement, summary, #[report])
  logReport ref summary details
  offerExample (some statement)

end CAS.Command.GeneratingFunction

namespace CAS.Command

open Lean Elab Command

/-- `#cas [seriesCoefficient x n] f` gives the coefficient `a(n)` of `x ^ n` in the power series of
a rational function `f` whose denominator has rational roots, and proves `HasSum (fun n ↦ a n * x ^
n) (f x)` for the real `x` that satisfy the printed conditions. The function may have parameters,
and the roots are then rational functions of them. -/
syntax (name := casSeriesCoefficientCommand)
  "#cas" "[" &"seriesCoefficient" ident ident ("," term)* "]" term : command

/-- `#cas [inverseZTransform z n] F` gives the sequence `a` with the Z-transform `F`, a rational
function whose denominator has rational roots, and proves `HasSum (fun n ↦ a n / z ^ n) (F z)` for
the real `z` that satisfy the printed conditions. -/
syntax (name := casInverseZTransformCommand)
  "#cas" "[" &"inverseZTransform" ident ident ("," term)* "]" term : command

elab_rules : command
  | `(#cas [seriesCoefficient $x:ident $n:ident $[, $h:term]*] $f:term) =>
      GeneratingFunction.logCoefficient false f x n h f
  | `(#cas [inverseZTransform $z:ident $n:ident $[, $h:term]*] $f:term) =>
      GeneratingFunction.logCoefficient true f z n h f

end CAS.Command
