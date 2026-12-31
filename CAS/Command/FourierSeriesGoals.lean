/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.FourierSeries
public import CAS.Command.PiecewiseIntegralGoals
public meta import CAS.Command.FourierSeries
public meta import CAS.Command.PiecewiseIntegralGoals

/-!
# Fourier series in a proof

Bare `cas` proves the theorems of `#cas [fourierSeries x n in [a, b]] f` and of the sine and cosine
series: that the partial sums converge,
`∀ x ∈ Set.Icc p q, Tendsto (fun N ↦ A + ∑ n ∈ Finset.Icc 1 N, t n x) atTop (𝓝 (f x))`, with the
values at the jumps, and equations with the coefficients `Fourier.cosCoeff f p q n`,
`Fourier.sinCoeff f p q n`, `Fourier.halfCosCoeff f L n` and `Fourier.halfSinCoeff f L n`. The
route `route` is registered under `fourierSeries`.

## Implementation notes

The function is read from the limit, and the interval from the hypothesis on `x`. Whether the series
is the full one, the sine or the cosine series follows from its terms: we compute the series that
are possible and compare them with the one in the goal.
-/

public meta section

namespace CAS.Command.FourierSeries

open Lean Elab Tactic Meta
open CAS.Elaboration
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Expectation
open CAS.Command.ExpectationGoals (conjuncts withoutConditions)
open CAS.Command.Piecewise (withRealFacts closeEquation closeByValues)

/-- Partial sums over `Finset.range`. -/
theorem sum_Icc_one (t : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, t n = ∑ n ∈ Finset.range N, t (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by lia), Finset.sum_range_succ, ih]

/-- Two partial sums with equal constant terms and equal sums. -/
theorem constants_congr {a b s t : ℝ} (h : a = b) (h' : s = t) : a + s = b + t := by rw [h, h']

/-- The convergence of equal partial sums to an equal limit. -/
theorem tendsto_of_eq {S T : ℕ → ℝ} {v w : ℝ}
    (h : Filter.Tendsto T Filter.atTop (nhds v)) (hS : ∀ N, S N = T N) (hw : v = w) :
    Filter.Tendsto S Filter.atTop (nhds w) :=
  hw ▸ h.congr fun N ↦ (hS N).symm

/-- The coefficients in an equation. -/
private def coefficientsOf (e : Expr) : Array Expr :=
  subterms e fun e ↦ !e.hasLooseBVars &&
    ([``Fourier.cosCoeff, ``Fourier.sinCoeff].any (e.isAppOfArity · 4) ||
      [``Fourier.halfCosCoeff, ``Fourier.halfSinCoeff].any (e.isAppOfArity · 3))

/-- A statement that partial sums converge: the partial sums, a function of `N`, and the limit. -/
private def convergence? (e : Expr) : Option (Expr × Expr) := do
  let (``Filter.Tendsto, #[index, value, sums, first, limit]) := e.getAppFnArgs | none
  guard (index.isConstOf ``Nat && value.isConstOf ``Real && first.isAppOf ``Filter.atTop)
  let (``nhds, #[_, _, limit]) := limit.getAppFnArgs | none
  guard (sums.find? (·.isConstOf ``Finset.sum)).isSome
  return (sums, limit)

/-- The goal predicate of `route`. -/
def isFourierGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  return statement target.consumeMData
where
  /-- Whether a proposition is built from such statements. -/
  statement (e : Expr) : Bool := match e with
    | .forallE _ _ body _ => statement body
    | .app (.app (.const ``And _) p) q => statement p && statement q
    | e => match e.getAppFnArgs with
      | (``Eq, #[type, _, _]) => type.isConstOf ``Real &&
          ([``Fourier.cosCoeff, ``Fourier.sinCoeff, ``Fourier.halfCosCoeff,
            ``Fourier.halfSinCoeff].any fun name ↦ (e.find? (·.isConstOf name)).isSome)
      | _ => (convergence? e).isSome

/-- The value of a coefficient, with its proof. -/
private def coefficientValue (unmet : Unmet) (e : Expr) : MetaM (Expr × Expr) := do
  let arguments := e.getAppArgs
  let index := arguments.back!
  let some (kind, isSin) := match e.getAppFn.constName? with
      | some ``Fourier.cosCoeff => some (Kind.full, false)
      | some ``Fourier.sinCoeff => some (.full, true)
      | some ``Fourier.halfCosCoeff => some (.cosine, false)
      | some ``Fourier.halfSinCoeff => some (.sine, true)
      | _ => none
    | throwError "internal error: a coefficient"
  let function := arguments[0]!
  let (lower, upper) ← if kind == .full then pure (arguments[1]!, arguments[2]!)
    else pure (← realNumeral 0, arguments[1]!)
  let var := if function.isLambda then function.bindingName! else `x
  let problem : Problem := { kind, lower, upper, function, var, index := `n }
  let (value, proof) ← problem.value unmet isSin index
  return (value, ← mkExpectedTypeHint proof (← mkEq e value))

/-- A proof of `∀ N, S N = S' N` for the partial sums `written` of a goal at one point and those of
a solution. -/
private def sameSums (written found : Expr) : MetaM Expr :=
  withLocalDeclD `N (mkConst ``Nat) fun N ↦ do
    let split (e : Expr) : MetaM (Expr × Expr) := do
      if e.isAppOf ``Finset.sum then return (← realNumeral 0, e)
      let (``HAdd.hAdd, #[_, _, _, _, a, b]) := e.getAppFnArgs
        | throwError "the partial sums are not of the form A + ∑ n ∈ Finset.Icc 1 N, t n"
      return (a, b)
    let (constant, sum) ← split (written.beta #[N])
    let (constant', sum') ← split (found.beta #[N])
    -- The sum of the solution over the set of the goal.
    let onRange ← mkAppM ``sum_Icc_one #[sum'.appArg!, N]
    let set := sum.getArg! 3
    let (terms', step) ← if set.isAppOf ``Finset.range then do
        let some (_, _, right) := (← inferType onRange).eq? | throwError "internal error: a sum"
        pure (right.appArg!, onRange)
      else pure (sum'.appArg!, ← mkEqRefl sum')
    let terms ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
      withLocalDeclD `hn (← mkAppM ``Membership.mem #[set, n]) fun hn ↦ do
        let first ← mkAppM ``LT.lt #[mkNatLit 0, n]
        let positive? ← prove? first (← `(tactic| (rename_i h; simp at h; lia))) #[hn]
        withLocalDeclsDND (positive?.map fun _ ↦ (`h, first)).toArray fun hs ↦ do
          let proof ← withRealFacts fun close ↦ do
            close (← withoutConditions
              (closeEquation · (sum.appArg!.beta #[n]) (terms'.beta #[n])))
          mkLambdaFVars #[n, hn] ((← instantiateMVars proof).replaceFVars hs positive?.toArray)
    let same ← mkAppM ``Finset.sum_congr #[← mkEqRefl set, terms]
    let constants ← withoutConditions (closeEquation · constant constant')
    let total ← mkAppM ``constants_congr #[constants, ← mkEqTrans same (← mkEqSymm step)]
    let start ← mkEq (written.beta #[N]) (← mkAppM ``HAdd.hAdd #[constant, sum])
    let stop ← mkEq (← mkAppM ``HAdd.hAdd #[constant', sum']) (found.beta #[N])
    let zero (statement : Expr) : MetaM Expr := do
      let some proof ← prove? statement (← `(tactic| first | rfl | simp only [zero_add]))
        | throwError "internal error: a constant term"
      return proof
    mkLambdaFVars #[N] (← mkEqTrans (← zero start) (← mkEqTrans total (← zero stop)))

/-- The interval of `x`, from a hypothesis `x ∈ Set.Icc p q` or with another interval. -/
private def intervalOf? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  for h in (← getLocalHyps).reverse do
    let (``Membership.mem, #[_, _, _, set, x]) := (← instantiateMVars (← inferType h)).getAppFnArgs
      | continue
    unless x.isFVar && x.occurs e do continue
    let (name, #[_, _, p, q]) := set.getAppFnArgs | continue
    if [``Set.Icc, ``Set.Ico, ``Set.Ioc, ``Set.Ioo].contains name then return some (x, p, q, h)
  return none

/-- The statements that were proved so far, with their proofs. -/
private abbrev Known := IO.Ref (Array (Expr × Expr))

/-- Prove that partial sums converge to a limit from a statement of the same form. -/
private def transport (sums limit statement proof : Expr) : MetaM Expr := do
  let some (sums', limit') := convergence? statement | throwError "internal error: a statement"
  let same ← sameSums sums sums'
  let limits ← withoutConditions (closeEquation · limit' limit)
  mkAppM ``tendsto_of_eq #[proof, same, limits]

/-- Prove that partial sums converge: at a variable point of the interval by the series of the
function in the limit, and at other points by the statements in `known`. -/
private def proveConvergence (known : Known) (sums limit : Expr) : MetaM Expr := do
  let whole ← mkLambdaFVars #[] sums
  let some (x, lower, upper, hx) ← intervalOf? (← mkAppM ``Prod.mk #[whole, limit])
    | for (statement, proof) in ← known.get do
        if (convergence? statement).isNone then continue
        let saved ← saveState
        try return ← transport sums limit statement proof
        catch _ => saved.restore
      throwError "the function is read from a limit f x with a hypothesis x ∈ Set.Icc p q, which \
        this goal does not have"
  let function ← mkLambdaFVars #[x] limit
  let has (name : Name) := (sums.find? (·.isConstOf name)).isSome
  let kinds : List Kind := if lower.nat? != some 0 then [.full] else
    match has ``Real.sin, has ``Real.cos with
    | true, false => [.sine, .full]
    | false, true => [.cosine, .full]
    | _, _ => [.full]
  let mut failure? := none
  for kind in kinds do
    let saved ← saveState
    try
      let problem : Problem := { kind, lower, upper, function, var := ← x.fvarId!.getUserName
                                 index := `n }
      let solution ← withoutConditions (solve · problem)
      let statements ← conjuncts solution.convergence.1 solution.convergence.2
      let some (_, main) := statements[0]? | throwError "internal error: no statement"
      -- The conditions on the point.
      let mut proof := mkApp main x
      for _ in [0:statements.size + 1] do
        let .forallE _ condition _ _ ← whnfCore (← inferType proof) | break
        let some h ← prove? condition (← `(tactic| first
            | assumption
            | (rename_i h; constructor <;> linarith [h.1, h.2])
            | (rename_i h; exact ne_of_gt (by linarith [h.1, h.2]))
            | (rename_i h; exact ne_of_lt (by linarith [h.1, h.2])))) #[hx]
          | throwError "the series is known to converge to the function when\
              {indentExpr condition}\nwhich does not follow from the hypotheses"
        proof := mkApp proof h
      let result ← transport sums limit (← Core.betaReduce (← inferType proof)) proof
      known.modify (· ++ statements.extract 1)
      return result
    catch error =>
      saved.restore
      failure? := failure? <|> some error
  throw (failure?.getD (.error .missing "internal error: no series"))

/-- Prove an equation with coefficients. The conditions `n = k` in it are cases. -/
private partial def proveCoefficients (target : Expr) : MetaM Expr := do
  let conditions := subterms target fun e ↦ !e.hasLooseBVars && e.isAppOfArity ``ite 5 &&
    match e.getAppArgs[1]!.eq? with
    | some (_, n, k) => n.isFVar && k.nat?.isSome
    | none => false
  if let some e := conditions[0]? then
    let condition := e.getAppArgs[1]!
    let some (_, n, k) := condition.eq? | throwError "internal error: a case"
    let case (holds : Bool) : MetaM Expr := do
      withLocalDeclD `h (if holds then condition else mkNot condition) fun h ↦ do
        let equation ← mkAppOptM (if holds then ``ite_eq_left else ``ite_eq_right)
          #[condition, e.getAppArgs[2]!, h, mkConst ``Real, e.getAppArgs[3]!, e.getAppArgs[4]!]
        let value := e.getAppArgs[if holds then 3 else 4]!
        let motive := .lam `y (mkConst ``Real) (← kabstract target e) .default
        let changed := motive.beta #[value]
        let proof ← if holds then do
            let motive ← mkLambdaFVars #[n] changed
            mkEqMPR (← mkCongrArg motive h) (← proveCoefficients (motive.beta #[k]))
          else proveCoefficients changed
        let step ← mkEqMPR (← mkCongrArg motive equation) proof
        mkLambdaFVars #[h] step
    return ← mkAppM ``Or.elim #[mkApp (mkConst ``Classical.em) condition, ← case true, ← case false]
  withRealFacts fun close ↦ do
    let values ← (coefficientsOf target).mapM fun e ↦ do
      let (_, proof) ← withoutConditions (coefficientValue · e)
      return (e, proof)
    close (← closeByValues values target)

/-- Prove a conjunction of the statements that the route reads. -/
private partial def proveStatement (known : Known) (target : Expr) : MetaM Expr := do
  let target := target.consumeMData
  if target.isForall then
    return ← forallBoundedTelescope target (some 1) fun xs body ↦ do
      mkLambdaFVars xs (← proveStatement known body)
  if let (``And, #[p, q]) := target.getAppFnArgs then
    return ← mkAppM ``And.intro #[← proveStatement known p, ← proveStatement known q]
  let proof ← match convergence? target with
    | some (sums, limit) => proveConvergence known sums limit
    | none => proveCoefficients target
  mkExpectedTypeHint proof target

/-- The route of bare `cas` for Fourier series, registered under `fourierSeries`. -/
@[cas_route fourierSeries (priority := 1250) (goal := isFourierGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  try goal.assign (← mkExpectedTypeHint (← proveStatement (← IO.mkRef #[]) target) target)
  catch error => throwError "cas Fourier series route: {error.toMessageData}"
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Fourier.tendsto_partialSum }

end CAS.Command.FourierSeries
