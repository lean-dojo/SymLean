/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.EnclosedRelation
public import CAS.Command.NSum
public meta import CAS.Command.EnclosedRelation
public meta import CAS.Command.ExpectationSolver
public meta import CAS.Command.NSum
public meta import CAS.Tactic.CommandShapes
public meta import CAS.Tactic.RouteRegistry

/-!
# Series in a proof

Bare `cas` proves statements about series `∑' k : ℕ, f k` of real numbers, for the summands of
`#cas [nsum k a ∞]`: `Summable f`, `HasSum f v`, equations and inequalities with `∑' k, f k`, and
conjunctions of these. The sums may be over the filter `SummationFilter.conditional ℕ`, which gives
the limit of the partial sums. The route `route` is registered under `series`.

## Implementation notes

Every series is replaced by a variable with decimal bounds, which come from a certificate, or by its
exact value when the certificate finds it. Linear arithmetic, and `cas` for goals with other
functions or constants, prove the rest. The number of digits grows until the bounds decide the goal.
The first terms up to the last zero of a denominator, where Lean's value of the quotient is `0`, are
added separately.
-/

public meta section

namespace CAS.Command.NSumGoals

open Lean Elab Tactic Meta
open CAS.Command.NSum
open CAS.Command.EnclosedRelation
open CAS.Command.Expectation (subterms)

/-! ## Series in a goal -/

/-- A series in a goal. -/
structure Occurrence where
  /-- The function `f`. -/
  summand : Expr
  /-- The summation filter. -/
  filter : Expr
  /-- Whether the filter is `SummationFilter.conditional ℕ`. -/
  ordered : Bool
deriving Inhabited

/-- The function, the filter and the value of `tsum f L`, `Summable f L` or `HasSum f v L`. -/
def parts? (e : Expr) : Option (Expr × Expr × Option Expr) :=
  match e.getAppFnArgs with
  | (``tsum, #[.const ``Real [], .const ``Nat [], _, _, f, L]) => some (f, L, none)
  | (``Summable, #[.const ``Real [], .const ``Nat [], _, _, f, L]) => some (f, L, none)
  | (``HasSum, #[.const ``Real [], .const ``Nat [], _, _, f, v, L]) => some (f, L, some v)
  | _ => none

/-- The series without free variables in an expression. -/
def occurrences (e : Expr) : Array Occurrence := Id.run do
  let mut found : Array Occurrence := #[]
  for part in subterms e fun e ↦ !e.hasFVar && (parts? e).isSome do
    let some (summand, filter, _) := parts? part | continue
    let ordered := filter.isAppOf ``SummationFilter.conditional
    unless ordered || filter.isAppOf ``SummationFilter.unconditional do continue
    unless summand.isLambda do continue
    unless found.any fun o ↦ o.summand == summand && o.filter == filter do
      found := found.push { summand, filter, ordered }
  return found

/-- Whether a proposition is a relation, or a conjunction of propositions, that the route reads. -/
partial def isStatement (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``And, #[p, q]) => isStatement p && isStatement q
  | (name, _) =>
      #[``Summable, ``HasSum, ``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains name

/-- The goal predicate of `route`: the goal is a relation or a conjunction with a series. -/
def isSeriesGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦
  return isStatement target && !(occurrences target).isEmpty

/-! ## The values of the series -/

/-- A series whose first terms are split off. -/
structure Prepared where
  /-- The series in the goal. -/
  occurrence : Occurrence
  /-- The rest of the series. -/
  rest : Series
  /-- The sum of the first terms, with the proof. -/
  first? : Option (ℚ × Expr)

/-- The largest number of first terms that are split off. -/
def maxFirst : ℕ := 200

/-- Read a series, and split off the terms up to the last zero of a denominator. -/
partial def prepare (occurrence : Occurrence) : MetaM Prepared := do
  let series ← readSeries 0 occurrence.summand
  let some last := (zeros 0 series.denominator).getLast?
    | return { occurrence, rest := series, first? := none }
  let n := last + 1
  if maxFirst < n then throwError "the summand has a denominator that is 0 at {last}"
  let range ← mkAppM ``Finset.range #[mkNatLit n]
  let sum ← mkAppM ``Finset.sum #[range, occurrence.summand]
  let result ← Mathlib.Meta.NormNum.deriveSimp (← Simp.mkContext
    (simpTheorems := #[← ({} : SimpTheorems).addConst ``Finset.sum_range_succ,
      ← ({} : SimpTheorems).addConst ``Finset.sum_range_zero])) (e := sum)
  let some value := rational? result.expr
    | throwError "the first terms were not added up:{indentExpr result.expr}"
  return { occurrence, rest := ← readSeries n occurrence.summand
           first? := some (value, ← result.getProof) }
where
  /-- The value of a rational number in normal form. -/
  rational? (e : Expr) : Option ℚ :=
    match e.getAppFnArgs with
    | (``Neg.neg, #[_, _, a]) => (- ·) <$> rational? a
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← rational? a) / (← rational? b)
    | _ => (·.cast) <$> e.nat?

/-- What is known about a series. -/
structure KnownSeries extends Known where
  /-- The series. -/
  occurrence : Occurrence
  /-- The proof of `Summable f`. -/
  summable : Expr

/-- Evaluate a series with `digits` digits after the decimal point. -/
def Prepared.evaluate (series : Prepared) (digits : ℕ) : TermElabM KnownSeries := do
  let occurrence := series.occurrence
  let C ← series.rest.certificate (digits * 10 / 3 + 6)
  let (center, radius) := C.enclosure
  let checkFilter (absolute : Bool) : MetaM Unit := do
    unless absolute || occurrence.ordered do
      throwError "the partial sums converge, but there is no certificate for absolute convergence. \
        Without it Summable is false and ∑' is 0 by definition; the limit of the partial sums is \
        written ∑'[SummationFilter.conditional ℕ]"
  let sum ← mkAppOptM ``tsum #[none, none, none, none, occurrence.summand, occurrence.filter]
  if radius = 0 then
    let (absolute, proof) ← series.rest.exactValue C occurrence.ordered
    checkFilter absolute
    let (value, proof) ← match series.first? with
      | none => pure (center, proof)
      | some (first, hfirst) => do
          let rule := if occurrence.ordered then ``SeriesTail.conditional_hasSum_of_first
            else ``SeriesTail.hasSum_of_first
          pure (first + center, ← mkAppM rule #[hfirst, proof])
    let proof ← fractionValue proof value
    return { occurrence, term := sum, exact := true
             summable := ← mkAppM ``HasSum.summable #[proof]
             facts := #[← mkAppM ``HasSum.tsum_eq #[proof]] }
  let first := (series.first?.map (·.1)).getD 0
  let scale : ℚ := 10 ^ digits
  let lo := ⌈(first + center - radius) * scale⌉ - 1
  let hi := ⌊(first + center + radius) * scale⌋ + 1
  let (absolute, proof) ← series.rest.bounds C (lo / scale - first) (hi / scale - first)
    occurrence.ordered
  checkFilter absolute
  let proof ← match series.first? with
    | none => pure proof
    | some (_, hfirst) =>
        mkAppM (if occurrence.ordered then ``SeriesTail.conditional_bounds_of_first
          else ``SeriesTail.bounds_of_first) #[hfirst, proof]
  let proof ← decimalBounds proof (.enclosure lo hi digits) (literal := true)
  let bounds ← mkAppM ``And.right #[proof]
  return { occurrence, term := sum, exact := false
           summable := ← mkAppM ``And.left #[proof]
           facts := #[← mkAppM ``And.left #[bounds], ← mkAppM ``And.right #[bounds]] }

/-! ## The proof -/

/-- Settle `Summable f` and `HasSum f v` from what is known about the series. -/
def settleSeries? (known : Array KnownSeries) (goal : Expr) (digits : ℕ) :
    TermElabM (Option Outcome) := do
  let some (summand, filter, value?) := parts? goal | return none
  let some series := known.find? fun k ↦
      k.occurrence.summand == summand && k.occurrence.filter == filter
    | throwError "the series in{indentExpr goal}\nhas free variables"
  let some value := value? | return some (.proof series.summable)
  let equation ← mkEq series.term value
  let equivalence ← mkAppOptM ``Summable.hasSum_iff
    #[none, none, none, none, filter, summand, value, none, none, series.summable]
  match ← settleRelation (known.map (·.toKnown)) equation digits "series" with
  | .proof proof => return some (.proof (← mkAppM ``Iff.mpr #[equivalence, proof]))
  | .refutation negation facts =>
      return some (.refutation (← withLocalDeclD `h goal fun h ↦ do
        mkLambdaFVars #[h] (.app negation (← mkAppM ``Iff.mp #[equivalence, h]))) facts)
  | failure => return some failure

/-- The route of bare `cas` for series, registered under `series`. -/
@[cas_route series (priority := 1250) (goal := isSeriesGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let result : Tactic.RouteRegistry.Result := {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``CAS.ClosedForm.SeriesCertificate.exists_hasSum }
  let located {α : Type} (action : TacticM α) : TacticM α :=
    try action catch error =>
      if Tactic.CommandShapes.isRefutation error then throw error
      throwError "cas series route: {error.toMessageData}"
  located do
    let series ← (occurrences target).mapM fun o ↦ (prepare o : MetaM _)
    runWithDigits "series" target precisions fun digits ↦ do
      let known ← series.mapM (·.evaluate digits)
      settle (known.map (·.toKnown)) target digits "series" (settleSeries? known · digits)
    return result

end CAS.Command.NSumGoals
