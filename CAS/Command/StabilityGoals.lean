/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Stability
public import CAS.Tactic.Syntax
public meta import CAS.Command.Stability
public meta import CAS.Tactic.RouteRegistry

/-!
# Stability of polynomials and matrices in a proof

Bare `cas` proves statements about the region of all complex roots of a polynomial, by the test of
`#cas [stable s]` for `s.re < 0` and that of `#cas [schurStable z]` for `‖z‖ < 1`:

* `∀ s : ℂ, L = R → s.re < 0`, when the hypotheses give the conditions of the test, and
  `s.re < 0` from a hypothesis `L = R` about the local variable `s`;
* `(∀ s : ℂ, L = R → s.re < 0) ↔ C`, when `C` is equivalent to these conditions;
* `∃ s : ℂ, L = R ∧ 0 ≤ s.re`, when the hypotheses refute them;
* the same with `s ∈ spectrum ℂ M` in place of the equation, for a matrix literal `M`.

The coefficients and the entries are polynomials in real parameters. The route `route` is
registered under `stable`.

## Implementation notes

The hypotheses `a < b` between real numbers whose variables all occur in the equation are the
assumptions of the test (`Stability.solve`). The conditions of the test, and the sign of the
leading coefficient when these assumptions do not give it, are closed by `assumption`,
`positivity`, `linarith`, `nlinarith` or `grind` from the whole context.
-/

public meta section

namespace CAS.Command.StabilityGoals

open Lean Elab Tactic Meta
open CAS.Polynomial CAS.Command.Stability

/-- What the target says about the roots. -/
inductive Shape where
  /-- Every root is in the region. -/
  | all (roots : Roots) (region : StabilityRegion)
  /-- Every root is in the region exactly when `condition` holds; `reversed` when the condition is
  the left side of the equivalence. -/
  | equivalence (roots : Roots) (region : StabilityRegion) (condition : Expr) (reversed : Bool)
  /-- Some root is outside the region. -/
  | outside (roots : Roots) (region : StabilityRegion)
  /-- The local variable `s` is in the region; the proofs are those that it is a root. -/
  | root (candidates : Array (Roots × Expr)) (region : StabilityRegion) (s : Expr)

/-- The region whose membership `s ∈ region` (`inside`) or `s ∉ region` the proposition `p` is. -/
def region? (inside : Bool) (s p : Expr) : MetaM (Option StabilityRegion) := do
  [StabilityRegion.leftHalfPlane, .unitDisc].findM? fun region ↦ do
    withReducible <| isDefEq p.consumeMData (← regionProp region inside s)

/-- The roots when the proposition `p` says that `s` is one: an equation between complex numbers, or
`s ∈ spectrum ℂ M` for a matrix `M` of a numeral size. -/
def roots? (s p : Expr) : MetaM (Option Roots) := do
  let p := p.consumeMData
  if let some (type, lhs, rhs) := p.eq? then
    unless type.isConstOf ``Complex do return none
    return some (.equation (← mkLambdaFVars #[s] lhs) (← mkLambdaFVars #[s] rhs))
  let (``Membership.mem, #[_, _, _, set, member]) := p.getAppFnArgs | return none
  unless member == s do return none
  let (``spectrum, #[field, type, _, _, _, matrix]) := set.getAppFnArgs | return none
  unless field.isConstOf ``Complex && !matrix.containsFVar s.fvarId! do return none
  let (``Matrix, #[.app (.const ``Fin []) rows, _, entry]) := type.getAppFnArgs | return none
  let some size := rows.nat? | return none
  unless entry.isConstOf ``Complex do return none
  return some (.spectrum matrix size)

/-- The roots of `∀ s : ℂ, s is a root → s ∈ region`, with the region. -/
def allRoots? (p : Expr) : MetaM (Option (Roots × StabilityRegion)) := do
  let .forallE name (.const ``Complex []) body _ := p.consumeMData | return none
  withLocalDeclD name (mkConst ``Complex) fun s ↦ do
    let .forallE _ contained conclusion _ := (body.instantiate1 s).consumeMData | return none
    if conclusion.hasLooseBVars then return none
    let some roots ← roots? s contained | return none
    let some region ← region? true s conclusion | return none
    return some (roots, region)

/-- The shape of a target, if it is one of those of the route. -/
def shape? (target : Expr) : MetaM (Option Shape) := do
  let target := target.consumeMData
  if let some (roots, region) ← allRoots? target then return some (.all roots region)
  if let some (a, b) := target.iff? then
    if let some (roots, region) ← allRoots? a then
      return some (.equivalence roots region b false)
    if let some (roots, region) ← allRoots? b then
      return some (.equivalence roots region a true)
    return none
  if let (``Exists, #[.const ``Complex [], predicate]) := target.getAppFnArgs then
    let .lam name type body _ := predicate | return none
    return ← withLocalDeclD name type fun s ↦ do
      let some (contained, outside) := (body.instantiate1 s).consumeMData.and? | return none
      let some roots ← roots? s contained | return none
      let some region ← region? false s outside | return none
      return some (.outside roots region)
  let some (_, value, _) := target.lt? | return none
  let some s := value.find? fun e ↦ e.isFVar | return none
  unless (← whnfR (← inferType s)).isConstOf ``Complex do return none
  let some region ← region? true s target | return none
  let mut candidates := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    unless type.containsFVar s.fvarId! do continue
    if let some roots ← roots? s type then candidates := candidates.push (roots, decl.toExpr)
  return if candidates.isEmpty then none else some (.root candidates region s)

/-- The goal predicate of `route`: the target has one of its shapes, after any parameters and
assumptions in front. -/
partial def isStabilityGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  if (← shape? target).isSome then return true
  let .forallE name type body info := target.consumeMData | return false
  withLocalDecl name info type fun x ↦ isStabilityGoal (body.instantiate1 x)

/-- The hypotheses `a < b` between real numbers whose variables all occur in the equation or the
matrix of the roots. -/
def assumptions (roots : Roots) : MetaM (Array Expr) := do
  let input := match roots with
    | .equation lhs rhs => mkApp2 (mkConst `equation) lhs rhs
    | .spectrum matrix _ => matrix
  (← getLCtx).decls.toArray.filterMapM fun decl? ↦ do
    let some decl := decl? | return none
    if decl.isImplementationDetail then return none
    let some (type, a, b) := (← instantiateMVars decl.type).consumeMData.lt? | return none
    unless type.isConstOf ``Real do return none
    if (mkApp2 (mkConst `sides) a b).hasAnyFVar (!input.containsFVar ·) then return none
    return some decl.toExpr

/-- Close one condition on the parameters from the context. -/
def conditionTactic : TacticM (TSyntax `tactic) :=
  `(tactic| first | assumption | positivity | linarith | nlinarith | grind)

/-- The solution for the roots, where the assumptions are those of the context. -/
def solution (roots : Roots) (region : StabilityRegion) : TacticM Solution := do
  let facts ← assumptions roots
  match ← solve region roots facts with
  | .solved solution => return solution
  | .leadingSign positive =>
      let some proof ← prove? positive (← conditionTactic)
        | throwError "cas stable route: the hypotheses do not give the sign of the leading \
            coefficient; the test needs{indentExpr positive}"
      match ← solve region roots (facts.push proof) with
      | .solved solution => return solution
      | .leadingSign _ => throwError "cas stable route: internal error"

/-- A proof that every root is in the region, from the conditions in the context. -/
def allProof (roots : Roots) (region : StabilityRegion) : TacticM Expr := do
  let solution ← solution roots region
  let some conditions := solution.conditions
    | throwError "cas stable route: some root is outside the region for all values of the \
        parameters that the hypotheses allow"
  let tactic ← conditionTactic
  let mut proofs := #[]
  for condition in conditions do
    let some proof ← prove? condition tactic
      | throwError "cas stable route: some root is outside the region unless\
          {indentExpr condition}\nand the hypotheses do not give this condition"
    proofs := proofs.push proof
  let conjunction ← match proofs.back? with
    | none => pure (mkConst ``True.intro)
    | some last => proofs.pop.foldrM (fun proof acc ↦ mkAppM ``And.intro #[proof, acc]) last
  mkAppM ``Iff.mpr #[solution.proof, conjunction]

/-- The route of bare `cas` for the region of the roots of a polynomial, registered under
`stable`. -/
@[cas_route stable (priority := 1250) (goal := isStabilityGoal)]
partial def route : Tactic.RouteRegistry.Closer := fun side? ↦ withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some shape ← shape? target
    | unless target.consumeMData.isForall do
        throwError "cas stable route: expected a statement about all roots of a \
          polynomial or all eigenvalues of a matrix"
      let (_, goal) ← (← getMainGoal).intro1P
      replaceMainGoal [goal]
      return ← route side?
  let proof ← match shape with
    | .all roots region => allProof roots region
    | .root candidates region s => do
        let mut failure : Option Exception := none
        for (roots, contained) in candidates do
          try
            let proof := mkApp2 (← allProof roots region) s contained
            closeMainGoal `cas (← mkExpectedTypeHint proof target)
            return { replay := ← `(tactic| cas), finalAttribution? := attribution }
          catch error => failure := failure <|> some error
        throw (failure.getD (.error .missing "cas stable route: internal error"))
    | .equivalence roots region condition reversed => do
        let solution ← solution roots region
        let some same ← prove? (mkIff solution.condition condition) (← `(tactic|
            constructor <;> intro h <;> (try casesm* _ ∧ _) <;> (try constructorm* _ ∧ _) <;>
              first | trivial | assumption | contradiction | positivity | linarith | nlinarith |
                grind))
          | throwError "cas stable route: the roots are in the region exactly when\
              {indentExpr solution.condition}\nwhich is not identified with{indentExpr condition}"
        let proof ← mkAppM ``Iff.trans #[solution.proof, same]
        if reversed then mkAppM ``Iff.symm #[proof] else pure proof
    | .outside roots region => do
        let solution ← solution roots region
        let some refutation ← prove? (mkNot solution.condition) (← `(tactic|
            intro h <;> (try casesm* _ ∧ _) <;>
              first | contradiction | linarith | nlinarith | grind))
          | throwError "cas stable route: every root is in the region exactly when\
              {indentExpr solution.condition}\nand the hypotheses do not refute this"
        let never ← mkAppM ``iff_false_intro #[refutation]
        mkAppM ``exists_excludes_of_forall_contains_iff
          #[← mkAppM ``Iff.trans #[solution.proof, never]]
  closeMainGoal `cas (← mkExpectedTypeHint proof target)
  return { replay := ← `(tactic| cas), finalAttribution? := attribution }
where
  /-- The theorem of the test. -/
  attribution : Option Name := some ``forall_contains_iff_of_stabilityCertified

end CAS.Command.StabilityGoals
