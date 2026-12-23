/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.LinearAlgebra.NumericSolve
public import CAS.Command.Systems

/-!
# Certified zeros of systems: `#cas [findRoot x in [a, b], y in [c, d]] (e₁ ∧ e₂)`

For `n` equations in `n` unknowns, the command searches a box for a common solution, prints it as
decimals `m` with `d` places, and proves that exactly one solution has every coordinate within
`10 ^ (-d)` of the printed one:

`∃! x : Fin n → ℝ, (∀ i, |x i - m i| ≤ 1 / 10 ^ d) ∧ e₁ ∧ … ∧ eₙ`,

with `x 0`, `x 1`, … for the unknowns in the order of the brackets.

## Implementation notes

The search is Newton's method over `ℚ` from the centers of a grid of cells in the box, those with
the smallest residual first; values and partial derivatives are midpoints of the enclosures of
`DigitsEval.eval`. None of this is trusted. The kernel evaluates `Verified.Expr.systemCheck` on the
box of the statement: the expressions are valid there, the enclosures of their partial derivatives
have an approximate inverse `R` with row sums of `|1 - R J|` at most `q < 1`, and the residual at
the printed point satisfies `|R f(m)| ≤ (1 - q) 10 ^ (-d)`.
`Verified.Expr.existsUnique_zero_of_systemCheck` turns this into the theorem. At a solution where
the Jacobian is singular there is no such `R`, and the command refuses.

## References

* R. Krawczyk, "Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken",
  *Computing* 4 (1969), pp. 187-201, <https://doi.org/10.1007/BF02234767>.
* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>. Section 13
  for nonlinear systems.
-/

public meta section

namespace CAS.Command.FindRootSystem

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Command.LinearAlgebra
open CAS.Continuum
open CAS.Continuum.MatrixVerification

variable {n : Nat}

/-- The midpoints of the enclosures of the values of `f` at the rational point `x`. -/
def valuesAt? (p : DigitsEval.Precision) (f : Fin n → Verified.Expr (Fin n)) (x : Array ℚ) :
    Option (Array ℚ) :=
  (entries f).mapM fun g ↦ RationalInterval.center <$>
    DigitsEval.eval p (fun i : Fin n ↦ .const (x.getD i 0)) g

/-- One Newton step from `x`, with the new point rounded to `p.bits` binary places, and the largest
coordinate of the step. It is `none` when a value has no enclosure or the Jacobian is singular. -/
def newtonStep? (p : DigitsEval.Precision) (f : Fin n → Verified.Expr (Fin n))
    (partials : Array (Array (Verified.Expr (Fin n)))) (x : Array ℚ) : Option (Array ℚ × ℚ) := do
  let env (i : Fin n) : RationalInterval := .const (x.getD i 0)
  let values ← valuesAt? p f x
  let jacobian : QMatrix ← partials.mapM (·.mapM fun g ↦
    RationalInterval.center <$> DigitsEval.eval p env g)
  let step ← (← jacobian.inverse?).mulVec values
  let next := (x.zip step).map fun (a, s) ↦ (⌊(a - s) * 2 ^ p.bits⌋ : ℚ) / 2 ^ p.bits
  return (next, step.foldl (fun m s ↦ max m |s|) 0)

/-- Newton's method from `x`, for at most `fuel` steps, until a step is at most `tolerance`; it
stops without a result when a coordinate leaves its interval of `region`. -/
def newton? (p : DigitsEval.Precision) (f : Fin n → Verified.Expr (Fin n))
    (partials : Array (Array (Verified.Expr (Fin n)))) (region : Array (ℚ × ℚ)) (tolerance : ℚ) :
    Nat → Array ℚ → Option (Array ℚ)
  | 0, _ => none
  | fuel + 1, x => do
      let (next, step) ← newtonStep? p f partials x
      guard <| (next.zip region).all fun (a, lo, hi) ↦ lo ≤ a && a ≤ hi
      if step ≤ tolerance then return next
      newton? p f partials region tolerance fuel next

/-- The number of cells of the search grid in each coordinate of `n`: the largest `m ≤ 9` with
`m ^ n ≤ 256`, and at least one. -/
def cells (n : Nat) : Nat :=
  ((List.range 10).filter fun m ↦ 0 < m && m ^ n ≤ 256).getLastD 1

/-- The centers of the cells of the search grid in `box`. -/
def gridPoints (box : Array (ℚ × ℚ)) : Array (Array ℚ) :=
  let m := cells box.size
  box.foldl (init := #[#[]]) fun points (lo, hi) ↦ points.flatMap fun point ↦
    (Array.range m).map fun k ↦ point.push (lo + (hi - lo) * (2 * k + 1) / (2 * m))

/-- A common zero of `f` in `box` as an approximation with an error far below `10 ^ (-digits)`, by
Newton's method from the 24 points of the grid with the smallest residuals. -/
def search? (p : DigitsEval.Precision) (digits : Nat) (f : Fin n → Verified.Expr (Fin n))
    (partials : Array (Array (Verified.Expr (Fin n)))) (box : Array (ℚ × ℚ)) :
    Option (Array ℚ) := do
  let coarse := DigitsEval.precisionFor 8
  -- Newton iterates may leave the box on their way to a zero in it.
  let region := box.map fun (lo, hi) ↦ (lo - (hi - lo), hi + (hi - lo))
  let starts := (gridPoints box).filterMap fun x ↦
    (valuesAt? coarse f x).map fun values ↦ (values.foldl (fun m v ↦ max m |v|) 0, x)
  let starts := (starts.qsort fun a b ↦ a.1 < b.1).extract 0 24
  let inside (x : Array ℚ) : Bool := (x.zip box).all fun (a, lo, hi) ↦
    lo - 1 / 10 ^ digits ≤ a && a ≤ hi + 1 / 10 ^ digits
  starts.findSome? fun (_, x) ↦ do
    let near ← newton? coarse f partials region (1 / 2 ^ 20) 40 x
    let zero ← newton? p f partials region (1 / 10 ^ (digits + 2)) 12 near
    guard (inside zero)
    return zero

/-- The certificate at the rounded point `center`: the integer data and the enclosures of the values
there, when the check passes in compiled code. -/
def certificate? (p : DigitsEval.Precision) (digits : Nat) (f : Fin n → Verified.Expr (Fin n))
    (partials : Array (Array (Verified.Expr (Fin n)))) (center : Fin n → ℚ) :
    Option (ScaledInverse n × (Fin n → ℤ × ℕ)) := do
  let radius : ℚ := 1 / 10 ^ digits
  if h : 0 ≤ radius then
    let box := Verified.Expr.boxAround center radius h
    let rows ← partials.mapM (·.mapM (DigitsEval.eval p box))
    let data ← ScaledInverse.propose? p.bits fun i j ↦ (rows.getD i #[]).getD j (.const 0)
    let values ← (entries f).mapM fun g ↦
      midRad p.bits <$> DigitsEval.eval p (fun i ↦ .const (center i)) g
    let value (i : Fin n) := values.getD i (0, 0)
    guard <| Verified.Expr.systemCheck p f center radius data (fun i ↦ (value i).1)
      fun i ↦ (value i).2
    return (data, value)
  else none

/-- The proof of `(∀ i, (f i).eval x = 0) ↔ (f₀).eval x = 0 ∧ (f₁).eval x = 0 ∧ …` for every `x`,
where `f` is the vector of the terms `fᵢ`. -/
def conjunctionProof (f : Lean.Expr) (values : Array Lean.Expr) : MetaM Lean.Expr := do
  let n := values.size
  withLocalDeclD `x (vectorType n (mkConst ``Real)) fun x ↦ do
    let zero (e : Lean.Expr) : MetaM Lean.Expr := do
      mkEq (← mkAppM ``Verified.Expr.eval #[x, e]) (← mkNumeral (mkConst ``Real) 0)
    let predicate ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n)) fun i ↦ do
      mkLambdaFVars #[i] (← zero (mkApp f i))
    let equations ← values.mapM zero
    let conjunction := equations.pop.foldr mkAnd equations.back!
    let statement ← mkAppM ``Iff
      #[← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n)) fun i ↦ do
        mkForallFVars #[i] (← zero (mkApp f i)), conjunction]
    mkLambdaFVars #[x] (← mkExpectedTypeHint (← proof n predicate) statement)
where
  /-- The proof for the predicate `P` on `Fin k`, for `1 ≤ k`. -/
  proof (k : Nat) (P : Lean.Expr) : MetaM Lean.Expr := do
    match k with
    | 0 | 1 => mkAppOptM ``Fin.forall_fin_one #[some P]
    | k + 1 =>
      let rest ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit k)) fun i ↦ do
        mkLambdaFVars #[i] (mkApp P (← mkAppM ``Fin.succ #[i])).headBeta
      mkAppM ``Iff.trans #[← mkAppOptM ``Fin.forall_fin_succ #[some (mkNatLit k), some P],
        ← mkAppOptM ``and_congr_right' #[none, none, some (.headBeta (mkApp P
          (← mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) (mkNatLit (k + 1))),
            some (mkRawNatLit 0), none]))), some (← proof k rest)]]

/-- The proof of the theorem of `#cas [findRoot x in [a, b], …]` for the system `f` and a
certificate of `certificate?` at precision `p`. With `equation`, a difference that vanishes is
stated as an equation. -/
def rootProof (p : DigitsEval.Precision) (digits : Nat) (f : Fin n → Verified.Expr (Fin n))
    (center : Fin n → ℚ) (data : ScaledInverse n) (value : Fin n → ℤ × ℕ) (equation : Bool) :
    MetaM Lean.Expr := do
  let functions ← (entries f).mapM quoteVerifiedExpr
  let exprType ← mkAppM ``Verified.Expr #[mkApp (mkConst ``Fin) (mkNatLit n)]
  let system := vectorOf exprType functions
  let centerTerms ← (entries center).mapM (SpecialFunctions.quoteDecimal digits)
  let centerTerm := vectorOf (mkConst ``Rat) centerTerms
  let partialProof ← mkAppOptM ``Verified.Expr.existsUnique_zero_of_systemCheck
    #[some (mkNatLit n), some (toExpr p), some system, some centerTerm,
      some (← SpecialFunctions.quoteDecimal digits (1 / 10 ^ digits)),
      some (scaledInverseTerm data),
      some (vectorOf (mkConst ``Int) ((entries value).map fun r ↦ toExpr r.1)),
      some (vectorOf (mkConst ``Nat) ((entries value).map fun r ↦ toExpr r.2))]
  let checked ← applyCheck "findRoot" p partialProof
  Digits.cleanProof (← mkAppM' checked #[← castVectorProof centerTerm centerTerms,
      ← conjunctionProof system functions])
    (SpecialFunctions.ratCastLemmas ++ [``Rat.cast_pow] ++
      if equation then [``sub_eq_zero] else [])

/-- The function of an equation `g = h`, or of an expression `g` standing for `g = 0`, in the
unknowns `names`, and whether it was an equation. -/
def parseEquation (names : Array Name) (stx : Syntax) :
    CommandElabM (Verified.Expr (Fin names.size) × Bool) := do
  let (equation, function) ← match SpecialFunctions.unparen stx with
    | `($l:term = $r:term) => pure (true, ← `(($l) - ($r)))
    | other => pure (false, ⟨other⟩)
  let reified ← parseExact function names.toList
  if h : reified.names.length = names.size then
    return (h ▸ reified.expr, equation)
  else throwErrorAt stx "findRoot: the equation mentions symbols other than the unknowns"

/-- Run `#cas [findRoot x in [a, b], y in [c, d], …] (e₁ ∧ e₂ ∧ …)`. -/
def logFindRootSystem (ref : Syntax) (digits : Nat)
    (bindings : Array (TSyntax `ident × Syntax × Syntax)) (input : Syntax) :
    CommandElabM Unit := do
  if digits = 0 || digits > 30 then throwErrorAt ref "findRoot accepts between 1 and 30 digits"
  let names := bindings.map (·.1.getId)
  let n := names.size
  unless names.toList.eraseDups.length = n do
    throwErrorAt ref "findRoot: an unknown has two intervals"
  let box ← bindings.mapM fun (_, a, b) ↦ do
    let lo ← SpecialFunctions.parseRational "findRoot" a
    let hi ← SpecialFunctions.parseRational "findRoot" b
    unless lo < hi do throwErrorAt a "findRoot needs rational endpoints a < b"
    pure (lo, hi)
  let equations := Systems.conjuncts input
  unless equations.length = n do
    throwErrorAt input "findRoot needs as many equations as unknowns; equations: \
      {equations.length}, unknowns: {n}"
  let parsed ← equations.toArray.mapM (parseEquation names)
  let f (i : Fin names.size) : Verified.Expr (Fin names.size) := (parsed.getD i (.nat 0, false)).1
  let partials := (entries f).map fun g ↦ Array.ofFn fun j ↦ Verified.Expr.closedPartial j g
  let base := DigitsEval.precisionFor (digits + 10)
  let some zero := search? base digits f partials box
    | throwErrorAt input "findRoot: Newton's method found no common zero in the box from \
        {(gridPoints box).size} starting points; a smaller box may help"
  let center (i : Fin names.size) : ℚ := roundDecimal digits (zero.getD i 0)
  let some (round, data, value) ← DigitsEval.firstRound? 3 fun round ↦
      return certificate? (base.doubled round) digits f partials center
    | throwErrorAt input "findRoot: the zero near {decimalVector digits (entries center)} has no \
        certificate; the Jacobian may be singular there, or another zero lies within 10^-{digits}"
  let p := base.doubled round
  let proof ← liftTermElabM <| rootProof p digits f center data value (parsed.any (·.2))
  let coordinates := ", ".intercalate <| (names.toList.zip (entries center).toList).map
    fun (x, m) ↦ s!"{x} = {FindRoot.decimalText digits m}"
  logReport ref {
    domain := ", ".intercalate <| (names.toList.zip box.toList).map
      fun (x, lo, hi) ↦ s!"{x} ∈ [{lo}, {hi}]"
    input := surfaceText input
    inputType := "system of equations in ℝ"
    output := s!"{coordinates}, each ± 10^-{digits}"
    outputType := "certified simple root"
  } #[
    computationNode "Certified root" #[
      m!"Zero found by Newton's method from a grid of the box (not proof)",
      m!"Unique zero within 10^-{digits} of the printed point: row sums of |1 - R J| at most \
        {boundText data} for an approximate inverse R of the Jacobian J on that box, checked by \
        the kernel"],
    ← liftTermElabM <| Algebra.checkedEvidence "findRoot" "Unique root near the printed point"
      (← liftTermElabM (inferType proof)) proof]

end CAS.Command.FindRootSystem

namespace CAS.Command

open Lean Elab Command

/-- `#cas [findRoot x in [a, b], y in [c, d], …] (e₁ ∧ e₂ ∧ …)` finds a common solution of `n`
equations in `n ≥ 2` unknowns, prints it with `d` decimal places, and proves that exactly one
solution has every coordinate within `10 ^ (-d)` of the printed one.

## Theorem
For the printed point `m`, the report proves
`∃! x : Fin n → ℝ, (∀ i, |x i - m i| ≤ 1 / 10 ^ d) ∧ e₁ ∧ … ∧ eₙ`, with `x 0`, `x 1`, … for the
unknowns in the order of the brackets
(`CAS.Verified.Expr.existsUnique_zero_of_systemCheck`).

## Conditions and limits
The endpoints are closed rational expressions, and there are as many equations as unknowns. An
equation is `g = h`, or an expression `g` for `g = 0`, in the unknowns alone and in the calculator
grammar of `#cas [N d]`. Newton's method starts from the centers of at most 256 cells of the box,
the 24 with the smallest residuals. The box says where to search: the theorem is about the
printed point, and the box may hold other solutions. The kernel checks an approximate inverse of
the Jacobian on the cube around the printed point, so a solution with a singular Jacobian is
refused.

## Options
`(digits := d)`: the number of decimal places, 1 to 30, default 10.

## Examples
```lean
#cas [findRoot x in [0, 1], y in [0, 1]] (cos x = y ∧ sin y = x)
```
```output
Output (certified simple root): x = 0.6948196907, y = 0.7681691567, each ± 10^-10
```

## In a proof
The tactic `cas` does not prove statements of this form. In one unknown it proves that a root exists
between two rational bounds.

## See also
Mathematica `FindRoot`, SymPy `nsolve`. The mode `solve` for all solutions of a polynomial system,
and `linearSolve` with `(digits := d)` for a linear one.

## Possible issues
```lean
#cas [findRoot x in [-1, 2], y in [-1, 2]] (x^2 + y^2 = 0 ∧ x = y)
```
```output
findRoot: Newton's method found no common zero in the box from 81 starting points; a smaller box may
help
```
The Jacobian is singular at the solution `(0, 0)`, which has no certificate here.
-/
syntax (name := casFindRootSystemCommand)
  "#cas" optConfig "[" &"findRoot" cegaIntervalBinding "," cegaIntervalBinding,+ "]" term : command

elab_rules : command
  | `(#cas $cfg:optConfig [findRoot $first:cegaIntervalBinding, $rest:cegaIntervalBinding,*]
      $expr:term) => do
      let bindings ← (#[first] ++ rest.getElems).mapM fun binding ↦ match binding with
        | `(cegaIntervalBinding| $x:ident in [$a:term, $b:term]) => pure (x, a.raw, b.raw)
        | _ => throwErrorAt binding "expected `x in [a, b]`"
      FindRootSystem.logFindRootSystem expr (← parseDigitsOption "findRoot" cfg 10) bindings expr

end CAS.Command
