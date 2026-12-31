/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.QuadraticMinimum
public meta import CAS.Command.QuadraticMinimum

/-!
# Least squares solutions of linear systems: `#cas [leastSquares] (A, b)`

`leastSquares` finds the vectors `x` for which `A *ᵥ x` is as close as possible to `b`, for a matrix
and a vector given by their entries, which may contain parameters. The square of the distance
`(A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)` is a quadratic function of the entries of `x`, so
`CAS.Command.Quadratic.minimize` gives its minimum with all minimizers, also when the columns of `A`
are linearly dependent.

## Main definitions

* `System`, `System.answer`: the theorem about a system.
* `logLeastSquares`: the command.
-/

@[expose] public section

namespace CAS.Command.LeastSquares

open Matrix

/-- The square of the distance of `A *ᵥ x` and `b` as a sum over lists, which computes to the sum
over the entries. -/
theorem dotProduct_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) =
      (List.ofFn fun i ↦ ((List.ofFn fun j ↦ A i j * x j).sum - b i) ^ 2).sum := by
  simp only [List.sum_ofFn, sq]
  rfl

/-- A vector is a literal when its first entry and the vector of the others are. -/
theorem eq_vecCons {n : ℕ} {x : Fin (n + 1) → ℝ} {a : ℝ} {v : Fin n → ℝ} (h : x 0 = a)
    (hv : (fun i ↦ x i.succ) = v) : x = Matrix.vecCons a v := by
  subst h hv
  exact (Fin.cons_self_tail x).symm

/-- The vector without entries. -/
theorem eq_vecEmpty (x : Fin 0 → ℝ) : x = ![] := Subsingleton.elim _ _

end CAS.Command.LeastSquares

end

public meta section

namespace CAS.Command.LeastSquares

open Lean Elab Command Meta
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Command.InfoView
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Tactic.RealExpression (vectorLiteral finLiteral)
open CAS.Command.Expectation (withConditions realTermOver namesOf readAssumption)
open CAS.Command.LinearAlgebra (matrixRows vectorEntries)
open CAS.Command.Quadratic (Problem)

/-- The proof of `x = ![v₀, …]` from the proofs of `x i = vᵢ`. -/
private def vectorProof (x : Lean.Expr) (entries : Array (Lean.Expr × Lean.Expr)) :
    MetaM Lean.Expr := do
  let rec build (x : Lean.Expr) (n : ℕ) : List (Lean.Expr × Lean.Expr) → MetaM Lean.Expr
    | [] => mkAppM ``eq_vecEmpty #[x]
    | (value, proof) :: rest => do
        let tail ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit (n - 1))) fun i ↦ do
          mkLambdaFVars #[i] (x.beta #[← mkAppM ``Fin.succ #[i]])
        let hv ← build tail (n - 1) rest
        mkAppOptM ``eq_vecCons #[mkNatLit (n - 1), x, value, none, proof, hv]
  build x entries.size entries.toList

/-- A linear system `A *ᵥ x = b`, given by terms and by the entries. -/
structure System where
  /-- The matrix. -/
  matrix : Lean.Expr
  /-- The vector. -/
  vector : Lean.Expr
  /-- The rows of the matrix. -/
  rows : Array (Array Lean.Expr)
  /-- The entries of the vector. -/
  right : Array Lean.Expr

/-- The number of unknowns. -/
def System.width (system : System) : ℕ := (system.rows[0]?.getD #[]).size

/-- The theorem about the least squares solutions of a system. -/
structure Answer where
  /-- The square of the distance, `(A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)`. -/
  distance : Lean.Expr
  /-- Its minimum. -/
  value : Lean.Expr
  /-- The values of the entries of `x`, where `x j` is its own value when it is free. -/
  entries : Array Lean.Expr
  /-- The equation `x = ![…]` for the minimizers, `none` when every vector is one. -/
  equation? : Option Lean.Expr
  /-- The theorem. -/
  proposition : Lean.Expr
  /-- The proof. -/
  proof : Lean.Expr
  deriving Inhabited

/-- The least squares solutions of a system, for the vector `x`. The entries of `x` that a system
with dependent columns leaves free are written as `x j`. -/
def System.answer (system : System) (unmet : Expectation.Unmet) (x : Lean.Expr) :
    MetaM Answer := do
  let real := mkConst ``Real
  let n := system.width
  let coordinates ← (Array.range n).mapM fun j ↦ return mkApp x (← finLiteral j n)
  -- The square of the distance as a function of the entries of `x`.
  let zero ← realNumeral 0
  let add (a b : Lean.Expr) := mkAppOptM ``HAdd.hAdd #[real, real, real, none, a, b]
  let objective (xs : Array Lean.Expr) : MetaM Lean.Expr := do
    let squares ← (system.rows.zip system.right).mapM fun (row, b) ↦ do
      let products ← (row.zip xs).mapM fun (a, x) ↦ mkAppM ``HMul.hMul #[a, x]
      let sum ← products.foldrM (init := zero) add
      mkAppM ``HPow.hPow #[← mkAppM ``HSub.hSub #[sum, b], mkNatLit 2]
    squares.foldrM (init := zero) add
  let expansion ← mkAppM ``dotProduct_eq_sum #[system.matrix, system.vector, x]
  let some (_, distance, _) := (← instantiateMVars (← inferType expansion)).eq?
    | throwError "internal error: the distance"
  let expansion ← mkExpectedTypeHint expansion (← mkEq distance (← objective coordinates))
  let names := (Array.range n).map fun j ↦
    (Name.mkSimple s!"x{j}", fun _ ↦ (pure real : MetaM Lean.Expr))
  withLocalDeclsD names fun points ↦ do
    let problem : Problem := { unknowns := points, objective := ← objective points }
    let .minimum value solution proof ← Quadratic.minimize unmet problem
      | throwError "internal error: a sum of squares is bounded below"
    let atEntries (e : Lean.Expr) := e.replaceFVars points coordinates
    let equal ← mkEq distance value
    let bound ← mkAppM ``LE.le #[value, distance]
    let condition := atEntries <|
      mkAndN (← solution.mapM fun (x, s) ↦ mkEq x s).toList
    let motive ← withLocalDeclD `J real fun J ↦ do
      mkLambdaFVars #[J] <| mkAnd (← mkAppM ``LE.le #[value, J]) (mkIff (← mkEq J value) condition)
    let proof ← mkEqMPR (← mkCongrArg motive expansion) (atEntries (← instantiateMVars proof))
    let proof ← mkExpectedTypeHint proof (mkAnd bound (mkIff equal condition))
    if solution.isEmpty then
      return { distance, value, entries := coordinates, equation? := none, proposition := equal
               proof := ← mkAppM ``Iff.mpr #[← mkAppM ``And.right #[proof], mkConst ``True.intro] }
    -- The equations for the entries as one equation for the vector.
    let entries := (points.zip coordinates).map fun (point, coordinate) ↦
      atEntries ((solution.find? (·.1 == point)).elim coordinate (·.2))
    let equation ← mkEq x (← vectorLiteral real entries)
    let toVector ← withLocalDeclD `h condition fun h ↦ do
      let mut proofs := #[]
      for (point, coordinate, entry) in points.zip (coordinates.zip entries) do
        let proof ← match solution.findIdx? (·.1 == point) with
          | none => mkEqRefl coordinate
          | some k => do
              let tail ← k.foldM (init := h) fun _ _ h ↦ mkAppM ``And.right #[h]
              if k + 1 = solution.size then pure tail else mkAppM ``And.left #[tail]
        proofs := proofs.push (entry, proof)
      mkLambdaFVars #[h] (← vectorProof x proofs)
    let toEntries ← withLocalDeclD `h equation fun h ↦ do
      let proofs ← solution.toList.mapM fun (point, s) ↦ do
        let j := points.idxOf point
        mkExpectedTypeHint (← mkAppM ``congrFun #[h, ← finLiteral j n])
          (← mkEq coordinates[j]! (atEntries s))
      let some last := proofs.getLast? | throwError "internal error: no equations"
      mkLambdaFVars #[h] (← proofs.dropLast.foldrM (init := last) fun p rest ↦
        mkAppM ``And.intro #[p, rest])
    let same ← mkAppM ``Iff.intro #[toVector, toEntries]
    return {
      distance, value, entries, equation? := some equation
      proposition := mkAnd bound (mkIff equal equation)
      proof := ← mkAppM ``And.intro #[← mkAppM ``And.left #[proof],
        ← mkAppM ``Iff.trans #[← mkAppM ``And.right #[proof], same]] }

/-- The text of `x = ![…]`, with the free entries written as `x j`. -/
def Answer.output (answer : Answer) (x : Lean.Expr) : MetaM String := do
  if answer.equation?.isNone then return "every vector"
  let name := renderName (← x.fvarId!.getUserName)
  let names := (Array.range answer.entries.size).map fun j ↦ s!"{name} {j}"
  let locals := names.map fun name ↦
    (Name.mkSimple name, fun _ ↦ (pure (mkConst ``Real) : MetaM Lean.Expr))
  withLocalDeclsD locals fun points ↦ do
    let coordinates ← (Array.range answer.entries.size).mapM fun j ↦
      return mkApp x (← finLiteral j answer.entries.size)
    let texts ← answer.entries.mapM fun entry ↦ do
      let entry := entry.replace fun e ↦ (coordinates.idxOf? e).map (points[·]!)
      return ((← renderTerm entry).replace "«" "").replace "»" ""
    return s!"{name} = ![{", ".intercalate texts.toList}]"

/-- Run `#cas [leastSquares, …] (A, b)`. -/
def logLeastSquares (ref : Syntax) (clauses : Array (TSyntax `term)) (input : TSyntax `term) :
    CommandElabM Unit := do
  let fail {α : Type} (at' : Syntax) (message : MessageData) : CommandElabM α :=
    throwErrorAt at' "leastSquares: {message}"
  let `(($matrix:term, $vector:term)) := input
    | fail input m!"expected a matrix and a vector (A, b)"
  let rows := (← matrixRows matrix).map (·.map fun entry ↦ (⟨entry⟩ : TSyntax `term))
  let right := (← vectorEntries vector).map fun entry ↦ (⟨entry⟩ : TSyntax `term)
  unless right.size = rows.size do
    fail vector m!"the matrix has {rows.size} rows and the vector has {right.size} entries"
  let assumptions := (← clauses.mapM (readAssumption "leastSquares")).flatten
  let mut parameters : Array Name := #[]
  for entry in rows.flatten ++ right ++ assumptions.flatMap fun (_, a, b) ↦ #[a, b] do
    for name in ← namesOf entry do
      unless parameters.contains name do parameters := parameters.push name
  let unknown := (List.range (parameters.size + 1)).findSome? fun k ↦
    let name := Name.mkSimple (if k = 0 then "x" else s!"x{k}")
    if parameters.contains name then none else some name
  let n := rows[0]!.size
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let real := mkConst ``Real
    let term := realTermOver #[]
    withLocalDeclsD (parameters.map (·, fun _ ↦ (pure real : TermElabM Lean.Expr)))
      fun parameterVariables ↦ do
    let facts ← assumptions.mapM fun (relation, a, b) ↦ do
      return (← mkFreshUserName `h, ← mkAppM relation #[← term a, ← term b])
    withLocalDeclsDND facts fun facts ↦ do
    let A ← rows.mapM (·.mapM term)
    let b ← right.mapM term
    let fin (k : ℕ) := mkApp (mkConst ``Fin) (mkNatLit k)
    let matrixTerm ← mkAppM ``DFunLike.coe #[← mkAppOptM ``Matrix.of
      #[fin rows.size, fin n, real],
      ← vectorLiteral (← mkArrow (fin n) real) (← A.mapM fun row ↦ vectorLiteral real row)]
    let vectorTerm ← vectorLiteral real b
    let system : System := { matrix := matrixTerm, vector := vectorTerm, rows := A, right := b }
    withLocalDeclD (unknown.getD `x) (← mkArrow (fin n) real) fun x ↦ do
    let action (unmet : Expectation.Unmet) := system.answer unmet x
    let finish (hypotheses : Array Lean.Expr) (answer : Answer) :
        MetaM (Lean.Expr × ReportSummary × Array MessageData) := do
      let binders := parameterVariables ++ facts ++ hypotheses ++ #[x]
      let proposition ← mkForallFVars binders answer.proposition
      let step : UncheckedExplanationStep := {
        label := "Least squares", proposition
        proof := ← mkExpectedTypeHint (← mkLambdaFVars binders answer.proof) proposition
        theoremName? := Quadratic.mainTheorem? answer.proof }
      let report ← evidenceReportMessage #[step]
      let conditions ← (facts ++ hypotheses).mapM fun h ↦ do renderProp (← inferType h)
      let summary : ReportSummary := {
        domain := if parameters.isEmpty then "ℝ" else s!"{renderNames parameters.toList} ∈ ℝ"
        input := surfaceText input
        inputType := s!"{rows.size} × {n} system"
        output := ← answer.output x
        outputType := "least squares"
        furtherResults := #[("Sum of squares", ← renderTerm answer.value)]
        conditions? := if conditions.isEmpty then none
          else some (", ".intercalate conditions.toList) }
      return (proposition, summary, #[report])
    try withConditions action finish
    catch error => throwErrorAt input "leastSquares: {error.toMessageData}"
  logReport ref summary details
  offerExample statement

end CAS.Command.LeastSquares

namespace CAS.Command

open Lean Elab Command

/-- `#cas [leastSquares] (A, b)` gives the vectors `x` for which `A *ᵥ x` is as close as possible to
`b`, with the square of the distance. The matrix is `!![a, b; c, d]` or `[[a, b], [c, d]]`, and the
vector `![p, q]` or `[p, q]`. Further parts of the brackets, as in `[leastSquares, 0 < a]`, are
assumptions on parameters in the entries.

## Theorem
For every vector `x` the report proves `m ≤ S ∧ (S = m ↔ x = ![…])`, where `S` is
`(A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)`. When the columns of `A` are linearly dependent, the vector on
the right contains entries `x j` of `x`, which are free. The minimum is that of a quadratic function
of the entries, `CAS.Analysis.AttainedWhen.square`.

## Conditions and limits
The entries are real numbers such as `1/2`, `pi` and `sqrt 2`, and rational functions of
parameters. The conditions on the parameters are printed under `Conditions`.

## Options
None.

## Examples
```lean
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])
```
```output
Output (least squares): x = ![7/6, 3/2]
Sum of squares: 1/6
```
```lean
#cas [leastSquares] (!![1, 1; 2, 2], ![p, q])
```
```output
Output (least squares): x = ![(p + 2*q - 5*x 1)/5, x 1]
Sum of squares: (2*p - q)^2/5
```

## In a proof
```lean
open Matrix in
theorem leastSquares_line (x : Fin 2 → ℝ) :
    1 / 6 ≤ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ∧
      ((!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ
        (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) = 1 / 6 ↔ x = ![7 / 6, 3 / 2]) := by
  cas
```

## See also
Mathematica `LeastSquares`, NumPy `lstsq`. The modes `linearSolve` for an exact solution, `fit` for
a model with named unknowns, and `minimize`.

## Possible issues
```lean
#cas [leastSquares] (!![1, 0; 1, 1], ![1, 3, 4])
```
```output
leastSquares: the matrix has 2 rows and the vector has 3 entries
```
-/
syntax (name := casLeastSquaresCommand)
  "#cas" "[" &"leastSquares" ("," term)* "]" term : command

elab_rules : command
  | `(#cas [leastSquares $[, $clauses:term]*] $input:term) => do
      LeastSquares.logLeastSquares (← getRef) clauses input

end CAS.Command
