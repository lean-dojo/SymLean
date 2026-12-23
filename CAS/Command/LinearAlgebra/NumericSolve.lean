/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.FindRootSystem
public import CAS.Command.LinearAlgebra.Basic
public import CAS.Command.FindRoot
public meta import CAS.Calculus.FindRootSystem
public import Mathlib.Data.Matrix.Reflection

/-!
# Numerical solutions of linear systems: `#cas (digits := d) [linearSolve] (A, b)`

For a square matrix `A` and a vector `b` whose entries are closed real expressions, such as `√2` or
`pi`, the command prints decimals `x₀` with `d` places and proves that `A x = b` has exactly one
solution over `ℝ` and that every coordinate of it is within `10 ^ (-d)` of the printed one.

## Main definitions

* `ScaledInverse.propose?`: the integer data of an approximate inverse from enclosures of a matrix.
* `vectorOf`, `matrixOf`, `scaledInverseTerm`: vectors, matrices and that data as terms.
* `logNumericSolve`: the command.

## Implementation notes

The search encloses the entries with `DigitsEval.eval`, solves the system of the midpoints exactly
over `ℚ` with `QMatrix.rowReduce`, rounds the solution to `d` places and rounds the exact inverse of
the midpoints to integers over a power of `2`. None of this is trusted. The kernel evaluates
`Verified.Expr.linearCheck` on the result: it encloses the entries and the residual `A x₀ - b` again
and checks the row sums of `1 - R A` and the bound on `R (A x₀ - b)` in integer arithmetic.
`Verified.Expr.solution_of_linearCheck` turns this into the theorem. When a check fails, the search
starts again with twice the precision, up to five rounds.

`CAS.Command.FindRootSystem` uses the same data for the Jacobian of a nonlinear system.

## References

* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>. Section 10
  for the verified solution of linear systems with an approximate inverse.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta
open CAS.Command.InfoView
open CAS.Continuum
open CAS.Continuum.MatrixVerification

/-! ## Integer data from enclosures -/

/-- Integers `mid` and `rad` with `I` inside `(mid ± rad) / 2 ^ bits`. -/
def midRad (bits : Nat) (I : RationalInterval) : ℤ × ℕ :=
  let lo := ⌊2 ^ bits * I.lo⌋
  let hi := ⌈2 ^ bits * I.hi⌉
  let mid := (lo + hi) / 2
  (mid, (max (hi - mid) (mid - lo)).toNat)

/-- The integer data of an approximate inverse of every matrix enclosed by `J`: the exact inverse of
the midpoints, rounded so that rounding adds at most about `2 ^ (-10)` to the row sums of the
residual, with the row sum bound that the data has. It is `none` when the matrix of the midpoints is
singular. -/
def ScaledInverse.propose? {n : Nat} (bits : Nat) (J : Fin n → Fin n → RationalInterval) :
    Option (ScaledInverse n) := do
  let mids : QMatrix := Array.ofFn fun i ↦ Array.ofFn fun j ↦ (J i j).center
  let R ← mids.inverse?
  let size := mids.foldl (fun s row ↦ row.foldl (fun s a ↦ s + |a|) s) 0
  let inverseBits := 10 + Nat.log2 (⌈size⌉.toNat + 1)
  let table := Array.ofFn fun i ↦ Array.ofFn fun j ↦ midRad bits (J i j)
  let entry (i j : Fin n) : ℤ × ℕ := (table.getD i #[]).getD j (0, 0)
  let inverse := Array.ofFn fun i : Fin n ↦ Array.ofFn fun j : Fin n ↦
    ⌊2 ^ inverseBits * R.get i j + 1 / 2⌋
  let data : ScaledInverse n :=
    { inverseBits, inverse := fun i j ↦ (inverse.getD i #[]).getD j 0, bits,
      mid := fun i j ↦ (entry i j).1, rad := fun i j ↦ (entry i j).2, bound := 0 }
  let bound := (List.finRange n).foldl (fun b i ↦
    max b ((List.finRange n).foldl (fun s j ↦ s + data.entryBound i j) 0)) 0
  return { data with bound }

/-! ## Terms -/

/-- The vector `![x₀, x₁, …]` of the type `α` in `Type`. -/
def vectorOf (α : Lean.Expr) (xs : Array Lean.Expr) : Lean.Expr := Id.run do
  let mut out := mkApp (mkConst ``Matrix.vecEmpty [.zero]) α
  for (x, k) in xs.reverse.zipIdx do
    out := mkApp4 (mkConst ``Matrix.vecCons [.zero]) α (mkNatLit k) x out
  return out

/-- The type `Fin n → α`. -/
def vectorType (n : Nat) (α : Lean.Expr) : Lean.Expr :=
  .forallE `i (mkApp (mkConst ``Fin) (mkNatLit n)) α .default

/-- The rows `![![x₀₀, …], …]` over the type `α` in `Type`, for a matrix with `n` columns. -/
def matrixOf (α : Lean.Expr) (n : Nat) (rows : Array (Array Lean.Expr)) : Lean.Expr :=
  vectorOf (vectorType n α) (rows.map (vectorOf α))

/-- The entries of a vector as an array. -/
def entries {α : Type} {n : Nat} (v : Fin n → α) : Array α := Array.ofFn v

/-- The integer data as a term. -/
def scaledInverseTerm {n : Nat} (data : ScaledInverse n) : Lean.Expr :=
  let table {α : Type} [ToExpr α] (f : Fin n → Fin n → α) : Lean.Expr :=
    matrixOf (toTypeExpr α) n ((entries f).map fun row ↦ (entries row).map toExpr)
  mkAppN (mkConst ``ScaledInverse.mk) #[mkNatLit n, toExpr data.inverseBits, table data.inverse,
    toExpr data.bits, table data.mid, table data.rad, toExpr data.bound]

/-- The proof of `(fun i ↦ (center i : ℝ)) = ![(q₀ : ℝ), (q₁ : ℝ), …]` for the terms `qᵢ` of the
entries of the rational vector `center`. -/
def castVectorProof (center : Lean.Expr) (values : Array Lean.Expr) : MetaM Lean.Expr := do
  let real := mkConst ``Real
  let cast (q : Lean.Expr) := mkAppOptM ``Rat.cast #[some real, none, some q]
  let left ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit values.size)) fun i ↦ do
    mkLambdaFVars #[i] (← cast (mkApp center i))
  etaProof left (vectorOf real (← values.mapM cast))
where
  /-- `f = ![f 0, f 1, …]`, with the right side as given. -/
  etaProof (f literal : Lean.Expr) : MetaM Lean.Expr := do
    mkExpectedTypeHint (← mkEqSymm (← mkAppM ``FinVec.etaExpand_eq #[f])) (← mkEq f literal)

/-- The proof of `(fun i ↦ (es i).eval Fin.elim0) = ![e₀.eval Fin.elim0, …]` for closed
expressions, given by the vector `es` and by the terms `eᵢ`. -/
def evalVectorProof (es : Lean.Expr) (values : Array Lean.Expr) : MetaM Lean.Expr := do
  let ρ ← closedPoint
  let left ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit values.size)) fun i ↦ do
    mkLambdaFVars #[i] (← mkAppM ``Verified.Expr.eval #[ρ, mkApp es i])
  castVectorProof.etaProof left
    (vectorOf (mkConst ``Real) (← values.mapM fun value ↦ mkAppM ``Verified.Expr.eval #[ρ, value]))
where
  /-- The point `Fin.elim0 : Fin 0 → ℝ`. -/
  closedPoint : MetaM Lean.Expr := Term.TermElabM.run' do
    Term.elabTerm (← `((Fin.elim0 : Fin 0 → ℝ))) none

/-- The proof of `(fun i j ↦ (A i j).eval Fin.elim0) = !![…]` for closed expressions. -/
def evalMatrixProof (A : Lean.Expr) (rows : Array (Array Lean.Expr)) : MetaM Lean.Expr := do
  let n := rows.size
  let real := mkConst ``Real
  let ρ ← evalVectorProof.closedPoint
  let index := mkApp (mkConst ``Fin) (mkNatLit n)
  let matrixType ← mkAppM ``Matrix #[index, index, real]
  let left ← withLocalDeclD `i index fun i ↦ withLocalDeclD `j index fun j ↦ do
    mkLambdaFVars #[i, j] (← mkAppM ``Verified.Expr.eval #[ρ, mkApp2 A i j])
  let left ← mkExpectedTypeHint left matrixType
  let literal := matrixOf real n
    (← rows.mapM (·.mapM fun value ↦ mkAppM ``Verified.Expr.eval #[ρ, value]))
  let literal ← mkAppM ``DFunLike.coe
    #[← mkAppOptM ``Matrix.of #[some index, some index, some real], literal]
  mkExpectedTypeHint (← mkEqSymm (← mkAppM ``Matrix.etaExpand_eq #[left]))
    (← mkAppOptM ``Eq #[some matrixType, some left, some literal])

/-- The proposition that a partial application of a checker's theorem asks for next, decided in the
kernel. -/
def applyCheck (command : String) (p : DigitsEval.Precision) (partialProof : Lean.Expr) :
    MetaM Lean.Expr := do
  let .forallE _ checkType _ _ ← whnfR (← inferType partialProof)
    | throwError "{command}: unexpected certificate theorem shape"
  return mkApp partialProof <| ← Digits.withSeriesRecDepth p <|
    CAS.CEGA.Elaboration.decideClosedCertificate checkType false

/-- A rational number rounded to `digits` decimal places. -/
def roundDecimal (digits : Nat) (q : ℚ) : ℚ := (⌊q * 10 ^ digits + 1 / 2⌋ : ℚ) / 10 ^ digits

/-- The row sum bound of the integer data as text, rounded up to six decimal places. -/
def boundText {n : Nat} (data : ScaledInverse n) : String :=
  FindRoot.decimalText 6
    (⌈(data.bound * 10 ^ 6 / 2 ^ (data.inverseBits + data.bits) : ℚ)⌉ / 10 ^ 6)

/-- A vector as text `![a, b]` with `digits` decimal places. -/
def decimalVector (digits : Nat) (v : Array ℚ) : String :=
  "![" ++ ", ".intercalate (v.toList.map (FindRoot.decimalText digits)) ++ "]"

/-! ## The command -/

/-- The certificate of `A x = b` with closed entries at precision `p`: the rounded solution and the
integer data, when the check passes in compiled code. -/
def numericSolve? {n : Nat} (p : DigitsEval.Precision) (digits : Nat)
    (A : Fin n → Fin n → Verified.Expr (Fin 0)) (b : Fin n → Verified.Expr (Fin 0)) :
    Option ((Fin n → ℚ) × ScaledInverse n × (Fin n → ℤ × ℕ)) := do
  let enclose := DigitsEval.eval p DigitsEval.closedEnv
  let rows ← (entries A).mapM fun row ↦ (entries row).mapM enclose
  let right ← (entries b).mapM enclose
  let data ← ScaledInverse.propose? p.bits fun i j ↦ (rows.getD i #[]).getD j (.const 0)
  let mids : QMatrix := rows.map (·.map (·.center))
  let solution := (← mids.solve? (right.map (·.center)) n).map (roundDecimal digits)
  let center (i : Fin n) : ℚ := solution.getD i 0
  let residual ← (List.finRange n).toArray.mapM fun i ↦ do
    midRad p.bits <$> enclose (.sub (Verified.Expr.addList (List.ofFn fun j ↦
      .mul (A i j) (.rat (center j).num (center j).den))) (b i))
  let residual (i : Fin n) := residual.getD i (0, 0)
  guard <| Verified.Expr.linearCheck p A b center (1 / 10 ^ digits) data (fun i ↦ (residual i).1)
    fun i ↦ (residual i).2
  return (center, data, residual)

/-- The proof of the theorem of `#cas (digits := d) [linearSolve] (A, b)`, for the rows of `A`, the
entries of `b` and a certificate of `numericSolve?` at precision `p`. -/
def solveProof {n : Nat} (p : DigitsEval.Precision) (digits : Nat)
    (rows : Array (Array (Verified.Expr (Fin 0)))) (b : Array (Verified.Expr (Fin 0)))
    (center : Fin n → ℚ) (data : ScaledInverse n) (residual : Fin n → ℤ × ℕ) :
    MetaM Lean.Expr := do
  let rowTerms ← rows.mapM (·.mapM quoteVerifiedExpr)
  let rightTerms ← b.mapM quoteVerifiedExpr
  let exprType ← mkAppM ``Verified.Expr #[mkApp (mkConst ``Fin) (mkNatLit 0)]
  let matrix := matrixOf exprType n rowTerms
  let vector := vectorOf exprType rightTerms
  let centerTerms ← (entries center).mapM (SpecialFunctions.quoteDecimal digits)
  let centerTerm := vectorOf (mkConst ``Rat) centerTerms
  let partialProof ← mkAppOptM ``Verified.Expr.solution_of_linearCheck
    #[some (mkNatLit n), some (toExpr p), some matrix, some vector, some centerTerm,
      some (← SpecialFunctions.quoteDecimal digits (1 / 10 ^ digits)),
      some (scaledInverseTerm data),
      some (vectorOf (mkConst ``Int) ((entries residual).map fun r ↦ toExpr r.1)),
      some (vectorOf (mkConst ``Nat) ((entries residual).map fun r ↦ toExpr r.2))]
  let checked ← applyCheck "linearSolve" p partialProof
  Digits.cleanProof (← mkAppM' checked #[← evalMatrixProof matrix rowTerms,
      ← evalVectorProof vector rightTerms, ← castVectorProof centerTerm centerTerms])
    (SpecialFunctions.ratCastLemmas ++ [``Rat.cast_pow])

/-- Run `#cas (digits := d) [linearSolve] (A, b)`. -/
def logNumericSolve (ref : Syntax) (digits : Nat) (left right : Syntax) : CommandElabM Unit := do
  let rows ← (← matrixRows left).mapM (·.mapM (Digits.parseClosed "linearSolve"))
  let b ← (← vectorEntries right).mapM (Digits.parseClosed "linearSolve")
  let n := rows.size
  unless rows.all (·.size = n) do
    throwErrorAt left "linearSolve: `(digits := {digits})` takes a square matrix, and this one has \
      {n} rows and {(rows.getD 0 #[]).size} columns"
  unless b.size = n do throwErrorAt right "linearSolve: the right side has {b.size} entries, \
    the matrix {n} rows"
  let A (i j : Fin n) : Verified.Expr (Fin 0) := (rows.getD i #[]).getD j (.nat 0)
  let v (i : Fin n) : Verified.Expr (Fin 0) := b.getD i (.nat 0)
  let base := DigitsEval.precisionFor (digits + 5)
  for entry in rows.flatten ++ b do
    if (DigitsEval.eval base DigitsEval.closedEnv entry).isNone then
      throwErrorAt ref "linearSolve could not enclose an entry: a logarithm or square root of a \
        value not certified positive, or a quotient by an interval containing zero"
  let some (round, center, data, residual) ← DigitsEval.firstRound? 5 fun round ↦
      return numericSolve? (base.doubled round) digits A v
    | throwErrorAt left "linearSolve: no approximate inverse of the matrix has a certificate at \
        {(base.doubled 4).bits} bits; the matrix is singular or close to a singular one"
  let p := base.doubled round
  let proof ← liftTermElabM <| solveProof p digits rows b center data residual
  logReport ref {
    domain := s!"ℝ^({n}×{n})"
    input := s!"{surfaceText left} . x = {surfaceText right}"
    inputType := "linear system over ℝ"
    output := s!"x = {decimalVector digits (entries center)} ± 10^-{digits}"
    outputType := "certified solution"
  } #[
    computationNode "Certified solution" #[
      m!"Solution and approximate inverse R found over ℚ from {p.bits}-bit enclosures (not proof)",
      m!"Row sums of |1 - R A| at most {boundText data}, so the matrix is invertible and the \
        residual bounds the error, checked by the kernel"],
    ← liftTermElabM <| Algebra.checkedEvidence "linearSolve" "Unique solution and its error"
      (← liftTermElabM (inferType proof)) proof]

end CAS.Command.LinearAlgebra
