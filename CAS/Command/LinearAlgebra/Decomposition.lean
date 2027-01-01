/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Headline
public import CAS.Command.LinearAlgebra.RowReduce
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public meta import Lean.Meta.Tactic.TryThis

/-!
# LU factorizations: `#cas [luDecomposition]`, `[pluDecomposition]`

LU factorizations of square matrices with rational entries, which Mathematica's `LUDecomposition`
and SymPy's `Matrix.LUdecomposition` compute too, with their own choices of pivots. The statements
are about Mathlib's `Matrix (Fin n) (Fin n) ℚ`:

* `luDecomposition`: `A = L * U ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular`,
  without row exchanges;
* `pluDecomposition`: `σ.permMatrix ℚ * A = L * U ∧ …` with the same three conditions, for a
  permutation `σ : Equiv.Perm (Fin n)` written as a product of `Equiv.swap`s. Row `i` of
  `σ.permMatrix ℚ * A` is row `σ i` of `A` (`PEquiv.toMatrix_toPEquiv_mul`). Every square matrix
  has such a factorization.

## Implementation notes

`QMatrix.lu` and `QMatrix.plu` propose the factors by Gaussian elimination. They are not trusted:
the kernel checks the product and the three conditions on `L` and `U` by evaluation, with Mathlib's
`Matrix.decidableBlockTriangular` for the triangular shapes.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., The Johns Hopkins
  University Press, Baltimore, 2013, <https://doi.org/10.56021/9781421407944>. Section 3.2, the
  LU factorization by Gaussian elimination, and Section 3.4, partial pivoting.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Algebra (natTerm proveStatement)

/-- A factorization `A = L U` of a square `A` with `L` unit lower triangular and `U` upper
triangular, whenever there is one. Row `i` of `U` is row `i` of `A` minus the combination of the
rows of `U` above it that agrees with it left of the diagonal, whose coefficients are row `i` of
`L`; the error names the first row without one. The rows of `U` above row `i` span the same space
as those of `A`, whatever the choices before, so no other choice would continue. -/
def QMatrix.lu (A : QMatrix) : Except String (QMatrix × QMatrix) :=
  A.zipIdx.foldlM (init := (#[], #[])) fun (L, U) (row, i) ↦ do
    let some x := solve? (U.transpose.extract 0 i) row i
      | throw s!"found no multiples of the rows above that clear the entries left of the diagonal \
          in row {i}; use #cas [pluDecomposition] {A.text}"
    let u := (x.zip U).foldl (fun u (c, above) ↦ u.zipWith (· - c * ·) above) row
    return (L.push ((x.push 1).rightpad A.rows 0), U.push u)

/-- The factorization of a square `A` by Gaussian elimination with partial pivoting:
`(swaps, L, U)` with `L` unit lower triangular, `U` upper triangular and `P A = L U`, where `P`
exchanges the rows `(k, p)` of `swaps` in order. The pivot of each column is the entry of largest
absolute value on or below the diagonal, the first on a tie. When it is zero, that column of `L`
is the unit vector. -/
def QMatrix.plu (A : QMatrix) : Array (Nat × Nat) × QMatrix × QMatrix := Id.run do
  let n := A.rows
  -- `L` without its diagonal, so that exchanging its rows exchanges the multipliers found so far.
  let mut L : QMatrix := A.map (·.map fun _ ↦ 0)
  let mut U := A
  let mut swaps : Array (Nat × Nat) := #[]
  for k in [0:n] do
    let p := (List.range' k (n - k)).foldl (fun p i ↦ if |U.get i k| > |U.get p k| then i else p) k
    if p ≠ k then
      swaps := swaps.push (k, p)
      L := L.swapIfInBounds k p
      U := U.swapIfInBounds k p
    if U.get k k = 0 then continue
    for i in [k + 1:n] do
      let f := U.get i k / U.get k k
      L := L.set! i (L[i]!.set! k f)
      U := U.set! i (U[i]!.zipWith (· - f * ·) U[k]!)
  return (swaps, L.mapIdx fun i row ↦ row.set! i 1, U)

/-- The permutation `σ : Equiv.Perm (Fin n)` with `σ.permMatrix ℚ * A = P A` for the row
exchanges `swaps` of `QMatrix.plu`: `Equiv.swap k₀ p₀ * Equiv.swap k₁ p₁ * …`, and `1` without
exchanges. Row `i` of `σ.permMatrix ℚ * A` is row `σ i` of `A`, so exchanging rows `k` and `p`
of it gives `(σ * Equiv.swap k p).permMatrix ℚ * A`. -/
def permTerm (swaps : Array (Nat × Nat)) (n : Nat) : TermElabM (TSyntax `term) := do
  let some (k, p) := swaps[0]? | `((1 : Equiv.Perm (Fin $(natTerm n))))
  let mut σ ← `(Equiv.swap $(← finTerm k n) $(← finTerm p n))
  for (k, p) in swaps.extract 1 swaps.size do
    σ ← `($σ * Equiv.swap $(← finTerm k n) $(← finTerm p n))
  `(($σ : Equiv.Perm (Fin $(natTerm n))))

/-- Run `#cas [luDecomposition] A`, or with `pivoting`, `#cas [pluDecomposition] A`. -/
def logLU (ref : Syntax) (pivoting : Bool) (input : Syntax) : CommandElabM Unit := do
  let name := if pivoting then "pluDecomposition" else "luDecomposition"
  let A ← parseQMatrix input
  unless A.rows = A.cols do throwErrorAt input "{name}: the matrix must be square"
  let n := A.rows
  let (swaps, L, U) ← if pivoting then pure A.plu else match A.lu with
    | .ok factors => pure (#[], factors)
    | .error reason =>
        -- The same matrix factors once rows are exchanged.
        let command ← getRef
        liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion command
          { suggestion := .string s!"#cas [pluDecomposition] {A.text}" } (origSpan? := command)
        throwErrorAt input "{name}: {reason}"
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTerm A n n
    let Lt ← matrixTerm L n n
    let Ut ← matrixTerm U n n
    let left ← if pivoting then `((Equiv.Perm.permMatrix ℚ $(← permTerm swaps n)) * $At)
      else pure At
    proveStatement name
      (← `($left = $Lt * $Ut ∧ Matrix.IsLowerTriangular $Lt ∧ (∀ i, $Lt i i = 1) ∧
        Matrix.IsUpperTriangular $Ut))
      (← kernelDecide)
  let (permutation, left) := if !pivoting then ("", "A") else
    let σ := if swaps.isEmpty then "1" else
      " * ".intercalate (swaps.toList.map fun (k, p) ↦ s!"swap {k} {p}")
    let order := swaps.foldl (fun order (k, p) ↦ order.swapIfInBounds k p) (Array.range n)
    (s!"σ = {σ}, rows of A in the order {order.toList}, ", "σ.permMatrix ℚ * A")
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := s!"{permutation}L = {L.text}, U = {U.text}"
    outputType := if pivoting then "PLU factorization" else "LU factorization"
  } #[← evidence name
      s!"{left} = L * U with L unit lower triangular and U upper triangular" proposition proof]
  -- Under `set_option cas.suggest true`: the theorem as an `example` proved by `cas`.
  offerExample proposition

end CAS.Command.LinearAlgebra

namespace CAS.Command

open Lean Elab Command

/-- `#cas [luDecomposition] A` factors a square matrix `A` with rational entries as `A = L * U`,
with `L` unit lower triangular and `U` upper triangular, and proves it.

## Theorem
The report proves `A = L * U ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular` for
Mathlib's `Matrix (Fin n) (Fin n) ℚ`. `U.IsUpperTriangular` says that `U i j = 0` whenever `j < i`,
and `L.IsLowerTriangular` that `L i j = 0` whenever `i < j`. The kernel checks every clause by
evaluation.

## Conditions and limits
`A` is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. The mode makes no row
exchanges. It finds a factorization whenever there is one, also for a singular `A`, which can have
several. Otherwise it refuses, names the row that stopped it, numbered from `0`, and offers
`#cas [pluDecomposition]` with the same matrix in place of the command. A refusal is not a proof
that `A` has no LU factorization.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, when that example elaborates there without errors to a
declaration of the theorem with no `sorry` (`cas.suggest`).

## Examples
```lean
#cas [luDecomposition] !![2, 1; 4, 5]
```
```output
Output (LU factorization): L = !![1, 0; 2, 1], U = !![2, 1; 0, 3]
```
```lean
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```
```output
Output (LU factorization): L = !![1, 0, 0; 4, 1, 0; 7, 2, 1], U = !![1, 2, 3; 0, -3, -6; 0, 0, 1]
```

## In a proof
```lean
theorem lu_two : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ, !![2, 1; 4, 5] = L * U ∧
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular := by
  cas
```
`cas` finds the factors as the mode does. It also checks factors written in the goal, and proves
the goal false when a clause fails, with the product of the factors when it is not `A`.

## See also
Mathematica `LUDecomposition`, SymPy `Matrix.LUdecomposition`. The modes `pluDecomposition`,
`rowReduce`, `det` and `positiveDefinite`, whose certificate is the factorization `A = L D Lᵀ` of
a symmetric matrix.

## Possible issues
```lean
#cas [luDecomposition] !![0, 1; 1, 0]
```
```output
luDecomposition: found no multiples of the rows above that clear the entries left of the diagonal
in row 1; use #cas [pluDecomposition] !![0, 1; 1, 0]
```
This matrix has no LU factorization: `L * U` has the entry `u₀₀` in its corner, and the entry
below it is `l₁₀ u₀₀`, so both would be `0`. `#cas [pluDecomposition]` factors it after a row
exchange.
-/
syntax (name := casLUDecompositionCommand) "#cas" "[" &"luDecomposition" "]" term : command

/-- `#cas [pluDecomposition] A` factors a square matrix `A` with rational entries as
`P * A = L * U`, with `P` a permutation matrix, `L` unit lower triangular and `U` upper
triangular, and proves it.

## Theorem
The report proves `σ.permMatrix ℚ * A = L * U ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
U.IsUpperTriangular` for Mathlib's `Matrix (Fin n) (Fin n) ℚ` and a permutation
`σ : Equiv.Perm (Fin n)` written as a product of `Equiv.swap`s. Row `i` of `σ.permMatrix ℚ * A` is
row `σ i` of `A`, and the report prints these rows in order, numbered from `0`. The kernel checks
every clause by evaluation.

## Conditions and limits
`A` is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. Every square matrix has
such a factorization, singular ones included. The pivot of each column is the entry of largest
absolute value on or below the diagonal (partial pivoting), the first one on a tie, so every
entry of `L` lies in `[-1, 1]`.

## Options
Under `set_option cas.suggest true` the report also offers the theorem as an `example` proved by
`cas`, to paste in place of the command, as for `luDecomposition`.

## Examples
```lean
#cas [pluDecomposition] !![0, 1; 1, 0]
```
```output
Output (PLU factorization): σ = swap 0 1, rows of A in the order [1, 0], L = !![1, 0; 0, 1],
U = !![1, 0; 0, 1]
```
```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```
```output
Output (PLU factorization): σ = swap 0 2 * swap 1 2, rows of A in the order [2, 0, 1],
L = !![1, 0, 0; 1/7, 1, 0; 4/7, 1/2, 1], U = !![7, 8, 10; 0, 6/7, 11/7; 0, 0, -1/2]
```

## In a proof
```lean
theorem plu_swap : ∃ (σ : Equiv.Perm (Fin 2)) (L U : Matrix (Fin 2) (Fin 2) ℚ),
    σ.permMatrix ℚ * !![0, 1; 1, 0] = L * U ∧
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular := by
  cas
```
`cas` finds the permutation and the factors as the mode does. It checks a permutation and factors
written in the goal as for `luDecomposition`.

## See also
Mathematica `LUDecomposition`, SymPy `Matrix.LUdecomposition`, SciPy `scipy.linalg.lu`. The modes
`luDecomposition`, `rowReduce` and `det`.

## Possible issues
```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6]
```
```output
pluDecomposition: the matrix must be square
```
The factorization is for square matrices only.
-/
syntax (name := casPLUDecompositionCommand) "#cas" "[" &"pluDecomposition" "]" term : command

elab_rules : command
  | `(#cas [luDecomposition] $A:term) => LinearAlgebra.logLU A false A
  | `(#cas [pluDecomposition] $A:term) => LinearAlgebra.logLU A true A

end CAS.Command
