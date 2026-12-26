/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.LinearAlgebra.RowReduce
public import CAS.Command.RootSplit
public import CAS.Command.Headline
public import Mathlib.LinearAlgebra.Matrix.Block
public meta import CAS.Tactic.RouteRegistry

/-!
# Jordan normal form: `#cas [jordanForm]`

For square matrices with rational entries whose characteristic polynomial splits completely over
`ℚ`, as Mathematica's `JordanDecomposition` and SymPy's `Matrix.jordan_form`. The statement is
about Mathlib's `Matrix (Fin n) (Fin n) ℚ`:

`A = P * J * P⁻¹ ∧ IsUnit P ∧ J.BlockTriangular id ∧`
`(∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → J i j = 0) ∧`
`(∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → J i j = 0 ∨ J i j = 1 ∧ J i i = J j j)`

The last three clauses state that `J` is a block-diagonal matrix of Jordan blocks: every entry
below the diagonal or above the superdiagonal is `0`, and every entry on the superdiagonal is
either `0` (a block boundary) or `1` with matching adjacent diagonal entries (inside a block).

## Implementation notes

The matrices `P`, `Q = P⁻¹` and `J` are a certificate. `jordanDecompose` finds the rational
eigenvalues with `CAS.Command.RootSplit.split`, computes bases of `ker ((A - λ I)^k)` via
`QMatrix.rowReduce` and `QMatrix.nullBasis`, and constructs Jordan chains top-down from the
highest generalized eigenspace level `s` down to `1` (Friedberg, Insel and Spence, Section 7.1).
Nothing about the search is trusted: Lean's kernel checks `Q * P = 1`, `P * Q = 1`,
`A = P * J * Q`, and all three shape clauses of `J` by evaluation (`decide +kernel`), proving
`P⁻¹ = Q` by `Matrix.inv_eq_left_inv` and `IsUnit P` directly from the unit `⟨P, Q, …⟩`.

## References

* Stephen H. Friedberg, Arnold J. Insel, and Lawrence E. Spence, *Linear Algebra*, 4th ed.,
  Pearson Education, Upper Saddle River, NJ, 2003. Section 7.1, Jordan canonical form and
  dot-diagram chain construction.
-/

public meta section

namespace CAS.Command.LinearAlgebra

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Algebra (natTerm proveStatement)

namespace QMatrix

/-- Whether `v` lies in the `ℚ`-span of the vectors `basis`. -/
def inSpan (basis : Array (Array ℚ)) (v : Array ℚ) : Bool :=
  if basis.isEmpty then v.all (· == 0)
  else (QMatrix.transpose basis).solve? v basis.size |>.isSome

/-- Construct Jordan chains for a rational eigenvalue `lam` of algebraic multiplicity `m` by
ascending the kernels `ker ((A - lam * I)^k)` and selecting chain heads top-down. Returns pairs
`(blockSize, chainColumns)` with each chain ordered `[N^(k-1) h, …, N h, h]`. -/
def jordanChains (A : QMatrix) (lam : ℚ) (m : Nat) :
    Except String (Array (Nat × Array (Array ℚ))) := Id.run do
  let n := A.rows
  let N := A.subScalar lam
  let mut kernels : Array (Array (Array ℚ)) := #[#[]]
  let mut Nk := identity n
  for _ in [0:m] do
    Nk := Nk.mul N
    let (R, _, pivots) := Nk.rowReduce
    let B := R.nullBasis pivots
    kernels := kernels.push B
    if B.size ≥ m then break
  let s := kernels.size - 1
  if kernels[s]!.size ≠ m then
    return .error s!"generalized eigenspace for eigenvalue {lam} did not reach multiplicity {m}"
  let mut fromAbove : Array (Array ℚ) := #[]
  let mut chains : Array (Nat × Array (Array ℚ)) := #[]
  for idx in [0:s] do
    let k := s - idx
    let Bk := kernels[k]!
    let Bprev := kernels[k - 1]!
    let mut spanSoFar := Bprev ++ fromAbove
    let mut newHeads : Array (Array ℚ) := #[]
    for v in Bk do
      if !inSpan spanSoFar v then
        spanSoFar := spanSoFar.push v
        newHeads := newHeads.push v
    for h in newHeads do
      let mut chain : Array (Array ℚ) := #[h]
      let mut cur := h
      for _ in [1:k] do
        cur := N.mulVec cur
        chain := chain.push cur
      chains := chains.push (k, chain.reverse)
    fromAbove := (fromAbove ++ newHeads).map (N.mulVec ·)
  return .ok chains

/-- Assemble `(P, P⁻¹, J, blocks)` for a square `A` from the list `roots` of its rational
eigenvalues with algebraic multiplicities summing to `A.rows`. -/
def jordanOfRoots? (A : QMatrix) (roots : List (ℚ × Nat)) :
    Except String (QMatrix × QMatrix × QMatrix × Array (ℚ × Nat)) := Id.run do
  let n := A.rows
  let mut cols : Array (Array ℚ) := #[]
  let mut blocks : Array (ℚ × Nat) := #[]
  for (lam, m) in roots do
    let chains ← match jordanChains A lam m with
      | .ok cs => pure cs
      | .error msg => return .error msg
    for (sz, vecs) in chains do
      cols := cols ++ vecs
      blocks := blocks.push (lam, sz)
  unless cols.size == n do
    return .error "internal error: Jordan basis does not have full dimension"
  let P : QMatrix := QMatrix.transpose cols
  let some Q := P.inverse?
    | return .error "internal error: computed change-of-basis matrix is singular"
  let mut J : QMatrix := Array.replicate n (Array.replicate n 0)
  let mut offset := 0
  for (lam, sz) in blocks do
    for r in [0:sz] do
      let idx := offset + r
      J := J.set! idx (J[idx]!.set! idx lam)
      if r + 1 < sz then
        J := J.set! idx (J[idx]!.set! (idx + 1) 1)
    offset := offset + sz
  unless P.mul Q == identity n && P.mul (J.mul Q) == A do
    return .error "internal error: computed Jordan factorization failed exact verification"
  return .ok (P, Q, J, blocks)

end QMatrix

/-- Compute `(P, P⁻¹, J, blocks)` for a square rational matrix `A` whose characteristic polynomial
splits completely over `ℚ`. Refuses when `A` has irrational or complex eigenvalues. -/
def jordanDecompose (A : QMatrix) :
    CoreM (Except String (QMatrix × QMatrix × QMatrix × Array (ℚ × Nat))) := do
  let n := A.rows
  let s := RootSplit.split (← Tactic.RouteRegistry.factorProvider?) A.charpoly
  let roots : List (ℚ × Nat) := (s.exact.filterMap fun (ρ, k) => match ρ with
    | .real r => some (r, k)
    | _ => none).mergeSort (·.1 ≤ ·.1)
  let totalMult := roots.foldl (fun acc (_, m) => acc + m) 0
  unless totalMult == n do
    return .error "not all eigenvalues are rational; the characteristic polynomial does not \
      split over ℚ (see #cas [eigenvalues])"
  return A.jordanOfRoots? roots

/-- The tactic proving the five-clause Jordan normal form statement for matrix literals, given `P`
and its proposed inverse `Q`. The kernel checks `Q * P = 1`, `P * Q = 1`, `A = P * J * Q`, and
the three Jordan-block shape clauses by evaluation (`decide +kernel`). -/
def jordanTactic (P Q : QMatrix) (n : Nat) : TermElabM (TSyntax `tactic) := do
  let Pt ← matrixTerm P n n
  let Qt ← matrixTerm Q n n
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.inv_eq_left_inv (show $Qt * $Pt = 1 by decide +kernel)]
      decide +kernel
    · refine ⟨⟨$Pt, $Qt, ?_, ?_⟩, rfl⟩ <;> decide +kernel
    · unfold Matrix.BlockTriangular
      simp only [id_eq, Matrix.of_apply]
      decide +kernel
    · intro i j
      simp only [Matrix.of_apply]
      revert i j
      decide +kernel
    · intro i j
      simp only [Matrix.of_apply]
      revert i j
      decide +kernel))

/-- Run `#cas [jordanForm] A`. -/
def logJordan (ref : Syntax) (input : Syntax) : CommandElabM Unit := do
  let A ← parseQMatrix input
  unless A.rows = A.cols do throwErrorAt input "jordanForm: the matrix must be square"
  let n := A.rows
  let (P, Q, J, _) ← match ← liftCoreM (jordanDecompose A) with
    | .ok res => pure res
    | .error msg => throwErrorAt input "jordanForm: {msg}"
  let (proposition, proof) ← liftTermElabM do
    let At ← matrixTerm A n n
    let Pt ← matrixTerm P n n
    let Jt ← matrixTerm J n n
    proveStatement "jordanForm"
      (← `($At =$Pt * $Jt * $Pt⁻¹ ∧ IsUnit $Pt ∧ Matrix.BlockTriangular $Jt id ∧
        (∀ i j : Fin $(natTerm n), (i : ℕ) + 1 < (j : ℕ) →$Jt i j = 0) ∧
        (∀ i j : Fin $(natTerm n), (i : ℕ) + 1 = (j : ℕ) →
          $Jt i j = 0 ∨$Jt i j = 1 ∧ $Jt i i =$Jt j j)))
      (← jordanTactic P Q n)
  logReport ref {
    domain := matrixDomain A
    input := A.text
    inputType := "matrix"
    output := s!"P = {P.text}, J = {J.text}"
    outputType := "Jordan normal form"
  } #[← evidence "jordanForm"
      "A = P * J * P⁻¹ with P invertible and J in Jordan normal form"
      proposition proof]
  let ptStr := s!"({P.text} : Matrix (Fin {n}) (Fin {n}) ℚ)"
  let qtStr := s!"({Q.text} : Matrix (Fin {n}) (Fin {n}) ℚ)"
  let standalone :=
    "(\n" ++
    "  refine ⟨?_, ?_, ?_, ?_, ?_⟩\n" ++
    s!"  · rw [Matrix.inv_eq_left_inv (show {qtStr} * {ptStr} = 1 by decide +kernel)]\n" ++
    "    decide +kernel\n" ++
    s!"  · refine ⟨⟨{ptStr}, {qtStr}, ?_, ?_⟩, rfl⟩ <;> decide +kernel\n" ++
    "  · unfold Matrix.BlockTriangular; simp only [id_eq, Matrix.of_apply]; decide +kernel\n" ++
    "  · intro i j; simp only [Matrix.of_apply]; revert i j; decide +kernel\n" ++
    "  · intro i j; simp only [Matrix.of_apply]; revert i j; decide +kernel)"
  offerExample (some proposition) #[standalone, "cas"]

end CAS.Command.LinearAlgebra

namespace CAS.Command

open Lean Elab Command

/-- `#cas [jordanForm] A` computes the Jordan normal form `A = P * J * P⁻¹` of a square matrix
`A` with rational entries whose eigenvalues are all rational, and proves it.

## Theorem
The report proves `A = P * J * P⁻¹ ∧ IsUnit P ∧ J.BlockTriangular id ∧ (∀ i j, (i : ℕ) + 1 <
(j : ℕ) → J i j = 0) ∧ (∀ i j, (i : ℕ) + 1 = (j : ℕ) → J i j = 0 ∨ J i j = 1 ∧ J i i = J j j)`
for Mathlib's `Matrix (Fin n) (Fin n) ℚ`. The last three clauses state that `J` is a
block-diagonal matrix of Jordan blocks. The kernel checks every clause by evaluation.

## Conditions and limits
`A` is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and each
entry is a closed rational expression such as `-3/2`, `0.25` or `1/10^15`. All eigenvalues of `A`
must be rational (the characteristic polynomial must split completely over `ℚ`); otherwise the
mode refuses and refers to `#cas [eigenvalues]`.

## Options
None.

## Examples
```lean
#cas [jordanForm] !![3, 1; -1, 1]
```
```output
Output (Jordan normal form): P = !![1, 1; -1, 0], J = !![2, 1; 0, 2]
```
```lean
#cas [jordanForm] !![4, 1; 2, 3]
```
```output
Output (Jordan normal form): P = !![-1/2, 1; 1, 1], J = !![2, 0; 0, 5]
```
```lean
#cas [jordanForm] !![2, 1, 0; 0, 2, 0; 0, 0, 2]
```
```output
Output (Jordan normal form): P = !![1, 0, 0; 0, 1, 0; 0, 0, 1], J = !![2, 1, 0; 0, 2, 0; 0, 0, 2]
```

## In a proof
```lean
theorem jordan_two : ∃ P J : Matrix (Fin 2) (Fin 2) ℚ, !![3, 1; -1, 1] = P * J * P⁻¹ ∧
    IsUnit P ∧ J.BlockTriangular id ∧
    (∀ i j : Fin 2, (i : ℕ) + 1 < (j : ℕ) → J i j = 0) ∧
    (∀ i j : Fin 2, (i : ℕ) + 1 = (j : ℕ) → J i j = 0 ∨ J i j = 1 ∧ J i i = J j j) := by
  cas
```
`cas` finds `P` and `J` as the mode does. It also checks literal `P` and `J` written in the goal,
and refuses a wrong similarity product, a singular `P`, or a matrix `J` that is not in Jordan
normal form.

## See also
Mathematica `JordanDecomposition`, SymPy `Matrix.jordan_form`. The modes `eigenvalues`,
`eigenvectors`, `characteristicPolynomial` and `inverse`.

## Possible issues
```lean
#cas [jordanForm] !![0, -1; 1, 0]
```
```output
jordanForm: not all eigenvalues are rational; the characteristic polynomial does not split over ℚ
(see #cas [eigenvalues])
```
This rotation matrix has eigenvalues `±i`, which are not rational.
```lean
#cas [jordanForm] !![1, 2, 3; 4, 5, 6]
```
```output
jordanForm: the matrix must be square
```
The Jordan normal form is defined for square matrices only.
-/
syntax (name := casJordanFormCommand) "#cas" "[" &"jordanForm" "]" term : command

elab_rules : command
  | `(#cas [jordanForm] $A:term) => LinearAlgebra.logJordan A A

end CAS.Command
