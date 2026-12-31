/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Groebner
public import CAS.Polynomial.Sparse.GroebnerBasis
public meta import CAS.Command.Groebner
public meta import CAS.Polynomial.Sparse.GroebnerBasis
public meta import Lean.ToExpr
public meta import Mathlib.Tactic.ToExpr

/-!
# Search for ideal certificates

`certify` runs Buchberger's algorithm (`CAS.Command.Groebner`) on some polynomials and turns the
result into a certificate that the kernel checks at one integer point
(`CAS.Polynomial.IntegerPoint.Certificate`): the derivation of the basis from the inputs, the
divisions of the inputs by the basis, and enough S-polynomials for Buchberger's criterion.

## Main definitions

* `certify`: the certificate for the reduced lexicographic Gröbner basis of some polynomials.
* `ofTerms`, `toTerms`: between the polynomials of the search and those of the certificate.
* `Writer.write`: the term that `CAS.Polynomial.IntegerPoint.written` unfolds to for a concrete
  polynomial, so that the statements of the commands are definitionally those of the theorems.

## Implementation notes

Nothing here is trusted. All polynomials of the certificate have coprime integer coefficients and a
positive leading coefficient, except the inputs, which stay as they are given. We go through the
pairs of the basis by increasing degree of the least common multiple of their leading monomials, and
certify a pair only when no chain of earlier pairs joins it. On the bases of implicit equations of
curves and surfaces this leaves about a third of the pairs.
-/

public meta section

namespace CAS.Command.Ideal

open CAS.Command

/-- The least common multiple of the denominators of the coefficients. -/
def denLcm (ps : List Groebner.Poly) : Nat :=
  ps.foldl (fun acc p ↦ p.foldl (fun (acc : Nat) (_, c) ↦ Nat.lcm acc c.den) acc) 1

/-- The positive rational `s` such that `s * p` has coprime integer coefficients. -/
def primitiveScale (p : Groebner.Poly) : ℚ :=
  let l := denLcm [p]
  let g := p.foldl (fun (acc : Nat) (_, c) ↦ Nat.gcd acc (c * (l : ℚ)).num.natAbs) 0
  if g == 0 then 1 else (l : ℚ) / g

/-- The primitive scale, with the sign that makes the leading coefficient positive. -/
def normalScale (p : Groebner.Poly) : ℚ :=
  if (Groebner.lead p).2 < 0 then -primitiveScale p else primitiveScale p

end CAS.Command.Ideal

namespace CAS.Command.IdealCertificate

open Lean Meta
open CAS.Command.Groebner CAS.Command.Ideal
open CAS.Polynomial.IntegerPoint

deriving instance ToExpr for Point
deriving instance ToExpr for Edge
deriving instance ToExpr for Certificate

/-- A polynomial with integer coefficients as a list of terms. -/
def toTerms (p : Groebner.Poly) : Terms := p.map fun (m, c) ↦ (c.num, m.toList)

/-- The polynomial of a list of terms, which may repeat a monomial. -/
def ofTerms (p : Terms) : Groebner.Poly :=
  p.foldl (fun acc (c, m) ↦ add acc (if c == 0 then [] else [(m.toArray, (c : ℚ))])) []

/-- A combination `∑ q * hₗ`, by the indices `l`. -/
private abbrev Combination := List (Groebner.Poly × Nat)

/-- The multiple of a combination with integer coefficients, and its factor. -/
private def cleared (rows : Combination) : Nat × Combination :=
  let d := rows.foldl (fun (acc : Nat) (q, _) ↦ acc.lcm (denLcm [q])) 1
  (d, rows.map fun (q, l) ↦ (scale (d : ℚ) q, l))

private def toRows (rows : Combination) : List Row := rows.map fun (q, l) ↦ (toTerms q, l)

/-- A chain from `i` to `j` through pairs of `edges` whose least common multiples divide `bound`:
its inner points. -/
private def chain? (edges : List (Nat × Nat × Mono)) (bound : Mono) (i j : Nat) :
    Option (List Nat) := Id.run do
  let edges := edges.filter fun (_, _, m) ↦ divides m bound
  let mut seen := [i]
  let mut front : List (Nat × List Nat) := [(i, [])]
  for _ in [0:2 * edges.length + 1] do
    let mut next : List (Nat × List Nat) := []
    for (a, path) in front do
      for (b, c, _) in edges do
        for (start, stop) in [(b, c), (c, b)] do
          if start == a && !seen.contains stop then
            if stop == j then return some path.reverse
            seen := stop :: seen
            next := (stop, stop :: path) :: next
    front := next.reverse
  return none

/-- The largest exponent of each of `n` variables. -/
private def exponentBounds (n : Nat) (ps : List Groebner.Poly) : List Nat :=
  (List.range n).map fun i ↦
    ps.foldl (fun acc p ↦ p.foldl (fun acc (m, _) ↦ max acc (m.getD i 0)) acc) 0

/-- The point that decides the identities whose norms are at most `size`. -/
private def pointFor (left right : List Nat) (size bound : Nat) : Point :=
  let bits := (size * bound).log2 + 1
  let (weights, _) := (left.zip right).foldr (init := ([], bits)) fun (d, e) (weights, next) ↦
    (next :: weights, next + next * (d + e))
  { bits, weights, left, right, size := bound }

/-- The certificate of the reduced Gröbner basis of `inputs`, polynomials in `n` variables, for the
lexicographic order with the first variable the largest. The error says which budget of the search
ran out. -/
def certify (n : Nat) (inputs : List Terms) : Except String Certificate := do
  let result ← groebner (inputs.map ofTerms)
  let basis := (result.basis.toArray.insertionSort fun a b ↦
    monoCmp (lead (result.poly a)).1 (lead (result.poly b)).1 == .gt).toList
  -- The polynomials of the certificate: the inputs, the multiples of inputs in the basis that have
  -- coprime coefficients, and the derived ones that the basis needs.
  let m := inputs.length
  let copies := basis.filter fun k ↦ k < m && normalScale (result.poly k) != 1
  let derived := (result.closure basis).filter fun k ↦ !(result.nodes.getD k default).input
  let normal (k : Nat) : Groebner.Poly := scale (normalScale (result.poly k)) (result.poly k)
  let polys := (List.range m).map result.poly ++ (copies ++ derived).map normal
  -- The index of the `k`-th polynomial of the search in the certificate, and the factor between
  -- the two, as an input and as an element of the basis.
  let asInput (k : Nat) : Nat × ℚ := if k < m then (k, 1) else
    (m + copies.length + derived.idxOf k, normalScale (result.poly k))
  let asBasis (k : Nat) : Nat × ℚ :=
    if copies.contains k then (m + copies.idxOf k, normalScale (result.poly k)) else asInput k
  let index (k : Nat) : Nat := (asBasis k).1
  let combination (place : Nat → Nat × ℚ) (c : ℚ) (rows : List (Nat × Groebner.Poly)) :
      Combination :=
    rows.map fun (k, q) ↦ (scale (c / (place k).2) q, (place k).1)
  let derivations := (copies.map fun k ↦
      cleared (combination asInput (-(asBasis k).2) [(k, constant n 1)])) ++
    derived.map fun k ↦
      cleared (combination asInput (-(asInput k).2) (result.nodes.getD k default).combo)
  let mut reductions : List (Nat × Combination) := []
  for i in List.range m do
    let some (_, quotients) := reduce result.nodes basis (result.poly i)
      | throw "the division of an input by the basis exceeded its budget"
    reductions := reductions ++ [cleared (combination asBasis (-1) quotients)]
  -- Enough pairs for the criterion.
  let leading (k : Nat) : Mono := (lead (result.poly k)).1
  let mut pairs : List (Nat × Nat × Mono) := []
  let mut rest := basis
  for i in basis do
    rest := rest.drop 1
    pairs := pairs ++ rest.map fun j ↦ (i, j, monoLcm (leading i) (leading j))
  let ordered := pairs.toArray.insertionSort fun a b ↦
    degree a.2.2 < degree b.2.2 || degree a.2.2 == degree b.2.2 && monoCmp a.2.2 b.2.2 == .lt
  let mut links := pairs.filter fun (i, j, _) ↦ Groebner.coprime (leading i) (leading j)
  let mut edges : List (Edge × Combination) := []
  for (i, j, m) in ordered do
    if (chain? links m i j).isSome then continue
    links := links ++ [(i, j, m)]
    let (gi, gj) := (result.poly i, result.poly j)
    let (a, b) := (1 / (lead gi).2, -1 / (lead gj).2)
    let s := add (mulTerm (monoDiv m (leading i)) a gi) (mulTerm (monoDiv m (leading j)) b gj)
    let some (remainder, quotients) := reduce result.nodes basis s
      | throw "the division of an S-polynomial exceeded its budget"
    unless remainder.isEmpty do throw "an S-polynomial does not reduce to zero"
    let rows := combination asBasis 1 ((i, constant n a) :: (j, constant n b) ::
      quotients.map fun (k, q) ↦ (k, scale (-1) q))
    if let (_, (a, i) :: (b, j) :: rows) := cleared rows then
      let edge : Edge := ⟨i, j, (lead a).2.num, (lead b).2.num, toRows rows⟩
      edges := edges ++ [(edge, (a, i) :: (b, j) :: rows)]
  let paths := pairs.map fun (i, j, m) ↦ ((chain? links m i j).getD []).map index
  -- The bounds and the point.
  let used := (derivations ++ reductions).map (·.2) ++ edges.map (·.2)
  let shifts := edges.flatMap fun (e, _) ↦
    let (mi, mj) := ((lead (polys.getD e.first [])).1, (lead (polys.getD e.second [])).1)
    let m := monoLcm mi mj
    [[(monoDiv m mi, (1 : ℚ))], [(monoDiv m mj, 1)]]
  let normOf (rows : Combination) : Nat := rowsNorm (toRows rows)
  let sizes : List Nat := (derivations ++ reductions).map (fun r ↦ r.1 + normOf r.2) ++
    edges.map fun e ↦ normOf e.2
  let size := sizes.foldl max 1
  let polyTerms := inputs ++ (polys.drop m).map toTerms
  let bound := (polyTerms.map Polynomial.IntegerPoint.norm).foldl max 1
  let right := (List.range n).map fun i ↦
    polyTerms.foldl (fun acc p ↦ p.foldl (fun acc (_, m) ↦ max acc (m.getD i 0)) acc) 0
  let left := exponentBounds n ((used.flatMap fun rows ↦ rows.map (·.1)) ++ shifts)
  let constantRows (rows : List (Nat × Combination)) : List (ℤ × List Row) :=
    rows.map fun (d, rows) ↦ ((d : ℤ), toRows rows)
  return {
    point := pointFor left right size bound
    polys := polyTerms
    inputs := inputs.length
    derivations := constantRows derivations
    basis := basis.map index
    reductions := constantRows reductions
    edges := edges.map (·.1)
    paths }

/-! ## The written form of a polynomial -/

/-- A commutative ring with the operations and numerals of its terms. -/
structure Writer where
  /-- The ring. -/
  ring : Expr
  /-- The binary operations `+`, `-` and `*`. -/
  (add sub mul : Expr)
  /-- The operation `-`. -/
  neg : Expr
  /-- The power by a natural number. -/
  pow : Expr
deriving Inhabited

/-- The operations of a commutative ring. -/
def Writer.of (ring : Expr) : MetaM Writer := do
  withLocalDeclsDND #[(`a, ring), (`b, ring)] fun xs ↦ withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let binary (f : Name) : MetaM Expr := return (← mkAppM f xs).getAppPrefix 4
    return {
      ring
      add := ← binary ``HAdd.hAdd
      sub := ← binary ``HSub.hSub
      mul := ← binary ``HMul.hMul
      neg := (← mkAppM ``Neg.neg #[xs[0]!]).getAppPrefix 2
      pow := (← mkAppM ``HPow.hPow #[xs[0]!, n]).getAppPrefix 4 }
where
  /-- An application without its arguments after the first `n`. -/
  _root_.Lean.Expr.getAppPrefix (e : Expr) (n : Nat) : Expr :=
    mkAppN e.getAppFn (e.getAppArgs.extract 0 n)

/-- The unfolded form of `written xs p` (`CAS.Polynomial.IntegerPoint.written`). -/
def Writer.write (w : Writer) (xs : Array Expr) (p : Terms) : MetaM Expr := do
  let term (es : List Nat) (a : Nat) : MetaM Expr := do
    let mut acc : Option Expr := none
    unless a == 1 do acc := some (← mkNumeral w.ring a)
    for (x, e) in xs.toList.zip es do
      if e == 0 then continue
      let power := if e == 1 then x else mkApp2 w.pow x (mkNatLit e)
      acc := some (match acc with
        | none => power
        | some r => mkApp2 w.mul r power)
    match acc with
    | some r => return r
    | none => mkNumeral w.ring 1
  match p with
  | [] => mkNumeral w.ring 0
  | (a, es) :: p => do
      let head ← term es a.natAbs
      let mut acc := if a < 0 then mkApp w.neg head else head
      for (a, es) in p do
        acc := mkApp2 (if a < 0 then w.sub else w.add) acc (← term es a.natAbs)
      return acc

end CAS.Command.IdealCertificate
