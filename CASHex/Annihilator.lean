/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS
public meta import CAS
public import HexNumberFieldTower
public meta import HexNumberFieldTower

/-!
# The annihilator provider of the zero search through Hex

With Hex (the optional build `lake -R -Khex=on build CASHex`), the zero search of closed
constants (`CAS.Constant.Search.certificate`) gains the annihilator provider `towerAnnihilator`
(`@[cas_route annihilator]`): when the facts of the atom table do not reduce the numerator `h` of
the constant to `0` over `ℚ`, it proposes a membership `h M = ∑ qₗ gₗ` whose multiplier `M` comes
from the factorizations of the facts over number fields. This is how
`∛(√5 + 2) - ∛(√5 - 2) = 1` (Cardano) is proved: over `ℚ(√5)` the fact `u ^ 3 - (√5 + 2)` of
`u = ∛(√5 + 2)` splits as `(u - φ) (u ^ 2 + φ u + φ ^ 2)` with `φ = (1 + √5) / 2`, and the
second factor is the multiplier. Without Hex, the search refuses Cardano: its numerator does not
reduce to `0` over the relations of its atoms.

## Main definitions

* `towerAnnihilator`: the provider, an `AnnihilatorProvider` registered with
  `@[cas_route annihilator]` (`CAS.Tactic.RouteRegistry`).
* `chain`, `needs`: the facts that place the variables of `h` one at a time.
* `extend`: the branches of a point by the factors of the next fact over its tower.

## Implementation notes

The variables of `h` that occur in no fact, such as `π` or `exp √2`, stay free, and the provider
orders the facts into a chain `(x₁, f₁), …, (x_k, f_k)` in which every variable of `fᵢ` other than
`xᵢ` is some `xⱼ` with `j < i`, the other variables of `h` among the `xᵢ`, taking at each step a
fact of least degree in its new variable (`chain`), and keeps only the steps that the variables of
`h` need, through the facts of the steps kept (`needs`): an atom that neither `h` nor the fact of a
step kept has, such as `√(√5 + 3)` in a denominator under Cardano's numerator, adds no level to the
towers. A point of a branch is a tower `T` of Hex (`Hex.NumberTower`, a sealed tower of number
fields over `ℚ` with a fixed complex embedding) with a value in `T` of each placed variable; it
starts at `ℚ`. At step `i`, Hex factors `fᵢ`, with the values of `x₁, …, x_{i-1}` substituted, as a
polynomial in `xᵢ` over `T` (`Hex.NumberTower.factor?`): `fᵢ = cᵢ qᵢ` for each factor `qᵢ` of
multiplicity one, with `cᵢ` the scalar times the other factors. A factor that the enclosures of the
atoms prove nonzero at the true values (the test `nonzero` that the search passes) is skipped,
since the true values lie on no branch of it. A linear `qᵢ` gives `xᵢ` its root in `T`; any other
`qᵢ` is adjoined as a new level of the tower (`Hex.NumberTower.factorRoot?`,
`Hex.NumberTower.adjoin?`), whose generator is the value of `xᵢ` (`extend`). A branch whose last
point gives every fact in the placed variables the value `0`, and every coefficient of `h` as a
polynomial in the free variables, succeeds, with the multiplier `∏ cᵢ`, an element of the towers
written as a polynomial in the variables by the coordinates of the levels.

Let `Pᵢ` be the ideal of the polynomials `qⱼ`, `j ≤ i`, so written. Then `cᵢ qᵢ ≡ fᵢ` modulo
`P_{i-1}`, so `c₁ ⋯ cᵢ Pᵢ` lies in the ideal of the facts by induction on `i`, and `h` lies in the
ideal of `P_k` over the free variables on a branch that succeeds: `h ∏ cᵢ` lies in the ideal of the
facts. The true values of the atoms lie on exactly one branch, which succeeds when the provider
keeps it and `h` is `0` there as a polynomial in the free variables, and there `∏ cᵢ` is not `0`,
since `qᵢ` has multiplicity one and no root in common with the other factors. When several branches
succeed the provider proposes `M = ∑ M_b ^ 2` over them, which is positive at the true values. The
provider then takes the cofactors of `h M` from a Gröbner basis of the facts
(`CAS.Command.Groebner.groebner`, `CAS.Command.Groebner.Result.flatRow?`), as the search does for its own
memberships, and gives a reason instead when `h M` does not reduce to `0`.

Nothing of the provider is trusted. The zero search checks the combination `h M = ∑ qₗ gₗ` and
certifies the sign of `M` at the true values from enclosures (`CAS.Constant.Search.annihilate`),
so a wrong branch or factor can only make it refuse. The provider leaves out a factor of
multiplicity more than one at the true values, a fact or factor beyond the bounds below, and one
that Hex does not factor or adjoin; when that drops the branch of the true values and another
succeeds, the search refuses its multiplier, which has no certified sign. The provider gives the
reason that it proposes no membership when no atom of `h` has a fact, when the facts place the
others in no chain, when a step has more than `maxBranches` (`64`) points, when no branch
succeeds, with the first factor that it left out, when the Gröbner basis of the facts exceeds its
budget, when the reduction of `h M` runs out of fuel or leaves a remainder, and when a cofactor has
more than 2000 terms.

Hex's factorizations over number fields run in Lean's interpreter (HexNumberField and
HexNumberFieldTower are not precompiled), and pure code does not check `maxHeartbeats`, so the
bounds are the budget of the provider: it factors a fact over a tower only when the degree of its
norm over `ℚ` is at most `maxNorm` (`36`), and adjoins a factor only when the new tower has degree
at most `maxDim` (`8`) over `ℚ`. Without them `2 ^ (1/12) - 4 ^ (1/24)` runs for more than 5
minutes; with them the provider refuses it in less than 0.2 s.

## References

* The Lean FRO and the Hex contributors, *hex: Verified computational algebra in Lean 4*,
  release v0.14.0, 2026, <https://github.com/leanprover/hex/tree/v0.14.0>. Its package
  HexNumberFieldTower, <https://github.com/leanprover/hex-number-field-tower> at the same tag,
  gives the towers of number fields over `ℚ` with a fixed complex embedding. We call the
  factorizer of polynomials over towers `Hex.NumberTower.factor?`, the root choice
  `Hex.NumberTower.factorRoot?` and the extension `Hex.NumberTower.adjoin?`, and read elements
  through `Hex.NumberTower.coeffs`.
* Barry M. Trager, "Algebraic Factoring and Rational Function Integration", in *Proceedings of the
  Third ACM Symposium on Symbolic and Algebraic Computation (SYMSAC '76)*, ACM, 1976,
  pp. 219-226, <https://doi.org/10.1145/800205.806338>. Factoring over an algebraic number field:
  the norm of a shifted polynomial, its factors, and gcds with them. `Hex.NumberTower.factor?`
  applies the method one level of a tower at a time, with the norm down to the field below,
  factored there; Hex's specification of HexNumberFieldTower cites this paper.
-/

public meta section

namespace CASHex.Annihilator

open CAS CAS.Command CAS.Constant CAS.Polynomial.Sparse
open Hex

/-- The largest degree over `ℚ` of a tower of the provider. Adjoining a factor `q` over a tower `T`
isolates the roots of a norm over `ℚ` of degree `dim T * deg q` (`Hex.NumberTower.factorRoot?`),
in Lean's interpreter: 2.2 s for `x ^ 8 - 2`, 11.7 s for `x ^ 12 - 2`. -/
def maxDim : ℕ := 8

/-- The largest product of the degree of a tower over `ℚ` and the degree of a fact over it that
the provider factors (`Hex.NumberTower.factor?`): 0.44 s for `w ^ 6 - 4` over `ℚ(2 ^ (1/6))`, of
product 36, and 25.5 s for `w ^ 12 - 4` over the same field, of product 72. -/
def maxNorm : ℕ := 36

/-- The largest number of points of the provider at a step of the chain. It is a guard against a
blow-up of the branches, not a measured cost as `maxDim` and `maxNorm` are. -/
def maxBranches : ℕ := 64

/-- The degree of the variable `u` in `p`. -/
def degreeIn (u : ℕ) (p : Groebner.Poly) : ℕ :=
  p.foldl (fun d (m, _) ↦ max d (m.getD u 0)) 0

/-- The variables of `p` among `n` variables. -/
def vars (n : ℕ) (p : Groebner.Poly) : List ℕ :=
  (List.range n).filter fun i ↦ p.any (0 < ·.1.getD i 0)

/-- The chain of the facts `facts`, not those marked `used`, that places the variables `needed`
after the variables `placed`: pairs `(x, k)` of a variable `x` and the index `k` of a fact in `x`
and earlier variables, of least degree in `x` at each step, or `none` when none places the next
variable. -/
def chain (n : ℕ) (facts : Array Groebner.Poly) (needed : List ℕ) :
    ℕ → List ℕ → Array Bool → Option (List (ℕ × ℕ))
  | fuel, placed, used =>
    if needed.all placed.contains then some [] else
      match fuel with
      | 0 => none
      | fuel + 1 => do
        let candidates := facts.toList.zipIdx.filterMap fun (f, k) ↦
          if used.getD k false then none else
            match (vars n f).filter (!placed.contains ·) with
            | [x] => some (degreeIn x f, x, k)
            | _ => none
        let (_, x, k) ← candidates.foldl (fun best c ↦ match best with
          | some b => if c.1 < b.1 then some c else some b
          | none => some c) none
        return (x, k) :: (← chain n facts needed fuel (x :: placed) (used.set! k true))

/-- The steps of the chain `steps`, in their order there, that place a variable of `needed` or a
variable of the fact of a later step kept, from the last step back. -/
def needs (n : ℕ) (facts : Array Groebner.Poly) (needed : List ℕ) (steps : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  (steps.foldr (fun (x, k) (kept, xs) ↦
    if xs.contains x then ((x, k) :: kept, xs ++ vars n (facts.getD k [])) else (kept, xs))
    ([], needed)).1

/-- A point of a branch: a tower over `ℚ`, the value in it of each placed variable (`none` for the
others), the variable and the degree of each proper level of the tower from the bottom up, and the
product of the multipliers `cᵢ` of the steps so far. -/
structure Point where
  /-- The tower. -/
  tower : NumberTower
  /-- The value of each variable, `none` before it is placed. -/
  values : Array (Option (NumberTower.Elem tower))
  /-- The variable and the degree of each proper level, from the bottom up. -/
  levels : Array (ℕ × ℕ)
  /-- The product of the multipliers. -/
  multiplier : Groebner.Poly

/-- The polynomial in `n` variables of the element of coordinates `a` of a tower whose proper
levels have the variables and degrees `levels` from the bottom up: the coordinate of index `i`
times the product of the variables of the levels to the digits of `i` in the mixed radix of the
degrees, the lowest level the fastest. -/
def toPoly (n : ℕ) (levels : Array (ℕ × ℕ)) (a : Array ℚ) : Groebner.Poly :=
  a.zipIdx.foldl (fun p (c, i) ↦
    if c == 0 then p else
      let (mono, _) := levels.foldl (fun (mono, r) (x, d) ↦
        (mono.modify x (· + r % d), r / d)) (Array.replicate n 0, i)
      Groebner.add p [(mono, c)]) []

/-- The polynomial in `n` variables of a polynomial `f` in the variable `x` over the tower of
`P`. -/
def polyIn (n x : ℕ) (P : Point) (f : NumberTower.Poly P.tower) : Groebner.Poly :=
  f.toArray.zipIdx.foldl (fun p (c, k) ↦ Groebner.add p (Groebner.mulTerm
    ((Array.replicate n 0).set! x k) 1 (toPoly n P.levels (NumberTower.coeffs c)))) []

/-- The coefficients of `p` as a polynomial in the variable `x`, from the constant term up, with
the values of the other variables of `p` at `P` substituted, or `none` when one is not placed. -/
def specialize (P : Point) (x : ℕ) (p : Groebner.Poly) :
    Option (Array (NumberTower.Elem P.tower)) := do
  let mut coefficients := Array.replicate (degreeIn x p + 1) 0
  for (m, c) in p do
    let mut t := NumberTower.ofRat P.tower c
    for (e, j) in m.zipIdx do
      if j ≠ x && e ≠ 0 then
        t := t * (← P.values.getD j none) ^ e
    coefficients := coefficients.modify (m.getD x 0) (· + t)
  return coefficients

/-- The coefficients of `p` as a polynomial in the variables that `P` does not place, with the
values of the others substituted. -/
def coefficients (P : Point) (p : Groebner.Poly) : List (NumberTower.Elem P.tower) :=
  let terms := p.map fun (m, c) ↦
    let free := m.zipIdx.map fun (e, j) ↦ if (P.values.getD j none).isSome then 0 else e
    (free, m.zipIdx.foldl (fun t (e, j) ↦ match P.values.getD j none with
      | some a => if e = 0 then t else t * a ^ e
      | none => t) (NumberTower.ofRat P.tower c))
  (terms.map (·.1)).eraseDups.map fun k ↦
    (terms.filter (·.1 == k)).foldl (fun t (_, a) ↦ t + a) 0

/-- The points after the step `(x, f)` from `P`, one for each factor `q` of multiplicity one of `f`
over the tower of `P` (with the values of `P` substituted, `f = c q`) that the test `nonzero` does
not prove nonzero at the atoms: `x` takes the root of a linear `q`, or the generator of the
extension of the tower by a root of `q`, and the multiplier is multiplied by `c`; no point when `f`
becomes a constant (`0` included). The second component gives the reason for each factor, or for
`f`, that the provider leaves out: a multiplicity above one, the bounds `maxNorm` and `maxDim`, or
Hex. -/
def extend (n : ℕ) (nonzero : Terms → Bool) (P : Point) (x : ℕ) (f : Groebner.Poly) :
    List Point × List String := Id.run do
  let some coefficients := specialize P x f | return ([], [])
  let fT : NumberTower.Poly P.tower := DensePoly.ofCoeffs coefficients
  if fT.natDegree = 0 then return ([], [])
  if maxNorm < P.tower.dim * fT.natDegree then
    return ([], [s!"a fact of degree {fT.natDegree} over a field of degree {P.tower.dim} over ℚ, \
      whose norm has degree {P.tower.dim * fT.natDegree}, more than the {maxNorm} \
      (CASHex.Annihilator.maxNorm) that the provider factors"])
  let some factorization := NumberTower.factor? fT
    | return ([], ["Hex gives no factorization of a fact over a number field"])
  let factors := factorization.factors.toList
  let mut points := []
  let mut skipped := []
  for ((q, m), k) in factors.zipIdx do
    if q.natDegree = 0 || nonzero (Search.terms n (polyIn n x P q)) then continue
    if m ≠ 1 then
      skipped := skipped ++ [s!"a factor of a fact has multiplicity {m}"]
      continue
    let c := factors.zipIdx.foldl (fun c ((g, e), j) ↦
      if j = k then c else (List.replicate e g).foldl (· * ·) c) (DensePoly.C factorization.scalar)
    let multiplier := Groebner.mul P.multiplier (polyIn n x P c)
    if q.natDegree = 1 then
      points := points ++ [{ P with
        values := P.values.set! x (some (-(q.coeff 0) / q.leadingCoeff)), multiplier }]
    else if maxDim < P.tower.dim * q.natDegree then
      skipped := skipped ++ [s!"a factor of degree {q.natDegree} over a field of degree \
        {P.tower.dim} would make a field of degree {P.tower.dim * q.natDegree}, more than the \
        {maxDim} (CASHex.Annihilator.maxDim) of the provider"]
    else
      let some root := NumberTower.factorRoot? q
        | skipped := skipped ++ ["Hex isolates no root of a factor"]
      let some e := NumberTower.adjoin? P.tower root
        | skipped := skipped ++ ["Hex does not adjoin a root of a factor"]
      unless e.tower.dim = P.tower.dim * q.natDegree do
        skipped := skipped ++ ["Hex adjoins a root of a factor with a field of another degree"]
        continue
      points := points ++ [{
        tower := e.tower
        values := (P.values.map (·.map e.embed)).set! x (some e.gen)
        levels := P.levels.push (x, q.natDegree), multiplier }]
  return (points, skipped)

/-- The membership `h M = ∑ qₗ gₗ` over the facts `gₗ` in `n` variables of the branches of their
chain through Hex's towers, with `M` the product of the multipliers of the branch that succeeds or
the sum of their squares when several do, or the reason that there is none: the provider of the
zero search under `@[cas_route annihilator]` when this module is imported. -/
@[cas_route annihilator]
def towerAnnihilator : Tactic.RouteRegistry.AnnihilatorProvider := fun n nonzero facts h ↦ do
  let facts := facts.toArray.map fun g ↦ Search.poly n (ofTerms g)
  let h := Search.poly n (ofTerms h)
  let needed := (vars n h).filter fun x ↦ facts.any fun f ↦ (vars n f).contains x
  if needed.isEmpty then throw "no atom of the numerator has a fact"
  let some steps := chain n facts needed n [] (facts.map fun _ ↦ false)
    | throw "the facts place the atoms of the numerator in no order of one new atom per fact"
  let steps := needs n facts needed steps
  let start : Point :=
    { tower := .rat, values := Array.replicate n none, levels := #[]
      multiplier := Groebner.constant n 1 }
  let (points, skipped) ← steps.foldlM (fun (points, skipped) (x, k) ↦ do
    let next := points.map fun P ↦ extend n nonzero P x (facts.getD k [])
    let points := next.flatMap (·.1)
    if maxBranches < points.length then
      throw s!"a step of the chain has {points.length} branches, more than the {maxBranches} \
        (CASHex.Annihilator.maxBranches) of the provider"
    return (points, skipped ++ next.flatMap (·.2))) ([start], [])
  let zero (P : Point) (p : Groebner.Poly) := (coefficients P p).all NumberTower.isZero
  let placed (P : Point) (p : Groebner.Poly) := (vars n p).all fun j ↦ (P.values.getD j none).isSome
  let multipliers := points.filterMap fun P ↦
    if zero P h && facts.all fun f ↦ !placed P f || zero P f then some P.multiplier else none
  let M ← match multipliers, skipped with
    | [], reason :: _ => throw reason
    | [], [] => throw "no branch of the factorizations over number fields makes the numerator 0"
    | [M], _ => pure M
    | Ms, _ => pure (Ms.foldl (fun t M ↦ Groebner.add t (Groebner.mul M M)) [])
  let result ← Groebner.groebner facts.toList
  let some (r, combo) := Groebner.reduce result.nodes result.basis (Groebner.mul h M)
    | throw "the reduction of the numerator times the multiplier runs out of fuel"
  unless r.isEmpty do
    throw "the numerator times the multiplier does not reduce to 0 over the facts"
  let some rows := result.flatRow? facts.size n combo 2000
    | throw "a cofactor of the membership has more than 2000 terms"
  return (Search.terms n M, rows.toList.map (Search.terms n))

end CASHex.Annihilator
