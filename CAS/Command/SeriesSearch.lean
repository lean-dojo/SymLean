/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.SeriesEnclosure
public import CAS.Command.SumGosper
public import CAS.Command.TelescoperSearch
public meta import CAS.ClosedForm.SeriesEnclosure
public meta import CAS.Command.SumGosper
public meta import CAS.Command.TelescoperSearch

/-!
# The search for the certificate of a series

`certificate` finds a `CAS.ClosedForm.SeriesCertificate` for a sum of hypergeometric terms over a
polynomial. The result is not trusted: the kernel checks the certificate.

For one group `h(k) p(k) / q(k)` with `h (k + 1) / h(k) = A(k) / B(k)`, the tail from `k` on is
`h(k) W(k)`, where `W` solves

`p(k) / q(k) = W(k) - A(k) / B(k) W(k + 1)`.

The search expands `W` in the functions `φᵢ = 1 / (y)_{i - s}` of `y = k + σ`, which are inverse
rising factorials, and polynomials for `i < s`. The number `-σ` is the largest rational zero of
`q B`, so that the expansion is finite for many rational `W`. Both `y φᵢ` and
`φᵢ(y + 1) = y φᵢ₊₁(y)` are combinations of neighbouring functions. So after multiplication by `q B`
the equation is a banded triangular system, and each coefficient costs a bounded number of
operations. The terms of the expansion at `k = N` first decrease like those of a binomial
coefficient `1 / (N + i choose N)`, so that the number of digits grows with `N` plus the number of
terms.

## References

* Niels Erik Nörlund, *Vorlesungen über Differenzenrechnung*, Springer (1924), chapter 9, for
  expansions in inverse factorials.
-/

public meta section

namespace CAS.Command.NSum

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.ClosedForm
open CAS.Command.Algebra CAS.Command.Telescoping

/-! ## Groups of similar terms -/

/-- One group `h(k) p(k) / q(k)` of the summand. All polynomials have integer coefficients, and
those of `den` and `bottom` are positive for large `k`. -/
structure Shape where
  /-- The factors of `h`. -/
  factors : List (Factor (0 + 2))
  /-- The numerator `A` of the ratio of `h`. -/
  num : Dense
  /-- The denominator `B` of the ratio of `h`. -/
  den : Dense
  /-- The numerator `p`. -/
  top : Dense
  /-- The denominator `q`. -/
  bottom : Dense
  /-- The value of `h` at the first index. -/
  value : ℚ
  /-- The number `σ` in the variable `y = k + σ` of the expansion. -/
  node : ℚ

/-- The coefficients of a polynomial in the variable of the series. -/
def denseOf? (p : Verified.Expr (Fin (0 + 2))) : Option Dense := do
  let p ← polyOf? p
  let mut result : Dense := #[]
  for (c, exponents) in p do
    guard (exponents 1 = 0)
    let d := exponents 0
    if result.size ≤ d then result := result ++ Array.replicate (d + 1 - result.size) 0
    result := result.modify d (· + c)
  return Dense.trim result

/-- A quotient of polynomials in lowest terms with integer coefficients and a positive leading
coefficient of the denominator. -/
def integral (N D : Dense) : Dense × Dense :=
  let (N, D) := SumGosper.reduce N D
  let multiple := (N ++ D).foldl (fun (m : ℕ) c ↦ m.lcm c.den) 1
  let N := Dense.scale multiple N
  let D := Dense.scale multiple D
  let content := (N ++ D).foldl (fun (g : ℕ) c ↦ g.gcd c.num.natAbs) 0
  (Dense.scale (1 / content) N, Dense.scale (1 / content) D)

/-- The absolute value of the numerator `A` for large `k`. -/
def Shape.absNum (S : Shape) : Dense :=
  if 0 ≤ Dense.lead S.num then S.num else Dense.scale (-1) S.num

/-- The coefficients of a polynomial with integer coefficients. -/
def integers (p : Dense) : List ℤ := (p.map Rat.num).toList

/-- The behaviour of `h(k + 1) / h(k)` for large `k`. -/
inductive Growth where
  /-- The limit has an absolute value below `1`. -/
  | geometric
  /-- The limit is `1` or `-1`, and `|h(k)|` has the size of `k ^ (-exponent)`. -/
  | algebraic (exponent : ℚ)
  /-- The limit has an absolute value above `1`. -/
  | expanding

/-- The behaviour of the ratio. -/
def Shape.growth (S : Shape) : Growth :=
  let A := S.absNum
  let a := Dense.lead A
  let b := Dense.lead S.den
  if Dense.degree A < Dense.degree S.den || (Dense.degree A == Dense.degree S.den && a < b) then
    .geometric
  else if Dense.degree A == Dense.degree S.den && a == b then
    let d := Dense.degree A
    let next (p : Dense) : ℚ := if d = 0 then 0 else p.getD (d - 1) 0
    .algebraic ((next S.den - next A) / b)
  else .expanding

/-- The degree of `p / q`. -/
def Shape.degree (S : Shape) : ℤ := Dense.degree S.top - Dense.degree S.bottom

/-- Whether the ratio is negative for large `k`. -/
def Shape.alternates (S : Shape) : Bool := Dense.lead S.num < 0

/-- Split a sum of terms over `D` into groups. -/
def shapes (first : ℕ) (terms : List (ClosedForm.Term (0 + 2))) (D : Dense) :
    SearchM (List Shape) := do
  let facts := seriesFacts first
  let groups ← Telescoping.collect facts (SeriesCertificate.prepare first terms)
  groups.mapM fun group ↦ do
    let some p := denseOf? (Expr.addList group.multiples)
      | throwThe String "a coefficient is not a polynomial"
    let some (u, v) := ClosedForm.Term.step? facts group.basis
      | throwThe String "a factorial or a binomial coefficient has an argument that decreases, or \
          one that can be negative at the first index, and the search does not take these"
    let some value := ClosedForm.Term.valueAt? first group.basis
      | throwThe String "the first term has no value"
    let (some u, some v) := (denseOf? u, denseOf? v)
      | throwThe String "the ratio of consecutive terms is not a rational function"
    let (num, den) := integral u v
    let (top, bottom) := if p.isEmpty then (#[], #[1]) else integral p D
    -- The poles of the tail are the zeros of `q B`, and those that lie integers below them.
    let (zeros, _, _) := Dense.rationalRoots (Dense.mul bottom den).toList
    let node := zeros.foldl (fun (best : Option ℚ) (r, _) ↦ some (best.elim r (max r))) none
    return { factors := group.basis, num, den, top, bottom, value, node := -node.getD 0 }

/-! ## The expansion of the tail -/

/-- The coefficients `g₀, g₁, …` with `P = ∑ gₜ ∏_{j < t} (k - node - j)`. -/
def newton (P : Dense) (node : ℚ) : Array ℚ := Id.run do
  let mut rest := P
  let mut result := #[]
  for t in [0:P.size] do
    let x := node + t
    -- Synthetic division by `k - x`.
    let mut carry : ℚ := 0
    let mut quotient := #[]
    for c in rest.reverse do
      carry := carry * x + c
      quotient := quotient.push carry
    result := result.push carry
    rest := quotient.pop.reverse
  return result

/-- The expansion of `W`. -/
structure Expansion where
  /-- The number `s`: the function `φₛ` is `1`. -/
  shift : ℤ
  /-- The coefficients of `φ₀, …, φ_m`. -/
  coeffs : Array ℚ
  /-- The coefficients of `φ_{m + 2 - band}, …, φ_{m + 1}` in what is left of the equation. -/
  rest : Array ℚ

/-- The number of neighbouring functions in the equation for one coefficient. -/
def Shape.band (S : Shape) : ℕ :=
  Dense.degree S.bottom + Dense.degree S.den + match S.growth with
    | .algebraic _ => if S.alternates then 1 else 0
    | _ => 1

/-- The number `s` of the expansion. If the terms are `0`, then every small number serves. -/
def Shape.shift (S : Shape) : ℤ :=
  let s : ℤ := 1 - S.band + Dense.degree S.top + Dense.degree S.den
  match S.growth with
  | .algebraic exponent => if S.top.isEmpty then min s (exponent.ceil - 1) else s
  | _ => s

/-- A polynomial in the variable `y = k + σ`. -/
def Shape.inNode (S : Shape) (p : Dense) : Dense := Dense.shift p (-S.node)

/-- The first `m + 1` coefficients of the expansion, for `m ≥ s`. -/
def Shape.expand (S : Shape) (m : ℕ) : SearchM Expansion := do
  let band := S.band
  let s := S.shift
  let base : ℤ := 1 - band
  let mut rest := Array.replicate (m + 1 + band) (0 : ℚ)
  let start := newton (S.inNode (Dense.mul S.top S.den)) 1
  for t in [0:start.size] do
    rest := rest.modify (s - t - base).toNat (· + start[t]!)
  let fixed := Dense.mul (S.inNode (Dense.mul S.bottom (Dense.sub S.den S.num))) #[0, 1]
  let moving := S.inNode (Dense.mul S.bottom S.den)
  let mut coeffs := #[]
  for i in [0:m + 1] do
    checkSystem "nsum"
    let c := rest[i]!
    if c == 0 then
      coeffs := coeffs.push 0
    else
      let g := newton (Dense.add fixed (Dense.scale (i - s : ℤ) moving)) (s - i : ℤ)
      let c := c / g[band]!
      coeffs := coeffs.push c
      for t in [0:band + 1] do
        rest := rest.modify (i + band - t) (· - c * g[t]!)
  return { shift := s, coeffs, rest := rest.extract (m + 1) (m + 1 + band) }

/-- The logarithm to base 2 of `|q|`, up to a rounding error, and `-∞` for `0`. -/
def log2 (q : ℚ) : Float :=
  if q == 0 then -1 / 0 else
    let size (n : ℕ) : Float :=
      let shift := n.log2 - 60
      Float.log2 (n >>> shift).toFloat + shift.toFloat
    size q.num.natAbs - size q.den

/-- The least `N ≥ start` in a sequence that grows by a quarter for which `test N` holds. -/
def search? (start limit : ℕ) (test : ℕ → Bool) : Option ℕ := Id.run do
  let mut N := start
  while N ≤ limit do
    if test N then return some N
    N := N + N / 4 + 1
  return none

/-- The largest index at which the search lets a tail start. -/
def maxCut : ℕ := 20000

/-- The coefficients of a polynomial at `N + x`. -/
private def shifted (N : ℕ) (p : Dense) : Dense := Dense.shift p N

/-- Whether the signs of the polynomials of a group are settled from `N` on. -/
def Shape.settled (S : Shape) (N : ℕ) : Bool :=
  isPositiveFrom N S.den.toList && isPositiveFrom N S.bottom.toList &&
    isNonnegFrom N S.absNum.toList && 0 < N + S.node

/-- The indices `k ≥ first` at which a polynomial is `0`. -/
def zeros (first : ℕ) (D : Dense) : List ℕ :=
  let D := if Dense.lead D < 0 then Dense.scale (-1) D else D
  let N := (search? first maxCut fun N ↦ isPositiveFrom N D.toList).getD maxCut
  (List.range (N - first)).filterMap fun i ↦
    if Dense.eval D (first + i : ℕ) == 0 then some (first + i) else none

/-- Numbers `c`, `up`, `down` such that `|h| ^ c k ^ up / k ^ down` decreases from some index on and
`c s + down < up`. -/
def Shape.powers? (S : Shape) : Option (ℕ × ℕ × ℕ) := do
  let s := S.shift
  let c ← match S.growth with
    | .geometric => some 1
    | .algebraic exponent => do
        let gap := exponent - s
        guard (0 < gap)
        some ((1 / gap).floor.toNat + 1)
    | .expanding => none
  guard (c ≤ 60)
  let e := c * s + 1
  return (c, e.toNat, (-e).toNat)

/-- The certificate of a group for the tail from `N` on, with the coefficients up to `m`. -/
def Shape.certificate? (S : Shape) (N m : ℕ) : SearchM (Option TailCertificate) := do
  let E ← S.expand m
  let some (power, up, down) := S.powers? | return none
  let length := (m - E.shift).toNat
  let exact := E.rest.all (· == 0)
  -- What is left of the equation, in the variable `y`.
  let mut rest : Dense := #[]
  let mut product : Dense := #[1]
  -- The function `φⱼ / φ_{m + 1}` is the product of the factors `y - s + l` for `j ≤ l ≤ m`.
  for t in [0:E.rest.size] do
    let j : ℤ := m + 1 - t
    rest := Dense.add rest (Dense.scale E.rest[E.rest.size - 1 - t]! product)
    product := Dense.mul product #[((j - 1 - E.shift : ℤ) : ℚ), 1]
  -- The certificate has the variable `d y`, for the denominator `d` of `σ`.
  let step : ℕ := S.node.den
  let node : ℤ := S.node.num
  let coeffs := E.coeffs.mapIdx fun i c ↦ c * (step : ℚ) ^ (i - E.shift : ℤ)
  let left := Dense.scale (step ^ (length + 1) : ℕ) (Dense.shift rest S.node)
  let scale := (coeffs ++ left).foldl (fun (d : ℕ) c ↦ d.lcm c.den) 1
  -- The bound of the error is an integer, and this factor makes room for rounding it up.
  let scale := if exact then scale else scale * 256
  let remainder := Dense.scale scale left
  let bound := shifted N (Dense.mul S.bottom (Dense.sub
    (Dense.mul #[(node + length * step : ℤ), (step : ℚ)] S.den)
    (Dense.mul #[(node : ℚ), (step : ℚ)] S.absNum)))
  let error := shifted N remainder
  if bound.any (· < 0) then return none
  let mut tolerance : ℕ := 0
  for i in [0:error.size] do
    let c := |error[i]!|
    if c ≠ 0 then
      let b := bound.getD i 0
      if b = 0 then return none
      tolerance := max tolerance (c / b).ceil.toNat
  let C : TailCertificate := {
    num := integers S.num, den := integers S.den, positive := !S.alternates
    top := integers S.top, bottom := integers S.bottom
    step, node, coeffs := (coeffs.map fun c : ℚ ↦ ((scale : ℚ) * c).num).toList
    offset := step * (-E.shift - 1), length, scale, error := tolerance
    remainder := integers remainder
    exponent := 0, power, up, down, start := N }
  let some start := search? N (2 ^ 40) fun K ↦ isNonnegFrom K C.decay | return none
  return some { C with start, exponent := C.identity.bound.toNat.log2 + 1 }

/-- The reason why the search does not take the series of a group, and whether the series diverges
for this reason. -/
def Shape.refusal? (S : Shape) : Option (String × Bool) :=
  if S.top.isEmpty then
    if (S.growth matches .expanding) || S.powers?.isNone then
      some ("some terms cancel; remove them from the summand", false)
    else none
  else match S.growth with
  | .geometric => none
  | .expanding =>
      some ("the ratio of consecutive terms has a limit of absolute value above 1", true)
  | .algebraic exponent =>
      let size := exponent - S.degree
      if size ≤ 0 then some ("the terms do not tend to 0", true)
      else if !S.alternates && size ≤ 1 then
        some (s!"the terms have the size of k^(-{size}) for large k", true)
      else if S.powers?.isNone then some (s!"the terms have the size of k^(-{size}) for large k, \
          and the search does not take series that converge so slowly", false)
      else none

/-- The logarithms of the coefficients of the expansion. -/
structure Sizes where
  /-- The group. -/
  shape : Shape
  /-- The logarithms to base 2 of the absolute values of the coefficients. -/
  sizes : Array Float

/-- The least number of terms for an error of at most `2 ^ (-bits)` at the index `N`, where `|h(N)|`
has the logarithm `size`. -/
def Sizes.terms? (Z : Sizes) (N : ℕ) (size bits : Float) : Option ℕ := Id.run do
  let s := Z.shape.shift
  let band := Z.shape.band
  let least := (max s 0).toNat
  let y : Float := N.toFloat + Float.ofInt Z.shape.node.num / Z.shape.node.den.toFloat
  -- The logarithm of `(y)_{i - s}` at `i = m + 1`.
  let mut rising : Float := 0
  for l in [0:(least - s).toNat] do rising := rising + Float.log2 (y + l.toFloat)
  for m in [least:Z.sizes.size - band] do
    let mut next := rising
    let mut largest : Float := -1 / 0
    for i in [m + 1:m + 1 + band] do
      next := next + Float.log2 (y + (i - 1 : ℕ).toFloat - Float.ofInt s)
      largest := max largest (Z.sizes[i]! - next)
    if size + largest ≤ -bits then return some m
    rising := rising + Float.log2 (y + m.toFloat - Float.ofInt s)
  return none

/-- The logarithm of `|h(N)|` from that of `|h(k)|`. -/
def Shape.sizeAt (S : Shape) (k N : ℕ) (size : Float) : Float := Id.run do
  let mut size := size
  for i in [k:N] do size := size + log2 (Dense.eval S.num i) - log2 (Dense.eval S.den i)
  return size

/-- The certificate of a series with the terms `terms / D` from `first` on, whose radius is at most
`2 ^ (-bits)`. The polynomial `D` has no zeros at the indices `k ≥ first`. -/
def certificate (first : ℕ) (terms : List (ClosedForm.Term (0 + 2))) (D : Dense) (bits : ℕ) :
    SearchM SeriesCertificate := do
  let groups ← shapes first terms D
  for S in groups do
    if let some (reason, diverges) := S.refusal? then
      throwThe String <| if groups.length = 1 then
          if diverges then s!"{reason}, so that the series diverges" else reason
        else s!"in a part of the summand, {reason}. The search sums the parts one by one, so this \
          does not say that the whole series diverges"
  let positive := if Dense.lead D < 0 then Dense.scale (-1) D else D
  let ready (N : ℕ) : Bool := isPositiveFrom N positive.toList && groups.all (·.settled N)
  let some least := search? (max first 1) maxCut ready
    | throwThe String s!"the signs of the polynomials in the summand are not settled up to \
        k = {maxCut}"
  -- The number of coefficients and the index are chosen together: the cost is their sum.
  let bits := bits.toFloat + 2 + Float.log2 groups.length.toFloat
  let count := (2 * bits).toUInt64.toNat + 40
  let expansions ← groups.mapM fun S ↦ do
    let E ← S.expand (count + S.shift.natAbs)
    return ({ shape := S, sizes := E.coeffs.map log2 } : Sizes)
  let mut best : Option (ℕ × ℕ) := none
  let mut sizes := groups.map fun S ↦ S.sizeAt first least (log2 S.value)
  let mut N := least
  while N ≤ maxCut && best.all (fun (cost, _) ↦ N < cost) do
    checkSystem "nsum"
    let counts := (expansions.zip sizes).map fun (Z, size) ↦ Z.terms? N size bits
    if counts.all (·.isSome) then
      let cost := N + (counts.map (·.getD 0)).foldl max 0
      if best.all (fun (c, _) ↦ cost < c) then best := some (cost, N)
    let next := N + N / 8 + 1
    sizes := (groups.zip sizes).map fun (S, size) ↦ S.sizeAt N next size
    N := next
  let some (_, cut) := best
    | throwThe String s!"the search needs more than {maxCut} terms for this accuracy"
  -- The estimate may be too small, and the signs in the error bound may need a larger index.
  let mut cut := cut
  for attempt in [0:12] do
    checkSystem "nsum"
    let slack := bits + (4 * attempt).toFloat
    let found ← (expansions.mapM fun Z ↦ do
      let S := Z.shape
      let some m := Z.terms? cut (S.sizeAt first cut (log2 S.value)) slack | return none
      let some tail ← S.certificate? cut m | return none
      let absolute := { S with num := S.absNum }
      let majorant? ← if S.alternates && absolute.refusal?.isNone then
          absolute.certificate? cut ((max absolute.shift 0).toNat + 2)
        else pure none
      return some ({ factors := S.factors, tail, majorant? } : SeriesGroup))
    if found.all (·.isSome) then
      let multiple := D.foldl (fun (m : ℕ) c ↦ m.lcm c.den) 1
      let C : SeriesCertificate := {
        first, cut, multiple, denominator := integers (Dense.scale multiple D)
        groups := found.filterMap id }
      if C.enclosure.2 ≤ 1 / 2 ^ (bits - 2).toUInt64.toNat then return C
    else cut := cut + cut / 4 + 1
  throwThe String "the search did not reach the accuracy"

end CAS.Command.NSum
