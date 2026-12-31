/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ClosedFormSearch
public meta import CAS.Command.ClosedFormSearch

/-!
# The search for generating functions of hypergeometric sequences

`splitTerm` writes a hypergeometric sequence `t(n)` as a combination of shifts of basic sequences,

`t(n) = (∑ i, Pᵢ c(n + j - i)) r ^ n`,

where `c(n)` is `1 / n!`, `1 / n` or `(τ)ₙ / n!`, the coefficients of `exp y`, `-log (1 - y)` and
`(1 - y) ^ (-τ)`. So the generating function is known, by
`CAS.GeneratingFunction.hasSum_combination`. The result is not trusted.

The ratio `t(n + 1) / t(n)` is a constant `r` times a quotient of products of linear factors
`n + β`. Factors of the numerator and of the denominator whose difference is an integer telescope
to a rational function. What is left decides the basic sequence: nothing, one factor of the
denominator, or one of each, and with more factors the generating function is a hypergeometric
function that is not elementary. Then `t(n) = c(n) r ^ n N(n) / D(n)` with linear factors in `D`,
and the `Pᵢ` solve a linear system: the coefficients of `N(n)` with respect to the products that
belong to the shifts `c(n + j - i)`. At the zeros of these products the system is triangular.
-/

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse CAS.ClosedForm
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping

/-- A basic sequence. -/
inductive Kind (N : ℕ) where
  /-- The sequence `1 / n!` with the generating function `exp y`. -/
  | exponential
  /-- The sequence `(τ)ₙ / n!` with the generating function `(1 - y) ^ (-τ)`. -/
  | power (τ : Affine N)
  /-- The sequence `1 / n`, and `0` for `n = 0`, with the generating function `-log (1 - y)`. -/
  | logarithm
deriving Inhabited

/-- The sequence `(∑ i, Pᵢ c(n + shift - i) + Q (n + shift)) rate ^ n`. -/
structure Part (N : ℕ) where
  /-- The sequence `c`. -/
  kind : Kind N
  /-- The number `rate`. -/
  rate : MvPoly N
  /-- The coefficients `Pᵢ`. -/
  left : List (MvPoly N)
  /-- The coefficients of `Q`. They cancel the values at the first `shift` indices. -/
  right : List (MvPoly N)
  /-- The number of terms that are cancelled. -/
  shift : ℕ
deriving Inhabited

/-- The product `(x + β) (x + β + 1) ⋯` of `k` factors. -/
def rising {N : ℕ} (L : Affine N) (k : ℕ) : MvPoly N := pProd ((risingForms L k).map pAffine)

/-- The constant polynomial `q`. -/
def constant {N : ℕ} (q : ℚ) : MvPoly N := if q = 0 then [] else Sparse.scale q pOne

/-- The value `c(k)` of a basic sequence, as a polynomial in the parameters. -/
def Kind.value {N : ℕ} (kind : Kind N) (k : ℕ) : MvPoly N :=
  match kind with
  | .exponential => constant (1 / k.factorial)
  | .power τ => storeExponents (Sparse.scale (1 / k.factorial) (rising τ k))
  | .logarithm => constant (1 / k)

/-- The value `∑ i, Pᵢ c(l - i)`. -/
def Part.combination {N : ℕ} (part : Part N) (l : ℕ) : MvPoly N :=
  (part.left.zipIdx.filter (·.2 ≤ l)).foldl
    (fun sum (p, i) ↦ pAdd sum (pMul p (part.kind.value (l - i)))) []

/-- The part with the polynomial `Q` that cancels the first values. -/
def Part.complete {N : ℕ} (part : Part N) : Part N :=
  { part with right := (List.range part.shift).map fun l ↦
      storeExponents (mvNeg (part.combination l)) }

/-- The value of the sequence at `n`, without the factor `rate ^ n`. -/
def Part.value {N : ℕ} (part : Part N) (n : ℕ) : MvPoly N := part.combination (n + part.shift)

/-- The generating function is not known to be elementary. -/
def refuse {α : Type} (reason : MessageData) : SearchM α := do
  throwThe String (← reason.toString)

/-- The form `n + δ` as the integer `δ`. -/
def offset? {N : ℕ} [NeZero N] (L : Affine N) : Option ℤ := L.diff? (.coord 0)

/-- Remove the factors `forms` of the denominator that divide the numerator. -/
def cancelFactors {N : ℕ} (numerator : MvPoly N) (forms : List (Affine N)) :
    MvPoly N × List (Affine N) :=
  forms.foldl (init := (numerator, [])) fun (p, kept) L ↦
    match Multivariate.exactQuotient? p (pAffine L) with
    | some q => (storeExponents q, kept)
    | none => (p, kept ++ [L])

/-- Factors that telescope, and the rest. -/
structure Matched (N : ℕ) where
  /-- The factors of the numerator of the rational function. -/
  numerator : List (Affine N) := []
  /-- The factors of its denominator. -/
  denominator : List (Affine N) := []
  /-- The factors of the numerator of the ratio that are left. -/
  tops : List (Affine N) := []
  /-- The factors of the denominator of the ratio that are left. -/
  bottoms : List (Affine N) := []

/-- Pair the factors of a ratio whose difference is an integer: the product of
`(l + β + d) / (l + β)` over `l < n` is a multiple of `(n + β) ⋯ (n + β + d - 1)`. -/
def matchFactors {N : ℕ} (tops bottoms : List (Affine N)) : Matched N := Id.run do
  let mut result : Matched N := { bottoms }
  for t in tops do
    match result.bottoms.find? fun b ↦ (t.diff? b).isSome with
    | none => result := { result with tops := result.tops ++ [t] }
    | some b =>
        let d := (t.diff? b).getD 0
        result := { result with
          bottoms := result.bottoms.erase b
          numerator := result.numerator ++ risingForms b d.toNat
          denominator := result.denominator ++ risingForms t (-d).toNat }
  return result

/-- The integers `l` for the factors `n + l` of a denominator, which have to be different. -/
def simplePoles {N : ℕ} [NeZero N] (forms : List (Affine N)) : SearchM (List ℤ) := do
  let some poles := forms.mapM offset?
    | refuse "the generating function of these terms is a hypergeometric function, and the search \
        finds no elementary form of it"
  unless poles.eraseDups.length = poles.length do
    refuse "a term has the square of a linear factor in its denominator, and its generating \
      function is a polylogarithm"
  return poles

/-- The product over the shift `i` in the system for `Pᵢ`, for `0 ≤ i ≤ j + m`: the value of
`c(n + j - i) / c(n)` times `(n + 1) ⋯ (n + j)`, and times `(n + τ - m) ⋯ (n + τ - 1)` for a power
with the exponent `-τ`. -/
def shiftProduct {N : ℕ} [NeZero N] (τ? : Option (Affine N)) (j m i : ℕ) : MvPoly N :=
  let n : Affine N := .coord 0
  let falling (v : ℕ) := rising (n.addConst (1 - v)) v
  let sum (τ : Affine N) (c : ℚ) : Affine N := (n.add τ).addConst c
  if i ≤ j then
    let u := j - i
    let rest := rising (n.addConst (u + 1)) (j - u)
    match τ? with
    | none => rest
    | some τ => pProd [rising (sum τ 0) u, rest, rising (sum τ (-m)) m]
  else
    let v := i - j
    let product := pMul (falling v) (rising (n.addConst 1) j)
    match τ? with
    | none => product
    | some τ => pMul product (rising (sum τ (-m)) (m - v))

/-- Solve `target / divisor = ∑ i, Pᵢ wᵢ` for the products `wᵢ` of `shiftProduct`. -/
def solveShifts {N : ℕ} [NeZero N] (τ? : Option (Affine N)) (j m : ℕ) (target divisor : MvPoly N) :
    SearchM (List (MvPoly N)) := do
  let at_ (n : ℤ) (p : MvPoly N) : MvPoly N :=
    Multivariate.coefficientIn 0 0 (shiftPoly 0 n p)
  let mut rest := target
  let mut found : Array (MvPoly N) := Array.replicate (j + m + 1) []
  -- The products for smaller shifts vanish at `-j, …, -1`, and those for larger ones at `0, …, m`.
  for i in [0:j + m + 1] do
    let n : ℤ := i - j
    checkSystem "generatingFunction"
    let w := shiftProduct τ? j m i
    let value := at_ n rest
    if value.isEmpty then continue
    let some p := Multivariate.exactQuotient? value (pMul divisor (at_ n w))
      | refuse "the coefficients of the generating function have a denominator with parameters, \
          which may vanish"
    let p := storeExponents p
    found := found.set! i p
    rest := pSub rest (pMul (pMul p divisor) w)
  unless rest.isEmpty do refuse "internal error: the system for the shifts has no solution"
  return found.toList

/-- Remove factors `1 - y` from the combination of a power, and lower the exponent `τ`, while
`τ` stays an exponent that `admissible` allows. -/
def cancelPowers {N : ℕ} (admissible : Affine N → Bool) (part : Part N) : Part N := Id.run do
  let mut part := part
  for _ in [0:part.left.length] do
    let .power τ := part.kind | return part
    let sums := part.left.scanl pAdd []
    unless (sums.getLast?.getD pOne).isEmpty && 1 < part.left.length &&
      admissible (τ.addConst (-1)) do return part
    part := { part with
      kind := .power (τ.addConst (-1)), left := (sums.drop 1).dropLast }
  return part

/-- Write the sequence `p(n) h(n)`, where `h` is a product of factors, as a sum of parts. The
sequence is only considered for `n ≥ start`. -/
def splitTerm {N : ℕ} [NeZero N] (start : ℕ)
    (admissible : Affine N → Bool) (p : MvPoly N) (factors : List (Factor N))
    (valueAt : ℕ → List (Factor N) → SearchM (Option (Fraction N))) :
    SearchM (List (Part N)) := do
  let n : Affine N := .coord 0
  let (a, b, tops, bottoms) ← monicRatio 0 factors
  let some rate := Multivariate.exactQuotient? a b
    | refuse "the ratio of the terms has a denominator with parameters"
  let rate := storeExponents rate
  if bottoms.length < tops.length then
    refuse "the terms grow faster than every geometric sequence, so the series converges only at 0"
  let matched := matchFactors tops bottoms
  let mut numerator := matched.numerator
  let mut denominator := matched.denominator
  -- The basic sequence, and `Γ(n + 1) / Γ(n + e)` for the factor `n + e` that is left.
  let nonelementary {α : Type} : SearchM α :=
    refuse "the generating function of these terms is a hypergeometric function, and the search \
      finds no elementary form of it"
  let τ? ← match matched.tops, matched.bottoms with
    | [], [] => pure (some (Affine.ofRat 1))
    | [], [_] => pure none
    | [t], [_] => pure (some (t.add (n.smul (-1))))
    | _, _ => nonelementary
  if let [b] := matched.bottoms then
    let some e := offset? b | nonelementary
    numerator := numerator ++ risingForms b (1 - e).toNat
    denominator := denominator ++ risingForms (n.addConst 1) (e - 1).toNat
  -- The constant factor, from the values at one index.
  let base : Kind N := match τ? with
    | some τ => .power τ
    | none => .exponential
  let product (forms : List (Affine N)) : MvPoly N := pProd (forms.map pAffine)
  let evaluate (k : ℕ) (q : MvPoly N) : MvPoly N :=
    Multivariate.coefficientIn 0 0 (shiftPoly 0 k q)
  let mut scale? : Option (MvPoly N × MvPoly N) := none
  for k in [start:start + 8] do
    let some (top, bottom) ← valueAt k factors | continue
    let other := pProd [base.value k, evaluate k (product numerator),
      pProd (List.replicate k rate)]
    let top := pMul top (evaluate k (product denominator))
    let bottom := pMul bottom other
    unless top.isEmpty || bottom.isEmpty do
      scale? := some (top, bottom)
      break
  let some (top, bottom) := scale?
    | refuse "the constant factor of the terms is not a rational function of the parameters"
  let mut divisor := bottom
  let (target, poles) := cancelFactors (pProd [p, top, product numerator]) denominator
  let mut target := target
  if let (true, some _) := (matched.tops.isEmpty, τ?) then
    -- A rational function times a geometric sequence, by partial fractions.
    let poles ← simplePoles poles
    let j := (poles.foldl max 0).toNat
    let pole (l : ℤ) := pAffine (n.addConst l)
    let mut left : Array (MvPoly N) := #[]
    let mut shifts := j
    unless poles.isEmpty do
      shifts := (j - poles.foldl min 0).toNat
      left := Array.replicate (shifts + 1) []
      for l in poles do
        let others := pProd ((poles.erase l).map pole)
        let at_ (q : MvPoly N) := Multivariate.coefficientIn 0 0 (shiftPoly 0 (-l) q)
        let some residue := Multivariate.exactQuotient? (at_ target) (pMul divisor (at_ others))
          | refuse "a partial fraction has a denominator with parameters, which may vanish"
        let residue := storeExponents residue
        left := left.set! (j - l).toNat residue
        target := pSub target (pProd [residue, divisor, others])
      for l in poles do
        target := storeExponents ((Multivariate.exactQuotient? target (pole l)).getD target)
    let logarithm : List (Part N) := if left.isEmpty then [] else
      [Part.complete { kind := .logarithm, rate, left := left.toList, right := [], shift := j }]
    if target.isEmpty then return logarithm
    let m := Multivariate.degreeIn 0 target
    -- `1 = (m + 1)ₙ / n! · m! / ((n + 1) ⋯ (n + m))`.
    let τ : Affine N := .ofRat (m + 1)
    let solution ← solveShifts (some τ) 0 m (pMul (constant m.factorial) target) divisor
    let part := { kind := .power τ, rate, left := solution, right := [], shift := 0 }
    return cancelPowers admissible part :: logarithm
  -- Lower `τ` for the factors `n + τ - i` of the denominator.
  let mut forms := poles
  let mut τ? := τ?
  if let some τ := τ? then
    let depth : ℕ := forms.foldl (init := 0) fun depth L ↦
      match (n.add τ).diff? L with
      | some d => max depth d.toNat
      | none => depth
    let lower := τ.addConst (-(depth : ℚ))
    let (cancelled, rest) := cancelFactors (pMul target (rising (n.add lower) depth)) forms
    target := cancelled
    forms := rest
    divisor := pMul divisor (rising lower depth)
    τ? := some lower
  let poles ← simplePoles forms
  if poles.any (· ≤ 0) then nonelementary
  let j := (poles.foldl max 0).toNat
  for l in [1:j + 1] do
    unless poles.contains l do target := pMul target (pAffine (n.addConst l))
  let degree := Multivariate.degreeIn 0 target
  let m := degree - j
  let mut kind : Kind N := .exponential
  if let some τ := τ? then
    target := pMul target (rising τ m)
    kind := .power (τ.addConst m)
  let left ← solveShifts (τ?.map (·.addConst m)) j m target divisor
  return [(cancelPowers admissible { kind, rate, left, right := [], shift := j }).complete]

end CAS.Command.GeneratingFunction
