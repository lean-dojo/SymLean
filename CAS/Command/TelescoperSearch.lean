/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Telescoping
public import CAS.Command.Sum
public import CAS.Polynomial.RouthTable
public meta import CAS.ClosedForm.Telescoping
public meta import CAS.Command.Sum
public meta import CAS.Polynomial.RouthTable
public meta import CAS.Polynomial.Sparse.MultivariateGcd
public meta import Lean.Meta.Basic

/-!
# The search for creative telescoping

`telescope` looks for polynomials `c₀, …, c_J` in `n` and a term `G` with
`∑ j, cⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`, for a sum `F(n, k)` of hypergeometric terms with
a common product of factors. The result is not trusted: `CAS.ClosedForm.Telescoper` checks it.

Let `B(n, k)` be a product of factors with `F(n + j, k) = Pⱼ B` for polynomials `Pⱼ`, and let
`B(n, k + 1) / B(n, k) = a(k) / b(k)` in lowest terms. For a polynomial `x(k)` the term
`G = b(k - 1) x(k) B` has the difference `(a(k) x(k + 1) - b(k - 1) x(k)) B`. So the search is for
polynomials `cⱼ` in `n` and `x` in `n` and `k` with

`a(k) x(k + 1) - b(k - 1) x(k) = ∑ j, cⱼ Pⱼ(k)`,

a homogeneous linear system over the field of rational functions in `n` and in the parameters.
Gosper's bound limits the degree of `x` in `k`. The bound and the method need that `a(k)` and
`b(k + h)` have no common factor for `h ≥ 0`. All of `a` and `b` are products of affine forms, up
to constants, and the search moves the factors of `B` until this holds.

## References

* Doron Zeilberger, "The method of creative telescoping", *Journal of Symbolic Computation* 11
  (1991), no. 3, pp. 195-204, <https://doi.org/10.1016/S0747-7171(08)80044-2>.
* Marko Petkovšek, Herbert S. Wilf and Doron Zeilberger, *A = B*, A K Peters (1996), chapters 5
  and 6.
-/

public meta section

namespace CAS.Command.Telescoping

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse CAS.ClosedForm
open CAS.Verified.Expr.Alg

/-- The search checks the limit `maxHeartbeats`, and fails with a reason. -/
abbrev SearchM := ExceptT String MetaM

/-! ## Polynomials -/

/-- The polynomial of an expression in normal form. -/
def polyOf? {N : ℕ} (p : Expr (Fin N)) : Option (MvPoly N) :=
  (mvPolyOf? p).map (storeExponents ∘ mvNormalize)

/-- The product in normal form. -/
def pMul {N : ℕ} (p q : MvPoly N) : MvPoly N :=
  if p.isEmpty || q.isEmpty then [] else storeExponents (mvMulPoly p q)

/-- The sum in normal form. -/
def pAdd {N : ℕ} (p q : MvPoly N) : MvPoly N := storeExponents (mvAdd p q)

/-- The difference in normal form. -/
def pSub {N : ℕ} (p q : MvPoly N) : MvPoly N := storeExponents (mvSub p q)

/-- The constant `1`. -/
def pOne {N : ℕ} : MvPoly N := mvPolyOne N

/-- An affine form as a polynomial. -/
def pAffine {N : ℕ} (L : Affine N) : MvPoly N := (polyOf? L.toExpr).getD []

/-- The product of `ps`. -/
def pProd {N : ℕ} (ps : List (MvPoly N)) : MvPoly N := ps.foldl pMul pOne

/-- The greatest common divisor of polynomials, up to a constant. -/
def pGcd {N : ℕ} (ps : List (MvPoly N)) : MvPoly N :=
  (ps.filter (!·.isEmpty)).foldl (init := []) fun g p ↦
    if g.isEmpty then p
    else if (mvConstant? g).isSome || (mvConstant? p).isSome then pOne
    else storeExponents (Sparse.Multivariate.gcd g p)

/-- Divide polynomials by their greatest common divisor and by their rational content. -/
def removeContent {N : ℕ} (ps : List (MvPoly N)) : List (MvPoly N) :=
  let g := pGcd ps
  let ps := if (mvConstant? g).isSome then ps else
    ps.map fun p ↦ (Sparse.Multivariate.exactQuotient? p g).getD p
  let content := rationalContent ps
  ps.map (storeExponents ∘ Sparse.scale content⁻¹)

/-! ## Linear factors -/

/-- The value of an affine form or of a polynomial at a rational point. -/
def evalPoly {N : ℕ} (x : Fin N → ℚ) (p : MvPoly N) : ℚ :=
  p.foldl (fun sum (c, e) ↦ sum + (List.finRange N).foldl (fun c i ↦ c * x i ^ e i) c) 0

/-- A polynomial as `content * ∏ (xᵢ + βⱼ) * rest`, where `content` is without `xᵢ` and the `βⱼ` are
affine forms in the other variables. The search substitutes large numbers for these variables and
reads each `βⱼ` off a rational root, so that `rest` may keep a factor with large coefficients. -/
def linearFactors {N : ℕ} (i : Fin N) (p : MvPoly N) :
    MvPoly N × List (Affine N) × MvPoly N := Id.run do
  let content := pGcd (Sparse.Multivariate.coefficientsIn i p)
  let mut rest := (Sparse.Multivariate.exactQuotient? p content).getD p
  let base : ℚ := 100000007
  let x (j : Fin N) : ℚ := base ^ (j.val + 1)
  let coefficients := (List.range (Sparse.Multivariate.degreeIn i rest + 1)).map fun d ↦
    evalPoly x (Sparse.Multivariate.coefficientIn i d rest)
  let mut factors := []
  for (root, multiplicity) in (Sum.rationalRoots coefficients).1 do
    -- The digits of the root in the base are the coefficients of the parameters. The root is
    -- reduced, so that its own denominator may be a proper divisor of theirs.
    let common := (2520 : ℕ).lcm root.den
    let mut remainder : ℚ := root * common
    let mut digits : List (Fin N × ℚ) := []
    for j in (List.finRange N).reverse do
      if j ≠ i then
        let digit : ℚ := ⌊remainder / x j + 1 / 2⌋
        remainder := remainder - digit * x j
        digits := (j, digit / common) :: digits
    let form : Affine N := .ofFn (-remainder / common) fun j ↦
      if j = i then 1 else -((digits.find? (·.1 = j)).elim 0 (·.2))
    for _ in [0:multiplicity] do
      if let some quotient := Sparse.Multivariate.exactQuotient? rest (pAffine form) then
        rest := storeExponents quotient
        factors := factors ++ [form]
  return (content, factors, rest)

/-- A polynomial as a constant times powers of primitive polynomials, with its linear factors
apart. -/
def factored {N : ℕ} (p : MvPoly N) : ℚ × List (MvPoly N × ℕ) := Id.run do
  let mut rest := p
  let mut counted := []
  for i in List.finRange N do
    let (content, forms, quotient) := linearFactors i rest
    counted := counted ++ forms.eraseDups.map fun L ↦ (pAffine L, forms.count L)
    rest := pMul content quotient
  let mut constant : ℚ := 1
  let mut factors := []
  for (polynomial, k) in counted ++ [(rest, 1)] do
    match mvConstant? polynomial with
    | some c => constant := constant * c ^ k
    | none =>
        let scale := rationalContent [polynomial]
        -- The sign is that of the leading coefficient, when a variable has a numeral as one, and
        -- else that of the sum of the coefficients.
        let leading := (List.finRange N).findSome? fun i ↦
          let degree := Sparse.Multivariate.degreeIn i polynomial
          if degree = 0 then none
          else mvConstant? (Sparse.Multivariate.coefficientIn i degree polynomial)
        let sum := polynomial.foldl (fun sum (c, _) ↦ sum + c) (0 : ℚ)
        let negative := leading.getD sum < 0
        let scale := if negative then -scale else scale
        constant := constant * scale ^ k
        factors := factors ++ [(storeExponents (Sparse.scale scale⁻¹ polynomial), k)]
  return (constant, factors)

/-- The factors of a positive integer that are primes below `1000`, and the rest. -/
def smallPrimes (n : ℕ) : List (ℕ × ℕ) := Id.run do
  let mut rest := n
  let mut factors := []
  for p in [2:1000] do
    let mut e := 0
    while 1 < rest && rest % p = 0 do
      rest := rest / p
      e := e + 1
    if 0 < e then factors := factors ++ [(p, e)]
  return if 1 < rest then factors ++ [(rest, 1)] else factors

/-- A nonzero polynomial as a product of powers: a sign, small primes, and primitive polynomials,
with its linear factors apart. -/
def basePowers {N : ℕ} (p : MvPoly N) : List (Expr (Fin N) × ℤ) :=
  let (constant, factors) := factored p
  (if constant < 0 then [(.int (-1), 1)] else []) ++
    (smallPrimes constant.num.natAbs).map (fun (q, e) ↦ (.nat q, (e : ℤ))) ++
    (smallPrimes constant.den).map (fun (q, e) ↦ (.nat q, -(e : ℤ))) ++
    factors.map fun (q, e) ↦ (mvPolyExpr (mvNormalize q), (e : ℤ))

/-! ## Factors in common -/

/-- The product of factors of which two similar ones are polynomial multiples. -/
def joinFactor? {N : ℕ} : Factor N → Factor N → Option (Factor N)
  | .gamma L, .gamma M => (L.diff? M).map fun d ↦ .gamma (if d ≤ 0 then L else M)
  | .gammaInv L, .gammaInv M => (L.diff? M).map fun d ↦ .gammaInv (if 0 ≤ d then L else M)
  | .power b L, .power b' M =>
      if b = b' then (L.diff? M).map fun d ↦ .power b (if d ≤ 0 then L else M) else none
  | _, _ => none

/-- Whether a product of factors is one of quotients `Γ(L) / Γ(L + c)`, so that `1` is a multiple of
it. -/
def isReciprocal {N : ℕ} (fs : List (Factor N)) : Bool :=
  let (tops, others) := fs.partitionMap fun
    | .gamma L => .inl L
    | f => .inr f
  let left := tops.foldl (init := some others) fun left L ↦ do
    let left ← left
    let i ← left.findIdx? fun
      | .gammaInv M => (M.diff? L).any (0 ≤ ·)
      | _ => false
    return left.eraseIdx i
  left.any (·.isEmpty)

/-- The factors of which two products are polynomial multiples, when the ratio of the products is a
rational function. -/
def joinFactors? {N : ℕ} (fs gs : List (Factor N)) : Option (List (Factor N)) := do
  let mut joined := []
  let mut alone := []
  let mut others := gs
  for f in fs do
    let similar := others.zipIdx.findSome? fun (g, i) ↦ (joinFactor? f g).map fun h ↦ (h, i)
    match similar with
    | some (h, i) =>
        joined := joined ++ [h]
        others := others.eraseIdx i
    | none => alone := alone ++ [f]
  guard (isReciprocal alone && isReciprocal others)
  return joined ++ alone ++ others

/-- Polynomial multiples of one product of factors. -/
structure Group (N : ℕ) where
  /-- The factors. -/
  basis : List (Factor N)
  /-- The polynomials. -/
  multiples : List (Expr (Fin N))

/-- Collect the terms by similarity. The terms are reduced (`Term.reduce`). -/
def collect {N : ℕ} (facts : List (Bound N)) (terms : List (Term N)) :
    SearchM (List (Group N)) := do
  let mut groups := []
  let mut rest := terms
  let mut fuel := terms.length + 1
  while !rest.isEmpty && fuel > 0 do
    fuel := fuel - 1
    checkSystem "sum"
    let first := (rest.head?.map (·.factors)).getD []
    let basis := rest.foldl (fun basis t ↦ (joinFactors? basis t.factors).getD basis) first
    let (multiples, others) := Term.split facts basis rest
    if multiples.isEmpty then
      throwThe String "the argument of a factorial, or the exponent of a power, is not known to be \
        nonnegative in the range of the sum"
    groups := groups ++ [{ basis, multiples }]
    rest := others
  return groups

/-- The groups of `Term.sumVanishes` for terms whose sum is `0`. -/
def certificate {N : ℕ} (facts : List (Bound N)) (terms : List (Term N)) :
    SearchM (List (List (Factor N) × List ℕ)) := do
  (← collect facts (terms.map (Term.reduce true facts))).mapM fun group ↦ do
    checkSystem "sum"
    return (group.basis, pointExponents (Expr.addList group.multiples))

/-- Whether a check of terms needs the option `poles` of `Term.reduce`. -/
def hasPole {N : ℕ} (facts : List (Bound N)) (terms : List (Term N)) : Bool :=
  terms.any (·.factors.any (Term.isPole facts))

/-- The sum of terms with one polynomial for each product of factors, without zero terms. -/
def combine {N : ℕ} (facts : List (Bound N)) (terms : List (Term N)) :
    SearchM (List (MvPoly N × List (Factor N))) := do
  let groups ← collect facts (terms.map (Term.reduce true facts))
  let sums ← groups.mapM fun group ↦ do
    checkSystem "sum"
    let some p := polyOf? (Expr.addList group.multiples)
      | throwThe String "a coefficient is not a polynomial"
    return (p, group.basis)
  return sums.filter (!·.1.isEmpty)

/-! ## The ratio of consecutive terms -/

/-- The factors `L`, `L + 1`, …, `L + c - 1`. -/
def risingForms {N : ℕ} (L : Affine N) (c : ℕ) : List (Affine N) :=
  (List.range c).map fun i ↦ L.addConst i

/-- The ratio `f(k + 1) / f(k)` of a factor in the variable `i`: the affine factors and the
constants, that is polynomials without `k`, of the numerator and the denominator. -/
def ratio {N : ℕ} (i : Fin N) (f : Factor N) :
    SearchM ((List (Affine N) × MvPoly N) × (List (Affine N) × MvPoly N)) := do
  let step (L : Affine N) : SearchM ℤ := do
    let c := L.coeff i
    unless c.den = 1 do
      throwThe String "a factorial or a power has an argument whose coefficient is not an integer"
    return c.num
  let top (forms : List (Affine N)) := ((forms, pOne), ([], pOne))
  let bottom (forms : List (Affine N)) := (([], pOne), (forms, pOne))
  match f with
  | .gamma L => do
      let c ← step L
      return if 0 ≤ c then top (risingForms L c.toNat)
        else bottom (risingForms (L.addConst c) c.natAbs)
  | .gammaInv L => do
      let c ← step L
      return if 0 ≤ c then bottom (risingForms L c.toNat)
        else top (risingForms (L.addConst c) c.natAbs)
  | .power b L => do
      let c ← step L
      let some p := polyOf? (.pow b c.natAbs)
        | throwThe String "the base of a power is not a polynomial"
      return if 0 ≤ c then (([], p), ([], pOne)) else (([], pOne), ([], p))

/-- The affine form divided by its coefficient of the variable `i`. -/
def monicIn {N : ℕ} (i : Fin N) (L : Affine N) : Affine N := L.smul (L.coeff i)⁻¹

/-- Remove common factors, up to constants, of two products of affine forms that contain the
variable `i`. The constants that are left are those of the two products. -/
def cancelForms {N : ℕ} (i : Fin N) (top bottom : List (Affine N)) :
    List (Affine N) × List (Affine N) × ℚ := Id.run do
  let mut kept := []
  let mut bottom := bottom
  let mut constant : ℚ := 1
  for L in top do
    match bottom.findIdx? fun M ↦ monicIn i L = monicIn i M with
    | some j =>
        constant := constant * L.coeff i / bottom[j]!.coeff i
        bottom := bottom.eraseIdx j
    | none => kept := kept ++ [L]
  return (kept, bottom, constant)

/-- The factor with its polynomial multiple `u` that has the same product, when the affine form is
moved by one in the direction that the relation of `Γ` allows. -/
def moveFactor? {N : ℕ} (facts : List (Bound N)) : Factor N → Option (Factor N × Affine N)
  | .gammaInv L => some (.gammaInv (L.addConst 1), L)
  | .gamma L =>
      let M := L.addConst (-1)
      if M.isPositive facts then some (.gamma M, M) else none
  | .power .. => none

/-! ## Elimination -/

/-- The entry of a matrix. -/
def entry {N : ℕ} (A : Array (Array (MvPoly N))) (r c : ℕ) : MvPoly N := (A.getD r #[]).getD c []

/-- The prime number of the rank computation. -/
def rankPrime : ℕ := 2 ^ 31 - 1

/-- The inverse of `a` modulo `rankPrime` when `a` is not a multiple of it, and `0` otherwise. -/
def rankInverse (a : ℕ) : ℕ := Sum.powMod a (rankPrime - 2) rankPrime

/-- The value modulo `rankPrime` of a polynomial at a point of large numbers without a pattern. -/
def residue {N : ℕ} (p : MvPoly N) : ℕ :=
  p.foldl (init := 0) fun sum (c, e) ↦
    let c := (c.num % rankPrime).toNat * rankInverse c.den % rankPrime
    (sum + (List.finRange N).foldl (init := c) fun c i ↦
      c * Sum.powMod 1234567891 ((2 * i.val + 3) * e i) rankPrime % rankPrime) % rankPrime

/-- Rows that are independent and span the first `j` columns of `M`, and `j`, the first column from
`start` on that is a combination of the columns before it. The computation is modulo a prime number
at one point of the variables, so that the answer is likely but not certain. -/
def dependentColumn? {N : ℕ} (M : Array (Array (MvPoly N))) (columns start : ℕ) :
    SearchM (Option (List ℕ × ℕ)) := do
  let mut rows := M.toList.zipIdx.map fun (row, r) ↦ (row.map residue, r)
  let mut used := []
  for column in [0:columns] do
    checkSystem "sum"
    match rows.find? fun (row, _) ↦ row.getD column 0 ≠ 0 with
    | none => if start ≤ column then return some (used, column)
    | some (pivot, r) =>
        used := used ++ [r]
        let inverse := rankInverse (pivot.getD column 0)
        rows := (rows.filter (·.2 ≠ r)).map fun (row, s) ↦
          let factor := row.getD column 0 * inverse % rankPrime
          if factor = 0 then (row, s) else
            (row.zipWith (fun a b ↦ (a + (rankPrime - factor) * b) % rankPrime) pivot, s)
  return none

/-- A nonzero solution of the homogeneous system with the rows `M`, over the rational functions in
the variables of the entries, with polynomial entries. The first column from `start` on that is a
combination of the columns before it gives the solution, and there is none when these columns are
independent. The rows and columns are those that `dependentColumn?` proposes, and the elimination is
that of Bareiss: every division by the last pivot is exact. -/
def nullVector {N : ℕ} (M : Array (Array (MvPoly N))) (columns start : ℕ) :
    SearchM (Option (Array (MvPoly N))) := do
  -- Short rows first.
  let size (row : Array (MvPoly N)) := row.foldl (fun sum p ↦ sum + p.length) 0
  let M := (M.map fun row ↦ (removeContent row.toList).toArray).qsort fun a b ↦ size a < size b
  let some (rows, last) ← dependentColumn? M columns start | return none
  let mut A := (rows.map fun r ↦ M[r]!).toArray
  let mut pivots : Array ℕ := #[]
  let mut previous : MvPoly N := pOne
  for column in [0:last] do
    let row := pivots.size
    let candidates := (List.range A.size).filter fun r ↦ row ≤ r && !(entry A r column).isEmpty
    let size (r : ℕ) := (entry A r column).length
    let some r := (candidates.mergeSort fun r s ↦ size r ≤ size s).head? | continue
    let pivotRow := A[r]!
    A := (A.set! r A[row]!).set! row pivotRow
    let pivot := pivotRow.getD column []
    for s in [0:A.size] do
      if s = row then continue
      checkSystem "sum"
      let factor := entry A s column
      let mut entries := #[]
      for c in [0:last + 1] do
        let value := pSub (pMul pivot (entry A s c)) (pMul factor (pivotRow.getD c []))
        let some quotient := if value.isEmpty then some [] else
            Sparse.Multivariate.exactQuotient? value previous
          | throwThe String "the search failed: a quotient is not exact"
        entries := entries.push (storeExponents quotient)
      A := A.set! s entries
    previous := pivot
    pivots := pivots.push column
  -- Every pivot is now the last one.
  let mut solution := Array.replicate columns ([] : MvPoly N)
  solution := solution.set! last previous
  for i in [0:pivots.size] do
    solution := solution.set! pivots[i]! (storeExponents (mvNeg (entry A i last)))
  return some (removeContent solution.toList).toArray

/-! ## The search -/

/-- The largest degree in `k` of the polynomial `x` that the search tries. -/
def maxDegree : ℕ := 40

/-- The largest order of a recurrence that the search tries. -/
def maxOrder : ℕ := 4

/-- The value of a polynomial at `xᵢ + h`. -/
def shiftPoly {N : ℕ} (i : Fin N) (h : ℚ) (p : MvPoly N) : MvPoly N :=
  let L := (Affine.coord i).addConst h
  let powers := (List.range (Sparse.Multivariate.degreeIn i p + 1)).foldl
    (fun (powers : Array (MvPoly N)) _ ↦ powers.push (pMul powers.back! (pAffine L))) #[pOne]
  (List.range (Sparse.Multivariate.degreeIn i p + 1)).foldl (init := []) fun sum d ↦
    pAdd sum (pMul (Sparse.Multivariate.coefficientIn i d p) powers[d]!)

/-- What the search finds. -/
structure Found (N : ℕ) where
  /-- The polynomials `c₀, …, c_J`. -/
  coefficients : List (MvPoly N)
  /-- The term `G`. -/
  primitive : Term N

/-- Creative telescoping in the variable `i` for terms `F₀, …, F_J`, sums of hypergeometric terms:
polynomials `cⱼ` without the variable and a term `G` with `∑ j, cⱼ Fⱼ = G(xᵢ + 1) - G(xᵢ)`. -/
def telescope {N : ℕ} (i : Fin N) (facts : List (Bound N)) (shifts : List (List (Term N))) :
    SearchM (Option (Found N)) := do
  let reduced := shifts.map (·.map (Term.reduce true facts))
  let some first := reduced.flatten.head? | return none
  let mut basis := first.factors
  for t in reduced.flatten do
    let some joined := joinFactors? basis t.factors
      | throwThe String "the summand is a sum of terms whose ratio is not a rational function"
    basis := joined
  -- Move the factors of the basis until the ratio satisfies Gosper's condition.
  let mut fuel := 64
  let mut a : List (Affine N) × MvPoly N := ([], pOne)
  let mut b : List (Affine N) × MvPoly N := ([], pOne)
  repeat
    fuel := fuel - 1
    if fuel = 0 then throwThe String "the search failed: the ratio has factors far apart"
    let ratios ← basis.mapM (ratio i)
    let (top, bottom, constant) := cancelForms i (ratios.flatMap (·.1.1)) (ratios.flatMap (·.2.1))
    a := (top, storeExponents (Sparse.scale constant (pProd (ratios.map (·.1.2)))))
    b := (bottom, pProd (ratios.map (·.2.2)))
    let clash := bottom.find? fun M ↦ top.any fun L ↦
      match (monicIn i L).diff? (monicIn i M) with
      | some h => decide (0 < h)
      | none => false
    let some M := clash | break
    let some j := ratios.findIdx? fun r ↦ r.2.1.contains M | break
    let some (moved, _) := basis[j]?.bind (moveFactor? facts)
      | throwThe String "the search failed at a factor that may vanish in the range"
    basis := basis.set j moved
  let polys ← reduced.mapM fun ts ↦ do
    let (multiples, rest) := Term.split facts basis ts
    unless rest.isEmpty do
      throwThe String "the argument of a factorial, or the exponent of a power, is not known to be \
        nonnegative in the range of the sum"
    let some p := polyOf? (Expr.addList multiples)
      | throwThe String "a coefficient is not a polynomial"
    return p
  let aPoly := pMul a.2 (pProd (a.1.map pAffine))
  -- `b(k - 1)`.
  let bForms := b.1.map fun L ↦ L.addConst (-L.coeff i)
  let bPoly := pMul b.2 (pProd (bForms.map pAffine))
  let degree (p : MvPoly N) : ℤ := if p.isEmpty then -1 else Sparse.Multivariate.degreeIn i p
  let plus := pAdd aPoly bPoly
  let minus := pSub aPoly bPoly
  let degreeP := (polys.map degree).foldl max (-1)
  let bound : ℤ :=
    if degree plus ≤ degree minus then degreeP - degree minus
    else
      let s := (degree plus).toNat
      let generic := degreeP - s + 1
      -- The degree at which the leading coefficients cancel.
      let second := if s = 0 then [] else Sparse.Multivariate.coefficientIn i (s - 1) minus
      let special := match Sparse.Multivariate.exactQuotient? second
          (Sparse.Multivariate.coefficientIn i s plus) with
        | some q => if q.isEmpty then some 0 else mvConstant? q
        | none => none
      match special with
      | some q => if (-2 * q).den = 1 then max generic (-2 * q).num else generic
      | none => generic
  if bound > maxDegree then
    throwThe String s!"the search needs a polynomial of degree {bound}, and the largest degree \
      that it tries is {maxDegree}"
  let unknowns := (bound + 1).toNat
  let variable_ := pAffine (Affine.coord i)
  let powers := (List.range unknowns).foldl
    (fun (powers : Array (MvPoly N)) _ ↦ powers.push (pMul powers.back! variable_)) #[pOne]
  let columns := (List.range unknowns).map (fun d ↦
      pSub (pMul aPoly (shiftPoly i 1 powers[d]!)) (pMul bPoly powers[d]!)) ++
    polys.map (storeExponents ∘ mvNeg)
  let height := (columns.map degree).foldl max 0
  let rows := (Array.range (height.toNat + 1)).map fun d ↦
    (columns.map fun c ↦ storeExponents (Sparse.Multivariate.coefficientIn i d c)).toArray
  let some solution ← nullVector rows columns.length unknowns | return none
  let x := (List.range unknowns).foldl (init := ([] : MvPoly N)) fun sum d ↦
    pAdd sum (pMul solution[d]! powers[d]!)
  let bExpr := bForms.foldl (fun product L ↦ Expr.mul product L.toExpr) (mvPolyExpr b.2)
  return some {
    coefficients := solution.toList.drop unknowns
    primitive := ⟨.mul bExpr (mvPolyExpr x), basis⟩ }

end CAS.Command.Telescoping
