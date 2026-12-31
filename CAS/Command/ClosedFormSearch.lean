/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.HypergeometricReader
public import CAS.Command.Stability
public meta import CAS.Command.HypergeometricReader
public meta import CAS.Command.Stability

/-!
# The search for closed forms of hypergeometric recurrences

`closedForm?` solves a recurrence `c₀(n) S(n) + c₁(n) S(n + 1) = R(n)`, or `c₀(n) S(n) = R(n)`,
with a hypergeometric right side, and writes the solution with factorials, binomial coefficients
and powers. The solution is a proposal, which `Telescoper.checksClosedForm` checks.

For `R = 0` the solution is `S(s) ∏ i ∈ [s, n), -c₀(i) / c₁(i)`. The polynomials split into linear
factors `n + β` in `n`. A product of `i + β` over `i < n` is a quotient of factorials for an integer
`β`, also when `β` contains natural parameters, and the products for all `β = 1/q, …, (q - 1)/q`
together are `(q n)! / (q ^ (q n) n!)`. When the factors do not combine in this way there is no
closed form of this kind. For `R ≠ 0` the method of variation of constants asks for one more sum,
which Gosper's algorithm finds or refuses.
-/

public meta section

namespace CAS.Command.Telescoping

open Lean Meta
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse CAS.ClosedForm
open CAS.Verified.Expr.Alg

/-- The value of a polynomial at `xᵢ = s`. -/
def valueAt {N : ℕ} (i : Fin N) (s : ℕ) (p : MvPoly N) : MvPoly N :=
  Sparse.Multivariate.coefficientIn i 0 (shiftPoly i s p)

/-! ## Products as factorials -/

/-- Quotients under construction. -/
structure Quotient where
  /-- The factors of the numerator. -/
  top : Array Lean.Expr := #[]
  /-- The factors of the denominator. -/
  bottom : Array Lean.Expr := #[]

/-- The coordinates of a polynomial as real terms and as natural numbers. -/
structure Coordinates where
  /-- The real terms, one for each coordinate. -/
  values : Array Lean.Expr
  /-- The natural numbers whose casts some of them are. -/
  naturals : Array (Option Lean.Expr)

/-- A linear combination of natural numbers with natural coefficients. -/
def Coordinates.natural? {N : ℕ} (c : Coordinates) (L : Affine N) : MetaM (Option Lean.Expr) := do
  let mut sum : Option Lean.Expr := none
  for i in List.finRange N do
    let q := L.coeff i
    if q = 0 then continue
    unless q.den = 1 && 0 < q.num do return none
    let some x := c.naturals.getD i none | return none
    let term ← if q = 1 then pure x else mkAppM ``HMul.hMul #[mkNatLit q.num.toNat, x]
    sum ← match sum with
      | none => pure (some term)
      | some s => some <$> mkAppM ``HAdd.hAdd #[s, term]
  unless L.const.den = 1 && 0 ≤ L.const.num do return none
  let constant := mkNatLit L.const.num.toNat
  match sum with
  | none => return some constant
  | some s => if L.const = 0 then return some s else some <$> mkAppM ``HAdd.hAdd #[s, constant]

/-- The product of real terms, and `1` for none. -/
def realProduct (factors : Array Lean.Expr) : MetaM Lean.Expr := do
  if h : 0 < factors.size then
    (factors.extract 1).foldlM (fun a b ↦ mkAppM ``HMul.hMul #[a, b]) factors[0]
  else CAS.Elaboration.RealExpression.realNumeral 1

/-- The quotient as a real term. -/
def Quotient.toTerm (q : Quotient) : MetaM Lean.Expr := do
  let top ← realProduct q.top
  if q.bottom.isEmpty then return top
  mkAppM ``HDiv.hDiv #[top, ← realProduct q.bottom]

/-- The power of a real term, itself for the exponent `1`. -/
def realPower (base : Lean.Expr) (k : ℕ) : MetaM Lean.Expr :=
  if k = 1 then pure base else mkAppM ``HPow.hPow #[base, mkNatLit k]

/-- The real term of a power of a polynomial. -/
def powerTerm {N : ℕ} (c : Coordinates) (factor : MvPoly N × ℕ) : MetaM Lean.Expr := do
  realPower (← Stability.signedTerm c.values factor.1) factor.2

/-- The term `x` when a polynomial is one coordinate with the value `x⁻¹`. -/
def reciprocal? {N : ℕ} (c : Coordinates) (p : MvPoly N) : Option Lean.Expr := do
  let i ← (List.finRange N).find? fun i ↦ mvNormalize p == mvNormalize (pAffine (.coord i))
  let (``Inv.inv, #[_, _, x]) := (← c.values[i.val]?).getAppFnArgs | none
  return x

/-- The quotient with one more factor, a power of a polynomial, in the numerator. -/
def Quotient.pushPower {N : ℕ} (q : Quotient) (c : Coordinates) (factor : MvPoly N × ℕ) :
    MetaM Quotient := do
  match reciprocal? c factor.1 with
  | some x => return { q with bottom := q.bottom.push (← realPower x factor.2) }
  | none => return { q with top := q.top.push (← powerTerm c factor) }

/-- A polynomial as a real term, a product with its linear factors apart. -/
def factoredTerm {N : ℕ} (c : Coordinates) (p : MvPoly N) : MetaM Lean.Expr := do
  if p.isEmpty then return ← CAS.Elaboration.RealExpression.realNumeral 0
  let (constant, factors) := factored p
  let factors ← factors.foldlM (fun (q : Quotient) factor ↦ q.pushPower c factor) {}
  let numerals ← if constant.num.natAbs = 1 then pure #[]
    else pure #[← CAS.Elaboration.RealExpression.realNumeral constant.num.natAbs]
  let denominator ← if constant.den = 1 then pure #[]
    else pure #[← CAS.Elaboration.RealExpression.realNumeral constant.den]
  let term ← Quotient.toTerm ⟨numerals ++ factors.top, denominator ++ factors.bottom⟩
  if constant < 0 then mkAppM ``Neg.neg #[term] else return term

/-- A list with exponents, with `e` added to the exponent of `a`. -/
def addExponent {α : Type} [BEq α] (list : List (α × ℤ)) (a : α) (e : ℤ) : List (α × ℤ) :=
  let list := if list.any (·.1 == a) then list.map fun (b, d) ↦ (b, if b == a then d + e else d)
    else list ++ [(a, e)]
  list.filter (·.2 ≠ 0)

/-- A product `∏ l < n, ∏ (l + βⱼ) ^ eⱼ = F(n) K ^ n`, where `F` is a product of factorials and
binomial coefficients, and a rational function `R(n)`. -/
structure FactorialProduct (N : ℕ) where
  /-- The affine forms whose factorials occur, with exponents. -/
  factorials : List (Affine N × ℤ) := []
  /-- The binomial coefficients `choose L M` with exponents. -/
  binomials : List ((Affine N × Affine N) × ℤ) := []
  /-- The forms `n + βⱼ` with the exponents `eⱼ`. -/
  forms : List (Affine N × ℤ) := []
  /-- The number `K`. -/
  scale : ℚ := 1
  /-- The numerator of `R`. -/
  top : MvPoly N := pOne
  /-- The denominator of `R`. -/
  bottom : MvPoly N := pOne

/-- Multiply the rational function by `R(n)` with
`∏ s ≤ l < n, ((l + β) / (l + β - h)) ^ e = R(n) / R(s)`, for a form `L = xᵢ + β`. -/
def FactorialProduct.shift {N : ℕ} (w : FactorialProduct N) (L : Affine N) (h e : ℤ) :
    FactorialProduct N :=
  let forms := pProd ((risingForms (if 0 ≤ h then L.addConst (-h) else L) h.natAbs).map pAffine)
  let power := pProd (List.replicate e.natAbs forms)
  if (0 ≤ h) = (0 ≤ e) then { w with top := pMul w.top power }
  else { w with bottom := pMul w.bottom power }

/-- Write `∏ s ≤ l < n, ∏ (l + βⱼ) ^ eⱼ`, for forms `n + βⱼ`, as a quotient of the values at `n` and
at `s` of a product with factorials times a rational function, which multiplies that of `w`. For a
natural form `M` the product of `l + (M + r) / q` over `l < n` and `1 ≤ r ≤ q` is
`(q n + M)! / (q ^ (q n) M!)`, and that of `l - (M + r) / q` over `0 ≤ r < q` is
`(-1 / q) ^ (q n) (q n)! choose M (q n)`. -/
def factorialProduct? {N : ℕ} (i : Fin N) (w : FactorialProduct N) (forms : List (Affine N × ℤ)) :
    Option (FactorialProduct N) := do
  let mut w := w
  -- The remaining forms: the part of `β` with parameters, its constant in `(0, 1]`, or in
  -- `(-1, 0]` when the parameters have negative coefficients.
  let mut rest : List ((Affine N × ℚ) × ℤ) := []
  let others := (List.finRange N).filter (· ≠ i)
  for (L, e) in forms do
    let part : Affine N := .ofFn 0 fun j ↦ if j = i then 0 else L.coeff j
    let decreasing := others.any fun j ↦ L.coeff j < 0
    let h : ℤ := if decreasing then ⌈L.const⌉ else ⌈L.const⌉ - 1
    if h ≠ 0 then w := w.shift L h e
    rest := addExponent rest (part, L.const - h) e
    w := { w with forms := w.forms ++ [(L.addConst (-h), e)] }
  let mut fuel := 64
  while !rest.isEmpty do
    fuel := fuel - 1
    guard (0 < fuel)
    let order (entry : (Affine N × ℚ) × ℤ) : ℕ :=
      others.foldl (fun q j ↦ q.lcm (entry.1.1.coeff j).den) entry.1.2.den
    let ((part, _), e) ← (rest.mergeSort fun a b ↦ order b ≤ order a).head?
    let q ← (rest.map order).max?
    let sign : ℚ := if others.any fun j ↦ part.coeff j < 0 then -1 else 1
    let M := part.smul (sign * q)
    guard (others.all fun j ↦ (M.coeff j).den = 1 ∧ 0 ≤ M.coeff j)
    let multiple := (Affine.coord i).smul q
    if sign = 1 then
      for r in List.range q do
        rest := addExponent rest (part, ((r + 1 : ℕ) : ℚ) / q) (-e)
      w := { w with
        factorials := addExponent (addExponent w.factorials (multiple.add M) e) M (-e) }
    else
      for r in List.range q do
        rest := addExponent rest (part, -(r : ℚ) / q) (-e)
      w := { w with
        factorials := addExponent w.factorials multiple e
        binomials := addExponent w.binomials (M, multiple) e }
    w := { w with scale := w.scale * ((sign / q) ^ q) ^ e }
  return { w with factorials := w.factorials.filter fun (L, _) ↦ L ≠ .ofRat 0 }

/-- Write quotients `(L + M)! / (L! M!)` of factorials as binomial coefficients. -/
def FactorialProduct.pair {N : ℕ} (i : Fin N) (w : FactorialProduct N) :
    FactorialProduct N := Id.run do
  let mut w := w
  let size (L : Affine N) : ℚ := (List.finRange N).foldl (fun sum j ↦ sum + L.coeff j) L.const
  -- Multiples of `n` come first as the second argument.
  let key (L : Affine N) : ℚ :=
    size L + if (List.finRange N).all fun j ↦ j = i ∨ L.coeff j = 0 then 0 else 1000
  let mut again := true
  let mut fuel := 256
  while again && 0 < fuel do
    again := false
    fuel := fuel - 1
    let forms := w.factorials
    let candidates := (forms.mergeSort fun a b ↦ size b.1 ≤ size a.1).flatMap fun a ↦
      (forms.mergeSort fun a b ↦ key a.1 ≤ key b.1).map fun b ↦ (a, b)
    for ((L, d), (M, e)) in candidates do
      let difference := L.add (M.smul (-1))
      let some (_, f) := forms.find? (·.1 = difference) | continue
      let same := difference = M
      unless d * e < 0 && d * f < 0 && (!same || 2 ≤ e.natAbs) do continue
      let times : ℤ := d.sign * min d.natAbs (if same then e.natAbs / 2 else min e.natAbs f.natAbs)
      w := { w with
        factorials := addExponent (addExponent (addExponent forms L (-times)) M times)
          difference times
        binomials := addExponent w.binomials (L, M) times }
      again := true
      break
  return w

/-- The factorials and binomial coefficients as a quotient of real terms. -/
def FactorialProduct.quotient? {N : ℕ} (c : Coordinates) (w : FactorialProduct N) :
    MetaM (Option Quotient) := do
  let mut result : Quotient := {}
  let mut terms := []
  for ((L, M), e) in w.binomials do
    let (some L, some M) := (← c.natural? L, ← c.natural? M) | return none
    terms := terms ++ [(← mkAppM ``Nat.choose #[L, M], e)]
  for (L, e) in w.factorials do
    let some L ← c.natural? L | return none
    terms := terms ++ [(← mkAppM ``Nat.factorial #[L], e)]
  for (term, e) in terms do
    let term ← realPower (← CAS.Elaboration.RealExpression.realNatCast term) e.natAbs
    result := if 0 < e then { result with top := result.top.push term }
      else { result with bottom := result.bottom.push term }
  return some result

/-- The product `P ∏ l ∈ [s, n), A ∏ (l + βⱼ) / ∏ (l + γⱼ) / Q` as a real term, where `P` and `Q`
are polynomials and `A` is without `n`, and `n + βⱼ`, `n + γⱼ` are the forms `tops` and `bottoms`.
The result is `none` when the product is not one of factorials, binomial coefficients and powers. -/
def productTerm? {N : ℕ} (i : Fin N) (c : Coordinates) (s : ℕ) (A : MvPoly N)
    (tops bottoms : List (Affine N)) (P Q : MvPoly N) : MetaM (Option Lean.Expr) := do
  let some n := c.naturals.getD i none | return none
  -- A factor `(l + β) / (l + β + h)` telescopes for an integer `h`.
  let mut w : FactorialProduct N := {}
  let mut tops := tops
  let mut bottoms := bottoms
  for L in tops do
    let some j := bottoms.findIdx? fun M ↦ (L.diff? M).isSome | continue
    let some h := L.diff? bottoms[j]! | continue
    w := w.shift L h 1
    tops := tops.erase L
    bottoms := bottoms.eraseIdx j
  let forms := (tops.map (·, (1 : ℤ)) ++ bottoms.map (·, (-1 : ℤ))).foldl
    (fun forms (L, e) ↦ addExponent forms L e) []
  let some product := factorialProduct? i w forms | return none
  let product := product.pair i
  let some quotient ← product.quotient? c | return none
  -- The product from `s` on is `A ^ (n - s) W(n) / W(s)`, where `K ^ n` goes into the power.
  let start (sign : ℤ) : MvPoly N := pProd ((List.range s).flatMap fun l ↦
    product.forms.flatMap fun (L, e) ↦ List.replicate (sign * e).toNat (valueAt i l (pAffine L)))
  let P := pProd [P, start (-1), product.top, valueAt i s product.bottom]
  let Q := pProd [Q, start 1, product.bottom, valueAt i s product.top]
  let mut P := storeExponents (Sparse.scale (product.scale ^ s) P)
  let mut Q := Q
  if Q.isEmpty then return none
  let A := storeExponents (Sparse.scale product.scale A)
  -- The power `base ^ (step * n + l)` of `A`.
  let mut l : ℤ := 0
  let mut base := A
  let mut step := 1
  let constant? := mvConstant? A
  match constant? with
  | some a => Q := storeExponents (Sparse.scale (a ^ s) Q)
  | none =>
      -- `A = base ^ step`.
      if let (1, [(q, e)]) := factored A then
        base := q
        step := e
      l := -(s * step : ℤ)
      while l ≤ maxDegree do
        let some reduced := Sparse.Multivariate.exactQuotient? P base | break
        P := storeExponents reduced
        l := l + 1
  -- The rational function.
  let common := pGcd [P, Q]
  let mut constant : ℚ := 1
  let mut parts : Quotient := {}
  for (p, sign) in [(P, (1 : ℤ)), (Q, -1)] do
    let (scale, factors) := factored ((Sparse.Multivariate.exactQuotient? p common).getD p)
    constant := constant * scale ^ sign
    let part ← factors.foldlM (fun (q : Quotient) factor ↦ q.pushPower c factor) {}
    parts := if sign = 1 then part
      else ⟨parts.top ++ part.bottom, parts.bottom ++ part.top⟩
  let mut top := #[]
  let mut bottom := #[]
  let powerOf (base : Lean.Expr) (l : ℤ) (step : ℕ := 1) : MetaM Lean.Expr := do
    let multiple ← if step = 1 then pure n else mkAppM ``HMul.hMul #[mkNatLit step, n]
    let exponent ← if l = 0 then pure multiple
      else mkAppM (if 0 < l then ``HAdd.hAdd else ``HSub.hSub) #[multiple, mkNatLit l.natAbs]
    mkAppM ``HPow.hPow #[base, exponent]
  match constant? with
  | none =>
      if let some x := reciprocal? c base then bottom := bottom.push (← powerOf x l step)
      else top := top.push (← powerOf (← Stability.signedTerm c.values base) l step)
  | some a =>
      -- Numerals that are factors of the constant go into the powers.
      if a < 0 && a.den ≠ 1 then
        let sign : MvPoly N := Sparse.scale (-1) pOne
        top := top.push (← powerOf (← Stability.signedTerm c.values sign) 0)
      let numeral := if a < 0 && a.den = 1 then a.num else a.num.natAbs
      if numeral ≠ 1 then
        while 1 < numeral && constant.num % numeral = 0 do
          constant := constant / numeral
          l := l + 1
        top := top.push (← powerOf (← Stability.signedTerm c.values
          (Sparse.scale (numeral : ℚ) (pOne : MvPoly N))) l)
      if a.den ≠ 1 then
        l := 0
        while constant.den % a.den = 0 do
          constant := constant * a.den
          l := l + 1
        bottom := bottom.push (← powerOf (← CAS.Elaboration.RealExpression.realNumeral a.den) l)
  let quote (q : ℕ) := CAS.Elaboration.RealExpression.realNumeral q
  let one (q : ℕ) : MetaM (Array Lean.Expr) := do
    if q = 1 then return #[] else return #[← quote q]
  let numerator := (← one constant.num.natAbs) ++ parts.top ++ top ++ quotient.top
  let denominator := (← one constant.den) ++ parts.bottom ++ bottom ++ quotient.bottom
  let result ← Quotient.toTerm ⟨numerator, denominator⟩
  if constant < 0 then some <$> mkAppM ``Neg.neg #[result] else return some result

/-! ## Terms in one variable -/

/-- The ratio of consecutive values of a product of factors in the variable `i`, as a constant and
two lists of forms `xᵢ + β`. -/
def monicRatio {N : ℕ} (i : Fin N) (factors : List (Factor N)) :
    SearchM (MvPoly N × MvPoly N × List (Affine N) × List (Affine N)) := do
  let ratios ← factors.mapM (ratio i)
  let (top, bottom, constant) :=
    cancelForms i (ratios.flatMap (·.1.1)) (ratios.flatMap (·.2.1))
  let leads (forms : List (Affine N)) : ℚ := forms.foldl (fun c L ↦ c * L.coeff i) 1
  let a := Sparse.scale (constant * leads top / leads bottom) (pProd (ratios.map (·.1.2)))
  return (storeExponents a, pProd (ratios.map (·.2.2)), top.map (monicIn i),
    bottom.map (monicIn i))

/-- A quotient of two polynomials. -/
abbrev Fraction (N : ℕ) := MvPoly N × MvPoly N

/-- The value of a sum of terms, when it is a rational function. -/
def fraction? {N : ℕ} (facts : List (Bound N)) (terms : List (ClosedForm.Term N)) :
    SearchM (Option (Fraction N)) := do
  match ← combine facts terms with
  | [] => return some ([], pOne)
  | [(p, factors)] => do
      let (u, []) := Term.complete facts factors | return none
      let some q := polyOf? u | return none
      return some (p, q)
  | _ => return none

/-- The sum of real terms, with the negative ones last. -/
def sumTerms (terms : Array Lean.Expr) : MetaM Lean.Expr := do
  let (negative, positive) := terms.partition (·.isAppOf ``Neg.neg)
  let sorted := positive ++ negative
  let some first := sorted[0]? | CAS.Elaboration.RealExpression.realNumeral 0
  (sorted.extract 1).foldlM (init := first) fun sum term ↦ do
    if term.isAppOf ``Neg.neg then mkAppM ``HSub.hSub #[sum, term.appArg!]
    else mkAppM ``HAdd.hAdd #[sum, term]

/-- A solution: `S(n) = numerator / divisor`, where the divisor is without `n`. -/
structure Solution (N : ℕ) where
  /-- The numerator. -/
  numerator : Lean.Expr
  /-- The divisor, when it is not `1`. -/
  divisor? : Option (MvPoly N)

/-- A term `p · factors` of one variable, divided by `q`, as a real term. -/
def termOf? {m : ℕ} (c : Coordinates) (facts : List (Bound (m + 2))) (s : ℕ)
    (p : MvPoly (m + 2)) (factors : List (Factor (m + 2))) (q : MvPoly (m + 2)) :
    SearchM (Option Lean.Expr) := do
  let (a, b, tops, bottoms) ← monicRatio 0 factors
  let some a := (mvConstant? b).map fun b ↦ storeExponents (Sparse.scale b⁻¹ a) | return none
  let some (value, divisor) ← fraction? facts (substSum (.ofRat s) (.ofRat 0) [⟨.nat 1, factors⟩])
    | return none
  productTerm? 0 c s a tops bottoms (pMul p value) (pMul q divisor)

/-- The real terms of the terms `pⱼ · factorsⱼ / q`. -/
def termsOf? {m : ℕ} (c : Coordinates) (facts : List (Bound (m + 2))) (s : ℕ)
    (terms : List (MvPoly (m + 2) × List (Factor (m + 2)))) (q : MvPoly (m + 2)) :
    SearchM (Option (Array Lean.Expr)) := do
  let mut result := #[]
  for (p, factors) in terms do
    let some term ← termOf? c facts s p factors q | return none
    result := result.push term
  return some result

/-- For polynomials `p = r q(xᵢ + h)`, or `q = r p(xᵢ + h)`, with a number `h ≤ 16`: constants `a`,
`b` and polynomials `f`, `g` such that `W = f / g` satisfies
`W(xᵢ + 1) / W(xᵢ) = (p / a) / (q / b)`. -/
def telescopingRatio? {N : ℕ} (i : Fin N) (p q : MvPoly N) :
    Option (ℚ × ℚ × MvPoly N × MvPoly N) := do
  if let (some a, some b) := (mvConstant? p, mvConstant? q) then return (a, b, pOne, pOne)
  (List.range 17).findSome? fun h ↦ do
    let product (p : MvPoly N) := pProd ((List.range h).map fun l ↦ shiftPoly i l p)
    if let some a := (Sparse.Multivariate.exactQuotient? p (shiftPoly i h q)).bind mvConstant? then
      return (a, 1, product q, pOne)
    let b ← (Sparse.Multivariate.exactQuotient? q (shiftPoly i h p)).bind mvConstant?
    return (1, b, pOne, product p)

/-- Solve the recurrence with the coefficients `coefficients`, for `n ≥ s`, and the right side
`right`, where the sum has the value `initial` at `s`. -/
def closedForm? {m : ℕ} (c : Coordinates) (facts : List (Bound (m + 2))) (s : ℕ)
    (coefficients : List (MvPoly (m + 2)))
    (right : List (MvPoly (m + 2) × List (Factor (m + 2)))) (initial : Option (Fraction (m + 2))) :
    SearchM (Option (Solution (m + 2))) := do
  let endFacts := facts ++ [Telescoper.start s]
  -- Split off the part of a polynomial without `n`.
  let divisor (content : MvPoly (m + 2)) : Option (MvPoly (m + 2)) :=
    if (mvConstant? content).isSome then none else some content
  match coefficients with
  | [c₀] => do
      let content := pGcd (Sparse.Multivariate.coefficientsIn 0 c₀)
      let q := if (divisor content).isSome then
          (Sparse.Multivariate.exactQuotient? c₀ content).getD c₀ else c₀
      let some terms ← termsOf? c facts s right q | return none
      return some { numerator := ← sumTerms terms, divisor? := divisor content }
  | [c₀, c₁] => do
      let some initial := initial | return none
      let (content₀, tops, rest₀) := linearFactors 0 c₀
      let (content₁, bottoms, rest₁) := linearFactors 0 c₁
      let some (r₀, r₁, top, bottom) := telescopingRatio? 0 rest₀ rest₁ | return none
      let some A := Sparse.Multivariate.exactQuotient? content₀ content₁ | return none
      let A := storeExponents (Sparse.scale (-r₀ / r₁) A)
      let homogeneous (value : Fraction (m + 2)) : SearchM (Option Lean.Expr) :=
        productTerm? 0 c s A tops bottoms (pProd [value.1, top, valueAt 0 s bottom])
          (pProd [value.2, bottom, valueAt 0 s top])
      if right.isEmpty then
        let some numerator ← homogeneous initial | return none
        return some { numerator, divisor? := none }
      if (mvConstant? (pMul top bottom)).isNone then return none
      -- A solution `H` of the homogeneous recurrence.
      let some a := mvConstant? A | return none
      let gammas ← (tops.map (·, true) ++ bottoms.map (·, false)).mapM fun (L, top) ↦ do
        unless L.isPositive endFacts do
          throwThe String "a factor of the recurrence may vanish"
        return if top then Factor.gamma L else .gammaInv L
      let powers (sign : ℚ) : List (Factor (m + 2)) :=
        (basePowers (Sparse.scale a pOne)).map fun (b, c) ↦
          .power b ((Affine.coord 0).smul (sign * c))
      let solution : ClosedForm.Term (m + 2) := ⟨.nat 1, powers 1 ++ gammas⟩
      -- The terms `R(n) / (c₁(n) H(n + 1))`.
      let inverse := powers (-1) ++ gammas.map fun
        | .gamma L => Factor.gammaInv L
        | .gammaInv L => .gamma L
        | f => f
      let some content₁ := mvConstant? content₁ | return none
      let reciprocal := bottoms.flatMap fun L ↦ [Factor.gamma L, .gammaInv (L.addConst 1)]
      let next : List (Factor (m + 2)) :=
        inverse.map (Factor.subst (substitution (Telescoper.shifted 1) (.coord 1)))
      let terms : List (ClosedForm.Term (m + 2)) := right.map fun (p, factors) ↦
        Term.mergePowers endFacts
          ⟨mvPolyExpr (Sparse.scale (content₁ * r₁)⁻¹ p), factors ++ reciprocal ++ next⟩
      let some found ← telescope 0 endFacts [terms] | return none
      let [d] := found.coefficients | return none
      let some d := mvConstant? d | return none
      let particular := Term.mergePowers endFacts
        ((Term.mul solution found.primitive).scale (Factor.ratExpr d⁻¹))
      let some value ← fraction? facts (substSum (.ofRat s) (.ofRat 0) [particular]) | return none
      let remaining := (pSub (pMul initial.1 value.2) (pMul value.1 initial.2),
        pMul initial.2 value.2)
      let first ← if remaining.1.isEmpty then pure #[] else do
        let some term ← homogeneous remaining | return none
        pure #[term]
      let some terms ← termsOf? c facts s (← combine endFacts [particular]) pOne | return none
      return some { numerator := ← sumTerms (first ++ terms), divisor? := none }
  | _ => return none

end CAS.Command.Telescoping
