/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.QuadraticSolver
public meta import CAS.Command.QuadraticSolver
public meta import CAS.Polynomial.Sparse.MultivariateGcd

/-!
# Linear systems of Markov chains without subtractions

The solution of `x = b + P x` for a transition matrix `P` has a denominator that is positive for all
probabilities, but this is hard to see from the polynomial in the parameters, for example
`p ^ 4 - 2 * p ^ 3 + 4 * p ^ 2 - 3 * p + 1`. Elimination of one state after the other, with the
diagonal entry `1 - P k k` written as the sum of the other entries of the row `k`, uses only sums,
products and quotients of positive numbers. This file runs it with a proof for every step, so the
denominators are proved to be different from zero from the signs of the entries.

## Main definitions

* `Nonzero`: polynomials in the parameters that are proved to be different from zero.
* `Nonzero.prove?`: a proof for every polynomial that is a product of factors of these.
* `eliminate`: the elimination, which adds the numerators and denominators of its steps.

## References

* Winfried K. Grassmann, Michael I. Taksar, Daniel P. Heyman, *Regenerative analysis and steady
  state distributions for Markov chains*, Operations Research 33 (1985), 1107–1116,
  <https://doi.org/10.1287/opre.33.5.1107>.
-/

public meta section

namespace CAS.Command.MarkovChain

open Lean Meta
open CAS.Verified CAS.Verified.Expr.Alg CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Command.Algebra (RatFun exactDiv? gcdPoly isConstant)
open CAS.Command.Expectation (expandedTerm prove?)
open CAS.Elaboration.RealExpression (realNumeral)

/-- Polynomials in the atoms with the proofs that they are not zero. -/
structure Nonzero (N : ℕ) where
  /-- The atoms. -/
  atoms : Array Lean.Expr
  /-- The polynomials, with the proofs for their terms. -/
  known : IO.Ref (Array (MvPoly N × Lean.Expr))

variable {N : ℕ}

/-- The term of a polynomial. -/
private def Nonzero.term (s : Nonzero N) (p : MvPoly N) : MetaM Lean.Expr :=
  expandedTerm s.atoms (.ofPoly p)

/-- The proof of `a = b` by `ring`. -/
private def ringProof? (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
  prove? (← mkEq a b) (← `(tactic| ring1))

/-- A proof that a term is not zero, when it is the polynomial `p` and this is a constant times a
product of factors of known polynomials. -/
def Nonzero.prove? (s : Nonzero N) (c : Lean.Expr) (p : MvPoly N) : MetaM (Option Lean.Expr) := do
  let mut rest := p
  let mut factors : Array (Lean.Expr × Lean.Expr) := #[]
  for (q, proof) in ← s.known.get do
    -- A factor can occur several times.
    for _ in [0:mvTotalDegreeOf p] do
      if isConstant rest then break
      let g := gcdPoly rest q
      if isConstant g then break
      let (some next, some cofactor) := (exactDiv? rest g, exactDiv? q g) | break
      let term ← s.term g
      let product ← mkAppM ``HMul.hMul #[term, ← s.term cofactor]
      let some equation ← ringProof? (← s.term q) product | break
      let product ← mkAppM ``ne_of_eq_of_ne #[← mkEqSymm equation, proof]
      factors := factors.push (term, ← mkAppM ``left_ne_zero_of_mul #[product])
      rest := next
  unless isConstant rest && !rest.isEmpty do return none
  let constant ← s.term rest
  let some start ← Expectation.prove? (← mkAppM ``Ne #[constant, ← realNumeral 0])
    (← `(tactic| norm_num)) | return none
  let (product, proof) ← factors.foldlM (init := (constant, start)) fun (a, ha) (b, hb) ↦
    return (← mkAppM ``HMul.hMul #[a, b], ← mkAppM ``mul_ne_zero #[ha, hb])
  let some equation ← ringProof? c product | return none
  return some (← mkAppM ``ne_of_eq_of_ne #[equation, proof])
where
  /-- The degree of a polynomial in all variables. -/
  mvTotalDegreeOf (p : MvPoly N) : ℕ := p.foldl (fun d t ↦ max d (mvTotalDegree t.2)) 0

/-- A proof that a term is not zero, by its sign or from the known polynomials. -/
def Nonzero.proveTerm? (s : Nonzero N) (c : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  if (← s.known.get).isEmpty then return ← Quadratic.nonzeroBySign? c facts
  let (readings, atoms) ← Quadratic.readTerms #[] (s.atoms.push c)
  if atoms.size = N then
    let r : RatFun N ← Quadratic.overAtoms [] readings.back!
    if r.isPoly then
      if let some proof ← s.prove? c r.num then return some proof
  Quadratic.nonzeroBySign? c facts

/-- Add a polynomial with a proof. -/
def Nonzero.insert (s : Nonzero N) (p : MvPoly N) (proof : Lean.Expr) : MetaM Unit := do
  unless isConstant p do
    unless (← s.known.get).any fun (q, _) ↦ (mvAdd p (mvNeg q)).isEmpty do
      s.known.modify (·.push (p, proof))

/-- A rational function of the atoms that is positive. -/
structure Positive (N : ℕ) where
  /-- The function. -/
  value : RatFun N
  /-- Its term. -/
  term : Lean.Expr
  /-- The proof of `0 < term`. -/
  proof : Lean.Expr

/-- A positive term `e` as a positive rational function. Its numerator and its denominator are added
to the known polynomials. The divisors of `e` are products of factors of known polynomials. -/
private def Nonzero.positive? (s : Nonzero N) (e proof : Lean.Expr) (value : RatFun N) :
    MetaM (Option (Positive N)) := do
  let value := value.reduce
  let term ← expandedTerm s.atoms value
  let denominator ← s.term value.den
  unless value.isPoly do
    let some different ← s.prove? denominator value.den | return none
    s.insert value.den different
  let some equation ← RationalIdentity.prove e term fun c ↦ s.proveTerm? c | return none
  let positive ← mkAppM ``lt_of_lt_of_eq #[proof, equation]
  if value.isPoly then
    s.insert value.num (← mkAppM ``ne_of_gt #[positive])
  else
    -- The numerator is the product with the denominator.
    let numerator ← s.term value.num
    let quotient ← mkAppM ``HDiv.hDiv #[numerator, denominator]
    let some equation ← RationalIdentity.prove term quotient fun c ↦ s.proveTerm? c | return none
    let different ← mkAppM ``ne_of_gt #[← mkAppM ``lt_of_lt_of_eq #[positive, equation]]
    s.insert value.num (← mkAppM ``And.left #[← mkAppM ``Iff.mp
      #[← mkAppOptM ``div_ne_zero_iff #[none, none, numerator, denominator], different]])
  return some { value, term, proof := positive }

/-- The sum of positive functions. -/
def Nonzero.sum? (s : Nonzero N) (terms : Array (Positive N)) :
    MetaM (Option (Positive N)) := do
  let some first := terms[0]? | return none
  -- A single term also adds its numerator and its denominator.
  let some start ← s.positive? first.term first.proof first.value | return none
  let mut total := start
  for next in terms[1:] do
    let some sum ← s.positive? (← mkAppM ``HAdd.hAdd #[total.term, next.term])
      (← mkAppM ``add_pos #[total.proof, next.proof]) (total.value.add next.value) | return none
    total := sum
  return some total

/-- The function `a + b * c / d`, or `b * c / d` when `a` is zero. -/
private def Nonzero.update? (s : Nonzero N) (a? : Option (Positive N)) (b c d : Positive N) :
    MetaM (Option (Positive N)) := do
  let mut term ← mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[b.term, c.term], d.term]
  let mut proof ← mkAppM ``div_pos #[← mkAppM ``mul_pos #[b.proof, c.proof], d.proof]
  let mut value := (b.value.mul c.value).div d.value
  if let some a := a? then
    term ← mkAppM ``HAdd.hAdd #[a.term, term]
    proof ← mkAppM ``add_pos #[a.proof, proof]
    value := a.value.add value
  s.positive? term proof value

/-- Eliminate the states of a chain. `rows` contains the probabilities to go from each state to the
other states, where `none` is zero, and in the last place the probability to go to a state outside.
With `total` it also adds the sum of the weights of a stationary distribution, for a chain without
the last place. The result says whether every step was proved. -/
def eliminate (s : Nonzero N) (rows : Array (Array (Option (Positive N)))) (total : Bool) :
    MetaM Bool := do
  let n := rows.size
  let mut rows := rows
  let mut pivots : Array (Option (Positive N)) := Array.replicate n none
  let entry (rows : Array (Array (Option (Positive N)))) (i j : ℕ) := (rows.getD i #[]).getD j none
  for step in [0:if total then n - 1 else n] do
    let k := n - 1 - step
    let remaining := (Array.range k).push n
    let some pivot ← s.sum? (remaining.filterMap (entry rows k)) | return false
    pivots := pivots.set! k (some pivot)
    for i in [0:k] do
      let some b := entry rows i k | continue
      for j in remaining do
        if i = j then continue
        let some c := entry rows k j | continue
        let some new ← s.update? (entry rows i j) b c pivot | return false
        rows := rows.modify i (·.set! j (some new))
  unless total do return true
  -- The weights of the stationary distribution.
  let one ← realNumeral 1
  let some positive ← prove? (← mkAppM ``LT.lt #[← realNumeral 0, one]) (← `(tactic| norm_num))
    | return false
  let mut weights : Array (Positive N) :=
    #[{ value := .ofPoly (Algebra.constPoly N 1), term := one, proof := positive }]
  for k in [1:n] do
    let some (some pivot) := pivots[k]? | return false
    let mut weight? : Option (Positive N) := none
    for (weight, i) in weights.zipIdx do
      let some c := entry rows i k | continue
      let some new ← s.update? weight? weight c pivot | return false
      weight? := some new
    let some weight := weight? | return false
    weights := weights.push weight
  return (← s.sum? weights).isSome

end CAS.Command.MarkovChain
