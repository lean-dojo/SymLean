/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.ExpectationReader
public meta import CAS.Command.ExpectationReader
public meta import CAS.Tactic.Syntax

/-!
# Identities of rational functions

`RationalIdentity.prove` proves an equation between rational functions of real terms from the facts
that the divisors are not zero. It needs these facts only for the divisors that the equation needs,
and it finds out by polynomial arithmetic, before any proof, whether the equation is an identity.

## Implementation notes

Each reciprocal `d⁻¹` is a further atom `u`, so the difference `p` of the sides is a polynomial in
the atoms and the reciprocals. Write `p = ∑ j ≤ e, p_j * u ^ j`. Modulo `d * u - 1` it is
`u ^ e * ∑ j, p_j * d ^ (e - j)`, which has one reciprocal less, and the multiple of `d * u - 1`
between them is explicit. When all reciprocals are eliminated the equation is an identity exactly
when the remaining polynomial is zero. The multiples give `p` as a combination of the numbers
`d * d⁻¹ - 1`, and `ring1` checks this combination, a polynomial identity.
-/

@[expose] public section

namespace CAS.Command.RationalIdentity

/-- Two numbers are equal when their difference is one of equal numbers. -/
theorem eq_of_sub_eq_sub {a b s t : ℝ} (h : a - b = s - t) (hst : s = t) : a = b := by
  rw [hst, sub_self] at h
  exact sub_eq_zero.mp h

/-- A positive multiple of a positive difference is positive. -/
theorem pos_of_eq_mul {a b c k : ℝ} (h : c = k * (b - a)) (hk : 0 < k) (hab : a < b) : 0 < c :=
  h ▸ mul_pos hk (sub_pos.mpr hab)

/-- A nonzero multiple of a nonzero difference is not zero. -/
theorem ne_zero_of_eq_mul {a b c k : ℝ} (h : c = k * (b - a)) (hk : k ≠ 0) (hab : a ≠ b) :
    c ≠ 0 :=
  h ▸ mul_ne_zero hk (sub_ne_zero.mpr hab.symm)

end CAS.Command.RationalIdentity

end

public meta section

namespace CAS.Command.RationalIdentity

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Algebra (constPoly)
open CAS.Command.Expectation

/-- Read a real term as a polynomial in atoms, where the reciprocals of the terms that are not
products are atoms too. -/
partial def readWithReciprocals (e : Lean.Expr) : AtomM (Verified.Expr ℕ) :=
  readRational (fun e ↦ do
    match e.getAppFnArgs with
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
        return some (.mul (← readWithReciprocals a) (← reciprocal b))
    | (``Inv.inv, #[_, _, a]) => some <$> reciprocal a
    | _ => return none) e
where
  /-- Read the reciprocal of a term. -/
  reciprocal (a : Lean.Expr) : AtomM (Verified.Expr ℕ) := do
    if let some k := a.nat? then return .div (.nat 1) (.nat k)
    match a.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reciprocal a) (← reciprocal b)
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
        return .mul (← reciprocal a) (← readWithReciprocals b)
    | (``Inv.inv, #[_, _, a]) => readWithReciprocals a
    | (``Neg.neg, #[_, _, a]) => return .neg (← reciprocal a)
    | (``HPow.hPow, #[_, _, _, _, b, k]) =>
        if let some k := k.nat? then return .pow (← reciprocal b) k
        atom (← mkAppM ``Inv.inv #[a])
    | _ => atom (← mkAppM ``Inv.inv #[a])

/-- A reciprocal among the atoms: its coordinate, the term `d`, and the polynomial of `d`. -/
private structure Reciprocal (N : ℕ) where
  /-- The coordinate of `d⁻¹`. -/
  index : Fin N
  /-- The term `d`. -/
  divisor : Lean.Expr
  /-- The polynomial of `d`. -/
  polynomial : MvPoly N

/-- The coordinates of the reciprocals among the atoms, with the readings of their divisors. The
divisors can have further atoms. -/
private partial def readDivisors (start : ℕ) (found : Array (ℕ × Lean.Expr × Verified.Expr ℕ)) :
    AtomM (Array (ℕ × Lean.Expr × Verified.Expr ℕ)) := do
  let atoms ← get
  if atoms.size ≤ start then return found
  let mut found := found
  for i in [start:atoms.size] do
    if let some (``Inv.inv, #[_, _, d]) := atoms[i]?.map Expr.getAppFnArgs then
      found := found.push (i, d, ← readWithReciprocals d)
  readDivisors atoms.size found

/-- The polynomial of a reading without divisions by atoms. -/
def polynomialOf? {N : ℕ} (reading : Verified.Expr ℕ) : Option (MvPoly N) := do
  let r ← ratFun? (Ideal.overAtoms N reading)
  let c ← Algebra.constValue? r.den
  return mvNormalize (Algebra.scalePoly (1 / c) r.num)

/-- The powers `1, p, …, p ^ n` of a polynomial. -/
private def powers {N : ℕ} (p : MvPoly N) (n : ℕ) : Array (MvPoly N) := Id.run do
  let mut result := #[constPoly N 1]
  for _ in [0:n] do result := result.push (mvNormalize (mvMulPoly result.back! p))
  return result

/-- One step of the elimination: the polynomial without the reciprocal `u` of `d`, the degree `e` in
`u`, and the polynomial `c` with `p = c * (d * u - 1) + u ^ e * rest`. -/
private def eliminate {N : ℕ} (r : Reciprocal N) (p : MvPoly N) : MvPoly N × ℕ × MvPoly N :=
  let e := Multivariate.degreeIn r.index p
  let parts := (List.range (e + 1)).map fun j ↦ (j, Multivariate.coefficientIn r.index j p)
  let d := powers r.polynomial e
  let u := powers (Algebra.varPoly r.index) (2 * e)
  let sum (ps : List (MvPoly N)) : MvPoly N := mvNormalize ps.flatten
  let rest := sum (parts.map fun (j, c) ↦ mvMulPoly c d[e - j]!)
  let cofactor := sum <| parts.flatMap fun (j, c) ↦
    (List.range (e - j)).map fun i ↦ mvNeg (mvMulPoly (mvMulPoly c d[i]!) u[i + j]!)
  (rest, e, cofactor)

/-- The tactic for a polynomial identity in atoms and their reciprocals. `ring1` multiplies out a
product before it takes the reciprocal, so the products in divisors are taken apart first. -/
def reciprocalRing : MetaM (TSyntax `tactic) :=
  `(tactic| first
    | ring1
    | (simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow]; ring1))

/-- Prove `left = right` for rational functions of real terms. The proofs that divisors are not zero
come from `nonzero?`, which is asked only for the divisors that the equation needs. The reciprocals
of the divisors `last` are eliminated last. When a proof is missing, the search runs again with its
divisor among them, since the equation may hold without it. The result is `none` when the equation
is not an identity or a proof is still missing. -/
partial def prove (left right : Lean.Expr) (nonzero? : Lean.Expr → MetaM (Option Lean.Expr))
    (last : Array Lean.Expr := #[]) : MetaM (Option Lean.Expr) := do
  let goal ← mkEq left right
  let ((reading, divisors), atoms) ← ((do
      let reading := .sub (← readWithReciprocals left) (← readWithReciprocals right)
      return (reading, ← readDivisors 0 #[]) : AtomM _).run #[])
  let N := atoms.size
  let some start := polynomialOf? (N := N) reading | return none
  let mut waiting : List (Reciprocal N) := []
  for (i, divisor, reading) in divisors do
    let some index := (List.finRange N)[i]? | return none
    let some polynomial := polynomialOf? (N := N) reading | return none
    waiting := waiting ++ [{ index, divisor, polynomial }]
  -- Eliminate the reciprocals, those inside other divisors last.
  let mut current := start
  let mut factor : MvPoly N := constPoly N 1
  let mut combination := #[]
  while !waiting.isEmpty do
    let free := waiting.filter fun r ↦ waiting.all fun other ↦
      Multivariate.degreeIn r.index other.polynomial = 0
    let some r := free.find? (!last.contains ·.divisor) <|> free.head? | return none
    waiting := waiting.filter (·.index != r.index)
    if Multivariate.degreeIn r.index current = 0 then continue
    let (rest, e, cofactor) := eliminate r current
    unless cofactor.isEmpty do
      combination := combination.push (r, mvNormalize (mvMulPoly factor cofactor))
    factor := mvNormalize (mvMulPoly factor (powers (Algebra.varPoly r.index) e).back!)
    current := rest
  unless current.isEmpty do return none
  if combination.isEmpty then return ← prove? goal (← reciprocalRing)
  -- `left - right = ∑ c * (d * d⁻¹) - ∑ c * 1`.
  let real := mkConst ``Real
  let one ← realNumeral 1
  let mut sums? : Option (Lean.Expr × Lean.Expr × Lean.Expr) := none
  let mut missing := #[]
  for (r, cofactor) in combination do
    let some proof ← nonzero? r.divisor | missing := missing.push r.divisor; continue
    let product ← mkAppM ``HMul.hMul #[r.divisor, atoms[r.index.val]!]
    let c ← Stability.signedTerm atoms cofactor
    let left ← mkAppM ``HMul.hMul #[c, product]
    let right ← mkAppM ``HMul.hMul #[c, one]
    let multiply ← mkAppOptM ``HMul.hMul #[real, real, real, none, c]
    let equation ← mkExpectedTypeHint (← mkCongrArg multiply (← mkAppM ``mul_inv_cancel₀ #[proof]))
      (← mkEq left right)
    sums? := some <| ← match sums? with
      | none => pure (left, right, equation)
      | some (s, t, h) => do
          let s' ← mkAppM ``HAdd.hAdd #[s, left]
          let t' ← mkAppM ``HAdd.hAdd #[t, right]
          let add ← mkAppOptM ``HAdd.hAdd #[real, real, real, none]
          let h' ← mkAppM ``congrArg₂ #[add, h, equation]
          pure (s', t', ← mkExpectedTypeHint h' (← mkEq s' t'))
  if missing.any (!last.contains ·) then
    return ← prove left right nonzero? (last ++ missing)
  unless missing.isEmpty do return none
  let some (s, t, hst) := sums? | return none
  let difference ← mkEq (← mkAppM ``HSub.hSub #[left, right]) (← mkAppM ``HSub.hSub #[s, t])
  let some proof ← prove? difference (← reciprocalRing)
    | return none
  return some (← mkAppM ``eq_of_sub_eq_sub #[proof, hst])

/-- The number `k` for which `p = k * q`. -/
private def ratio? {N : ℕ} (p q : MvPoly N) : Option ℚ := do
  let (a, _) ← p.head?
  let (b, _) ← q.head?
  guard (mvAdd p (mvNeg (Algebra.scalePoly (a / b) q))).isEmpty
  return a / b

/-- A proof of `0 < c`, or of `c ≠ 0` when `strict` is false, from one hypothesis `a < b` or `a ≠ b`
for which `c` is a multiple of `b - a`. This is linear arithmetic with one hypothesis, and it is
fast for polynomials with many terms. -/
def fromHypothesis? (c : Lean.Expr) (strict : Bool) : MetaM (Option Lean.Expr) := do
  let read := readRational fun _ ↦ return none
  let (reading, atoms) ← (read c : AtomM _).run #[]
  for decl in ← getLCtx do
    let (relation, a, b) ← match (← instantiateMVars decl.type).getAppFnArgs with
      | (``LT.lt, #[type, _, a, b]) =>
          if type.isConstOf ``Real then pure (true, a, b) else continue
      | (``Ne, #[type, a, b]) =>
          if type.isConstOf ``Real && !strict then pure (false, a, b) else continue
      | _ => continue
    let (difference, atoms) ← (do return .sub (← read b) (← read a) : AtomM _).run atoms
    let N := atoms.size
    let (some p, some q) := (polynomialOf? (N := N) reading, polynomialOf? (N := N) difference)
      | continue
    let some k := ratio? p q | continue
    if strict && k < 0 then continue
    let factor ← Stability.signedTerm atoms (constPoly N k)
    let product ← mkAppM ``HMul.hMul #[factor, ← mkAppM ``HSub.hSub #[b, a]]
    let some equation ← prove? (← mkEq c product) (← `(tactic| ring1)) | continue
    let zero ← realNumeral 0
    let condition ← if strict then mkAppM ``LT.lt #[zero, factor] else mkAppM ``Ne #[factor, zero]
    let some hk ← prove? condition (← `(tactic| norm_num)) | continue
    if strict then return some (← mkAppM ``pos_of_eq_mul #[equation, hk, decl.toExpr])
    let different ← if relation then mkAppM ``ne_of_lt #[decl.toExpr] else pure decl.toExpr
    return some (← mkAppM ``ne_zero_of_eq_mul #[equation, hk, different])
  return none

/-- A proof of `c ≠ 0` from the hypotheses, `none` when they do not give it. For a number without
parameters, `cas` decides it. -/
partial def nonzero? (c : Lean.Expr) (facts : Array Lean.Expr := #[]) :
    MetaM (Option Lean.Expr) := do
  if let (``Neg.neg, #[_, _, a]) := c.getAppFnArgs then
    let some proof ← nonzero? a facts | return none
    return some (← mkAppM ``Iff.mpr #[← mkAppOptM ``neg_ne_zero #[none, none, a], proof])
  if let some proof ← fromHypothesis? c false then return some proof
  let condition ← mkAppM ``Ne #[c, ← realNumeral 0]
  if let some proof ← prove? condition (← signTactic) facts then return some proof
  if c.hasFVar then return none
  prove? condition (← `(tactic| cas))

end CAS.Command.RationalIdentity
