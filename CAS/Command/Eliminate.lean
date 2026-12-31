/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Headline
public import CAS.Command.IdealCertificate
public import CAS.Polynomial.Sparse.Relations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public meta import CAS.Command.Headline
public meta import CAS.Command.Ideal
public meta import CAS.Command.IdealCertificate
public meta import CAS.Polynomial.Sparse.Relations
public meta import Mathlib.Tactic.LinearCombination
public meta import Mathlib.Tactic.Positivity

/-!
# Elimination: `#cas [eliminate t]`

`#cas [eliminate t, s] (x = f ∧ y = g ∧ …)` finds what a system of equations says about the
variables that are not listed. When each of these is a rational function of the listed ones, the
answer generates all polynomial relations between the functions, such as the implicit equation of a
curve or surface. For other systems it generates the elimination ideal. The sines and cosines of one
angle are allowed, with `cos θ ^ 2 + sin θ ^ 2 = 1`.

## Main definitions

* `Problem.of`: read the equations and conditions as polynomials.
* `Problem.system`, `check`: the ideal of the system and its certificate, checked by the kernel.
* `consequences`, `allRelations`, `eliminationIdeal`: the three theorems.
* `IsQuotient a p d`: `a = p / d` with `d ≠ 0`, with one rule for each operation.

## Implementation notes

A denominator is a product of powers of factors, and a factor is the numerator of an expression by
which the input divides, or of a condition `a ≠ b`. Equal factors are merged, so that each of
them needs one condition. A factor that `positivity` proves to be nonzero needs none. The inverse
of the product of the factors is one more variable `u` of the ideal, with the polynomial `u E - 1`,
so that a relation may be divided by a factor.

The theorems of `CAS.Polynomial.Sparse.Relations` are about polynomials. We connect them with the
input by proofs of `e = N / D` for its expressions `e`: the rules of `IsQuotient` give a quotient
without simplification, and `ring1` proves one equation between cross products.

For a system that is not given by functions, the ideal can be smaller than the set of all
polynomials that vanish at the real solutions. From `x ^ 2 + y ^ 2 = 0` it follows that `x = 0`, but
`x` is not in the ideal.

## References

* David A. Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th edition,
  Springer, 2015, <https://doi.org/10.1007/978-3-319-16721-3>. Chapter 3 has the elimination theorem
  and the implicit equations of rational parametrizations.
-/

public section

namespace CAS.Command.Eliminate

/-! ## Facts used by the proofs -/

/-- An equation `a = b` with `a - b = p / d` and `d ≠ 0` gives `p = 0`. -/
theorem eq_zero_of_sub_eq_div {a b p d : ℝ} (h : a - b = p / d) (hd : d ≠ 0) (hab : a = b) :
    p = 0 := by
  rw [hab, sub_self, eq_comm, div_eq_zero_iff] at h
  exact h.resolve_right hd

/-- `a` is the quotient `p / d` with `d ≠ 0`. -/
def IsQuotient (a p d : ℝ) : Prop := a = p / d ∧ d ≠ 0

namespace IsQuotient

variable {a b p q d e : ℝ}

/-- A number is itself divided by `1`. -/
theorem self (a : ℝ) : IsQuotient a a 1 := ⟨(div_one a).symm, one_ne_zero⟩

/-- The quotient of a sum. -/
theorem add (ha : IsQuotient a p d) (hb : IsQuotient b q e) :
    IsQuotient (a + b) (p * e + d * q) (d * e) :=
  ⟨by rw [ha.1, hb.1, div_add_div _ _ ha.2 hb.2], mul_ne_zero ha.2 hb.2⟩

/-- The quotient of a difference. -/
theorem sub (ha : IsQuotient a p d) (hb : IsQuotient b q e) :
    IsQuotient (a - b) (p * e - d * q) (d * e) :=
  ⟨by rw [ha.1, hb.1, div_sub_div _ _ ha.2 hb.2], mul_ne_zero ha.2 hb.2⟩

/-- The quotient of a product. -/
theorem mul (ha : IsQuotient a p d) (hb : IsQuotient b q e) :
    IsQuotient (a * b) (p * q) (d * e) :=
  ⟨by rw [ha.1, hb.1, div_mul_div_comm], mul_ne_zero ha.2 hb.2⟩

/-- The quotient of a negation. -/
theorem neg (ha : IsQuotient a p d) : IsQuotient (-a) (-p) d :=
  ⟨by rw [ha.1, neg_div], ha.2⟩

/-- The quotient of a power. -/
theorem pow (ha : IsQuotient a p d) (k : ℕ) : IsQuotient (a ^ k) (p ^ k) (d ^ k) :=
  ⟨by rw [ha.1, div_pow], pow_ne_zero k ha.2⟩

/-- The quotient of the inverse of a nonzero number. -/
theorem inv (ha : IsQuotient a p d) (h : a ≠ 0) : IsQuotient a⁻¹ d p :=
  ⟨by rw [ha.1, inv_div], fun hp ↦ h (by rw [ha.1, hp, zero_div])⟩

/-- The quotient of `a / b` from those of `a` and `b⁻¹`. -/
theorem div (ha : IsQuotient a p d) (hb : IsQuotient b⁻¹ q e) :
    IsQuotient (a / b) (p * q) (d * e) :=
  div_eq_mul_inv a b ▸ ha.mul hb

/-- The quotient of the inverse of a product. -/
theorem inv_mul (ha : IsQuotient a⁻¹ p d) (hb : IsQuotient b⁻¹ q e) :
    IsQuotient (a * b)⁻¹ (p * q) (d * e) :=
  mul_inv a b ▸ ha.mul hb

/-- The quotient of the inverse of `a / b`, where `b` may be zero. -/
theorem inv_div' (ha : IsQuotient a⁻¹ p d) (hb : IsQuotient b q e) :
    IsQuotient (a / b)⁻¹ (p * q) (d * e) := by
  rw [div_eq_mul_inv, mul_inv, inv_inv]
  exact ha.mul hb

/-- The quotient of the inverse of a negation. -/
theorem inv_neg (ha : IsQuotient a⁻¹ p d) : IsQuotient (-a)⁻¹ (-p) d :=
  _root_.inv_neg (a := a) ▸ ha.neg

/-- The quotient of the inverse of a power. -/
theorem inv_pow (ha : IsQuotient a⁻¹ p d) (k : ℕ) : IsQuotient (a ^ k)⁻¹ (p ^ k) (d ^ k) :=
  _root_.inv_pow a k ▸ ha.pow k

/-- The quotient of a double inverse. -/
theorem inv_inv (ha : IsQuotient a p d) : IsQuotient a⁻¹⁻¹ p d :=
  (_root_.inv_inv a).symm ▸ ha

/-- Two quotients are equal when their cross products are. -/
theorem eq_div (ha : IsQuotient a p d) (he : e ≠ 0) (h : p * e = q * d) : a = q / e := by
  rw [ha.1, div_eq_div_iff ha.2 he, h]

end IsQuotient

/-- The numerator of a nonzero quotient is not zero. -/
theorem ne_zero_of_eq_div {a p d : ℝ} (h : a = p / d) (ha : a ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact ha (by rw [h, zero_div])

/-- A quotient of nonzero numbers is not zero. -/
theorem ne_zero_of_eq_div' {a p d : ℝ} (h : a = p / d) (hp : p ≠ 0) (hd : d ≠ 0) : a ≠ 0 :=
  h ▸ div_ne_zero hp hd

/-- The first factor of a nonzero product is not zero. -/
theorem ne_zero_of_eq_mul {a b c : ℝ} (h : a = b * c) (ha : a ≠ 0) : b ≠ 0 :=
  left_ne_zero_of_mul (h ▸ ha)

/-- `sub_ne_zero.mp` with its hypothesis as an argument, for `mkAppM`. -/
theorem ne_of_sub_ne_zero {a b : ℝ} (h : a - b ≠ 0) : a ≠ b := sub_ne_zero.mp h

/-- The ideal of `{0}` contains only zero. -/
theorem mem_span_zero_iff {R : Type*} [CommRing R] {a : R} :
    a ∈ Ideal.span ({0} : Set R) ↔ a = 0 := by
  rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot]

/-- The point `(cos t, sin t)` lies on the unit circle. -/
theorem cos_sq_add_sin_sq_sub_one (t : ℝ) : Real.cos t ^ 2 + Real.sin t ^ 2 - 1 = 0 :=
  sub_eq_zero.mpr (Real.cos_sq_add_sin_sq t)

end CAS.Command.Eliminate

end

public meta section

namespace CAS.Command.Eliminate

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Command.IdealCertificate CAS.Tactic.Explanation
open CAS.Command.Ideal (denLcm)
open CAS.Polynomial.IntegerPoint
open CAS.Tactic (KernelReadBack.runTacticOnGoal KernelReadBack.decideByKernel)

/-! ## Rational functions -/

/-- Prove `goal` by `tactic` from the propositions that `facts` prove. -/
def proveFrom (facts : Array Expr) (goal : Expr) (tactic : TSyntax `tactic) : MetaM Expr := do
  let types ← facts.mapM fun fact ↦ inferType fact
  let statement := types.foldr (fun type goal ↦ .forallE `h type goal .default) goal
  let proof ← mkFreshExprSyntheticOpaqueMVar statement
  let remaining ← KernelReadBack.runTacticOnGoal proof.mvarId!
    (← `(tactic| (intros; ($tactic:tactic))))
  unless remaining.isEmpty do throwError "no proof of{indentExpr goal}"
  return mkAppN (← instantiateMVars proof) facts

/-- A quotient `num / ∏ fᵢ ^ mᵢ`, where `fᵢ` is the `i`-th factor of the reader. -/
structure Fraction where
  /-- The numerator. -/
  num : Groebner.Poly
  /-- The pairs `(i, mᵢ)` with `mᵢ ≠ 0`. -/
  den : List (Nat × Nat) := []
deriving Inhabited

/-- An expression that occurs as a factor of a denominator, or that is assumed not to be zero. It
equals `poly / (scale * ∏ fᵢ ^ mᵢ)` for the pairs `(i, mᵢ)` of `den`, where `poly` is the polynomial
of a factor. -/
structure Form where
  /-- The index of the factor. -/
  factor : Nat
  /-- The expression. -/
  expression : Expr
  /-- The integer in the denominator. -/
  scale : Int
  /-- The factors of the denominator. -/
  den : List (Nat × Nat)

/-- A polynomial that is not zero on the domain. -/
structure Factor where
  /-- The polynomial, with integer coefficients. -/
  poly : Groebner.Poly
  /-- The assumption `e ≠ 0` or `a ≠ b` for the first form `e` or `a - b` with this numerator. -/
  condition : Expr
  /-- A proof that the first form is not zero, when it needs no assumption. -/
  known? : Option Expr := none
deriving Inhabited

/-- The variables of the polynomials and the factors found so far. -/
structure Reader where
  /-- The variables: real local variables and terms `cos e`, `sin e`. -/
  vars : Array Expr
  /-- The factors. -/
  factors : Array Factor := #[]
  /-- The expressions with these numerators, each after those that occur in it. -/
  forms : Array Form := #[]

/-- Reading an input. -/
abbrev ReadM := StateT Reader MetaM

/-- The product of powers of factors. -/
def Reader.product (r : Reader) (den : List (Nat × Nat)) : Groebner.Poly :=
  let n := r.vars.size
  den.foldl (fun p (i, m) ↦ Groebner.mul p (Groebner.pow n (r.factors.getD i default).poly m))
    (Groebner.constant n 1)

/-- The multiplicity of a factor. -/
def multiplicity (den : List (Nat × Nat)) (i : Nat) : Nat := (den.lookup i).getD 0

/-- `f a b` of the multiplicities of each factor. -/
private def mergeWith (f : Nat → Nat → Nat) (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  ((a ++ b).map (·.1)).eraseDups.filterMap fun i ↦
    let m := f (multiplicity a i) (multiplicity b i)
    if m == 0 then none else some (i, m)

/-- The sum over the least common multiple of the denominators. -/
def Fraction.add (r : Reader) (a b : Fraction) : Fraction :=
  let den := mergeWith max a.den b.den
  let part (f : Fraction) := Groebner.mul f.num (r.product (mergeWith (· - ·) den f.den))
  { num := Groebner.add (part a) (part b), den }

/-- The product. -/
def Fraction.mul (a b : Fraction) : Fraction :=
  { num := Groebner.mul a.num b.num, den := mergeWith (· + ·) a.den b.den }

/-- The product with a number. -/
def Fraction.scale (c : ℚ) (a : Fraction) : Fraction := { a with num := Groebner.scale c a.num }

/-- The power by a natural number. -/
def Fraction.pow (n : Nat) (a : Fraction) (k : Nat) : Fraction :=
  { num := Groebner.pow n a.num k
    den := if k == 0 then [] else a.den.map fun (i, m) ↦ (i, m * k) }

/-- The integer polynomials `N` and `D` of the quotient `N / D`, with the numeral factor of
`D`. -/
def Fraction.integral (r : Reader) (a : Fraction) : Terms × Int × Terms :=
  let l := denLcm [a.num]
  (toTerms (Groebner.scale l a.num), l, toTerms (Groebner.scale l (r.product a.den)))

/-- The names of the local variables of an expression. -/
private def localNames (e : Expr) : MetaM String := do
  return renderNames (← (collectFVars {} e).fvarIds.toList.mapM fun x ↦ x.getUserName)

/-- Record that `expression`, read as `f`, is not zero: the index of its numerator among the
factors, and the integer `l` for which `l * f` has this numerator. -/
def addFactor (expression : Expr) (f : Fraction) (condition? : Option Expr := none) :
    ReadM (Nat × Int) := do
  let r ← get
  let scale : Int := denLcm [f.num] * if (Groebner.lead f.num).2 < 0 then -1 else 1
  let poly := Groebner.scale scale f.num
  let form (factor : Nat) : Form := { factor, expression, scale, den := f.den }
  if let some i := r.factors.findIdx? fun g ↦ g.poly == poly then
    unless r.forms.any (·.expression == expression) do
      set { r with forms := r.forms.push (form i) }
    return (i, scale)
  let notZero ← mkAppM ``Ne #[expression, ← mkNumeral (mkConst ``Real) 0]
  -- Without the local hypotheses, which are conditions of the statement.
  let variables' := (collectFVars {} notZero).fvarIds.map mkFVar
  let closed ← mkForallFVars variables' notZero
  let known? ← (withLCtx {} {} do
    observing? do proveFrom #[] closed (← `(tactic| (intros; positivity))) : MetaM _)
  let known? := known?.map fun proof ↦ mkAppN proof variables'
  let factor : Factor := { poly, condition := condition?.getD notZero, known? }
  set { r with
    factors := r.factors.push factor
    forms := r.forms.push (form r.factors.size) }
  return (r.factors.size, scale)

mutual

/-- Read a real expression as a quotient of polynomials in the variables. -/
partial def read (e : Expr) : ReadM Fraction := do
  let e := e.consumeMData
  let r ← get
  let n := r.vars.size
  if let some i := r.vars.findIdx? (· == e) then return { num := Groebner.var n i }
  if let some k := e.nat? then return { num := Groebner.constant n k }
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
      let (a, b) := (← read a, ← read b)
      return a.add (← get) b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do
      let (a, b) := (← read a, ← read b)
      return a.add (← get) (b.scale (-1))
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← read a).mul (← read b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← read a).mul (← readInverse b)
  | (``Neg.neg, #[_, _, a]) => return (← read a).scale (-1)
  | (``Inv.inv, #[_, _, a]) => readInverse a
  | (``HPow.hPow, #[_, _, _, _, a, k]) => do
      let some k := k.nat? | refuse e
      return (← read a).pow n k
  | _ => refuse e

/-- Read the inverse of a real expression. -/
partial def readInverse (e : Expr) : ReadM Fraction := do
  let e := e.consumeMData
  let n := (← get).vars.size
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← readInverse a).mul (← readInverse b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← readInverse a).mul (← read b)
  | (``Neg.neg, #[_, _, a]) => return (← readInverse a).scale (-1)
  | (``Inv.inv, #[_, _, a]) => read a
  | (``HPow.hPow, #[_, _, _, _, a, k]) => do
      let some k := k.nat? | refuse e
      return (← readInverse a).pow n k
  | _ => do
      let f ← read e
      let den := (← get).product f.den
      match f.num with
      | [] => throwError "the denominator {← renderTerm e} is zero"
      | [(m, c)] => if Groebner.degree m == 0 then return { num := Groebner.scale (1 / c) den }
      | _ => pure ()
      let (i, scale) ← addFactor e f
      return { num := Groebner.scale scale den, den := [(i, 1)] }

/-- The refusal of an expression that is not a rational function of the variables. -/
partial def refuse {α : Type} (e : Expr) : ReadM α := do
  throwError "{← renderTerm e} is not a rational function with rational coefficients \
    of the variables and of sines and cosines"

end

/-! ## Proofs about the factors -/

/-- What is known about the factors of a reader in a context. -/
structure Facts where
  /-- The proofs that the polynomials of the factors are not zero. -/
  polys : Array Expr := #[]
  /-- The forms with proofs that they are not zero. -/
  forms : Array (Expr × Expr) := #[]

/-- The terms of the polynomial `scale * ∏ fᵢ ^ mᵢ`. -/
def Reader.denominator (r : Reader) (scale : Int) (den : List (Nat × Nat)) : Terms :=
  toTerms (Groebner.scale scale (r.product den))

variable (w : Writer) (r : Reader)

/-- A proof that `r.denominator scale den` is not zero. -/
def denominatorProof (facts : Facts) (scale : Int) (den : List (Nat × Nat)) : MetaM Expr := do
  let zero ← mkNumeral w.ring 0
  let written ← w.write r.vars (r.denominator scale den)
  if den.isEmpty then
    return ← proveFrom #[] (← mkAppM ``Ne #[written, zero]) (← `(tactic| norm_num))
  let numeral ← w.write #[] [(scale, [])]
  let mut product := numeral
  let mut proof ← proveFrom #[] (← mkAppM ``Ne #[numeral, zero]) (← `(tactic| norm_num))
  for (i, m) in den do
    let factor ← w.write r.vars (toTerms (r.factors.getD i default).poly)
    product := mkApp2 w.mul product (mkApp2 w.pow factor (mkNatLit m))
    proof ← mkAppM ``mul_ne_zero #[proof, ← mkAppM ``pow_ne_zero #[mkNatLit m, facts.polys[i]!]]
  let same ← proveFrom #[] (← mkEq product written) (← `(tactic| ring1))
  mkAppM ``ne_of_eq_of_ne #[← mkEqSymm same, proof]

mutual

/-- A proof of `IsQuotient e p d` for some terms `p` and `d` without division. -/
partial def splitQuotient (facts : Facts) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let leaf := mkApp (mkConst ``IsQuotient.self) e
  if (e.find? fun x ↦ x.isAppOf ``HDiv.hDiv || x.isAppOf ``Inv.inv).isNone then return leaf
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => binary ``IsQuotient.add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => binary ``IsQuotient.sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => binary ``IsQuotient.mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      mkAppM ``IsQuotient.div #[← splitQuotient facts a, ← splitInverse facts b]
  | (``Neg.neg, #[_, _, a]) => mkAppM ``IsQuotient.neg #[← splitQuotient facts a]
  | (``Inv.inv, #[_, _, a]) => splitInverse facts a
  | (``HPow.hPow, #[_, _, _, _, a, k]) => mkAppM ``IsQuotient.pow #[← splitQuotient facts a, k]
  | _ => return leaf
where
  /-- The rule for an operation with two arguments. -/
  binary (rule : Name) (a b : Expr) : MetaM Expr := do
    mkAppM rule #[← splitQuotient facts a, ← splitQuotient facts b]

/-- The same for `e⁻¹`, by the rules of `readInverse`. -/
partial def splitInverse (facts : Facts) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some (_, notZero) := facts.forms.find? (·.1 == e) then
    return ← mkAppM ``IsQuotient.inv #[← splitQuotient facts e, notZero]
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      mkAppM ``IsQuotient.inv_mul #[← splitInverse facts a, ← splitInverse facts b]
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      mkAppM ``IsQuotient.inv_div' #[← splitInverse facts a, ← splitQuotient facts b]
  | (``Neg.neg, #[_, _, a]) => mkAppM ``IsQuotient.inv_neg #[← splitInverse facts a]
  | (``Inv.inv, #[_, _, a]) => mkAppM ``IsQuotient.inv_inv #[← splitQuotient facts a]
  | (``HPow.hPow, #[_, _, _, _, a, k]) => mkAppM ``IsQuotient.inv_pow #[← splitInverse facts a, k]
  | _ => do
      let notZero ← mkAppM ``Ne #[e, ← mkNumeral (mkConst ``Real) 0]
      let proof ← proveFrom #[] notZero (← `(tactic| first | norm_num; done | (ring_nf; norm_num)))
      mkAppM ``IsQuotient.inv #[← splitQuotient facts e, proof]

end

/-- A proof of `e = num / D` for the polynomials `num` in `vars` and `D = r.denominator scale den`,
and a proof of `D ≠ 0`. -/
def quotientProof (facts : Facts) (e : Expr) (vars : Array Expr) (num : Terms) (scale : Int)
    (den : List (Nat × Nat)) : MetaM (Expr × Expr) := do
  let notZero ← denominatorProof w r facts scale den
  let split ← splitQuotient facts e
  let (``IsQuotient, #[_, p, d]) := (← instantiateMVars (← inferType split)).getAppFnArgs
    | throwError "internal error"
  let cross ← mkEq (mkApp2 w.mul p (← w.write r.vars (r.denominator scale den)))
    (mkApp2 w.mul (← w.write vars num) d)
  let cross ← proveFrom #[] cross (← `(tactic| ring1))
  return (← mkAppM ``IsQuotient.eq_div #[split, notZero, cross], notZero)

/-- The facts about the factors, where `known i form equation` proves that the `i`-th polynomial is
not zero, from `equation : form = poly / D` for its first form. -/
def factsOf (known : Nat → Expr → MetaM Expr) : MetaM Facts := do
  let mut facts : Facts := {}
  for form in r.forms do
    let i := form.factor
    let (equation, notZero) ← quotientProof w r facts form.expression r.vars
      (toTerms (r.factors.getD i default).poly) form.scale form.den
    if i == facts.polys.size then
      facts := { facts with polys := facts.polys.push (← known i equation) }
    let proof ← mkAppM ``ne_zero_of_eq_div' #[equation, facts.polys[i]!, notZero]
    facts := { facts with forms := facts.forms.push (form.expression, proof) }
  return facts

/-- The conditions of the factors that need one. -/
def Reader.conditions : Array Expr :=
  r.factors.filterMap fun g ↦ if g.known?.isSome then none else some g.condition

/-- Whether the condition of a factor is `a ≠ b` for the form `a - b`, and not `e ≠ 0`. -/
private def isDifference (g : Factor) : Bool :=
  match g.condition.getAppFnArgs with
  | (``Ne, #[_, _, b]) => b.nat? != some 0
  | _ => false

/-- The facts about the factors from proofs of the conditions. -/
def factsOfConditions (conditions : Array Expr) : MetaM Facts := do
  let mut proofs : Array Expr := #[]
  let mut next := 0
  for g in r.factors do
    match g.known? with
    | some proof => proofs := proofs.push proof
    | none =>
        let proof := conditions[next]!
        next := next + 1
        proofs := proofs.push (← if isDifference g then mkAppM ``sub_ne_zero_of_ne #[proof]
          else pure proof)
  factsOf w r fun i equation ↦ mkAppM ``ne_zero_of_eq_div #[equation, proofs[i]!]

/-- The proofs of the `n` parts of a conjunction in the form of `List.Forall`. -/
def conjuncts : Nat → Expr → MetaM (List Expr)
  | 0, _ => return []
  | 1, h => return [h]
  | n + 2, h => do
      return (← mkAppM ``And.left #[h]) :: (← conjuncts (n + 1) (← mkAppM ``And.right #[h]))

/-! ## The system -/

/-- A system of equations between rational functions of its variables. -/
structure Problem where
  /-- The real variables of the input that are eliminated. -/
  eliminated : Array Expr
  /-- The other variables. -/
  kept : Array Expr
  /-- The equations. -/
  equations : Array (Expr × Expr)
  /-- The variables of the polynomials with the factors that are not zero. The kept variables are
  the last ones. -/
  reader : Reader
  /-- The fractions of the differences of the sides. -/
  differences : Array Fraction
  /-- The arguments of the sines and cosines. Their values are the variables in front of the kept
  ones. -/
  angles : Array Expr
  /-- When each equation gives one kept variable as a function of the eliminated ones: for each
  kept variable the equation, whether its left side is the variable, the function and its
  fraction. -/
  functions? : Option (Array (Nat × Bool × Expr × Fraction))

/-- The arguments of sines and cosines in `e`, and its other variables. -/
private partial def atoms (e : Expr) (acc : Array Expr × Array Expr) : Array Expr × Array Expr :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Real.sin, #[a]) | (``Real.cos, #[a]) =>
      if acc.1.contains a then acc else (acc.1.push a, acc.2)
  | (_, arguments) =>
      if e.isFVar then (if acc.2.contains e then acc else (acc.1, acc.2.push e)) else
        arguments.foldl (fun acc a ↦ atoms a acc) acc

/-- Read a system. -/
def Problem.of (eliminated kept : Array Expr) (equations conditions : Array (Expr × Expr)) :
    MetaM Problem := do
  let (angles, free) := (conditions ++ equations).foldl (init := (#[], #[])) fun acc (a, b) ↦
    atoms b (atoms a acc)
  let mut inAngles : Array Expr := #[]
  for angle in angles do
    for x in (collectFVars {} angle).fvarIds do
      let x := mkFVar x
      if kept.contains x then
        throwError "{← renderTerm x} is not eliminated and occurs in \
          {← renderTerm angle}, the argument of a sine or cosine"
      if inAngles.contains x then
        throwError "{← renderTerm x} occurs in the arguments of two different sines or \
          cosines. Write them in terms of one angle, such as sin (2*t) = 2 * sin t * cos t"
    inAngles := inAngles ++ (collectFVars {} angle).fvarIds.map mkFVar
  let cosine (a : Expr) := mkApp (mkConst ``Real.cos) a
  let sine (a : Expr) := mkApp (mkConst ``Real.sin) a
  let parameters := eliminated.filter free.contains
  let vars := parameters ++ angles.flatMap (fun a ↦ #[cosine a, sine a]) ++ kept
  let reading : ReadM (Array Fraction) := do
    for (a, b) in conditions do
      let e ← if b.nat? == some 0 then pure a else mkAppM ``HSub.hSub #[a, b]
      let f ← read e
      let condition ← mkAppM ``Ne #[a, b]
      match f.num with
      | [] => throwError "the condition {← renderProp condition} fails everywhere"
      | [(m, _)] => if Groebner.degree m == 0 then continue
      | _ => pure ()
      discard <| addFactor e f condition
    equations.mapM fun (a, b) ↦ do
      let (a, b) := (← read a, ← read b)
      return a.add (← get) (b.scale (-1))
  let (differences, reader) ← reading.run { vars }
  -- One function of the eliminated variables for each kept variable.
  let isFunction (e : Expr) : Bool := !e.hasAnyFVar fun x ↦ kept.contains (mkFVar x)
  let functions ← kept.filterMapM fun x ↦ do
    for h : i in [0:equations.size] do
      let (a, b) := equations[i]
      for (left, value) in [(true, b), (false, a)] do
        if (if left then a else b) == x && isFunction value then
          let (f, same) ← (read value).run reader
          if same.factors.size == reader.factors.size then return some (i, left, value, f)
    return none
  let parametrized := angles.isEmpty && functions.size == kept.size &&
    equations.size == kept.size && reader.conditions.all isFunction
  return { eliminated, kept, equations, reader, differences, angles
           functions? := if parametrized then some functions else none }

/-! ## The certificate -/

/-- The input of the certificate: polynomials that are zero for every solution, with the inverse
`u` of a product of factors in front of the variables. -/
structure System where
  /-- The polynomials. -/
  given : List Terms
  /-- The polynomials with the product `u⁻¹`; `none` without the variable `u`. -/
  factors? : Option (List Terms)
  /-- The functions `N / D` for each kept variable. -/
  functions : List (Terms × Terms) := []

/-- The factors that the functions and the conditions of a parametrized system need: the
denominators, and the polynomials of the factors that divide none of them. For each its numeral
and its pairs `(i, mᵢ)`. -/
def graphFactors (dens : List (Int × List (Nat × Nat))) : List (Int × List (Nat × Nat)) :=
  let dens := (dens.filter fun d ↦ d.1 != 1 || !d.2.isEmpty).eraseDups
  dens ++ ((List.range r.factors.size).filter fun i ↦
    dens.all fun d ↦ multiplicity d.2 i == 0).map fun i ↦ (1, [(i, 1)])

/-- The number of the variables of the polynomials that are eliminated, without `u`. -/
def Problem.count (p : Problem) : Nat := p.reader.vars.size - p.kept.size

/-- The polynomials of the system, with the numerals and pairs of `factors?`. -/
def Problem.system (p : Problem) : System × List (Int × List (Nat × Nat)) :=
  let r := p.reader
  match p.functions? with
  | some functions =>
      let k := p.eliminated.size
      let short (terms : Terms) : Terms := terms.map fun (c, es) ↦ (c, es.take k)
      let parts := functions.toList.map fun (_, _, _, f) ↦
        let (num, scale, _) := f.integral r
        (short num, scale, f.den)
      let factors := graphFactors r (parts.map (·.2))
      let polys := factors.map fun (scale, den) ↦ short (r.denominator scale den)
      let functions := parts.map fun (num, scale, den) ↦ (num, short (r.denominator scale den))
      ({ given := graph k functions polys, factors? := some polys, functions }, factors)
  | none =>
      let factors := (List.range r.factors.size).map fun i ↦ (1, [(i, 1)])
      let n := r.vars.size
      let one := if factors.isEmpty then 0 else 1
      let extend (e : Nat) (terms : Terms) : Terms :=
        if factors.isEmpty then terms else terms.map fun (c, es) ↦ (c, e :: es)
      let inverse := if factors.isEmpty then [] else
        [extend 1 (toTerms (r.product (factors.flatMap (·.2)))) ++
          [(-1, List.replicate (n + one) 0)]]
      let circles := (List.range p.angles.size).map fun i ↦
        let at' := p.eliminated.filter r.vars.contains |>.size
        let unit (j e : Nat) : List Nat := (List.replicate n 0).set j e
        extend 0 [(1, unit (at' + 2 * i) 2), (1, unit (at' + 2 * i + 1) 2), (-1, unit 0 0)]
      let equations := p.differences.toList.map fun f ↦ extend 0 (f.integral r).1
      ({ given := inverse ++ equations ++ circles
         factors? := if factors.isEmpty then none else
          some (factors.map fun (scale, den) ↦ r.denominator scale den) }, factors)

/-- The checked certificate of a system. -/
structure Checked where
  /-- The certificate. -/
  certificate : Certificate
  /-- The certificate as a term. -/
  term : Expr
  /-- The number of variables that are eliminated, with `u`. -/
  count : Nat
  /-- The elements of the basis in the kept variables. -/
  relations : List Terms
  /-- The term of `relations`. -/
  relationsTerm : Expr
  /-- The proofs that the certificate is valid, that it spans the ideal, that its basis is a
  Gröbner basis, and that `relations` are the kept elements. -/
  proofs : Array Expr

/-- Whether the system has no solution, by the relation `1 = 0`. -/
def Checked.isUnit (c : Checked) : Bool := c.relations.any fun p ↦ p.all fun t ↦ t.2.all (· == 0)

/-- Search for the certificate of a system with `m` kept variables and check it. -/
def check (system : System) (count m : Nat) : MetaM Checked := do
  let certificate ← match certify (count + m) system.given with
    | .ok certificate => pure certificate
    | .error reason => throwError "{reason}"
  let term := toExpr certificate
  let decide (check : Expr) : MetaM Expr := do
    KernelReadBack.decideByKernel "eliminate" (← mkEq check (mkConst ``Bool.true))
  let relations := certificate.kept count
  let relationsTerm := toExpr relations
  let size ← mkAppM ``HAdd.hAdd #[mkNatLit count, mkNatLit m]
  return { certificate, term, count, relations, relationsTerm
           proofs := #[
            ← decide (mkApp2 (mkConst ``Certificate.isValid) term size),
            ← decide (mkApp (mkConst ``Certificate.spans) term),
            ← decide (mkApp (mkConst ``Certificate.isGroebner) term),
            ← KernelReadBack.decideByKernel "eliminate" (← mkEq
              (mkApp2 (mkConst ``Certificate.kept) term (mkNatLit count)) relationsTerm)] }

/-! ## The theorems -/

/-- A list literal. -/
private def listTerm (type : Expr) (xs : Array Expr) : MetaM Expr := mkListLit type xs.toList

/-- The set `{p, q, …}` of written polynomials, `{0}` for none. -/
private def setTerm (w : Writer) (xs : Array Expr) (ps : List Terms) : MetaM Expr := do
  let set ← mkAppM ``Set #[w.ring]
  let rec go : List Terms → MetaM Expr
    | [] => do mkAppOptM ``Singleton.singleton #[none, some set, none, ← mkNumeral w.ring 0]
    | [p] => do mkAppOptM ``Singleton.singleton #[none, some set, none, ← w.write xs p]
    | p :: ps => do mkAppM ``Insert.insert #[← w.write xs p, ← go ps]
  go ps

/-- Assume the conditions of the factors in front of `k`. -/
private def withConditions {α : Type} [Inhabited α] (r : Reader) (k : Array Expr → MetaM α) :
    MetaM α :=
  withLocalDeclsDND (r.conditions.map (`h, ·)) k

variable (p : Problem) (system : System) (factors : List (Int × List (Nat × Nat)))
  (checked : Checked)

/-- The theorem that the relations hold for every solution:
`∀ x y …, conditions → equations → p₁ = 0 ∧ p₂ = 0 ∧ …`. -/
def consequences : MetaM (Expr × Expr) := do
  let r := p.reader
  let real := mkConst ``Real
  let zero ← mkNumeral real 0
  withConditions r fun conditions ↦ do
  let equations ← p.equations.mapM fun (a, b) ↦ mkEq a b
  withLocalDeclsDND (equations.map (`h, ·)) fun equations ↦ do
    let facts ← factsOfConditions w r conditions
    let mut proofs : List Expr := []
    let mut vars := r.vars
    let mut given := system.given
    if system.factors?.isSome then
      -- The value of `u` is the inverse of the product of the factors.
      let mut product ← mkNumeral real 1
      let mut notZero ← proveFrom #[] (← mkAppM ``Ne #[product, zero]) (← `(tactic| positivity))
      for (scale, den) in factors do
        product := mkApp2 w.mul product (← w.write r.vars (r.denominator scale den))
        notZero ← mkAppM ``mul_ne_zero #[notZero, ← denominatorProof w r facts scale den]
      let general ← withLocalDeclD `u real fun u ↦ do
        withLocalDeclD `h (← mkEq (mkApp2 w.mul u product) (← mkNumeral real 1)) fun h ↦ do
          let goal ← mkEq (← w.write (#[u] ++ r.vars) (given.headD [])) zero
          mkLambdaFVars #[u, h] (← proveFrom #[h] goal
            (← `(tactic| (rename_i h; linear_combination h))))
      let inverse ← mkAppM ``Inv.inv #[product]
      vars := #[inverse] ++ vars
      proofs := [mkApp2 general inverse (← mkAppM ``inv_mul_cancel₀ #[notZero])]
      given := given.drop 1
    -- The equations.
    let sources : Array (Expr × Fraction × Expr × Expr) ← match p.functions? with
      | some functions => functions.mapIdxM fun j (i, left, value, f) ↦ do
          let proof := equations[i]!
          return (p.kept[j]!, f, value, ← if left then pure proof else mkEqSymm proof)
      | none => (Array.range p.equations.size).mapM fun i ↦
          let (a, b) := p.equations[i]!
          return (a, p.differences[i]!, b, equations[i]!)
    for (a, f, b, proof) in sources do
      let (_, scale, _) := f.integral r
      let (equation, notZero) ← quotientProof w r facts (← mkAppM ``HSub.hSub #[a, b]) vars
        (given.headD []) scale f.den
      proofs := proofs ++ [← mkAppM ``eq_zero_of_sub_eq_div #[equation, notZero, proof]]
      given := given.drop 1
    proofs := proofs ++ p.angles.toList.map (mkApp (mkConst ``cos_sq_add_sin_sq_sub_one) ·)
    -- The theorem.
    let count := vars.size - p.kept.size
    let vs ← listTerm real (vars.extract 0 count)
    let ws ← listTerm real p.kept
    let ring ← synthInstance (← mkAppM ``CommRing #[real])
    let algebra ← synthInstance
      (← mkAppOptM ``Algebra #[some (mkConst ``Rat), some real, none, none])
    let [h, hs, hg, hK] := checked.proofs.toList | throwError "internal error"
    let proof := mkAppN (mkConst ``Certificate.written_kept_eq_zero [.zero])
      #[checked.term, mkNatLit count, mkNatLit p.kept.size, h, hs, hg, checked.relationsTerm, hK,
        real, ring, algebra, vs, ws, ← mkEqRefl (mkNatLit count),
        ← mkEqRefl (mkNatLit p.kept.size), ← mkAndIntroN proofs]
    let binders := p.eliminated ++ p.kept ++ conditions ++ equations
    if checked.isUnit then
      let never ← mkAppOptM ``one_ne_zero #[some real, none, none, none]
      return (← mkForallFVars binders (mkConst ``False),
        ← mkLambdaFVars binders (mkApp never proof))
    let statement := mkAndN
      (← checked.relations.mapM fun q ↦ do mkEq (← w.write p.kept q) zero)
    return (← mkForallFVars binders statement, ← mkLambdaFVars binders proof)

/-- The ring `MvPolynomial (Fin n) ℚ` with its variables. -/
private def polynomialRing (n : Expr) (size : Nat) : MetaM (Writer × Array Expr) := do
  let fin := mkApp (mkConst ``Fin) n
  let rat := mkConst ``Rat
  let ring ← mkAppOptM ``MvPolynomial #[some fin, some rat, none]
  let vars ← (Array.range size).mapM fun i ↦ do
    mkAppOptM ``MvPolynomial.X #[some rat, some fin, none, some (← mkNumeral fin i)]
  return (← Writer.of ring, vars)

/-- The theorem about all relations between the functions of a parametrized system, where one
vector `v : Fin k → ℝ` contains the parameters. -/
structure VectorForm where
  /-- The ring of the relations. -/
  writer : Writer
  /-- The variables of the ring. -/
  unknowns : Array Expr
  /-- The type `Fin k → ℝ` of `v`. -/
  domain : Expr
  /-- The coordinates `v 0, v 1, …` of a vector. -/
  coordinates : Expr → MetaM (Array Expr)
  /-- The term `fun v ↦ [c₁, c₂, …]` of the conditions. -/
  conditions : Expr
  /-- The term `fun v ↦ ![f, g, …]` of the values. -/
  value : Expr
  /-- A proof of `(∀ v, implies (conditions v) (aeval (value v) P = 0)) ↔ P ∈ I` for each `P`. -/
  proof : Expr

/-- The theorem about all relations between functions, for a vector of parameters. -/
def vectorForm (functions : Array (Nat × Bool × Expr × Fraction)) : MetaM VectorForm := do
  let r := p.reader
  let real := mkConst ``Real
  let zero ← mkNumeral real 0
  let ts := p.eliminated
  let (k, m) := (ts.size, p.kept.size)
  let polys := factors.map fun (scale, den) ↦ r.denominator scale den
  let values := functions.map fun f ↦ f.2.2.1
  let notZero (q : Terms) : MetaM Expr := do mkAppM ``Ne #[← w.write r.vars q, zero]
  -- The conditions give that the factors are not zero, and the values of the functions.
  let (first, third) ← withConditions r fun conditions ↦ do
    let facts ← factsOfConditions w r conditions
    let proofs ← factors.mapM fun (scale, den) ↦ denominatorProof w r facts scale den
    let mut equality ← mkEqRefl (← mkListLit real [])
    for (_, _, value, f) in functions.reverse do
      let (num, scale, _) := f.integral r
      let (equation, _) ← quotientProof w r facts value r.vars num scale f.den
      let cons := mkApp (mkConst ``List.cons [.zero]) real
      equality ← mkCongr (← mkCongrArg cons equation) equality
    return (← mkLambdaFVars (ts ++ conditions) (← mkAndIntroN proofs),
      ← mkLambdaFVars (ts ++ conditions) equality)
  -- The factors give the conditions.
  let second ← withLocalDeclD `h (mkAndN (← polys.mapM notZero)) fun h ↦ do
    let parts := (← conjuncts polys.length h).toArray
    let facts ← factsOf w r fun i _ ↦ do
      let some j := factors.findIdx? fun d ↦ multiplicity d.2 i != 0
        | throwError "internal error"
      let (scale, den) := factors[j]!
      let rest := den.filterMap fun (l, m) ↦
        if l != i then some (l, m) else if m == 1 then none else some (l, m - 1)
      let product := mkApp2 w.mul (← w.write r.vars (toTerms (r.factors.getD i default).poly))
        (← w.write r.vars (r.denominator scale rest))
      let same ← proveFrom #[] (← mkEq (← w.write r.vars polys[j]!) product) (← `(tactic| ring1))
      mkAppM ``ne_zero_of_eq_mul #[same, parts[j]!]
    let mut proofs := []
    for h : i in [0:r.factors.size] do
      let g := r.factors[i]
      if g.known?.isSome then continue
      let some form := r.forms.findIdx? (·.factor == i) | continue
      let proof := facts.forms[form]!.2
      proofs := proofs ++ [← if isDifference g then mkAppM ``ne_of_sub_ne_zero #[proof]
        else pure proof]
    mkLambdaFVars (ts.push h) (← mkAndIntroN proofs)
  -- The same for a vector of parameters.
  let index (n i : Nat) : MetaM Expr := mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)) i
  let domain ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit k)) real
  let coordinates (v : Expr) : MetaM (Array Expr) :=
    (Array.range k).mapM fun i ↦ return mkApp v (← index k i)
  let onVector (body : Array Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `v domain fun v ↦ do mkLambdaFVars #[v] (← body (← coordinates v))
  let conditions ← onVector fun v ↦ do
    mkListLit (mkSort .zero) (r.conditions.toList.map (·.replaceFVars ts v))
  let value ← onVector fun v ↦
    Tactic.RealExpression.vectorLiteral real (values.map (·.replaceFVars ts v))
  let (writer, unknowns) ← polynomialRing (mkNatLit m) m
  let functionsTerm := toExpr system.functions
  let polysTerm := toExpr (system.factors?.getD [])
  let holds ← KernelReadBack.decideByKernel "eliminate" (← mkEq
    (mkApp3 (mkConst ``functionsHold) (mkNatLit k) functionsTerm polysTerm) (mkConst ``Bool.true))
  let given ← KernelReadBack.decideByKernel "eliminate" (← mkEq
    (mkApp (mkConst ``Certificate.given) checked.term)
    (mkApp3 (mkConst ``graph) (mkNatLit k) functionsTerm polysTerm))
  let ys ← listTerm writer.ring unknowns
  let [h, hs, hg, hK] := checked.proofs.toList | throwError "internal error"
  let applied (e : Expr) : MetaM Expr := onVector fun v ↦ return mkAppN e v
  let proof ← withLocalDeclD `P writer.ring fun P ↦ do
    mkLambdaFVars #[P] <| mkAppN (mkConst ``forall_implies_aeval_eq_zero_iff)
      #[checked.term, mkNatLit k, mkNatLit m, h, hs, hg, functionsTerm, polysTerm, holds,
        ← mkEqRefl (mkNatLit m), given, checked.relationsTerm, hK, ys, ← mkEqRefl ys, conditions,
        value, ← applied first, ← applied second, ← applied third, P]
  return { writer, unknowns, domain, coordinates, conditions, value, proof }

/-- The value of a polynomial at some real numbers. -/
def evaluation (values : Array Expr) (polynomial : Expr) : MetaM Expr := do
  let real := mkConst ``Real
  let evaluation ← mkAppOptM ``MvPolynomial.aeval
    #[some (mkConst ``Rat), some real, none, none, none, none,
      some (← Tactic.RealExpression.vectorLiteral real values)]
  mkAppM ``DFunLike.coe #[evaluation, polynomial]

/-- The statement `body` for all values of the parameters, first for each of them as a variable of
its own and then for a vector, with a proof of the second from the first and conversely. -/
def curried (form : VectorForm) (body : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let ts := p.eliminated
  let body := p.reader.conditions.foldr (fun c acc ↦ .forallE `h c acc .default) body
  let curried ← mkForallFVars ts body
  let vector ← withLocalDeclD `v form.domain fun v ↦ do
    mkForallFVars #[v] (body.replaceFVars ts (← form.coordinates v))
  let forward ← withLocalDeclD `h curried fun h ↦ withLocalDeclD `v form.domain fun v ↦ do
    mkLambdaFVars #[h, v] (mkAppN h (← form.coordinates v))
  let backward ← withLocalDeclD `h vector fun h ↦ do
    mkLambdaFVars (#[h] ++ ts) (mkApp h (← Tactic.RealExpression.vectorLiteral (mkConst ``Real) ts))
  return (curried, vector, forward, backward)

/-- The theorem that the relations generate all polynomial relations between the functions of a
parametrized system. -/
def allRelations (functions : Array (Nat × Bool × Expr × Fraction)) : MetaM (Expr × Expr) := do
  let form ← vectorForm w p system factors checked functions
  let ring := form.writer.ring
  withLocalDeclD `P ring fun P ↦ do
    let vanishes ← mkEq (← evaluation (functions.map (·.2.2.1)) P) (← mkNumeral w.ring 0)
    let (curried, vector, forward, backward) ← curried p form vanishes
    let same := mkApp4 (mkConst ``Iff.intro) curried vector forward backward
    let set ← setTerm form.writer form.unknowns checked.relations
    let mut membership ← mkAppM ``Membership.mem #[← mkAppM ``Ideal.span #[set], P]
    let mut proof := mkAppN (mkConst ``Iff.trans)
      #[curried, vector, membership, same, form.proof.beta #[P]]
    if checked.relations.isEmpty then
      let isZero ← mkEq P (← mkNumeral ring 0)
      let zeroSpan ← mkAppOptM ``mem_span_zero_iff #[some ring, none, some P]
      proof := mkAppN (mkConst ``Iff.trans) #[curried, membership, isZero, proof, zeroSpan]
      membership := isZero
    let statement ← mkForallFVars #[P] (mkIff curried membership)
    return (statement, ← mkLambdaFVars #[P] proof)

/-- The theorem that the relations generate the elimination ideal of the system. -/
def eliminationIdeal : MetaM (Expr × Expr) := do
  let (k, m) := (checked.count, p.kept.size)
  let size ← mkAppM ``HAdd.hAdd #[mkNatLit k, mkNatLit m]
  let (writer, _) ← polynomialRing size 0
  let (_, literals) ← polynomialRing (mkNatLit (k + m)) (k + m)
  let (keptWriter, keptVars) ← polynomialRing (mkNatLit m) m
  let xs ← listTerm writer.ring literals
  let ys ← listTerm keptWriter.ring keptVars
  let [h, hs, hg, hK] := checked.proofs.toList | throwError "internal error"
  let proof := mkAppN (mkConst ``Certificate.comap_span_writtenSet)
    #[checked.term, mkNatLit k, mkNatLit m, h, hs, hg, checked.relationsTerm, hK, xs,
      ← mkEqRefl xs, ys, ← mkEqRefl ys]
  let some (_, comap, _) := (← instantiateMVars (← inferType proof)).eq?
    | throwError "internal error"
  let ideal ← mkAppM ``Ideal.span #[← setTerm writer literals system.given]
  let comap := mkApp comap.appFn! ideal
  let statement ← mkEq comap
    (← mkAppM ``Ideal.span #[← setTerm keptWriter keptVars checked.relations])
  return (statement, proof)

/-! ## The command -/

/-- The equations `a = b` and the conditions `a ≠ b` of a conjunction. -/
partial def conjunctsOf (command : String) (stx : TSyntax `term) :
    CommandElabM (Array (Bool × TSyntax `term × TSyntax `term)) := do
  match stx with
  | `(($inner:term)) => conjunctsOf command inner
  | `($a ∧ $b) => return (← conjunctsOf command a) ++ (← conjunctsOf command b)
  | `($a = $b) => return #[(true, a, b)]
  | `($a ≠ $b) => return #[(false, a, b)]
  | _ => throwErrorAt stx "{command}: {surfaceText stx} is not an equation. The input consists of \
      equations a = b and conditions a ≠ b"

/-- Elaborate a term over the local variables of its names. -/
def realTerm (stx : TSyntax `term) : TermElabM Expr := do
  let reified ← parseWithLeading stx []
  let term ← reified.inputTerm fun i ↦ mkIdent (reified.names.get i)
  let value ← Term.elabTermEnsuringType term (some (mkConst ``Real))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- Run `#cas [eliminate t, …] system`. -/
def logEliminate (ref : Syntax) (variableIds : Array (TSyntax `ident))
    (input : TSyntax `term) : CommandElabM Unit := do
  let parts ← conjunctsOf "eliminate" input
  let mut names : List Name := []
  for (_, a, b) in parts do
    for side in [a, b] do
      names := (names ++ (← parseWithLeading side []).names).eraseDups
  let eliminated := (← declareVariables "eliminate" variableIds).toList
  for x in variableIds do
    unless names.contains x.getId.eraseMacroScopes do
      throwErrorAt x "eliminate: {x} does not occur in the system"
  let kept := names.filter (!eliminated.contains ·)
  if kept.isEmpty then
    throwErrorAt ref "eliminate: every variable of the system is eliminated"
  unless parts.any (·.1) do throwErrorAt input "eliminate: the system has no equation"
  let shown := (kept.map renderName).toArray
  let real := mkConst ``Real
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let declarations := (eliminated ++ kept).toArray.map fun name ↦
      (name, fun _ ↦ (pure real : TermElabM Expr))
    withLocalDeclsD declarations fun locals ↦ do
      let sides (equation : Bool) := (parts.filter (·.1 == equation)).mapM fun (_, a, b) ↦
        return (← realTerm a, ← realTerm b)
      let equations ← sides true
      let k := eliminated.length
      let problem ← try
          Problem.of (locals.extract 0 k) (locals.extract k locals.size) equations (← sides false)
        catch error => throwErrorAt input "eliminate: {error.toMessageData}"
      let (system, factors) := problem.system
      let count := problem.count + if system.factors?.isSome then 1 else 0
      let checked ← try check system count problem.kept.size
        catch error => throwErrorAt input "eliminate: {error.toMessageData}"
      let w ← Writer.of real
      let relations := checked.relations.map ofTerms
      let text := " ∧ ".intercalate (relations.map fun p ↦ s!"{Ideal.renderPoly shown p} = 0")
      let conditions ← problem.reader.conditions.toList.mapM fun c ↦ renderProp c
      let without := s!"without {renderNames eliminated}"
      let consequence : Array UncheckedExplanationStep ← if relations.isEmpty then pure #[] else do
        let (proposition, proof) ← consequences w problem system factors checked
        pure #[{ label := "Every solution satisfies the output", proposition, proof
                 theoremName? := some ``Certificate.written_kept_eq_zero }]
      let (output, outputType, all) ← match problem.functions? with
        | some functions => do
            let (proposition, proof) ← allRelations w problem system factors checked functions
            let step : UncheckedExplanationStep := {
              label := "All polynomial relations", proposition, proof
              theoremName? := some ``forall_implies_aeval_eq_zero_iff }
            pure (if relations.isEmpty then
                ("none" ++ (if kept.length == 1 then "" else
                  s!": {renderNames kept} are algebraically independent"),
                  "polynomial relations with rational coefficients", step)
              else (text, "generators of all polynomial relations", step))
        | none => do
            let (proposition, proof) ← eliminationIdeal problem system checked
            let step : UncheckedExplanationStep := {
              label := "Elimination ideal", proposition, proof
              theoremName? := some ``Certificate.comap_span_writtenSet }
            pure (if relations.isEmpty then
                ("none", s!"generators of the elimination ideal {without}", step)
              else if checked.isUnit then
                ("no solution", "the ideal of the system contains 1", step)
              else (text, s!"generators of the elimination ideal {without}", step))
      let report ← Ideal.withMvPolynomialNames do evidenceReportMessage (#[all] ++ consequence)
      let summary : ReportSummary := {
        domain := s!"{renderNames (eliminated ++ kept)} ∈ ℝ"
        input := surfaceText (LinearAlgebra.unparen input)
        inputType := if problem.functions?.isSome then
          s!"{renderNames kept} as {if kept.length == 1 then "a function" else "functions"} of \
            {renderNames eliminated}"
          else "system of equations"
        output, outputType
        conditions? := if conditions.isEmpty then none else some (", ".intercalate conditions) }
      let search := m!"{checked.certificate.polys.length} polynomials in the derivation, \
        {checked.certificate.basis.length} in the lexicographic Gröbner basis, \
        {relations.length} of them {without}"
      return (if h : 0 < consequence.size then some consequence[0].proposition else none, summary,
        #[computationNode "Gröbner basis" #[search], report])
  Ideal.logIdealReport ref summary details
  offerExample statement

end CAS.Command.Eliminate

namespace CAS.Command

open Lean Elab Command

/-- `#cas [eliminate t, s] (x = f ∧ y = g ∧ …)` eliminates the listed real variables from a system
of equations between rational functions and gives equations `p = 0` for the other variables. A part
`a ≠ b` of the conjunction is a condition.

## Theorem
When the system gives each of the other variables as a function of the listed ones, as in
`x = f ∧ y = g`, the report proves that the printed polynomials generate all relations: for every
`P : MvPolynomial (Fin m) ℚ`,
`(∀ t s : ℝ, conditions → aeval ![f, g, …] P = 0) ↔ P ∈ Ideal.span {p₁, …, pₖ}`, where the other
variables are `X 0`, `X 1`, … in the order of the domain line. When there is no relation, `P = 0`
stands in place of the membership. The theorem used is
`CAS.Polynomial.IntegerPoint.forall_implies_aeval_eq_zero_iff`.

For every other system the report proves that the printed polynomials generate the elimination
ideal, the intersection of the ideal of the system with the polynomials in the other variables
(`CAS.Polynomial.IntegerPoint.Certificate.comap_span_writtenSet`).

In both cases it proves
`∀ t s x y …, conditions → x = f → y = g → … → p₁ = 0 ∧ … ∧ pₖ = 0`, with `False` in place of the
equations for a system without a solution. The kernel checks one certificate for these theorems.

## Conditions and limits
Both sides of the equations are rational functions with rational coefficients of the variables, and
of `sin e` and `cos e` for arguments `e` whose variables are all eliminated and occur in no other
argument. A divisor that is not a nonzero number, and that `positivity` does not prove to be
nonzero, becomes a condition, printed under `Conditions`. The elimination ideal contains what
follows from the equations by algebra. The real solutions of a system that is not given by functions
may satisfy more equations: `x^2 + t^2 = 0` implies `x = 0`, and its elimination ideal without `t`
is zero. A solution of the printed equations need not extend to one of the system, also when the
system is given by functions: `x = (1 - t^2)/(1 + t^2) ∧ y = 2*t/(1 + t^2)` misses the point
`(-1, 0)` of the circle. The search stops after 400 polynomials or 4000 pairs.

## Options
None.

## Examples
```lean
#cas [eliminate t] (x = t^2 ∧ y = t^3)
```
```output
Output (generators of all polynomial relations): x^3 - y^2 = 0
```
```lean
#cas [eliminate x, y] (x + y = s ∧ x*y = p ∧ x^2 + y^2 = q)
```
```output
Output (generators of all polynomial relations): s^2 - 2*p - q = 0
```
```lean
#cas [eliminate θ] (x = r * cos θ ∧ y = r * sin θ)
```
```output
Output (generators of the elimination ideal without θ): x^2 - r^2 + y^2 = 0
```

## In a proof
```lean
theorem eliminate_circle (t x y : ℝ) (hx : x = 2 * t / (1 + t ^ 2))
    (hy : y = (1 - t ^ 2) / (1 + t ^ 2)) : x ^ 2 + y ^ 2 = 1 := by
  cas
```
`cas` proves an equation between the other variables from the equations of the system, and the first
theorem for any generators of the same ideal:
```lean
open MvPolynomial in
theorem eliminate_cusp (P : MvPolynomial (Fin 2) ℚ) :
    (∀ t : ℝ, aeval ![t ^ 2, t ^ 3] P = 0) ↔ P ∈ Ideal.span {X 1 ^ 2 - X 0 ^ 3} := by
  cas
```

## See also
Mathematica `Eliminate`, Sage `elimination_ideal`. The modes `groebner` for a basis with all
variables, `express` for one function in terms of others, and `solve`.

## Possible issues
```lean
#cas [eliminate t] (x = exp t ∧ y = t)
```
```output
eliminate: exp(t) is not a rational function with rational coefficients of the variables and of
sines and cosines
```
```lean
#cas [eliminate t] (x = sin t ∧ y = cos (2*t))
```
```output
eliminate: t occurs in the arguments of two different sines or cosines. Write them in terms of one
angle, such as sin (2*t) = 2 * sin t * cos t
```
-/
syntax (name := casEliminateCommand) "#cas" "[" &"eliminate" ident,+ "]" term : command

elab_rules : command
  | `(#cas [eliminate $xs:ident,*] $system:term) => do
      Eliminate.logEliminate (← getRef) xs.getElems system

end CAS.Command
