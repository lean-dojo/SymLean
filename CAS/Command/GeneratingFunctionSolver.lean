/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.GeneratingFunction
public import CAS.Command.DefiniteSumSolver
public import CAS.Command.GeneratingFunctionSearch
public import CAS.Command.RationalIdentity
public meta import CAS.Command.DefiniteSumSolver
public meta import CAS.Command.GeneratingFunctionSearch
public meta import CAS.Command.RationalIdentity

/-!
# Generating functions with proofs

`solve` finds the generating function `f(x) = ∑ a(n) x ^ n` of a sequence that is given by a real
expression in `n`, with the conditions on `x` and the parameters that the proof needs, and proves
`HasSum (fun n ↦ a n * x ^ n) (f x)`. The search (`splitTerm`) writes the sequence as a sum of
combinations of basic sequences. The proof has three kinds of equations for all `n`: the recurrence
of each basic sequence, the first values that cancel, and the sum of the parts. Each of them is an
identity between hypergeometric terms, checked by the kernel from an index on
(`Term.sumVanishes`), and its first cases are checked one by one.
-/

@[expose] public section

namespace CAS.GeneratingFunction

open CAS.ClosedForm

/-- An equation from the check that the terms of the difference of its sides have the sum `0`. -/
theorem eq_of_sumVanishes {N : ℕ} {facts : List (Bound N)} {ts : List (Term N)}
    {groups : List (List (Factor N) × List ℕ)} {poles : Bool} {l r : ℝ} {x : Fin N → ℝ}
    (h : Term.sumVanishes facts (ts.map (Term.reduce poles facts)) groups = true)
    (hx : ∀ f ∈ facts, f.Holds x) (value : l - r = Term.evalSum x ts) : l = r := by
  have same : Term.evalSum x (ts.map (Term.reduce poles facts)) = Term.evalSum x ts := by
    simp only [Term.evalSum, List.map_map, Function.comp_def, Term.eval_reduce poles hx]
  rw [Term.sum_eval_eq_zero_of_sumVanishes h hx] at same
  exact sub_eq_zero.mp (value.trans same.symm)

/-- A series with its value replaced by an equal one. -/
theorem hasSum_of_eq {f : ℕ → ℝ} {v w : ℝ} (h : HasSum f v) (hw : v = w) : HasSum f w := hw ▸ h

/-- A series whose terms are equal to those of another one times `x ^ n`. -/
theorem hasSum_of_forall_eq {a b : ℕ → ℝ} {x v : ℝ} (h : HasSum (fun n ↦ b n * x ^ n) v)
    (hab : ∀ n, a n = b n) : HasSum (fun n ↦ a n * x ^ n) v := by
  simpa only [hab] using h

/-- The sum of two power series. -/
theorem hasSum_add {a b : ℕ → ℝ} {x v w : ℝ} (ha : HasSum (fun n ↦ a n * x ^ n) v)
    (hb : HasSum (fun n ↦ b n * x ^ n) w) :
    HasSum (fun n ↦ (a n + b n) * x ^ n) (v + w) := by
  simpa only [add_mul] using ha.add hb

/-- A multiple `c` of a function with `c = 1`. -/
theorem mul_eq_of_eq_one {c e : ℝ} (h : c = 1) : c * e = e := by rw [h, one_mul]

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse CAS.ClosedForm CAS.Tactic
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping
open CAS.Command.Stability (prove?)
open CAS.Elaboration.RealExpression (realNumeral realNatCast)

/-! ## Equations for all `n` -/

/-- A continuation with a variable `n` and a proof of `0 ≤ n`. -/
private def withIndex {α : Type} (action : (n hn : Lean.Expr) → MetaM α) : MetaM α :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    withLocalDeclD `hn (← mkAppM ``LE.le #[mkNatLit 0, n]) fun hn ↦ action n hn

/-- Prove `l(n) = r(n)` for a variable `n`, by the check of the hypergeometric terms of the
difference. The sides are functions `ℕ → ℝ`. The result is a proof of `∀ n, l n = r n`. -/
def proveIdentity (setting : Setting) (l r : Lean.Expr) : MetaM Lean.Expr := do
  let nat := mkConst ``Nat
  let difference ← withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (← mkAppM ``HSub.hSub #[l.beta #[n], r.beta #[n]])
  let (terms, value) ← setting.readFunction 0 difference
  withIndex fun n hn ↦ do
    let frame ← setting.firstFrame 0 n hn
    let facts := setting.facts ++ [Telescoper.start 0]
    let groups ← runSearch (certificate facts terms)
    let quoted ← quoteTerms terms
    let reduced ← mkAppM ``List.map #[← mkAppM ``Term.reduce #[toExpr true, frame.quotedFacts],
      quoted]
    let check ← KernelReadBack.decideByKernel "generatingFunction" (← mkEq
      (← mkAppM ``Term.sumVanishes #[frame.quotedFacts, reduced, ← quoteGroups groups])
      (mkConst ``Bool.true))
    let value := mkApp2 value n hn
    let value ← mkExpectedTypeHint value (← mkEq (difference.beta #[n])
      (← mkAppM ``Term.evalSum #[frame.point, quoted]))
    let proof ← mkAppM ``CAS.GeneratingFunction.eq_of_sumVanishes #[check, frame.factsProof, value]
    let proof := proof.replaceFVar hn (← mkAppM ``Nat.zero_le #[n])
    mkLambdaFVars #[n] (← mkExpectedTypeHint proof (← mkEq (l.beta #[n]) (r.beta #[n])))

/-- Prove an equation between two numbers, by the check of hypergeometric terms or by
evaluation. -/
def proveValue (setting : Setting) (l r : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← mkEq l r
  let evaluated? ← prove? goal (← `(tactic|
    (norm_num [Nat.choose, Nat.factorial, Nat.centralBinom] <;> ring)))
  if let some proof := evaluated? then return proof
  let nat := mkConst ``Nat
  let saved ← saveState
  try
    return mkApp (← proveIdentity setting (.lam `n nat l .default) (.lam `n nat r .default))
      (mkNatLit 0)
  catch _ =>
    saved.restore
    throwError "the equation{indentExpr goal}\nis not confirmed"

/-- An index `n + offset` with a variable `n`, or the number `offset`. -/
def index (n? : Option Lean.Expr) (offset : ℕ) : MetaM Lean.Expr :=
  match n? with
  | none => return mkNatLit offset
  | some n => if offset = 0 then return n else mkAppM ``HAdd.hAdd #[n, mkNatLit offset]

/-- A proof of `∀ n, statement n` from the statement at `n + start` and the first cases. -/
def fromCases (statement : Lean.Expr) (start : ℕ)
    (general : (n : Lean.Expr) → MetaM Lean.Expr) (value : ℕ → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  let nat := mkConst ``Nat
  let shifted (offset : ℕ) : MetaM Lean.Expr := withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (statement.beta #[← index (some n) offset])
  let mut proof ← withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (← mkExpectedTypeHint (← general n) ((← shifted start).beta #[n]))
  for offset in (List.range start).reverse do
    let motive ← shifted offset
    let zero ← mkExpectedTypeHint (← value offset) (motive.beta #[mkNatLit 0])
    let next ← withLocalDeclD `n nat fun n ↦ do
      mkLambdaFVars #[n] (← mkExpectedTypeHint (mkApp proof n)
        (motive.beta #[← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]]))
    proof ← mkAppOptM ``CAS.GeneratingFunction.forall_of_zero_of_succ #[motive, zero, next]
  return proof

/-- Prove `∀ n, statement n`, an equation for every `n`. The function `sides` gives its two sides
at an index `n + offset`, or at the number `offset`, in a form that unfolds to them. From `start` on
the sides are compared as hypergeometric terms, and the first cases are proved one by one. -/
def proveForall (setting : Setting) (statement : Lean.Expr) (start : ℕ)
    (sides : (n? : Option Lean.Expr) → (offset : ℕ) → MetaM (Lean.Expr × Lean.Expr)) :
    MetaM Lean.Expr := do
  let (l, r) ← withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let (l, r) ← sides (some n) start
    return (← mkLambdaFVars #[n] l, ← mkLambdaFVars #[n] r)
  let general ← proveIdentity setting l r
  fromCases statement start (fun n ↦ return .app general n) fun k ↦ do
    let (l, r) ← sides none k
    proveValue setting l r

/-! ## Basic sequences -/

/-- The data of a problem. -/
structure Context where
  /-- The function `fun n : ℕ ↦ a n`. -/
  sequence : Lean.Expr
  /-- The variable `x`. -/
  point : Lean.Expr
  /-- The parameters with the facts about them. -/
  setting : Setting

/-- The number of coordinates: `n`, `x` and the parameters. -/
abbrev Context.dimension (context : Context) : ℕ := context.setting.m + 2

/-- The real terms of the coordinates `n`, `x` and the parameters. -/
def Context.values (context : Context) (n : Lean.Expr) : MetaM Coordinates := do
  let c ← context.setting.coordinates n
  return { c with values := c.values.set! 1 context.point }

/-- A polynomial in `x` and the parameters as a real term. -/
def Context.term (context : Context) (p : MvPoly context.dimension) : MetaM Lean.Expr := do
  factoredTerm (← context.values (mkConst ``Nat.zero)) p

/-- The natural number that an affine form in natural parameters is, as a term. -/
def Context.natural? (context : Context) (L : Affine context.dimension) :
    MetaM (Option Lean.Expr) := do
  (← context.values (mkConst ``Nat.zero)).natural? L

/-- Whether an exponent `-τ` has one of the forms that the proofs treat: with natural parameters
either `τ` or `-τ` is natural. -/
def Context.admissible (context : Context) (τ : Affine context.dimension) : Bool :=
  let coefficients := (List.finRange context.dimension).map τ.coeff
  if coefficients.all (· = 0) then τ.const.den ≠ 1 || 1 ≤ τ.const
  else (τ.const :: coefficients).all (fun q ↦ q.den = 1 && 0 ≤ q) ||
    (τ.const :: coefficients).all (fun q ↦ q.den = 1 && q ≤ 0)

/-- A basic sequence `c` with its generating function at `y`. -/
structure Basic where
  /-- The function `fun n ↦ c n`. -/
  sequence : Lean.Expr
  /-- The first index from which on the terms of `c` are hypergeometric. -/
  start : ℕ
  /-- The value of the generating function. -/
  value : Lean.Expr
  /-- The proof of `HasSum (fun n ↦ c n * y ^ n) value`. -/
  proof : Lean.Expr

/-- The first hypothesis of the theorem `rule`, applied to `arguments`, as a function of `n` that
gives an equation. -/
private def recurrenceOf (rule : Lean.Expr) : MetaM Lean.Expr := do
  let .forallE _ domain _ _ ← whnf (← inferType rule) | throwError "internal error"
  let .forallE name nat body _ := domain | throwError "internal error"
  return .lam name nat body .default

/-- Prove an equation for every `n` whose sides are read as they are. -/
def proveRecurrence (setting : Setting) (statement : Lean.Expr) : MetaM Lean.Expr := do
  let mut error? := none
  for start in [0:7] do
    let saved ← saveState
    try
      return ← proveForall setting statement start fun n? offset ↦ do
        let equation ← Core.betaReduce (statement.beta #[← index n? offset])
        let some (_, l, r) := equation.eq? | throwError "internal error"
        return (l, r)
    catch error =>
      saved.restore
      error? := error? <|> some error
  throw (error?.getD (.error .missing "internal error"))

/-- The basic sequence of a part with its generating function at `y`. The generating function is a
function of `exp y` or of `1 - y`, and `base` is a short form of `y` or of `1 - y`, by the proof
`sameBase`. A proof of `|y| < 1` is needed for some of them. -/
def Context.basic (context : Context) (kind : Kind context.dimension) (y base sameBase : Lean.Expr)
    (small? : Option Lean.Expr) : MetaM Basic := do
  let setting := context.setting
  let nat := mkConst ``Nat
  let small : MetaM Lean.Expr := do
    let some small := small? | throwError "internal error"
    return small
  let one ← realNumeral 1
  let long ← match kind with
    | .exponential => pure y
    | _ => mkAppM ``HSub.hSub #[one, y]
  -- Write the generating function with `base`.
  let rebase (value proof : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let motive ← withLocalDeclD `b (mkConst ``Real) fun b ↦ do
      let value := value.replace fun e ↦ if e == long then some b else none
      mkLambdaFVars #[b] value
    return (motive.beta #[base], ← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq
      #[proof, ← mkCongrArg motive sameBase])
  if let .logarithm := kind then
    let proof ← mkAppM ``CAS.GeneratingFunction.hasSum_log #[← small]
    let sequence ← withLocalDeclD `n nat fun n ↦ do
      mkLambdaFVars #[n] (← mkAppM ``Inv.inv #[← realNatCast n])
    let value := (← instantiateMVars (← inferType proof)).getAppArgs[5]!
    let (value, proof) ← rebase value proof
    return { sequence, start := 1, value, proof }
  let sequence ← withLocalDeclD `n nat fun n ↦ do
    let c ← context.values n
    let n' : Affine context.dimension := .coord 0
    let tops := match kind with
      | .power τ => [n'.add τ]
      | _ => []
    let some term ← productTerm? 0 c 0 pOne tops [n'.addConst 1] pOne pOne
      | throwError "the coefficients of the powers of 1 - y with this exponent have no expression \
          in factorials, binomial coefficients and powers"
    mkLambdaFVars #[n] term
  let (rule, arguments) ← match kind with
    | .power τ => do
        let numeric := (List.finRange context.dimension).all (τ.coeff · = 0)
        if numeric && τ.const.den ≠ 1 then
          unless τ.const.den = 2 do
            throwError "the exponent of the power is not a half-integer"
          let k := τ.const - 1 / 2
          if 0 ≤ k then pure (``CAS.GeneratingFunction.hasSum_sqrt_inv, mkNatLit k.num.toNat)
          else pure (``CAS.GeneratingFunction.hasSum_sqrt, mkNatLit (-k - 1).num.toNat)
        else if let some m ← context.natural? τ then
          pure (``CAS.GeneratingFunction.hasSum_natPow_inv, m)
        else if let some m ← context.natural? (τ.smul (-1)) then
          pure (``CAS.GeneratingFunction.hasSum_natPow, m)
        else throwError "internal error"
    | _ => pure (``CAS.GeneratingFunction.hasSum_exp, mkNatLit 0)
  let partially ← match kind with
    | .power _ => mkAppOptM rule #[sequence, arguments]
    | _ => mkAppOptM rule #[sequence]
  let recurrence ← proveRecurrence setting (← recurrenceOf partially)
  let last ← if rule == ``CAS.GeneratingFunction.hasSum_natPow ||
      rule == ``CAS.GeneratingFunction.hasSum_exp then pure y else small
  let proof ← mkAppM' (mkApp partially recurrence) #[last]
  let value := (← instantiateMVars (← inferType proof)).getAppArgs[5]!
  let (``HMul.hMul, #[_, _, _, _, first, value]) := value.getAppFnArgs
    | throwError "internal error"
  let first ← proveValue setting (← Core.betaReduce first) one
  let proof ← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq
    #[proof, ← mkAppOptM ``CAS.GeneratingFunction.mul_eq_of_eq_one #[none, value, first]]
  let (value, proof) ← rebase value proof
  return { sequence, start := 0, value, proof }

/-! ## The value -/

/-- A numeral as a factor, and none for `1`. -/
def numeralFactor (q : ℕ) : MetaM (Array Lean.Expr) := do
  if q = 1 then return #[] else return #[← realNumeral q]

/-- A sum of terms with the lowest powers of `x` first. -/
def Context.ascending (context : Context) (p : MvPoly context.dimension) : MetaM Lean.Expr := do
  let c ← context.values (mkConst ``Nat.zero)
  let order (t : ℚ × (Fin context.dimension → ℕ)) : ℕ := t.2 1
  let sorted := (mvNormalize p).mergeSort fun s t ↦ order s ≤ order t
  -- A monomial, with the parameters that are reciprocals in the denominator.
  let term (t : ℚ × (Fin context.dimension → ℕ)) : MetaM Lean.Expr := do
    let mut result : Quotient := {
      top := ← numeralFactor t.1.num.natAbs
      bottom := ← numeralFactor t.1.den }
    for i in (List.finRange context.dimension).rotateLeft 1 |>.rotateLeft 1 do
      unless t.2 i = 0 do result ← result.pushPower c (pAffine (.coord i), t.2 i)
    result.toTerm
  match sorted with
  | [] => realNumeral 0
  | first :: rest => do
      let start ← term first
      let start ← if first.1 < 0 then mkAppM ``Neg.neg #[start] else pure start
      rest.foldlM (init := start) fun sum t ↦ do
        mkAppM (if t.1 < 0 then ``HSub.hSub else ``HAdd.hAdd) #[sum, ← term t]

/-- A product of real terms with a rational constant and polynomials. -/
structure Product (N : ℕ) where
  /-- The rational factor. -/
  scale : ℚ := 1
  /-- The polynomials of the numerator with their exponents. -/
  top : List (MvPoly N × ℕ) := []
  /-- The polynomials of the denominator with their exponents. -/
  bottom : List (MvPoly N × ℕ) := []
  /-- The other factors of the numerator. -/
  topTerms : Array Lean.Expr := #[]
  /-- The other factors of the denominator. -/
  bottomTerms : Array Lean.Expr := #[]

/-- The factors of a polynomial, each with a positive coefficient at the lowest power of `x`. -/
def factors {N : ℕ} [NeZero N] (p : MvPoly N) : ℚ × List (MvPoly N × ℕ) :=
  let (constant, list) := factored p
  list.foldl (init := (constant, [])) fun (constant, list) (q, k) ↦
    let order := Multivariate.degreeIn 1 q
    let lowest := ((List.range (order + 1)).map fun d ↦ Multivariate.coefficientIn 1 d q).find?
      (!·.isEmpty)
    let negative := (lowest.bind (·.head?)).any (·.1 < 0)
    if negative then (constant * (-1) ^ k, list ++ [(storeExponents (mvNeg q), k)])
    else (constant, list ++ [(q, k)])

/-- The product as a real term. The result is a negation when the constant is negative. -/
def Context.product (context : Context) (product : Product context.dimension) :
    MetaM Lean.Expr := do
  let power (factor : MvPoly context.dimension × ℕ) : MetaM Lean.Expr := do
    realPower (← context.ascending factor.1) factor.2
  -- The factors without `x` come first, then the powers of `x`.
  let place (factor : MvPoly context.dimension × ℕ) : ℕ :=
    if factor.1.all (·.2 1 = 0) then 0 else if factor.1.length = 1 then 1 else 2
  let sorted (factors : List (MvPoly context.dimension × ℕ)) :=
    (factors.mergeSort fun a b ↦ place a ≤ place b).toArray
  let quotient : Quotient := {
    top := (← numeralFactor product.scale.num.natAbs) ++ (← (sorted product.top).mapM power) ++
      product.topTerms
    bottom := (← numeralFactor product.scale.den) ++ (← (sorted product.bottom).mapM power) ++
      product.bottomTerms }
  let term ← quotient.toTerm
  if product.scale < 0 then mkAppM ``Neg.neg #[term] else return term

/-- The value of a basic generating function as factors of a product, where `base` is `y` for the
exponential function and `1 - y` for the others. -/
def Context.basicFactors (context : Context) (kind : Kind context.dimension) (base : Lean.Expr)
    (basePolynomial : MvPoly context.dimension) :
    MetaM (Product context.dimension) := do
  match kind with
  | .exponential => return { topTerms := #[← mkAppM ``Real.exp #[base]] }
  | .logarithm => return { scale := -1, topTerms := #[← mkAppM ``Real.log #[base]] }
  | .power τ =>
      let root := mkAppM ``Real.sqrt #[base]
      let some k := τ.integer? | do
        if let some m ← context.natural? τ then
          return { bottomTerms := #[← mkAppM ``HPow.hPow #[base, m]] }
        if let some m ← context.natural? (τ.smul (-1)) then
          return { topTerms := #[← mkAppM ``HPow.hPow #[base, m]] }
        let k := τ.const - 1 / 2
        if 0 ≤ k then
          return { bottom := if k = 0 then [] else [(basePolynomial, k.num.toNat)]
                   bottomTerms := #[← root] }
        let k := (-k - 1).num.toNat
        return { top := if k = 0 then [] else [(basePolynomial, k)], topTerms := #[← root] }
      return { bottom := [(basePolynomial, k.toNat)] }

/-- The polynomial `∑ pᵢ yⁱ` for `y = rate * x`. -/
def substituteRate {N : ℕ} [NeZero N] (rate : MvPoly N) (ps : List (MvPoly N)) : MvPoly N :=
  let y := pMul rate (Multivariate.shiftIn 1 1 pOne)
  ps.foldr (fun p sum ↦ pAdd p (pMul y sum)) []

/-- The generating function `(P(y) e + Q(y)) / y ^ j` of a part in a short form. -/
def Context.partValue (context : Context) (part : Part context.dimension) (base : Lean.Expr) :
    MetaM Lean.Expr := do
  let line := pMul part.rate (Multivariate.shiftIn 1 1 pOne)
  let e ← context.basicFactors part.kind base (pSub pOne line)
  let left := substituteRate part.rate part.left
  let right := substituteRate part.rate part.right
  let power := pProd (List.replicate part.shift line)
  let g := pGcd [left, right, power]
  let reduce (p : MvPoly context.dimension) := storeExponents
    ((Multivariate.exactQuotient? p g).getD p)
  let (left, right, power) := (reduce left, reduce right, reduce power)
  let (scale, divisors) := factors power
  if right.isEmpty then
    let (constant, tops) := factors left
    return ← context.product { e with
      scale := e.scale * constant / scale, top := tops ++ e.top, bottom := divisors ++ e.bottom }
  let content := rationalContent [left, right]
  let (constant, tops) := factors (Sparse.scale content⁻¹ left)
  let first ← context.product { e with scale := e.scale * constant, top := tops ++ e.top }
  let (constant, tops) := factors (Sparse.scale content⁻¹ right)
  let second ← if tops.length ≤ 1 && constant.den = 1 then
      let sum ← context.ascending (Sparse.scale content⁻¹ right)
      pure sum
    else context.product { scale := constant, top := tops }
  let sum ← sumTerms #[second, first]
  let ratio := content / scale
  context.product { scale := ratio, bottom := divisors, topTerms := #[sum] }

/-- The sum of the generating functions: one fraction for all rational functions with rational
coefficients, and the others as they are. -/
def Context.totalValue (context : Context) (parts : List (Part context.dimension × Lean.Expr))
    (correction : MvPoly context.dimension) : MetaM Lean.Expr := do
  let numeric (p : MvPoly context.dimension) : Bool := p.all fun (_, e) ↦
    (List.finRange context.dimension).all fun i ↦ i = 1 || e i = 0
  let mut fraction : Fraction context.dimension := (correction, pOne)
  let mut others := #[]
  let count := parts.length + if correction.isEmpty then 0 else 1
  for (part, value) in parts do
    let polynomial := substituteRate part.rate part.left
    if let .power τ := part.kind then
      if let some k := τ.integer? then
        if 1 < count && numeric polynomial && numeric part.rate then
          let base := pSub pOne (pMul part.rate (Multivariate.shiftIn 1 1 pOne))
          let d := pProd (List.replicate k.toNat base)
          fraction := (pAdd (pMul fraction.1 d) (pMul polynomial fraction.2), pMul fraction.2 d)
          continue
    others := others.push value
  unless fraction.1.isEmpty do
    let g := pGcd [fraction.1, fraction.2]
    let reduce (p : MvPoly context.dimension) := storeExponents
      ((Multivariate.exactQuotient? p g).getD p)
    let (constant, tops) := factors (reduce fraction.1)
    let (scale, bottoms) := factors (reduce fraction.2)
    let term ← if bottoms.isEmpty then
        context.ascending (Sparse.scale scale⁻¹ (reduce fraction.1))
      else context.product { scale := constant / scale, top := tops, bottom := bottoms }
    others := #[term] ++ others
  sumTerms others

/-! ## The proof -/

/-- The first values of an expression without `n`, with the convention `a / 0 = 0`. -/
partial def valueOf? (context : Context) (e : Lean.Expr) :
    MetaM (Option (MvPoly context.dimension)) := do
  let e := e.consumeMData
  let binary (a b : Lean.Expr) (f : MvPoly context.dimension → MvPoly context.dimension →
      Option (MvPoly context.dimension)) : MetaM (Option (MvPoly context.dimension)) := do
    let some a ← valueOf? context a | return none
    let some b ← valueOf? context b | return none
    return f a b
  for h : i in [0:context.setting.parameters.size] do
    if context.setting.parameters[i].value == e then
      return some (pAffine (.coord (Fin.ofNat _ (i + 2))))
  if let some c := e.nat? then return some (constant c)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => binary a b fun p q ↦ some (pAdd p q)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => binary a b fun p q ↦ some (pSub p q)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => binary a b fun p q ↦ some (pMul p q)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      if let some p ← binary a b divide then return some p
      let some p ← valueOf? context a | return none
      return (← reciprocal? b).map (pMul p)
  | (``Inv.inv, #[_, _, a]) => reciprocal? a
  | (``Neg.neg, #[_, _, a]) => return (← valueOf? context a).map (storeExponents ∘ mvNeg)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      let some k ← natural? k | return none
      if k = 0 then return some pOne
      return (← valueOf? context a).map fun p ↦ pProd (List.replicate k p)
  | (``Nat.cast, #[_, _, k]) =>
      if let some k ← natural? k then return some (constant k)
      let (terms, _) ← context.setting.readFunction 0 (.lam `n (mkConst ``Nat) e .default)
      let .ok (some (p, q)) ← (fraction? context.setting.facts terms).run | return none
      return divide p q
  | _ => return none
where
  /-- The quotient when it is a polynomial. -/
  divide (p q : MvPoly context.dimension) : Option (MvPoly context.dimension) :=
    if q.isEmpty then some [] else (Multivariate.exactQuotient? p q).map storeExponents
  /-- The value of `e⁻¹`, where the reciprocals of the factors can be parameters. -/
  reciprocal? (e : Lean.Expr) : MetaM (Option (MvPoly context.dimension)) := do
    let e := e.consumeMData
    for h : i in [0:context.setting.parameters.size] do
      if let (``Inv.inv, #[_, _, a]) := context.setting.parameters[i].value.getAppFnArgs then
        if a == e then return some (pAffine (.coord (Fin.ofNat _ (i + 2))))
    match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
        let some p ← reciprocal? a | return none
        return (← reciprocal? b).map (pMul p)
    | (``HPow.hPow, #[_, _, _, _, a, k]) =>
        let some k ← natural? k | return none
        if k = 0 then return some pOne
        return (← reciprocal? a).map fun p ↦ pProd (List.replicate k p)
    | _ => return (← valueOf? context e).bind (divide pOne)
  /-- The value of a natural number without variables. -/
  natural? (k : Lean.Expr) : MetaM (Option ℕ) := do
    if k.hasFVar then return none
    let k ← withTransparency .all <| whnf (← instantiateMVars k)
    return k.rawNatLit? <|> k.nat?

/-- The terms `P₀ c(k) + (P₁ c(k - 1) + ⋯)` to which `convolve P c k` unfolds at `k = n + offset`,
where `offset` is at least the length of `P` when there is a variable `n`. -/
def unfoldConvolution (c : Lean.Expr) (n? : Option Lean.Expr) :
    List Lean.Expr → ℕ → MetaM Lean.Expr
  | [], _ => realNumeral 0
  | p :: ps, offset => do
      let first ← mkAppM ``HMul.hMul #[p, c.beta #[← index n? offset]]
      if offset = 0 then return first
      mkAppM ``HAdd.hAdd #[first, ← unfoldConvolution c n? ps (offset - 1)]

/-- The value `p₀ + y (p₁ + y (⋯ + y 0))` to which `horner` unfolds. -/
def unfoldHorner (y : Lean.Expr) : List Lean.Expr → MetaM Lean.Expr
  | [] => realNumeral 0
  | p :: ps => do
      mkAppM ``HAdd.hAdd #[p, ← mkAppM ``HMul.hMul #[y, ← unfoldHorner y ps]]

/-- The proposition `HasSum f v` for a real series. -/
def mkHasSum (f v : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``HasSum #[f, v, ← mkAppOptM ``SummationFilter.unconditional #[mkConst ``Nat]]

/-- A summand of the sequence with its generating function. -/
structure Summand where
  /-- The function `fun n ↦ b n`. -/
  sequence : Lean.Expr
  /-- The value `b (n + offset)` in terms of the basic sequence. -/
  unfolded : (n? : Option Lean.Expr) → (offset : ℕ) → MetaM Lean.Expr
  /-- The first index from which on `unfolded` can be used with a variable. -/
  start : ℕ
  /-- The value of the generating function. -/
  value : Lean.Expr
  /-- The proof of `HasSum (fun n ↦ b n * x ^ n) value`. -/
  proof : Lean.Expr

/-- The combination `(P(y) e + Q(y)) / y ^ j` with its proof. -/
def Context.summand (context : Context) (part : Part context.dimension) (basic : Basic)
    (rate y : Lean.Expr) (nonzero? : Option Lean.Expr) : MetaM Summand := do
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let zero ← realNumeral 0
  let left ← part.left.mapM context.term
  let right ← part.right.mapM context.term
  let P ← mkListLit real left
  let Q ← mkListLit real right
  let c := basic.sequence
  let j := part.shift
  let total ← withLocalDeclD `l nat fun l ↦ do
    mkLambdaFVars #[l] (← mkAppM ``HAdd.hAdd #[
      ← mkAppM ``CAS.GeneratingFunction.convolve #[P, c, l], ← mkAppM ``List.getD #[Q, l, zero]])
  let mut low ← withLocalDeclD `l nat fun l ↦ do
    withLocalDeclD `h (← mkAppM ``LT.lt #[l, mkNatLit 0]) fun h ↦ do
      let goal ← mkEq (total.beta #[l]) zero
      mkLambdaFVars #[l, h] (← mkAppOptM ``absurd
        #[none, goal, h, ← mkAppM ``Nat.not_lt_zero #[l]])
  for l in [0:j] do
    let value ← mkAppM ``HAdd.hAdd #[← unfoldConvolution c none left l, right.getD l zero]
    let vanishes ← mkExpectedTypeHint (← proveValue context.setting value zero)
      (← mkEq (total.beta #[mkNatLit l]) zero)
    low ← mkAppOptM ``CAS.GeneratingFunction.forall_lt_succ #[total, mkNatLit l, low, vanishes]
  let condition ← mkAppM ``Ne #[y, zero]
  let trivial ← mkEq (mkNatLit j) (mkNatLit 0)
  let side ← if j = 0 then mkAppOptM ``Or.inr #[condition, trivial, ← mkEqRefl (mkNatLit 0)] else do
    let some nonzero := nonzero? | throwError "internal error"
    mkAppOptM ``Or.inl #[condition, trivial, nonzero]
  let proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_combination
    #[P, Q, c, rate, context.point, basic.value, mkNatLit j, basic.proof, side, low]
  let sequence ← withLocalDeclD `n nat fun n ↦ do
    let shifted := total.beta #[← mkAppM ``HAdd.hAdd #[n, mkNatLit j]]
    mkLambdaFVars #[n] (← mkAppM ``HMul.hMul #[shifted, ← mkAppM ``HPow.hPow #[rate, n]])
  let value ← mkAppM ``HDiv.hDiv #[← mkAppM ``HAdd.hAdd #[
      ← mkAppM ``HMul.hMul #[← unfoldHorner y left, basic.value], ← unfoldHorner y right],
    ← mkAppM ``HPow.hPow #[y, mkNatLit j]]
  let series ← withLocalDeclD `n nat fun n ↦ do
    mkLambdaFVars #[n] (← mkAppM ``HMul.hMul #[sequence.beta #[n],
      ← mkAppM ``HPow.hPow #[context.point, n]])
  let proof ← mkExpectedTypeHint proof (← mkHasSum series value)
  return {
    sequence, value, proof
    start := left.length + basic.start - j
    unfolded := fun n? offset ↦ do
      let sum ← unfoldConvolution c n? left (offset + j)
      let last := if n?.isSome then zero else right.getD (offset + j) zero
      mkAppM ``HMul.hMul #[← mkAppM ``HAdd.hAdd #[sum, last],
        ← mkAppM ``HPow.hPow #[rate, ← index n? offset]] }

/-! ## The solution -/

/-- A generating function. -/
structure Solution where
  /-- The value `f(x)`. -/
  value : Lean.Expr
  /-- The conditions on `x` and the parameters, which are hypotheses of the statement. -/
  conditions : Array Lean.Expr
  /-- The proof of `HasSum (fun n ↦ a n * x ^ n) (f x)` from the conditions. -/
  proof : Lean.Expr
  /-- Terms with proofs from the conditions that they are not zero, among them the divisors in the
  value. -/
  divisors : Array (Lean.Expr × Lean.Expr)
deriving Inhabited

/-- Read the parameters of a sequence. -/
def readSequenceParameters (sequence : Lean.Expr) : MetaM (Array Parameter) := do
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    -- At a large `n` no difference such as `n - 1` is truncated.
    withLocalDeclD `hn (← mkAppM ``LE.le #[mkNatLit 1000, n]) fun _ ↦ do
      let (e, _) ← pushCasts (sequence.beta #[n])
      return (← ((readValue e).run { first := n, second? := none }).run #[]).2

/-- The parts of a sequence and the first index from which on it is their sum. -/
def Context.findParts (context : Context) : MetaM (List (Part context.dimension) × ℕ) := do
  let setting := context.setting
  let mut found? := none
  let mut error? := none
  for start in [0:7] do
    let saved ← saveState
    try
      found? := some ((← setting.readFunction start context.sequence).1, start)
      break
    catch error =>
      saved.restore
      error? := error? <|> some error
  let some (terms, start) := found?
    | throw (error?.getD (.error .missing "internal error"))
  let groups ← runSearch (combine (setting.facts ++ [Telescoper.start start]) terms)
  let valueAt (k : ℕ) (factors : List (Factor context.dimension)) :
      SearchM (Option (Fraction context.dimension)) :=
    fraction? setting.facts (substSum (.ofRat k) (.ofRat 0) [⟨.nat 1, factors⟩])
  let parts ← groups.flatMapM fun (p, factors) ↦
    runSearch (splitTerm start context.admissible p factors valueAt)
  for part in parts do
    if let .power τ := part.kind then
      unless context.admissible τ do
        throwError "the generating function contains a power whose exponent may be negative for \
          small values of the parameters"
  return (parts, start)

/-- Whether the generating function of a basic sequence is known only for `|y| < 1`. -/
def Context.needsSmall (context : Context) (kind : Kind context.dimension) : Bool :=
  match kind with
  | .exponential => false
  | .logarithm => true
  | .power τ => !((List.finRange context.dimension).any (τ.coeff · < 0))

/-- The absolute value of `rate * x`, where the sign of its first term is positive. -/
def Context.absoluteLine (context : Context) (rate : MvPoly context.dimension) :
    MetaM Lean.Expr := do
  let line := pMul rate (Multivariate.shiftIn 1 1 pOne)
  let line := if line.head?.any (·.1 < 0) then storeExponents (mvNeg line) else line
  mkAppOptM ``abs #[none, none, none, ← context.ascending line]

/-- The conditions under which the parts have their generating functions. -/
def Context.conditions (context : Context) (parts : List (Part context.dimension)) :
    MetaM (Array Lean.Expr) := do
  let x := context.point
  let zero ← realNumeral 0
  let one ← realNumeral 1
  let absolute (e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``abs #[none, none, none, e]
  let mut conditions := #[]
  let rates := ((parts.filter fun p ↦ context.needsSmall p.kind).map (·.rate)).filter (!·.isEmpty)
  let numbers := rates.filterMap fun r ↦ (mvConstant? r).map (|·|)
  if let some largest := numbers.max? then
    let radius ← context.product { scale := largest⁻¹ }
    conditions := conditions.push (← mkAppM ``LT.lt #[← absolute x, radius])
  for rate in (rates.filter fun r ↦ (mvConstant? r).isNone).eraseDups do
    conditions := conditions.push (← mkAppM ``LT.lt #[← context.absoluteLine rate, one])
  let shifted := parts.filter (0 < ·.shift)
  unless shifted.isEmpty do conditions := conditions.push (← mkAppM ``Ne #[x, zero])
  for rate in ((shifted.map (·.rate)).filter fun r ↦ (mvConstant? r).isNone).eraseDups do
    conditions := conditions.push (← mkAppM ``Ne #[← context.term rate, zero])
  conditions.filterM fun condition ↦ return (← prove? condition (← `(tactic| first
    | assumption | positivity | linarith))).isNone

/-- Prove a goal with the hypotheses, or fail. -/
private def proveOrFail (goal : Lean.Expr) (tactic : TSyntax `tactic) : MetaM Lean.Expr := do
  let some proof ← prove? goal tactic
    | throwError "internal error: no proof of{indentExpr goal}"
  return proof

/-- `absoluteLine` with the proof that `|y|` is equal to it, for `y = rate * x`. -/
def Context.absoluteEq (context : Context) (rate : MvPoly context.dimension) (y : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let short ← context.absoluteLine rate
  let same ← proveOrFail (← mkEq (← mkAppOptM ``abs #[none, none, none, y]) short)
    (← `(tactic| first
      | rfl
      | (congr 1; ring1)
      | (rw [← abs_neg]; congr 1; ring1)))
  return (short, same)

/-- Prove `|y| < 1` for `y = rate * x` from the hypotheses. -/
def Context.proveSmall (context : Context) (rate : MvPoly context.dimension) (y : Lean.Expr) :
    MetaM Lean.Expr := do
  let one ← realNumeral 1
  let (short, same) ← context.absoluteEq rate y
  let small ← proveOrFail (← mkAppM ``LT.lt #[short, one]) (← `(tactic| first
    | assumption
    | (simp only [abs_lt] at *; constructor <;> linarith)))
  let long ← mkAppOptM ``abs #[none, none, none, y]
  mkExpectedTypeHint (← mkAppM ``lt_of_eq_of_lt #[same, small]) (← mkAppM ``LT.lt #[long, one])

/-- The proof that a divisor is not zero, from the hypotheses or from `nonzero`, terms with such
proofs. -/
def divisorProof? (nonzero : Array (Lean.Expr × Lean.Expr)) (d : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let zero ← realNumeral 0
  if let some (_, h) := nonzero.find? (·.1 == d) then return some h
  let goal ← mkAppM ``Ne #[d, zero]
  if let some h ← prove? goal (← `(tactic| first | assumption | positivity)) then return some h
  if let (``HPow.hPow, #[_, _, _, _, b, m]) := d.getAppFnArgs then
    if let some (_, h) := nonzero.find? (·.1 == b) then
      return some (← mkAppM ``pow_ne_zero #[m, h])
  if let some h ← RationalIdentity.fromHypothesis? d false then return some h
  for (b, h) in nonzero do
    -- A multiple of a known divisor.
    let proof? ← withLocalDeclD `h0 (← mkEq d zero) fun h0 ↦ do
      let some vanishes ← prove? (← mkEq b zero) (← `(tactic| linarith)) | return none
      return some (← mkLambdaFVars #[h0] (mkApp h vanishes))
    if let some proof := proof? then return some (← mkExpectedTypeHint proof goal)
  return none

/-- The solution from a proof with the value in a long form, and its short form. The divisors in
`nonzero` are known not to be zero. -/
def finish (context : Context) (long short proof : Lean.Expr)
    (hypotheses conditions : Array Lean.Expr) (nonzero : Array (Lean.Expr × Lean.Expr)) :
    MetaM Solution := do
  let some equal ← RationalIdentity.prove long short (divisorProof? nonzero)
    | throwError "internal error: the generating function{indentExpr long}\nis not equal to its \
        short form{indentExpr short}"
  let proof ← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq #[proof, equal]
  let index := if context.sequence.isLambda then context.sequence.bindingName! else `n
  let series ← withLocalDeclD index (mkConst ``Nat) fun n ↦ do
    mkLambdaFVars #[n] (← mkAppM ``HMul.hMul #[← Core.betaReduce (context.sequence.beta #[n]),
      ← mkAppM ``HPow.hPow #[context.point, n]])
  let proof ← mkExpectedTypeHint proof (← mkHasSum series short)
  return {
    value := short, conditions, proof := ← mkLambdaFVars hypotheses proof
    divisors := ← nonzero.mapM fun (d, h) ↦ return (d, ← mkLambdaFVars hypotheses h) }

/-- Find the generating function of a sequence and prove it. -/
def solve (sequence x : Lean.Expr) : MetaM Solution := do
  let nat := mkConst ``Nat
  let setting ← mkSetting (← readSequenceParameters sequence)
  let context : Context := { sequence, point := x, setting }
  let (parts, start) ← context.findParts
  let conditions ← context.conditions parts
  withLocalDeclsDND (conditions.map (`h, ·)) fun hypotheses ↦ do
    let zero ← realNumeral 0
    let one ← realNumeral 1
    let equation (a b : Lean.Expr) : MetaM Lean.Expr := do
      proveOrFail (← mkEq a b) (← `(tactic| ring))
    -- The parts, their values in a short form, and the divisors that are known not to vanish.
    let mut summands : Array Summand := #[]
    let mut values := []
    let mut nonzero : Array (Lean.Expr × Lean.Expr) := #[]
    for part in parts do
      let rate ← context.term part.rate
      let y ← mkAppM ``HMul.hMul #[rate, x]
      let line := pMul part.rate (Multivariate.shiftIn 1 1 pOne)
      let (long, base) ← match part.kind with
        | .exponential => pure (y, ← context.term line)
        | _ => pure (← mkAppM ``HSub.hSub #[one, y], ← context.ascending (pSub pOne line))
      let small? ← if context.needsSmall part.kind then
          some <$> context.proveSmall part.rate y
        else pure none
      let sameBase ← equation long base
      if let some small := small? then
        let positive ← mkAppM ``CAS.GeneratingFunction.one_sub_pos #[small]
        let positive ← mkExpectedTypeHint
          (← mkAppM ``lt_of_lt_of_eq #[positive, sameBase]) (← mkAppM ``LT.lt #[zero, base])
        nonzero := nonzero.push (base, ← mkAppM ``ne_of_gt #[positive])
        let root ← mkAppM ``Real.sqrt #[base]
        nonzero := nonzero.push (root,
          ← mkAppM ``ne_of_gt #[← mkAppM ``Real.sqrt_pos_of_pos #[positive]])
      let nonzero? ← if part.shift = 0 then pure none else
        some <$> proveOrFail (← mkAppM ``Ne #[y, zero]) (← `(tactic|
          exact mul_ne_zero (by first | assumption | norm_num) (by assumption)))
      let basic ← context.basic part.kind y base sameBase small?
      summands := summands.push (← context.summand part basic rate y nonzero?)
      values := values ++ [(part, ← context.partValue part base)]
    -- The first values that the parts do not give.
    let mut correction : List (MvPoly context.dimension) := []
    for k in List.range start do
      let some value ← valueOf? context (← Core.betaReduce (sequence.beta #[mkNatLit k]))
        | throwError "the value of the sequence at {k} is not a polynomial in the parameters"
      let known := parts.foldl (init := []) fun sum part ↦
        pAdd sum (pMul (part.value k) (pProd (List.replicate k part.rate)))
      correction := correction ++ [pSub value known]
    correction := (correction.reverse.dropWhile (·.isEmpty)).reverse
    let entries ← correction.mapM context.term
    let list ← mkListLit (mkConst ``Real) entries
    if summands.isEmpty || !entries.isEmpty then
      let proof ← mkAppM ``CAS.GeneratingFunction.hasSum_getD #[list, x]
      summands := summands.push {
        proof, start := entries.length
        value := ← unfoldHorner x entries
        sequence := ← withLocalDeclD `n nat fun n ↦ do
          mkLambdaFVars #[n] (← mkAppM ``List.getD #[list, n, zero])
        unfolded := fun n? offset ↦ return if n?.isSome then zero else entries.getD offset zero }
    -- The sum of the parts.
    let some first := summands[0]? | throwError "internal error"
    let mut total := first
    for summand in summands.toList.drop 1 do
      let previous := total
      let proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_add
        #[previous.sequence, summand.sequence, x, previous.value, summand.value,
          previous.proof, summand.proof]
      total := {
        proof
        start := max previous.start summand.start
        value := ← mkAppM ``HAdd.hAdd #[previous.value, summand.value]
        sequence := ← withLocalDeclD `n nat fun n ↦ do
          mkLambdaFVars #[n] (← mkAppM ``HAdd.hAdd
            #[previous.sequence.beta #[n], summand.sequence.beta #[n]])
        unfolded := fun n? offset ↦ do
          mkAppM ``HAdd.hAdd #[← previous.unfolded n? offset, ← summand.unfolded n? offset] }
    let statement ← withLocalDeclD `n nat fun n ↦ do
      mkLambdaFVars #[n] (← mkEq (sequence.beta #[n]) (total.sequence.beta #[n]))
    let same ← proveForall setting statement (max start total.start) fun n? offset ↦
      return (← Core.betaReduce (sequence.beta #[← index n? offset]), ← total.unfolded n? offset)
    let proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_of_forall_eq
      #[sequence, total.sequence, x, total.value, total.proof, same]
    -- The short form of the value.
    let polynomial := correction.foldr (fun p sum ↦ pAdd p (Multivariate.shiftIn 1 1 sum)) []
    let value ← context.totalValue values polynomial
    finish context total.value value proof hypotheses conditions nonzero

end CAS.Command.GeneratingFunction
end
