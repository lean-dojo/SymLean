/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.GeneratingFunction
public meta import CAS.Command.GeneratingFunction

/-!
# Z-transforms: `#cas [zTransform n z]`

`#cas [zTransform n z] a` gives the Z-transform `F(z) = ∑ a(n) / z ^ n` of a sequence, as
Mathematica's `ZTransform` does, and proves `HasSum (fun n ↦ a n / z ^ n) (F z)` for every real `z`
that satisfies the printed conditions. The transform is the generating function at `1 / z`, so the
sequences are those of `#cas [generatingFunction x n]`, and a recurrence with first values is
accepted too.

`atReciprocal` takes a solution for the variable `x` and gives the one for `x = z⁻¹`. A condition
`L < R` on `x` is multiplied by a power of `|z|`, so that it is a condition on `|z|`.
-/

@[expose] public section

namespace CAS.GeneratingFunction

/-- A number is not zero when a bound for a nonnegative number would vanish with it. -/
theorem ne_zero_of_lt {z L R : ℝ} (h : L < R) (hL : 0 ≤ L) (hR : z = 0 → R = 0) : z ≠ 0 :=
  fun h0 ↦ (hL.trans_lt h).ne' (hR h0)

/-- An inequality from its product with a positive number. -/
theorem lt_of_sub_eq_div {L R L' R' s u : ℝ} (h : L' < R') (hs : 0 < s) (hu : 0 < u)
    (e : R - L = s * (R' - L') / u) : L < R :=
  sub_pos.mp (e ▸ div_pos (mul_pos hs (sub_pos.mpr h)) hu)

/-- A power series at `z⁻¹` as a series in the powers of `1 / z`. -/
theorem hasSum_div_of_inv {a : ℕ → ℝ} {z v w : ℝ} (h : HasSum (fun n ↦ a n * z⁻¹ ^ n) v)
    (hw : v = w) : HasSum (fun n ↦ a n / z ^ n) w := by
  subst hw
  simpa only [div_eq_mul_inv, inv_pow] using h

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Tactic.Explanation
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping
open CAS.Command.Stability (prove?)
open CAS.Command.Expectation (AtomM ratFun? ratFunTerm readRational)
open CAS.Elaboration.RealExpression (realNumeral)

/-! ## Values -/

/-- The rational function of a real term in the terms of `atoms` and further atoms. -/
def rationalFunction? (atoms : Array Lean.Expr) (e : Lean.Expr) :
    MetaM (Option ((N : ℕ) × Array Lean.Expr × Algebra.RatFun N)) := do
  let (reading, atoms) ← (readRational (fun _ ↦ return none) e : AtomM _).run atoms
  return (ratFun? (Ideal.overAtoms atoms.size reading)).map fun r ↦ ⟨atoms.size, atoms, r.reduce⟩

/-- Write a term as a rational function of `z` and of functions whose arguments are written in the
same way, with a proof. The proofs that divisors are not zero come from `nonzero?`. -/
partial def rationalForm (z : Lean.Expr) (nonzero? : Lean.Expr → MetaM (Option Lean.Expr))
    (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  -- The largest subterms that are not rational in `z`.
  let functions := (functionsIn e).toList.eraseDups
  let mut current := e
  let mut proof ← mkEqRefl e
  for f in functions do
    let (inside, rebuild) ← match f.getAppFnArgs with
      | (``HPow.hPow, #[_, _, _, _, b, k]) => pure (b, fun b ↦ mkAppM ``HPow.hPow #[b, k])
      | _ => pure (f.appArg!, fun b ↦ pure (.app f.appFn! b))
    let (inside', same) ← rationalForm z nonzero? inside
    let function ← withLocalDeclD `b (mkConst ``Real) fun b ↦ do mkLambdaFVars #[b] (← rebuild b)
    let equal ← mkExpectedTypeHint (← mkCongrArg function same)
      (← mkEq f (← rebuild inside'))
    let motive ← withLocalDeclD `b (mkConst ``Real) fun b ↦ do
      mkLambdaFVars #[b] (current.replace fun e ↦ if e == f then some b else none)
    let next := motive.beta #[← rebuild inside']
    proof ← mkEqTrans proof (← mkExpectedTypeHint (← mkCongrArg motive equal) (← mkEq current next))
    current := next
  let some ⟨_, atoms, r⟩ ← rationalFunction? #[z] current
    | throwError "internal error: a division by 0 in{indentExpr current}"
  let short ← ratFunTerm atoms r
  if short == current then return (current, proof)
  if let some equal ← RationalIdentity.prove current short nonzero? then
    return (short, ← mkEqTrans proof equal)
  -- The parameters in the divisors may be zero, so they stay in quotients.
  let short ← parameterQuotients current
  let some equal ← RationalIdentity.prove current short nonzero?
    | throwError "internal error: no proof of{indentExpr (← mkEq current short)}"
  return (short, ← mkEqTrans proof equal)
where
  /-- The rational function where the reciprocals of the terms without `z` are atoms. -/
  parameterQuotients (e : Lean.Expr) : MetaM Lean.Expr := do
    let real := mkConst ``Real
    let isParameter (d : Lean.Expr) : Bool :=
      !d.containsFVar z.fvarId! && !d.hasLooseBVars && d.nat?.isNone
    let mut divisors : Array Lean.Expr := #[]
    let mut rest := e
    repeat
      let some quotient := rest.find? fun q ↦
          q.isAppOfArity ``HDiv.hDiv 6 && isParameter q.appArg! && !divisors.contains q.appArg!
        | break
      divisors := divisors.push quotient.appArg!
      rest := rest.replace fun q ↦ if q == quotient then some quotient.appFn!.appArg! else none
    withLocalDeclsDND (divisors.map fun _ ↦ (`u, real)) fun us ↦ do
      let pairs := divisors.zip us
      let multiply ← mkAppOptM ``HMul.hMul #[real, real, real, none]
      let e := pairs.foldl (init := e) fun e (d, u) ↦ e.replace fun q ↦
        if q.isAppOfArity ``HDiv.hDiv 6 && q.appArg! == d then
          some (mkApp2 multiply q.appFn!.appArg! u) else none
      let some ⟨_, atoms, _⟩ ← rationalFunction? #[z] e | throwError "internal error"
      -- The reciprocals come last in a product.
      let some ⟨_, atoms, r⟩ ← rationalFunction? (atoms.filter (!us.contains ·) ++ us) e
        | throwError "internal error"
      let one ← realNumeral 1
      let term ← ratFunTerm atoms r
      pairs.foldlM (init := term) fun term (d, u) ↦ do
        let quotient ← mkAppM ``HDiv.hDiv #[one, d]
        let term := term.replace fun q ↦
          if q.isAppOfArity ``HMul.hMul 6 && q.appArg! == u then
            some (mkApp2 quotient.appFn!.appFn! q.appFn!.appArg! d) else none
        return term.replaceFVar u quotient
  /-- The largest subterms of `e` that contain `z` and are not rational. -/
  functionsIn (e : Lean.Expr) : Array Lean.Expr :=
    if !e.containsFVar z.fvarId! || e == z then #[] else
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b])
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
        functionsIn a ++ functionsIn b
    | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) => functionsIn a
    | (``HPow.hPow, #[_, _, _, _, a, k]) => if k.nat?.isSome then functionsIn a else #[e]
    | _ => #[e]

/-- A proof that `d` is not zero when it is a product of terms in `known`, which have such proofs,
and of a quotient of monomials. -/
def productNonzero? (known : Array (Lean.Expr × Lean.Expr)) (d : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let zero ← realNumeral 0
  let nonzero? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
    Expectation.prove? (← mkAppM ``Ne #[e, zero]) (← `(tactic| first
      | assumption | positivity | (simp [*]; done))) (known.map (·.2))
  if let some proof ← divisorProof? known d then return some proof
  if let some proof ← nonzero? d then return some proof
  -- Divide by the known terms as long as this leaves a polynomial over a monomial.
  let quotient? (e b : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
    let some ⟨_, _, r⟩ ← rationalFunction? #[] b | return none
    if r.num.length ≤ 1 then return none
    let some ⟨_, atoms, r⟩ ← rationalFunction? #[] (← mkAppM ``HDiv.hDiv #[e, b]) | return none
    if r.den.length = 1 then return some (← ratFunTerm atoms r, r.num.length = 1) else return none
  let mut rest := d
  let mut used := #[]
  let mut finished := false
  for (b, h) in known do
    for _ in [0:24] do
      if finished then break
      let some (next, last) ← quotient? rest b | break
      rest := next
      used := used.push (b, h)
      finished := last
  unless finished do return none
  let some nonzero ← nonzero? rest | return none
  let mut product := rest
  let mut proof := nonzero
  for (b, h) in used do
    product ← mkAppM ``HMul.hMul #[product, b]
    proof ← mkAppM ``mul_ne_zero #[proof, h]
  let some same ← RationalIdentity.prove product d fun e ↦ do
      if let some (_, h) := known.find? (·.1 == e) then return some h
      nonzero? e
    | return none
  let motive ← withLocalDeclD `b (mkConst ``Real) fun b ↦ do
    mkLambdaFVars #[b] (← mkAppM ``Ne #[b, zero])
  proof ← mkExpectedTypeHint proof (motive.beta #[product])
  return some (← mkExpectedTypeHint (← mkEqNDRec motive proof same) (motive.beta #[d]))

/-- The solution with another form of its value. -/
def Solution.withValue (solution : Solution) (target : Lean.Expr) : MetaM Solution := do
  withLocalDeclsDND (solution.conditions.map (`h, ·)) fun hypotheses ↦ do
    let known := solution.divisors.map fun (d, h) ↦ (d, h.beta hypotheses)
    let some same ← RationalIdentity.prove solution.value target (productNonzero? known)
      | throwError "the function is different from its reduced form where a common factor of the \
          numerator and the denominator is zero, so cancel this factor first"
    let proof ← mkAppM ``CAS.GeneratingFunction.hasSum_of_eq
      #[solution.proof.beta hypotheses, same]
    return { solution with value := target, proof := ← mkLambdaFVars hypotheses proof }

/-! ## Conditions -/

/-- A condition on `x` as a condition on `z = x⁻¹`: the statement, and the proof of the condition
for `z⁻¹` from its proof and one of `z ≠ 0`. -/
private structure Converted where
  /-- The condition on `z`. -/
  statement : Lean.Expr
  /-- The proof of the condition for `z⁻¹`. -/
  back : (h hz : Lean.Expr) → MetaM Lean.Expr

/-- Find `|e'|` in an expression, where `e' = r x`, and give `e'` and `|r| * |x|`. -/
private def absoluteProduct? (x e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some inside := e.find? fun e ↦ e.isAppOfArity ``abs 4 && e.appArg! != x &&
      e.appArg!.containsFVar x.fvarId!
    | return none
  let absolute (e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``abs #[none, none, none, e]
  let some ⟨_, atoms, r⟩ ← rationalFunction? #[x]
      (← mkAppM ``HDiv.hDiv #[inside.appArg!, x]) | return none
  return some (inside, ← mkAppM ``HMul.hMul #[← absolute (← ratFunTerm atoms r), ← absolute x])

/-- Multiply a condition `L < R` on `x` by a power of `|z|`. The result is `none` for `x ≠ 0`. -/
private def convertCondition (x z condition : Lean.Expr) : MetaM (Option Converted) := do
  unless condition.containsFVar x.fvarId! do
    return some { statement := condition, back := fun h _ ↦ pure h }
  let some (left, right) := match condition.getAppFnArgs with
      | (``LT.lt, #[_, _, a, b]) => some (a, b)
      | _ => none
    | return none
  let absolute (e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``abs #[none, none, none, e]
  let product? ← absoluteProduct? x condition
  let split (e : Lean.Expr) : Lean.Expr := match product? with
    | some (inside, product) => e.replace fun e ↦ if e == inside then some product else none
    | none => e
  -- The sides as polynomials in `|x|`, `x` and further atoms.
  let ((l, r), atoms) ← ((do
    return (← RationalIdentity.readWithReciprocals (split left),
      ← RationalIdentity.readWithReciprocals (split right)) : AtomM _).run
        #[← absolute x, x])
  let N := atoms.size - 2
  let some l := RationalIdentity.polynomialOf? (N := N + 2) l | throwError "internal error"
  let some r := RationalIdentity.polynomialOf? (N := N + 2) r | throwError "internal error"
  let order (e : Fin (N + 2) → ℕ) := e 0 + e 1
  let k := ((l ++ r).map fun (_, e) ↦ order e).foldl max 0
  let turn (p : MvPoly (N + 2)) : MvPoly (N + 2) := storeExponents <| p.map fun (c, e) ↦
    let i := k - order e
    (c, fun j ↦ if j = 0 then (if i % 2 = 0 then 0 else i) else
      if j = 1 then (if i % 2 = 0 then i else 0) else e j)
  let scale := match turn r with
    | [(c, _)] => c⁻¹
    | _ => (rationalContent [turn l, turn r])⁻¹
  let atoms := (atoms.set! 0 (← absolute z)).set! 1 z
  let write (p : MvPoly (N + 2)) := Stability.signedTerm atoms (mvNormalize (Sparse.scale scale p))
  let left' ← write (turn l)
  let right' ← write (turn r)
  let statement ← mkAppM ``LT.lt #[left', right']
  let back (h hz : Lean.Expr) : MetaM Lean.Expr := do
    let real := mkConst ``Real
    let inverse ← mkAppM ``Inv.inv #[z]
    let at' (e : Lean.Expr) : Lean.Expr := e.replaceFVar x inverse
    let size ← absolute z
    let positive ← mkAppM ``Iff.mpr #[← mkAppOptM ``abs_pos #[real, none, none, none, z], hz]
    let power ← mkAppM ``HPow.hPow #[size, mkNatLit k]
    let factor ← ratFunTerm (N := 0) #[] (.ofPoly (Algebra.constPoly 0 scale⁻¹))
    let mut facts := #[]
    for i in [1:k + 1] do
      if i % 2 = 0 then
        let same ← mkEq (← mkAppM ``HPow.hPow #[z, mkNatLit i])
          (← mkAppM ``HPow.hPow #[size, mkNatLit i])
        facts := facts.push (← proveWith #[] same (← `(tactic|
          exact (Even.pow_abs (by decide) _).symm)))
    facts := facts.push (← mkAppM ``ne_of_gt #[positive])
    if let some (inside, product) := product? then
      facts := facts.push (← proveWith #[] (← mkEq (at' inside) (at' product)) (← `(tactic|
        first | exact abs_mul _ _ | (rw [← abs_mul]; congr 1; ring1))))
    let equation ← mkEq (← mkAppM ``HSub.hSub #[at' right, at' left])
      (← mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[factor,
        ← mkAppM ``HSub.hSub #[right', left']], power])
    let equation ← proveWith facts equation (← `(tactic|
      ((try simp only [*])
        <;> simp only [abs_mul, abs_div, abs_inv, inv_pow, div_eq_mul_inv, *]
        <;> field_simp <;> try ring1)))
    let factorPositive ← proveWith #[] (← mkAppM ``LT.lt #[← realNumeral 0, factor])
      (← `(tactic| norm_num))
    mkAppM ``CAS.GeneratingFunction.lt_of_sub_eq_div #[h, factorPositive,
      ← mkAppM ``pow_pos #[positive, mkNatLit k], equation]
  return some { statement, back }

/-- A proof of `z ≠ 0` from conditions `L < R` with `0 ≤ L`, where `R` vanishes with `z`. -/
private def nonzeroOf? (z : Lean.Expr) (hypotheses : Array Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let zero ← realNumeral 0
  if let some proof ← prove? (← mkAppM ``Ne #[z, zero]) (← `(tactic| assumption)) then
    return some proof
  for h in hypotheses do
    let (``LT.lt, #[_, _, left, right]) := (← inferType h).getAppFnArgs | continue
    let some nonneg ← prove? (← mkAppM ``LE.le #[zero, left]) (← `(tactic| positivity)) | continue
    let vanishes ← mkArrow (← mkEq z zero) (← mkEq right zero)
    let some vanishes ← prove? vanishes (← `(tactic| (intro h0; simp [h0]; done))) | continue
    return some (← mkAppM ``CAS.GeneratingFunction.ne_zero_of_lt #[h, nonneg, vanishes])
  return none

/-! ## The solution at `z⁻¹` -/

/-- The solution for `x = z⁻¹` as a series in the powers of `1 / z`. The value is `target` when it
is given, and otherwise the value of the generating function as a rational function of `z`. -/
def atReciprocal (sequence z : Lean.Expr) (solve : Lean.Expr → MetaM Solution)
    (target? : Option Lean.Expr := none) : MetaM Solution := do
  let real := mkConst ``Real
  let zero ← realNumeral 0
  let inverse ← mkAppM ``Inv.inv #[z]
  withLocalDeclD `x real fun x ↦ do
    let solution ← solve x
    let converted ← solution.conditions.mapM (convertCondition x z)
    let statements := (converted.filterMap id).map (·.statement)
    -- The condition `z ≠ 0` is stated when the others do not contain it.
    let implied ← withLocalDeclsDND (statements.map (`h, ·)) fun hypotheses ↦ do
      return (← nonzeroOf? z hypotheses).isSome
    let conditions ← if implied then pure statements else
      pure <| statements.push (← mkAppM ``Ne #[z, zero])
    withLocalDeclsDND (conditions.map (`h, ·)) fun hypotheses ↦ do
      let some hz ← nonzeroOf? z hypotheses | throwError "internal error"
      let mut arguments := #[]
      let mut next := 0
      for condition in converted do
        match condition with
        | some c =>
            let some h := hypotheses[next]? | throwError "internal error"
            arguments := arguments.push (← c.back h hz)
            next := next + 1
        | none => arguments := arguments.push (← mkAppM ``inv_ne_zero #[hz])
      let place (e : Lean.Expr) : Lean.Expr := e.replaceFVar x inverse
      let apply (proof : Lean.Expr) : Lean.Expr := (place proof).beta arguments
      let known := (solution.divisors.map fun (d, h) ↦ (place d, apply h)).push (z, hz)
      let value := place solution.value
      let nonzero? := productNonzero? known
      let (short, same) ← match target? with
        | none => rationalForm z nonzero? value
        | some target => do
            let some same ← RationalIdentity.prove value target nonzero?
              | throwError "the function is different from its reduced form where a common factor \
                  of the numerator and the denominator is zero, so cancel this factor first"
            pure (target, same)
      let proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_div_of_inv
        #[sequence, z, value, short, apply solution.proof, same]
      let index := if sequence.isLambda then sequence.bindingName! else `n
      let series ← withLocalDeclD index (mkConst ``Nat) fun n ↦ do
        mkLambdaFVars #[n] (← mkAppM ``HDiv.hDiv #[← Core.betaReduce (sequence.beta #[n]),
          ← mkAppM ``HPow.hPow #[z, n]])
      let proof ← mkExpectedTypeHint proof (← mkHasSum series short)
      return {
        value := short, conditions, proof := ← mkLambdaFVars hypotheses proof
        divisors := #[] }

/-- Run `#cas [zTransform n z, h, …] a`. -/
def logZTransform (ref : Syntax) (n z : Ident) (assumptions : Array (TSyntax `term))
    (stx : TSyntax `term) : CommandElabM Unit :=
  logTransform "zTransform" "Z-transform" "Sum of the series in the powers of 1/z" ref z n
    assumptions stx fun sequence solve z ↦ atReciprocal sequence z solve

end CAS.Command.GeneratingFunction

namespace CAS.Command

open Lean Elab Command

/-- `#cas [zTransform n z] a` gives the Z-transform `F(z) = ∑ a(n) / z ^ n` of a sequence and proves
`HasSum (fun n ↦ a n / z ^ n) (F z)` for every real `z` that satisfies the printed conditions. The
sequence is a term in `n` or a recurrence with first values, as in
`#cas [zTransform n z, a 0 = 1] (a (n + 1) = a n / 2)`. -/
syntax (name := casZTransformCommand)
  "#cas" "[" &"zTransform" ident ident ("," term)* "]" term : command

elab_rules : command
  | `(#cas [zTransform $n:ident $z:ident $[, $h:term]*] $a:term) =>
      GeneratingFunction.logZTransform a n z h a

end CAS.Command
