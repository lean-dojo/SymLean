/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.Eliminate
public meta import CAS.Command.Eliminate

/-!
# A function in terms of others: `#cas [express a = g, b = h] f`

`#cas [express a = g, b = h] f` writes the rational function `f` as a polynomial in the given
functions `g` and `h`. When there is no such polynomial, it proves so and gives a quotient of
polynomials or an algebraic equation for `f` instead.

## Main definitions

* `Answer.of`: what the relations between the functions say about `f`.
* `quotientTheorem`, `notPolynomial`: the theorems.

## Implementation notes

The command eliminates the variables from `v = f ∧ a = g ∧ b = h` (`CAS.Command.Eliminate`), with
`v` in front of the other kept variables. In the lexicographic order `f` is a polynomial in the
given functions exactly when the basis has an element whose leading monomial divides `v`. Without
one, `CAS.Polynomial.IntegerPoint.not_exists_aeval_eq` shows that there is no such polynomial.

## References

* David A. Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th edition,
  Springer, 2015, <https://doi.org/10.1007/978-3-319-16721-3>. Chapter 7 uses this elimination for
  the polynomials in given invariants.
-/

public section

namespace CAS.Command.Express

/-- `c = p / q` from the relation `r = q * c - p` that is zero. -/
theorem eq_div_of_linear {c p q r : ℝ} (h : r = 0) (hq : q ≠ 0) (hr : r = q * c - p) :
    c = p / q := by
  rw [eq_div_iff hq, mul_comm, ← sub_eq_zero, ← hr, h]

end CAS.Command.Express

end

public meta section

namespace CAS.Command.Express

open Lean Elab Command Meta
open CAS.Command.InfoView CAS.Command.IdealCertificate CAS.Tactic.Explanation
open CAS.Command.Eliminate
open CAS.Polynomial.IntegerPoint

/-- The relations between a function and the given ones, sorted by what they say about it. -/
inductive Answer where
  /-- The relation with this index is `q * f = p` for polynomials `p` and `q` in the given
  functions. -/
  | quotient (index : Nat) (numerator denominator : Terms)
  /-- The relation with this index is an equation of the least degree for the function. -/
  | algebraic (index : Nat)
  /-- No relation contains the function. -/
  | none

/-- The degree in the first variable. -/
private def degreeOf (p : Terms) : Nat := p.foldl (fun acc t ↦ max acc (t.2.headD 0)) 0

/-- What the relations say about the function that is the first variable. -/
def Answer.of (relations : List Terms) : Answer := Id.run do
  let mut best : Option (Nat × Nat × Nat) := Option.none
  for (p, i) in relations.zipIdx do
    let key := (degreeOf p, (headTerm p).2.foldl (· + ·) 0)
    if key.1 == 0 then continue
    if best.all fun (d, e, _) ↦ key.1 < d || key.1 == d && key.2 < e then
      best := some (key.1, key.2, i)
  match best with
  | Option.none => return .none
  | some (1, _, i) =>
      let p := relations.getD i []
      let part (d : Nat) : Terms := p.filter (·.2.headD 0 == d) |>.map fun (c, es) ↦ (c, es.drop 1)
      return .quotient i ((part 0).map fun (c, es) ↦ (-c, es)) (part 1)
  | some (_, _, i) => return .algebraic i

/-- Whether the polynomial is a constant. -/
private def isConstant (p : Terms) : Bool := p.all fun t ↦ t.2.all (· == 0)

variable (w : Writer) (p : Problem) (system : System)
  (factors : List (Int × List (Nat × Nat))) (checked : Checked)

/-- The `i`-th of the `n` parts of a conjunction in the form of `List.Forall`. -/
private def conjunct (n i : Nat) (h : Expr) : MetaM Expr :=
  return (← conjuncts n h).getD i h

/-- The theorem `∀ x … a …, conditions → a = g → … → q ≠ 0 → f = p / q`, where the first kept
variable stands for `f` and the others are `a`, …. -/
def quotientTheorem (index : Nat) (numerator denominator : Terms) (target : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let real := mkConst ``Real
  let some f := p.kept[0]? | throwError "express: internal error"
  let given := p.kept.drop 1
  let (type, theorem') ← consequences w p system factors checked
  let above ← w.write given numerator
  let below ← w.write given denominator
  let isOne := denominator == [(1, List.replicate given.size 0)]
  let value ← if isOne then pure above else mkAppM ``HDiv.hDiv #[above, below]
  let relation := checked.relations.getD index []
  -- The equation for `f`, which is the first equation of the theorem.
  forallTelescope (← instantiateForall type p.eliminated) fun xs _ ↦ do
    let hypotheses := xs.drop p.kept.size
    let conditions := p.reader.conditions.size
    let own := xs.extract 0 p.kept.size
    let rename (e : Expr) : Expr := e.replaceFVars p.kept own
    let (above, below, given) := (rename above, rename below, given.map rename)
    let some equation := hypotheses[conditions]? | throwError "express: internal error"
    let zero ← mkAppM ``Ne #[below, ← mkNumeral real 0]
    let conclusion ← mkEq target (rename value)
    let relations := mkAppN theorem' (p.eliminated ++ own ++ hypotheses)
    withLocalDeclD `h zero fun notZero ↦ do
      let vanishes ← mkExpectedTypeHint
        (← conjunct checked.relations.length index relations)
        (← mkEq (← w.write own relation) (← mkNumeral real 0))
      let linear ← mkEq (← w.write own relation)
        (← mkAppM ``HSub.hSub #[mkApp2 w.mul below (rename f), above])
      let linear ← proveFrom #[] linear (← `(tactic| ring1))
      let proof ← mkAppM ``eq_div_of_linear #[vanishes, notZero, linear]
      let proof ← if isOne then
          mkEqTrans proof (← mkAppM ``div_one #[above])
        else pure proof
      -- Put the function in the place of its variable.
      let others := given ++ hypotheses.extract 0 conditions ++ hypotheses.drop (conditions + 1)
      let binders := p.eliminated ++ others
      let close (e : Expr) : MetaM Expr := do
        let e := e.replaceFVars #[own[0]!, equation] #[target, ← mkEqRefl target]
        if isConstant denominator then
          let known ← proveFrom #[] zero (← `(tactic| norm_num))
          instantiateMVars (e.replaceFVar notZero known)
        else mkLambdaFVars #[notZero] e
      let proof ← mkLambdaFVars binders (← close proof)
      let statement ← if isConstant denominator then pure conclusion else mkArrow zero conclusion
      return (← mkForallFVars binders statement, proof, value)

/-- The theorem `¬ ∃ P : MvPolynomial (Fin n) ℚ, ∀ x …, conditions → f = aeval ![g, …] P`. -/
def notPolynomial (functions : Array (Nat × Bool × Expr × Fraction)) : MetaM (Expr × Expr) := do
  let form ← vectorForm w p system factors checked functions
  let n := p.kept.size - 1
  let [h, hs, hg, hK] := checked.proofs.toList | throwError "express: internal error"
  let hc ← CAS.Tactic.KernelReadBack.decideByKernel "express" (← mkEq
    (mkApp2 (mkConst ``Certificate.isStandard) checked.term
      (mkApp2 (mkConst ``pivotExponents) (mkNatLit checked.count) (mkNatLit n)))
    (mkConst ``Bool.true))
  let ys ← mkListLit form.writer.ring form.unknowns.toList
  let never := mkAppN (mkConst ``not_exists_aeval_eq [.zero])
    #[checked.term, mkNatLit checked.count, mkNatLit n, h, hs, hg, checked.relationsTerm, hK, ys,
      ← mkEqRefl ys, hc, form.domain, form.conditions, form.value, form.proof]
  let values := functions.map (·.2.2.1)
  let ring ← mkAppOptM ``MvPolynomial
    #[some (mkApp (mkConst ``Fin) (mkNatLit n)), some (mkConst ``Rat), none]
  withLocalDeclD `P ring fun P ↦ do
    let equation ← mkEq values[0]! (← evaluation (values.drop 1) P)
    let (curried, vector, forward, _) ← curried p form equation
    let predicate ← mkLambdaFVars #[P] curried
    let transfer ← mkAppOptM ``Exists.imp
      #[some ring, some predicate, some (← mkLambdaFVars #[P] vector),
        some (← mkLambdaFVars #[P] forward)]
    let statement ← mkAppM ``Exists #[predicate]
    let proof ← withLocalDeclD `h statement fun h ↦ do
      mkLambdaFVars #[h] (mkApp never (mkApp transfer h))
    return (mkNot statement, proof)

/-- Run `#cas [express a = g, …] f`. -/
def logExpress (ref : Syntax) (items : Array (TSyntax `term)) (input : TSyntax `term) :
    CommandElabM Unit := do
  let parts ← items.flatMapM fun item ↦ conjunctsOf "express" item
  let mut given : Array (Name × TSyntax `term) := #[]
  for (equation, a, b) in parts do
    unless equation do continue
    let some name := if a.raw.isIdent then some a.raw.getId.eraseMacroScopes else none
      | throwErrorAt a "express: the left side of {surfaceText a} = {surfaceText b} is not a name"
    checkVariable a "express" name
    if given.any (·.1 == name) then
      throwErrorAt a "express: {renderName name} has two definitions"
    given := given.push (name, b)
  if given.isEmpty then throwErrorAt ref "express: no function is given, such as a = x + y"
  let namesOf (stx : Syntax) : CommandElabM (List Name) := return (← parseWithLeading stx []).names
  let mut variables' : List Name := []
  for stx in given.toList.map (·.2) ++ [input] do
    variables' := (variables' ++ (← namesOf stx)).eraseDups
  for (name, stx) in given do
    if variables'.contains name then
      throwErrorAt stx "express: {renderName name} is the name of a function and occurs in one"
  for (equation, a, b) in parts do
    if equation then continue
    for name in (← namesOf a) ++ (← namesOf b) do
      unless variables'.contains name do
        throwErrorAt a "express: {renderName name} is not a variable of the functions"
  let names := given.map (·.1)
  let used := variables' ++ names.toList
  let some fresh := [`f, `g, `h, `F, `G, `H].find? (!used.contains ·)
    | throwErrorAt ref "express: the names f, g, h, F, G and H are in use"
  let shown := names.map renderName
  let real := mkConst ``Real
  let (statement, summary, details) ← liftTermElabM <| PolySystems.withProofBudget do
    let declarations := (variables'.toArray ++ #[fresh] ++ names).map fun name ↦
      (name, fun _ ↦ (pure real : TermElabM Expr))
    withLocalDeclsD declarations fun locals ↦ do
      let k := variables'.length
      let kept := locals.extract k locals.size
      let target ← realTerm input
      let functions ← given.mapM fun (_, stx) ↦ realTerm stx
      let conditions ← (parts.filter (!·.1)).mapM fun (_, a, b) ↦
        return (← realTerm a, ← realTerm b)
      let problem ← try
          Problem.of (locals.extract 0 k) kept (kept.zip (#[target] ++ functions)) conditions
        catch error => throwErrorAt input "express: {error.toMessageData}"
      let (system, factors) := problem.system
      let count := problem.count + if system.factors?.isSome then 1 else 0
      let checked ← try check system count kept.size
        catch error => throwErrorAt input "express: {error.toMessageData}"
      let w ← Writer.of real
      let answer := Answer.of checked.relations
      let isPolynomial := match answer with
        | .quotient _ _ q => isConstant q
        | _ => false
      let never : Array UncheckedExplanationStep ← if isPolynomial then pure #[] else
        match problem.functions? with
        | some functions => do
            let (proposition, proof) ← notPolynomial w problem system factors checked functions
            pure #[{ label := "Not a polynomial in the given functions", proposition, proof
                     theoremName? := some ``not_exists_aeval_eq }]
        | none => pure #[]
      let inputText := surfaceText (LinearAlgebra.unparen input)
      let conditions ← problem.reader.conditions.toList.mapM fun c ↦ renderProp c
      let summary : ReportSummary := {
        domain := s!"{renderNames variables'} ∈ ℝ"
        input := s!"{inputText}, with {", ".intercalate (items.map fun x ↦ surfaceText x).toList}"
        inputType := "function and given functions"
        output := "", outputType := ""
        conditions? := if conditions.isEmpty then none else some (", ".intercalate conditions) }
      let (summary, steps) ← match answer with
        | .quotient index numerator denominator => do
            let (proposition, proof, value) ← quotientTheorem w problem system factors checked index
              numerator denominator target
            let step : UncheckedExplanationStep := {
              label := "The function in terms of the given ones", proposition, proof
              theoremName? := some ``Certificate.written_kept_eq_zero }
            let conditions := if isPolynomial then conditions else
              conditions ++ [s!"{Ideal.renderPoly shown (ofTerms denominator)} ≠ 0"]
            pure ({ summary with
              output := s!"{inputText} = {← renderTerm value}"
              outputType := if isPolynomial then "polynomial in the given functions"
                else "quotient of polynomials in the given functions"
              conditions? := if conditions.isEmpty then none
                else some (", ".intercalate conditions) }, #[step] ++ never)
        | .algebraic index => do
            let (proposition, proof) ← consequences w problem system factors checked
            let step : UncheckedExplanationStep := {
              label := "Relations", proposition, proof
              theoremName? := some ``Certificate.written_kept_eq_zero }
            let relation := Ideal.renderPoly (#[renderName fresh] ++ shown)
              (ofTerms (checked.relations.getD index []))
            pure ({ summary with
              output := s!"{relation} = 0 for {renderName fresh} = {inputText}"
              outputType := if never.isEmpty then "an equation for the function"
                else "no polynomial in the given functions; an equation for the function" },
              never ++ #[step])
        | .none => pure ({ summary with
              output := "none"
              outputType := "not a polynomial in the given functions" }, never)
      let some main := steps[0]?
        | throwErrorAt input "express: no polynomial in {", ".intercalate shown.toList} was found"
      -- The type of `P` in `∃ P, …` is a part of the statement.
      let report ← withOptions (pp.funBinderTypes.set · true) <|
        Ideal.withMvPolynomialNames do evidenceReportMessage steps
      let search := m!"{checked.certificate.polys.length} polynomials in the derivation, \
        {checked.certificate.basis.length} in the lexicographic Gröbner basis"
      return (main.proposition, summary, #[computationNode "Gröbner basis" #[search], report])
  Ideal.logIdealReport ref summary details
  offerExample (some statement)

end CAS.Command.Express

namespace CAS.Command

open Lean Elab Command

/-- `#cas [express a = g, b = h, …] f` writes the function `f` in terms of the functions `g`, `h`,
…, which get the names `a`, `b`, …: as a polynomial with rational coefficients when there is one,
and otherwise as a quotient of polynomials or by an equation for `f`. A condition `p ≠ q` on the
variables is another item of the list.

## Theorem
For a polynomial or quotient the report proves
`∀ x … a b …, conditions → a = g → b = h → … → f = p` with the printed `p` in `a`, `b`, …, and for a
quotient `p / q` the hypothesis `q ≠ 0`. For an equation it proves the relations between
`f`, `g`, `h`, …, the printed one among them. When `f` is not a polynomial in the given functions,
the report also proves
`¬ ∃ P : MvPolynomial (Fin n) ℚ, ∀ x …, conditions → f = aeval ![g, h, …] P`
(`CAS.Polynomial.IntegerPoint.not_exists_aeval_eq`), except when sines or cosines occur.

## Conditions and limits
`f` and the given functions are rational functions with rational coefficients of real variables,
and of the sines and cosines of one angle in each variable, as for `eliminate`. That no quotient
exists is not proved. With sines or cosines, an answer that is not a polynomial does not say that
there is none.

## Options
None.

## Examples
```lean
#cas [express a = x + y, b = x*y] (x^2 + y^2)
```
```output
Output (polynomial in the given functions): x^2 + y^2 = a^2 - 2*b
```
```lean
#cas [express a = x + y, b = x*y] (1/x + 1/y)
```
```output
Output (quotient of polynomials in the given functions): 1/x + 1/y = a/b
Conditions: x ≠ 0, y ≠ 0, b ≠ 0
```
```lean
#cas [express a = x + y, b = x*y] (x - y)
```
```output
Output (no polynomial in the given functions; an equation for the function):
f^2 - a^2 + 4*b = 0 for f = x - y
```

## In a proof
```lean
theorem express_power_sum (x y a b : ℝ) (ha : a = x + y) (hb : b = x * y) :
    x ^ 2 + y ^ 2 = a ^ 2 - 2 * b := by
  cas
```

## See also
Mathematica `SymmetricReduction` for symmetric polynomials, SymPy `symmetrize`. The mode
`eliminate`, for the relations between several functions.

## Possible issues
```lean
#cas [express p = 2*x] (p*x)
```
```output
express: p is the name of a function and occurs in one
```
A name is new, and the functions are written in the variables alone.
-/
syntax (name := casExpressCommand) "#cas" "[" &"express" term,+ "]" term : command

elab_rules : command
  | `(#cas [express $items:term,*] $f:term) => do
      Express.logExpress (← getRef) items.getElems f

end CAS.Command
