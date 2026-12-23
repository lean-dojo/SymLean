/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Gegenbauer
public import CAS.Analysis.SpecialFunctions.Laguerre
public import CAS.Command.OrthogonalPolynomials
public meta import CAS.Analysis.SpecialFunctions.Pochhammer
public meta import CAS.Tactic.Classify
public meta import CAS.Tactic.ProofCarrier
public meta import CAS.Tactic.RouteRegistry

/-!
# Laguerre, Jacobi and Gegenbauer polynomials

A call such as `#cas (LaguerreL 3 (1/2) x)` prints a classical polynomial with parameters in
monomials, as Mathematica's `LaguerreL[n, a, x]` does, and proves the expansion for SymLean's
polynomial in every field of characteristic zero. The degree is a natural number and the
parameters are rational numbers, both closed expressions; the variable may have any name, and at
a rational number in its place the call proves the exact value.

* `LaguerreL n x`, `LaguerreL n a x`: `CAS.Analysis.SpecialFunctions.laguerre n a`, the
  generalized Laguerre polynomial `L_n^(a)`, with `a = 0` in the first form.
* `JacobiP n a b x`: `CAS.Analysis.SpecialFunctions.jacobi n a b`, the Jacobi polynomial
  `P_n^(a,b)`.
* `GegenbauerC n a x`: `CAS.Analysis.SpecialFunctions.gegenbauer n a`, the Gegenbauer polynomial
  `C_n^(a)`. At `a = 0` it is `0` for `n ≥ 1`, as its recurrence gives, where Mathematica's
  `GegenbauerC[n, 0, x]` is `2 T_n (x) / n`.

The theorem of a call in a variable is
`∀ (K : Type) [Field K] [CharZero K] (x : K), Polynomial.eval x (laguerre n a) = p`, with the
parameters written as numerals of `K`. At a rational `q` it is the value
`Polynomial.eval q (laguerre n a) = v` in `ℝ`, and `#cas [N d]` adds the first `d` significant
digits of `v` with their decimal bounds, as for the other families. The tactic `cas` proves the
same equations in a proof, through the route `classicalPolynomial`: for a goal
`Polynomial.eval x P = e` (or `e = Polynomial.eval x P`), possibly under `∀`, where `P` is one of
the three families at a numeral degree and rational parameters, in a field of characteristic
zero, it proves the expansion of `P` and identifies `e` with it by `ring1` or `norm_num`.

## Implementation notes

The theorems of `CAS/Analysis/SpecialFunctions/Laguerre.lean`, `Jacobi.lean` and
`Gegenbauer.lean` write each polynomial at rational parameters as a sum of powers of a basis
polynomial (`x` for Laguerre and Gegenbauer, `(x - 1) / 2` for Jacobi) with coefficients cast from
`ℚ` (`laguerre_eval_of_ratCast`, `jacobi_eval_of_ratCast`, `gegenbauer_eval_of_ratCast`). The
command computes these coefficients in compiled code (`basisCoefficient`), and the proof checks
each one in the kernel (`decide +kernel`), after `ascPochhammerRat_eq` has written the Pochhammer
symbols as the recursion that the kernel evaluates; `push_cast` and one `ring` then give the
monomials. The degrees are at most `Family.maxDegree`.
-/

public meta section

namespace CAS.Command.ClassicalPolynomials

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.Digits
open CAS.Continuum
open CAS.Analysis.SpecialFunctions (ascPochhammerRat)

/-- A family of classical polynomials with parameters. -/
inductive Family where
  | laguerre | jacobi | gegenbauer
  deriving BEq, Inhabited

/-- The command name of a family, Mathematica's. -/
def Family.name : Family → String
  | .laguerre => "LaguerreL"
  | .jacobi => "JacobiP"
  | .gegenbauer => "GegenbauerC"

/-- The number of parameters of a family. -/
def Family.parameterCount : Family → Nat
  | .laguerre | .gegenbauer => 1
  | .jacobi => 2

/-- The largest degree accepted for a family. At these degrees a call in a variable took about
2 s (`LaguerreL 30 (1/2) x`), 4 s (`JacobiP 20 (1/2) (1/3) x`) and 1 s (`GegenbauerC 30 (1/3) x`)
beyond its imports, against 1 s for `LegendreP 30 x`. A Jacobi polynomial costs more, since `ring`
multiplies out the powers of `(x - 1) / 2`. -/
def Family.maxDegree : Family → Nat
  | .laguerre | .gegenbauer => 30
  | .jacobi => 20

/-- The definition of a family's polynomial. -/
def Family.polynomialName : Family → Name
  | .laguerre => ``CAS.Analysis.SpecialFunctions.laguerre
  | .jacobi => ``CAS.Analysis.SpecialFunctions.jacobi
  | .gegenbauer => ``CAS.Analysis.SpecialFunctions.gegenbauer

/-- The definition of a family's coefficient in its basis. -/
def Family.coefficientName : Family → Name
  | .laguerre => ``CAS.Analysis.SpecialFunctions.laguerreCoeff
  | .jacobi => ``CAS.Analysis.SpecialFunctions.jacobiCoeff
  | .gegenbauer => ``CAS.Analysis.SpecialFunctions.gegenbauerCoeff

/-- The family of a definition, for the route of `cas`. -/
def familyOf? (name : Name) : Option Family :=
  [Family.laguerre, .jacobi, .gegenbauer].find? (·.polynomialName == name)

/-- The coefficient of index `k` of a family at degree `n` and parameters `ps` in its basis, in
compiled code: `laguerreCoeff`, `jacobiCoeff` and `gegenbauerCoeff` at rational parameters, with
`ascPochhammerRat` for the Pochhammer symbols. The kernel checks every value that a proof
uses against the definition. -/
def basisCoefficient (family : Family) (n : Nat) (ps : Array ℚ) (k : Nat) : ℚ :=
  let a := ps[0]!
  match family with
  | .laguerre =>
      (-1) ^ k * ascPochhammerRat (a + k + 1) (n - k) / ((n - k).factorial * k.factorial)
  | .jacobi =>
      ascPochhammerRat (a + k + 1) (n - k) * ascPochhammerRat (n + a + ps[1]! + 1) k /
        ((n - k).factorial * k.factorial)
  | .gegenbauer =>
      if k ≤ n ∧ (n - k) % 2 = 0 then
        (-1) ^ ((n - k) / 2) * ascPochhammerRat a ((n + k) / 2) * 2 ^ k /
          (((n - k) / 2).factorial * k.factorial)
      else 0

/-- The coefficients of a family in its basis, from index `0` to `n`. -/
def basisCoefficients (family : Family) (n : Nat) (ps : Array ℚ) : Array ℚ :=
  (Array.range (n + 1)).map (basisCoefficient family n ps)

/-- `p (x) (x - 1) / 2` for the coefficient list `p`, lowest degree first. -/
def mulHalfXSubOne (p : Array ℚ) : Array ℚ :=
  (Array.range (p.size + 1)).map fun i ↦
    ((if i = 0 then (0 : ℚ) else p[i - 1]!) - p.getD i 0) / 2

/-- The monomial coefficients of a family at degree `n` and parameters `ps`, lowest degree first;
for `jacobi`, the powers of `(x - 1) / 2` multiplied out by Horner's rule. -/
def monomialCoefficients (family : Family) (n : Nat) (ps : Array ℚ) : Array ℚ :=
  let c := basisCoefficients family n ps
  match family with
  | .jacobi => c.foldr (fun cₗ acc ↦ (mulHalfXSubOne acc).modify 0 (· + cₗ)) #[]
  | _ => c

/-- The parameters of a call as text, separated by spaces. -/
def parameterText (ps : Array ℚ) : String :=
  " ".intercalate (ps.toList.map fun p ↦ if p < 0 || p.den ≠ 1 then s!"({p})" else toString p)

/-- The statement and proof script of `family` at degree `n` and parameters `ps`, in the
variable `var`: `∀ (K : Type) [Field K] [CharZero K] (x : K), Polynomial.eval x P = p`, or with
`field? = some K` the statement `∀ x : K, Polynomial.eval x P = p` in the field `K` of the
context, with the parameters written as `parameters?` (a goal's own terms) when given. The script
rewrites with the family's `_eval_of_ratCast` theorem, checks each coefficient in the kernel and
normalizes with `ring`. -/
def familyStatement (family : Family) (n : Nat) (ps : Array ℚ) (var : Name := `x)
    (field? : Option (TSyntax `term) := none)
    (parameters? : Option (Array (TSyntax `term)) := none) :
    TermElabM (TSyntax `term × TSyntax `tactic × Array ℚ) := do
  let K := field?.getD (mkIdent `K)
  let x := mkIdent var
  let nLit : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let coefficients := monomialCoefficients family n ps
  let inK ← match parameters? with
    | some terms => pure terms
    | none => ps.mapM fun p ↦ do `(($(← ratSyntax p) : $K))
  let inQ ← ps.mapM fun p ↦ do `(($(← ratSyntax p) : ℚ))
  let polynomial := mkIdent family.polynomialName
  let lhs ← `(Polynomial.eval $x ($polynomial $nLit $inK*))
  let rhs ← OrthogonalPolynomials.polySyntax x coefficients fun t ↦ `(($t : $K))
  let fieldIdent := mkIdent `K
  let statement ← match field? with
    | none => `(∀ ($fieldIdent : Type) [Field $K] [CharZero $K] ($x : $K), $lhs = $rhs)
    | some _ => `(∀ $x:ident : $K, $lhs = $rhs)
  let intro ← match field? with
    | none => `(tactic| intro $fieldIdent:ident _ _ $x:ident)
    | some _ => `(tactic| intro $x:ident)
  -- The casts are written with `Rat.cast`, which stays a cast in `K = ℚ` as well.
  let casts ← ps.zipIdx.mapM fun (p, i) ↦ do
    `(term| (by norm_num : (Rat.cast ($(← ratSyntax p) : ℚ) : $K) = $(inK[i]!)))
  let expansion ← match family with
    | .laguerre => `(CAS.Analysis.SpecialFunctions.laguerre_eval_of_ratCast (q := $(inQ[0]!))
        $(casts[0]!) $nLit $x)
    | .jacobi => `(CAS.Analysis.SpecialFunctions.jacobi_eval_of_ratCast (a := $(inQ[0]!))
        (b := $(inQ[1]!)) $(casts[0]!) $(casts[1]!) $nLit $x)
    | .gegenbauer => `(CAS.Analysis.SpecialFunctions.gegenbauer_eval_of_ratCast (q := $(inQ[0]!))
        $(casts[0]!) $nLit $x)
  let coefficient := mkIdent family.coefficientName
  let rewrites : Array (TSyntax ``Lean.Parser.Tactic.rwRule) ←
      (basisCoefficients family n ps).zipIdx.mapM fun (c, k) ↦ do
    let kLit : TSyntax `term := ⟨Syntax.mkNumLit (toString k)⟩
    `(Lean.Parser.Tactic.rwRule|
        show $coefficient $nLit $inQ* $kLit = ($(← ratSyntax c) : ℚ) by
          (simp only [$coefficient:ident, ← CAS.Analysis.SpecialFunctions.ascPochhammerRat_eq])
            <;> decide +kernel)
  return (statement, ← `(tactic| (
    $intro:tactic
    rw [$expansion:term]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [$rewrites,*]
    push_cast
    ring)), coefficients)

/-- The polynomial term of a family at degree `n` and parameters `ps`, in `ℝ`. -/
def realPolynomial (family : Family) (n : Nat) (ps : Array ℚ) : TermElabM (TSyntax `term) := do
  let nLit : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let inR ← ps.mapM fun p ↦ do `(($(← ratSyntax p) : ℝ))
  `($(mkIdent family.polynomialName) $nLit $inR*)

/-- The declaration that a report names for a family's expansion. -/
def Family.expansionName : Family → Name
  | .laguerre => ``CAS.Analysis.SpecialFunctions.laguerre_eval_of_ratCast
  | .jacobi => ``CAS.Analysis.SpecialFunctions.jacobi_eval_of_ratCast
  | .gegenbauer => ``CAS.Analysis.SpecialFunctions.gegenbauer_eval_of_ratCast

/-- Run `#cas (LaguerreL n a x)` and the other calls in a variable, at degree `n` and parameters
`ps`, in the variable `var`; `input` is the call as written. -/
def logFamily (ref : Syntax) (family : Family) (n : Nat) (ps : Array ℚ) (var : Name)
    (input : Syntax) : CommandElabM Unit := do
  if n > family.maxDegree then
    throwErrorAt ref "{family.name} accepts degrees up to {family.maxDegree}"
  let (proposition, proof, coefficients) ← liftTermElabM do
    let (statement, script, coefficients) ← familyStatement family n ps var
    let (proposition, proof) ← Algebra.proveStatement family.name statement script
    return (proposition, proof, coefficients)
  let call := s!"{family.name} {n} {parameterText ps}"
  logReport ref {
    domain := s!"{family.polynomialName} {n} {parameterText ps}, {var} ∈ K, every field K of \
      characteristic zero"
    input := surfaceText input
    inputType := s!"polynomial in {var}"
    output := OrthogonalPolynomials.polyText coefficients (renderName var)
    outputType := if coefficients.all (·.den = 1) then "polynomial with integer coefficients"
      else "polynomial with exact rational coefficients"
  } #[← liftTermElabM <| Algebra.checkedEvidence family.name
    s!"Monomial expansion of {call}" proposition proof (some family.expansionName)]

/-- Run `#cas (LaguerreL n a q)` and the other calls at a rational `q`: the exact value, and with
`digits = some d` (`#cas [N d] (LaguerreL n a q)`) its first `d` significant digits, truncated
toward zero, with their decimal bounds in the theorem. -/
def logFamilyValue (ref : Syntax) (digits : Option Nat) (family : Family) (n : Nat)
    (ps : Array ℚ) (argument input : Syntax) : CommandElabM Unit := do
  if let some d := digits then checkDigitCount ref "N" d
  if n > family.maxDegree then
    throwErrorAt input "{family.name} accepts degrees up to {family.maxDegree}"
  let q ← SpecialFunctions.parseRational (if digits.isSome then "N" else family.name) argument
  let some value := Arguments.polyEvalBelow? (monomialCoefficients family n ps).toList q
    | Arguments.refuseEvaluationSize family.name input
  let outcome? := SpecialFunctions.valueOutcome? digits value
  let (proposition, proof) ← liftTermElabM do
    let qT ← `(($(← ratSyntax q) : ℝ))
    let vT ← `(($(← ratSyntax value) : ℝ))
    let (identity, script, _) ← familyStatement family n ps `x (some (← `(ℝ)))
    let lhs ← `(Polynomial.eval $qT $(← realPolynomial family n ps))
    let valueTac ← `(tactic| (
      obtain hP : $identity := by $script:tactic
      rw [hP] <;> norm_num))
    let (statement, finish) ← match outcome? with
      | none => pure (← `($lhs = $vT), ← `(tactic| exact hV))
      | some outcome => pure (← `($lhs = $vT ∧ $(← SpecialFunctions.boundsSyntax lhs outcome)),
          ← `(tactic| exact ⟨hV, by rw [hV] <;> norm_num⟩))
    Algebra.proveStatement family.name statement (← `(tactic| (
      obtain hV : $lhs = $vT := by $valueTac:tactic
      $finish:tactic)))
  let (output, outputType) := SpecialFunctions.valueOutput value digits outcome?
  logReport ref {
    domain := s!"{family.name} polynomial at a rational point"
    input := surfaceText input
    inputType := "scalar ℝ"
    output
    outputType
  } #[← liftTermElabM <| Algebra.checkedEvidence family.name
    (if outcome?.isSome then s!"Exact value and digits of {family.name} {n}"
      else s!"Exact value of {family.name} {n}") proposition proof (some family.expansionName)]

/-- Run the call `c` of `family` with the degree `degree`, the parameters `parameters` and the
last argument `argument`: the polynomial in a variable, or its value at a rational number, with
its digits for `digits = some d`. `usage` names the call in the refusals. -/
def logCall (c : Syntax) (digits : Option Nat) (family : Family) (usage : String)
    (degree : Term) (parameters : Array Term) (argument input : Term) : CommandElabM Unit := do
  let n ← Arguments.natArgument family.name "the degree" degree
  let ps ← parameters.mapM (SpecialFunctions.parseRational family.name ·)
  match Arguments.variableName? argument, digits with
  | some var, none => logFamily c family n ps var input
  | some _, some _ =>
      throwErrorAt argument "`[N d]` evaluates `{usage}` at a number; \
        `#cas ({surfaceText (Arguments.stripParens input)})` gives the polynomial"
  | none, _ => logFamilyValue c digits family n ps argument input

/-! ## The route of `cas` -/

/-- The family, degree, parameters and field of `Polynomial.eval x P` when `P` is a family at a
numeral degree and rational parameters. -/
def familyEvaluation? (e : Expr) :
    MetaM (Option (Family × Nat × Array ℚ × Expr × Array Expr)) := do
  let e := e.consumeMData
  unless e.isAppOfArity ``Polynomial.eval 4 do return none
  let P := (e.getArg! 3).consumeMData
  let .const head _ := P.getAppFn | return none
  let some family := familyOf? head | return none
  let args := P.getAppArgs
  unless args.size == 3 + family.parameterCount do return none
  let some n ← evalNat (← instantiateMVars args[2]!) | return none
  let mut ps := #[]
  for p in args.extract 3 args.size do
    let some q ← Tactic.Classify.rationalLiteral? p | return none
    ps := ps.push q
  return some (family, n, ps, args[0]!, args.extract 3 args.size)

/-- The family evaluation of a side of the equation `target`, under its universal quantifiers. -/
partial def goalEvaluation? (target : Expr) :
    MetaM (Option (Family × Nat × Array ℚ × Expr × Array Expr)) := do
  let target := target.consumeMData
  if let .forallE n t b bi := target then
    return ← withLocalDecl n bi t fun x ↦ goalEvaluation? (b.instantiate1 x)
  let some (_, lhs, rhs) := target.eq? | return none
  if let some found ← familyEvaluation? lhs then return some found
  familyEvaluation? rhs

/-- The goals of the route `classicalPolynomial`: an equation, possibly under `∀`, with a side
`Polynomial.eval x P` for a Laguerre, Jacobi or Gegenbauer polynomial `P` at a numeral degree and
rational parameters. -/
def isClassicalPolynomialGoal : CAS.Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  return (← goalEvaluation? (← instantiateMVars target)).isSome

/-- The route `classicalPolynomial` of `cas`: for a goal of `isClassicalPolynomialGoal` in a
field `K` of characteristic zero, it proves the expansion `∀ x : K, Polynomial.eval x P = p` as
`#cas` does and closes the goal by rewriting with it and `ring1`, or `norm_num` at a numeral
point. A goal whose other side is not identified with `p` is refused, with `p` in the message. -/
@[cas_route classicalPolynomial (priority := 1950) (goal := isClassicalPolynomialGoal)]
def classicalPolynomialRoute : CAS.Tactic.RouteRegistry.Closer := fun _ ↦ do
  let description := "cas on a classical polynomial"
  let some (family, n, ps, field, parameters) ← Lean.Elab.Tactic.withMainContext do
      goalEvaluation? (← instantiateMVars (← Lean.Elab.Tactic.getMainTarget))
    | throwError "cas: no Laguerre, Jacobi or Gegenbauer polynomial to expand"
  if n > family.maxDegree then
    throwError "cas: {family.name} accepts degrees up to {family.maxDegree}"
  let (identity, script, coefficients) ← Lean.Elab.Tactic.withMainContext do
    familyStatement family n ps `x (some (← Term.exprToSyntax field))
      (some (← parameters.mapM fun p ↦ Term.exprToSyntax p))
  let tactic ← `(tactic| (
    intros
    obtain hP : $identity := by $script:tactic
    first
      | (rw [hP] <;> ring1)
      | (rw [hP] <;> norm_num <;> done)
      | (simp only [hP] <;> ring_nf <;> done)))
  try
    discard <| CAS.Tactic.ProofCarrier.runClosingMainGoal description
      (Lean.Elab.Tactic.evalTactic tactic)
  catch _ =>
    throwError "cas: {family.name} {n} {parameterText ps} x is \
      {OrthogonalPolynomials.polyText coefficients}; the other side of the goal is not \
      identified with it"
  return {
    replay := ← `(tactic| cas)
    plannerMetadata := #[{
      label := s!"expansion of {family.name} {n} {parameterText ps}"
      status := .selected
      detail := s!"{family.expansionName}, coefficients checked by the kernel"
    }]
    finalAttribution? := some family.expansionName
  }

end CAS.Command.ClassicalPolynomials
