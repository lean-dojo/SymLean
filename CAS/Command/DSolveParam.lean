/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.DSolveOrder
public import CAS.Command.ParamSystems
public import CAS.Calculus.ExpTrigPrimitive
public import CAS.Constant.Search.Ladder
public meta import CAS.Constant.Search.Ladder
public meta import CAS.Integration.ExponentialTrig
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# First-order equations with symbolic coefficients: `#cas [dsolve y x]`

`#cas [dsolve y x] (y' + p * y = q)` with `p` a constant expression in other variables and `q` a
sum of terms `c xᵏ e ^ (a x) cos (b x)`, `c xᵏ e ^ (a x) sin (b x)` (parameters allowed) uses
the integrating factor `e ^ (p x)` and proves, for all values of the parameters, that the
solutions are `y = (Q + C) e ^ (-p x)` with `Q` a primitive of `e ^ (p x) q`. The conditions
with parameters that the primitive needs, such as `(p + a) ^ 2 + b ^ 2 ≠ 0`, are hypotheses of
the theorem, and the `Conditions` line of the report lists them. Equations of higher order and
initial values are refused.

## Implementation notes

`logParam` reads the coefficients of `y'` and of `y` as partial derivatives of `lhs - rhs`; the
first must be a nonzero rational constant, the second free of `x`. `terms?` (see
`CAS/Integration/ExponentialTrig.lean`) splits `q` into terms `c xᵏ e ^ (a x) cos (b x)` and
`c xᵏ e ^ (a x) sin (b x)`, and the factor `e ^ (p x)` turns each rate `a` into `p + a`. Each term
has its primitive in closed form, `CAS.ExpTrig.primPair` or `CAS.ExpTrig.primExp`, and
`CAS.ExpTrig.hasDerivAt_primPair` and `CAS.ExpTrig.hasDerivAt_primExp` prove its derivative for
all real rates and frequencies under `(p + a) ^ 2 + b ^ 2 ≠ 0` or `p + a ≠ 0`, so the parameters
stay symbolic; see `CAS/Calculus/ExpTrigPrimitive.lean`. When `ring` proves that `p + a` is a
constant for all values of the parameters (`constantValue?`), the primitive has that constant as its
rate, and for the constant `0` it is `c xᵏ⁺¹ / (k + 1)` (`CAS.ExpTrig.hasDerivAt_primPow`), without
a condition. A condition whose left side is such a constant, or has no parameters and a sign that
the search of `#cas [sign]` finds, as `1 + √2 ^ 2`, is proved (`constantNe?`); the others become the
hypotheses `h0`, `h1`, …. A tactic proof restates the equation as `y' + p y = q` (`simp`,
`push_cast`, `linear_combination`), and `LinearODE.firstOrder_iff` gives the family; see
`CAS/Calculus/LinearODEVariable.lean`.
-/

public meta section

namespace CAS.Command.DSolveParam

open Lean Elab Command Meta Term
open CAS.Command.InfoView
open CAS.Command.SpecialFunctions
open CAS.Command.ExpPolynomials
open CAS.IntegrationPlanner.ExponentialTrig
open CAS.Verified.Expr

/-- The proof by `ring` that two evaluations of closed or parametric expressions are equal. -/
def evalRing : TermElabM (TSyntax `tactic) :=
  `(tactic| ((try simp only [Verified.Expr.eval, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]) <;> push_cast <;> ring1))

/-- The rational number `c` and a proof of `value = c` for all values of the parameters `params`,
when `ring` proves that `source`, with real value `value`, does not depend on them. `c` is the
value of `source` where every variable is `2`. -/
def constantValue? {N : Nat} (params : Array (TSyntax `ident)) (source : Verified.Expr (Fin N))
    (value : TSyntax `term) : TermElabM (Option (ℚ × TSyntax `term)) := do
  let some c := exactValue? (fun _ ↦ (2 : ℚ)) source | return none
  let cT ← real c
  let mut statement ← `($value = ($cT : ℝ))
  for p in params.reverse do
    statement ← `(∀ $p:ident : ℝ, $statement)
  let state ← saveState
  try
    let type ← elabType statement
    let arguments : Array (TSyntax `term) := params.map fun p ↦ ⟨p.raw⟩
    let proof ← withoutErrToSorry <| elabTermEnsuringType (← `(by
      intro $arguments*
      $(← evalRing):tactic)) type
    withoutErrToSorry synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasSorry || proof.hasExprMVar then
      state.restore
      return none
    return some (c, ← `($(← exprToSyntax proof) $arguments*))
  catch _ =>
    state.restore
    return none

/-- A proof of `value ≠ 0` for the real value `value` of `source`, when `source` has no variables
and the sign search (`Constant.Search.sign`) finds its sign within `cas.constant.maxBits`. -/
def constantNe? {N : Nat} (source : Verified.Expr (Fin N)) (value : TSyntax `term) :
    TermElabM (Option (TSyntax `term)) := do
  if (List.finRange N).any (source.containsVar ·) then return none
  let closed : Verified.Expr (Fin 0) := source.mapVars fun _ ↦ .nat 0
  let maxBits := Constant.Search.cas.constant.maxBits.get (← getOptions)
  let .decided _ cert ← Constant.Search.sign closed maxBits | return none
  let sign ← Constant.Search.signProof (← quoteVerifiedExpr closed) cert
  let ne ← mkAppM (if 0 < cert.lo then ``LT.lt.ne' else ``LT.lt.ne) #[sign]
  let equal ← `(by $(← evalRing):tactic)
  return some (← `((ne_of_eq_of_ne $equal $(← exprToSyntax ne) : $value ≠ 0)))

/-- The primitive of a sum of terms, the theorem term for its derivative, and the conditions that
are not proved (`constantValue?`, `constantNe?`), named `h0`, `h1`, … in order. The coefficients are
evaluated in `env0`, with `x` replaced by `0`. A rate that is a constant `c` for all values of the
parameters (`constantValue?`) enters the primitive as `c`, and as `xᵏ⁺¹ / (k + 1)` for `c = 0`. -/
def buildPrimitive {N : Nat} (env0 : TSyntax `term) (x : TSyntax `ident)
    (params : Array (TSyntax `ident))
    (ts : List (Bool × CAS.IntegrationPlanner.ExponentialTrig.Term N)) :
    TermElabM (TSyntax `term × TSyntax `term × Array (TSyntax `term)) := do
  let xT : TSyntax `term := ⟨x.raw⟩
  let quote (source : Verified.Expr (Fin N)) : TermElabM (TSyntax `term) := do
    exprToSyntax (← quoteVerifiedExpr source)
  let constant (q : ℚ) : Verified.Expr (Fin N) :=
    (ratExpr q).mapVars fun _ ↦ (.nat 0 : Verified.Expr (Fin N))
  -- For each term: its primitive, the derivative theorem, the coefficient, the condition and
  -- its proof, or `none` when it is a hypothesis.
  let mut pieces : Array (TSyntax `term × TSyntax `term × TSyntax `term × TSyntax `term ×
    Option (TSyntax `term)) := #[]
  for (negative, t) in ts do
    let cT ← `(Verified.Expr.eval $env0 $(← quote t.coeff))
    let cT ← if negative then `(-$cT) else pure cT
    let kT : TSyntax `term := ⟨Syntax.mkNumLit (toString t.power)⟩
    let some a := t.rate | throwError "dsolve: a term without exponential factor"
    let aT ← `(Verified.Expr.eval $env0 $(← quote a))
    -- The primitive has the rate `rT`, the constant `c` when the rate `a` is `c` for all values of
    -- the parameters; `restated` gives its derivative with the rate `a`.
    let value? ← constantValue? params a aT
    let (rate, rT) ← match value? with
      | some (c, _) => pure (constant c, ← real c)
      | none => pure (a, aT)
    let restated (rule comp derivative : TSyntax `term) : TermElabM (TSyntax `term) :=
      match value? with
      | some (_, h) => `(fun h ↦ (show HasDerivAt (fun $x:ident ↦ $comp) $derivative $xT from
          ($rule h).congr_deriv (by rw [$h:term])))
      | none => pure rule
    let provedNe (e : TSyntax `term) (source : Verified.Expr (Fin N)) :
        TermElabM (TSyntax `term × Option (TSyntax `term)) := do
      let cond ← `($e ≠ 0)
      match ← constantValue? params source e with
      | some (c, h) =>
          if c = 0 then
            throwError "dsolve: a term of the right side has the frequency 0 for all values of \
              the parameters; write it without the sine or cosine"
          return (cond, some (← `((by rw [$h:term]; norm_num : $cond))))
      | none => return (cond, ← constantNe? source e)
    -- The primitive, its derivative theorem, and its condition with a proof.
    let (comp, rule, cond, condProof) ← match t.freq with
      | some (b, isSin) => do
          let bT ← `(Verified.Expr.eval $env0 $(← quote b))
          let (cond, condProof) ←
            provedNe (← `($rT ^ 2 + $bT ^ 2)) (.add (.pow rate 2) (.pow b 2))
          let pair ← `(fun h ↦ CAS.ExpTrig.hasDerivAt_primPair h $kT $xT)
          let power ← `($xT ^ $kT * Real.exp ($aT * $xT))
          let (comp, rule, derivative) ← if isSin then
              pure (← `((CAS.ExpTrig.primPair $rT $bT $kT).2 $xT), ← `(fun h ↦ ($pair h).2),
                ← `($power * Real.sin ($bT * $xT)))
            else
              pure (← `((CAS.ExpTrig.primPair $rT $bT $kT).1 $xT), ← `(fun h ↦ ($pair h).1),
                ← `($power * Real.cos ($bT * $xT)))
          pure (comp, ← restated rule comp derivative, cond, condProof)
      | none => do
          let derivative ← `($xT ^ $kT * Real.exp ($aT * $xT))
          if let some (0, h) := value? then
            pure (← `($xT ^ ($kT + 1) / ((($kT : ℕ) : ℝ) + 1)),
              ← `(fun h ↦ CAS.ExpTrig.hasDerivAt_primPow h $kT $xT), ← `($aT = 0), some h)
          else
            let (cond, condProof) ← provedNe rT rate
            let comp ← `(CAS.ExpTrig.primExp $rT $kT $xT)
            pure (comp, ← restated (← `(fun h ↦ CAS.ExpTrig.hasDerivAt_primExp h $kT $xT)) comp
              derivative, cond, condProof)
    pieces := pieces.push (← `($cT * $comp), rule, cT, cond, condProof)
  -- The primitive and the derivative.
  let mut Fbody : Option (TSyntax `term) := none
  let mut hyps : Array (TSyntax `term) := #[]
  let mut haves : Array (TSyntax `term) := #[]
  for (piece, rule, cT, cond, proof?) in pieces do
    Fbody := some (← match Fbody with
      | none => pure piece
      | some acc => `($acc + $piece))
    let condProof ← match proof? with
      | some proof => pure proof
      | none => do
        let hname := mkIdent (Name.mkSimple s!"h{hyps.size}")
        hyps := hyps.push cond
        pure ⟨hname.raw⟩
    haves := haves.push (← `((($rule) $condProof).const_mul $cT))
  let some Fb := Fbody | throwError "dsolve: no term"
  let mut total := haves[0]!
  for h in haves.toList.drop 1 do
    total ← `(($total).fun_add $h)
  return (Fb, total, hyps)

/-- The parameters of `e`: its identifiers other than `x`, `y`, the derivatives of `y` up to
`order` and the names of functions and constants. -/
def parameters (y x : Name) (order : Nat) (e : Syntax) : List Name :=
  let skip := ParamSystems.functionNames ++ [`Real.exp, `Real.sin, `Real.cos, `Real.pi, `e]
  let derivatives := (List.range (order + 1)).map (DSolveOrder.primed y)
  ((ExpPolynomials.identifiers e).toList.filter fun n ↦ !n.isAnonymous && n != x &&
    !derivatives.contains n && !skip.contains n).eraseDups

/-- Run `#cas [dsolve y x] (a y' + p y = q)` with symbolic `p`, for an equation of order
`order` whose parameters are not empty. -/
def logParam (ref : Syntax) (y x : TSyntax `ident) (conditions : Array (TSyntax `term))
    (input : Syntax) (order : Nat) : CommandElabM Unit := do
  let (lhs, rhs) ← match unparen input with
    | `($l:term = $r:term) => pure (l, r)
    | _ => throwErrorAt input "dsolve: expected an equation lhs = rhs"
  let yName := y.getId
  let d1 := DSolveOrder.primed yName 1
  let params := parameters yName x.getId order input
  if order ≥ 2 then
    throwErrorAt input "dsolve: symbolic coefficients are treated for first-order equations"
  unless conditions.isEmpty do
    throwErrorAt input "dsolve: initial values with symbolic coefficients are not treated"
  let names := [x.getId, yName, d1] ++ params
  let reified ← parseExact (← `($lhs - $rhs)) names
  let N := reified.names.length
  let E := reified.expr
  unless 3 ≤ N do throwErrorAt input "dsolve: the equation could not be read"
  let varIs (i : Fin N) (k : Nat) : Bool := i.val = k
  let coefficient (k : Nat) : Verified.Expr (Fin N) :=
    if h : k < N then Verified.Expr.simplify (E.diff ⟨k, h⟩) else .nat 0
  let cTop := coefficient 2
  let cY := coefficient 1
  let mentions (c : Verified.Expr (Fin N)) (ks : List Nat) : Bool :=
    (List.finRange N).any fun i ↦ ks.contains i.val && c.containsVar i
  if mentions cTop ((List.range N)) || mentions cY [0, 1, 2] then
    throwErrorAt input "dsolve: the equation must be linear, with a coefficient of y free of x"
  let some top := exactValue? (fun _ ↦ (0 : ℚ)) cTop
    | throwErrorAt input "dsolve: the coefficient of {d1} must be a rational constant"
  if top = 0 then throwErrorAt input "dsolve: the coefficient of {d1} vanishes"
  let F0 : Verified.Expr (Fin N) := Verified.Expr.simplify (E.mapVars fun i ↦
    if varIs i 1 || varIs i 2 then .nat 0 else .var i)
  let constant (q : ℚ) : Verified.Expr (Fin N) :=
    (ratExpr q).mapVars fun _ ↦ (.nat 0 : Verified.Expr (Fin N))
  let pE : Verified.Expr (Fin N) := .mul (constant (1 / top)) cY
  let qE : Verified.Expr (Fin N) := .mul (constant (-1 / top)) F0
  let some ts := terms? qE
    | throwErrorAt input "dsolve: the right side is not a sum of terms x ^ k e ^ (a x) \
        cos (b x) and x ^ k e ^ (a x) sin (b x)"
  -- `e ^ (p x) q`: every term gets the exponent `p + a`.
  let shifted := ts.map fun (s, t) ↦
    (s, { t with rate := some (match t.rate with | some a => .add pE a | none => pE) })
  let xT : TSyntax `term := ⟨x.raw⟩
  let yT : TSyntax `term := ⟨y.raw⟩
  let paramIdents : Array (TSyntax `ident) := params.toArray.map mkIdent
  let paramTerms : Array (TSyntax `term) := paramIdents.map fun i ↦ ⟨i.raw⟩
  let proof ← liftTermElabM do
    let quote (source : Verified.Expr (Fin N)) : TermElabM (TSyntax `term) := do
      exprToSyntax (← quoteVerifiedExpr source)
    let zero : TSyntax `term ← `((0 : ℝ))
    let envEntries := #[xT, ← `($yT $xT), ← `(deriv $yT $xT)] ++ paramTerms
    let env0Entries := #[zero, zero, zero] ++ paramTerms
    let envXEntries := #[xT, zero, zero] ++ paramTerms
    let env ← `(![$envEntries,*])
    let env0 ← `(![$env0Entries,*])
    let envX ← `(![$envXEntries,*])
    let ET ← quote E
    let pT ← `(Verified.Expr.eval $env0 $(← quote pE))
    let qT ← `(fun $x:ident ↦ Verified.Expr.eval $envX $(← quote qE))
    let (Qb, total, hyps) ← buildPrimitive env0 x paramIdents shifted
    let topT ← real top
    let simpEval ← `(tactic| simp only [Verified.Expr.eval, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Int.cast_one, Int.cast_zero])
    let C := mkIdent `C
    let mut core : TSyntax `term ← `(∀ $y:ident : ℝ → ℝ, Differentiable ℝ $yT →
      ((∀ $x:ident, Verified.Expr.eval $env $ET = 0) ↔
        ∃ $C:ident : ℝ, ∀ $x:ident, $yT $xT = ($Qb + $C) * Real.exp (-($pT * $xT))))
    for c in hyps.reverse do
      core ← `($c → $core)
    for p in paramIdents.reverse do
      core ← `(∀ $p:ident : ℝ, $core)
    let introHyps : Array (TSyntax `term) := (Array.range hyps.size).map fun i ↦
      ⟨(mkIdent (Name.mkSimple s!"h{i}")).raw⟩
    let introArgs : Array (TSyntax `term) := paramTerms ++ introHyps ++ #[⟨y.raw⟩]
    let proofT ← `(by
      intro $introArgs* hy
      obtain hP : ∀ $x:ident, HasDerivAt (fun $x:ident ↦ $pT * $xT) $pT $xT := fun $x:ident ↦ by
        simpa using (hasDerivAt_id $xT).const_mul $pT
      obtain hQ : ∀ $x:ident, HasDerivAt (fun $x:ident ↦ $Qb)
          (Real.exp ($pT * $xT) * $qT $xT) $xT := fun $x:ident ↦ by
        refine ($total).congr_deriv ?_
        $simpEval:tactic
        try simp only [add_mul, Real.exp_add]
        ring_nf
      obtain hbridge : (∀ $x:ident, Verified.Expr.eval $env $ET = 0) ↔
          ∀ $x:ident, deriv $yT $xT + ((fun _ ↦ $pT) $xT) * $yT $xT = $qT $xT := by
        apply forall_congr'
        intro $x:ident
        $simpEval:tactic
        push_cast
        constructor
        · intro h
          linear_combination (norm := first | ring1 | ring_nf) (1 / $topT) * h
        · intro h
          linear_combination (norm := first | ring1 | ring_nf) ($topT) * h
      rw [hbridge]
      exact LinearODE.firstOrder_iff hP hQ hy)
    elabCheckedProof "dsolve" core proofT
  let proof ← liftTermElabM <| DSolveOrder.cleanDSolveProof proof [``Matrix.head_cons]
    [``CAS.ExpTrig.primPair, ``CAS.ExpTrig.baseCos, ``CAS.ExpTrig.baseSin, ``CAS.ExpTrig.primExp]
  let report ← liftTermElabM do
    evidenceReportMessage
      #[← CAS.Tactic.Explanation.UncheckedExplanationStep.ofProof
        "The general solution by the integrating factor, and every solution has this form"
        proof]
  let answer ← liftTermElabM do
    let some rhs ← solutionRhs (← inferType proof) | pure "see the statement"
    pure s!"{yName}({x.getId}) = {rhs}"
  -- The hypotheses on the parameters, such as `k + 2 ≠ 0`, read off the statement.
  let conditions ← liftTermElabM do
    forallTelescope (← inferType proof) fun binders _ ↦
      binders.filterMapM fun binder ↦ do
        let type ← instantiateMVars (← inferType binder)
        if type.ne?'.isSome then return some (← renderProp type) else return none
  logReport ref {
    domain := s!"{x.getId} ∈ ℝ"
    input := surfaceText input
    inputType := "linear equation of order one with symbolic coefficients"
    output := answer
    outputType := "integrating factor e ^ (p x)"
    conditions? := if conditions.isEmpty then none else some ("; ".intercalate conditions.toList)
  } #[report]

end CAS.Command.DSolveParam
