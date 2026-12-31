/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.QuadraticMinimum
public import CAS.Command.GeneratingFunctionSolver
public import Mathlib.Tactic.NormNum.NatFib
public meta import CAS.Command.GeneratingFunctionSolver

/-!
# Generating functions of sequences with linear recurrences

`solveRecurrent` finds the generating function of a sum of terms `c * n ^ k * r ^ n * w (n + i)`,
where `w` satisfies a linear recurrence with constant coefficients. Such a `w` is one of
`cos (n * t + s)`, `sin (n * t + s)`, `cosh (n * t + s)`, `sinh (n * t + s)`, `exp (n * t + s)` and
the Fibonacci numbers, or a sequence that is given by a recurrence, whose right side may contain
terms `c * n ^ k * r ^ n`.

The generating function is a rational function `P / Q`. A recurrence with the characteristic
polynomial `χ` of degree `d` gives the factor `((r x) ^ d * χ (1 / (r x))) ^ (k + 1)` of `Q`, and
`P` comes from the first values. The proof checks that the coefficients of `Q * ∑ a n * x ^ n` from
the degree of `Q` on are zero, a ring identity after the recurrences are inserted, and that the
first ones are those of `P`. Common factors of `P` and `Q` are cancelled before the conditions on
`x` are stated, so a zero of `Q` that is not a pole gives no condition.
-/

@[expose] public section

namespace CAS.GeneratingFunction

/-- The constant polynomial `1` has no zero. -/
theorem noZero_one (ρ : ℝ) : NoZero [1] ρ := fun z _ ↦ by simp [horner]

end CAS.GeneratingFunction
end

public meta section

namespace CAS.Command.GeneratingFunction

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Command.Telescoping
open CAS.Command.Stability (prove?)
open CAS.Command.Expectation (AtomM atom)
open CAS.Command.RationalIdentity (readWithReciprocals polynomialOf?)
open CAS.Elaboration.RealExpression (realNumeral realNatCast)

/-! ## Reading -/

/-- A term `coefficient * n ^ degree * rate ^ n * w (n + shift)`, where `w` is the sequence with the
number `rule`, or `1`. The coefficient and the rate are readings over the atoms. -/
structure Monomial where
  /-- The coefficient. -/
  coefficient : Verified.Expr ℕ := .nat 1
  /-- The exponent of `n`. -/
  degree : ℕ := 0
  /-- The base of the power. -/
  rate : Verified.Expr ℕ := .nat 1
  /-- The number of the sequence and its shift. -/
  factor? : Option (ℕ × ℕ) := none

/-- The kind of a recurrence, which determines the conditions on `x`. -/
inductive RuleKind where
  /-- `cos` and `sin` of `n * t + s`. -/
  | circular
  /-- `cosh` and `sinh` of `n * t + s`, with the term `t`. -/
  | hyperbolic (t : Lean.Expr)
  /-- Any other recurrence. -/
  | general

/-- A sequence `w` with `w (n + d) = c₀ * w n + ⋯ + rest n`. -/
structure Rule where
  /-- The function `fun n ↦ w n`. -/
  sequence : Lean.Expr
  /-- The term `w n` in the input for a sequence that is not a local variable. -/
  source? : Option Lean.Expr
  /-- The kind. -/
  kind : RuleKind
  /-- The coefficients `c₀, …` as terms and as readings. -/
  coefficients : Array (Lean.Expr × Verified.Expr ℕ)
  /-- The part of the right side without `w`. -/
  rest : Array Monomial
  /-- The function `fun n ↦ rest n`, when it is not zero. -/
  rest? : Option Lean.Expr
  /-- The first values as terms and as readings. -/
  initial : Array (Lean.Expr × Verified.Expr ℕ)
  /-- The proofs that these are the first values. -/
  initialProofs : Array Lean.Expr
  /-- The proof of `∀ n, w (n + d) = c₀ * w n + ⋯ + rest n`. -/
  proof : Lean.Expr

/-- The right side of a rule for the sequence `w` at an index. -/
def Rule.right (rule : Rule) (w : Lean.Expr) (n? : Option Lean.Expr) (offset : ℕ) :
    MetaM Lean.Expr := do
  let mut sum? : Option Lean.Expr := none
  let mut terms := #[]
  for (c, i) in rule.coefficients.zipIdx do
    terms := terms.push (← mkAppM ``HMul.hMul #[c.1, .app w (← index n? (offset + i))])
  if let some rest := rule.rest? then
    terms := terms.push (rest.beta #[← index n? offset])
  for term in terms do
    sum? := some (← match sum? with
      | none => pure term
      | some sum => mkAppM ``HAdd.hAdd #[sum, term])
  match sum? with
  | some sum => return sum
  | none => realNumeral 0

/-- The state of the reader: the sequences with their recurrences. -/
abbrev RuleM := StateRefT (Array Rule) AtomM

/-- The variables of a reading: the index `n`, and the sequence that is given by a recurrence, with
its number. -/
structure Scope where
  /-- The index. -/
  n : Lean.Expr
  /-- The sequence that is a local variable. -/
  given? : Option Lean.Expr := none

/-- The difference and the start of an arithmetic progression of natural numbers `α n + β`, where
`α` is a numeral. -/
partial def progression? (n k : Lean.Expr) : MetaM (Option (ℕ × Lean.Expr)) := do
  if k == n then return some (1, mkNatLit 0)
  if !k.containsFVar n.fvarId! then return some (0, k)
  let combine (operation : Name) (a b : Lean.Expr) : MetaM Lean.Expr := do
    if let (some p, some q) := (a.nat?, b.nat?) then
      return mkNatLit (if operation == ``HAdd.hAdd then p + q else p * q)
    if operation == ``HAdd.hAdd then
      if a.nat? == some 0 then return b
      if b.nat? == some 0 then return a
    mkAppM operation #[a, b]
  match k.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      let some (α, β) ← progression? n a | return none
      let some (γ, δ) ← progression? n b | return none
      return some (α + γ, ← combine ``HAdd.hAdd β δ)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      let some (α, β) ← progression? n a | return none
      let some (γ, δ) ← progression? n b | return none
      match α, γ, β.nat?, δ.nat? with
      | 0, γ, some c, _ => return some (c * γ, ← combine ``HMul.hMul β δ)
      | α, 0, _, some c => return some (α * c, ← combine ``HMul.hMul β δ)
      | _, _, _, _ => return none
  | _ => return none

/-- A proof of an equation by ring normalization and evaluation, or an error. -/
def proveEquation (goal : Lean.Expr) : MetaM Lean.Expr := do
  let some proof ← prove? goal (← `(tactic| first
      | ring1
      | (push_cast; ring1)
      | (push_cast; field_simp; ring1)))
    | throwError "internal error: no proof of{indentExpr goal}"
  return proof

/-- The term as `simp` writes it, with a proof, when this removes the function `name`. -/
private def evaluated (name : Name) (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let saved ← saveState
  try
    let context ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let (result, _) ← simp e context (simprocs := #[← Simp.getSimprocs])
    let known (e : Lean.Expr) : Bool := (e.find? fun e ↦ e.isConst && [name, ``Real.cos, ``Real.sin,
      ``Real.exp, ``Real.cosh, ``Real.sinh, ``Real.sqrt].contains e.constName!).isNone
    if known result.expr then return (result.expr, ← result.getProof)
  catch _ => pure ()
  saved.restore
  return (e, ← mkEqRefl e)

/-- The sequence `f (L n)` for one of the functions with a recurrence, where `L n = t * n + s`. -/
private def functionRule (scope : Scope) (f : Name) (e L : Lean.Expr) : RuleM Rule := do
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let cast ← realNatCast scope.n
  let (t, s) ← show MetaM _ from do
    let (reading, atoms) ← (readWithReciprocals (← pushCasts L).1 : AtomM _).run #[cast]
    let N := atoms.size - 1
    let some p := polynomialOf? (N := N + 1) reading
      | throwError "the argument{indentExpr L}\nis not a linear form in the index"
    unless Multivariate.degreeIn 0 p ≤ 1 &&
        (atoms.toList.drop 1).all (!·.containsFVar scope.n.fvarId!) do
      throwError "the argument{indentExpr L}\nis not a linear form in the index"
    let term (k : ℕ) : MetaM Lean.Expr := do
      Expectation.ratFunTerm atoms (.ofPoly (Multivariate.coefficientIn 0 k p))
    return (← term 1, ← term 0)
  let line ← mkLambdaFVars #[scope.n] L
  let at' (i : ℕ) : Lean.Expr := line.beta #[mkNatLit i]
  let step ← withLocalDeclD `n nat fun n ↦ do
    let goal ← mkEq (line.beta #[← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]])
      (← mkAppM ``HAdd.hAdd #[line.beta #[n], t])
    mkLambdaFVars #[n] (← proveEquation goal)
  let step ← withLocalDeclD `n nat fun n ↦ do
    mkExpectedTypeHint step (← mkForallFVars #[n] (← mkEq
      (.app line (← mkAppM ``HAdd.hAdd #[n, mkNatLit 1])) (← mkAppM ``HAdd.hAdd #[.app line n, t])))
  let start ← proveEquation (← mkEq (at' 0) s)
  let next ← proveEquation (← mkEq (at' 1) (← if s.nat? == some 0 then pure t else
    mkAppM ``HAdd.hAdd #[t, s]))
  let function := mkConst f
  let value (k : ℕ) (argument same : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let (v, proof) ← evaluated f (.app function argument)
    let proof ← mkEqTrans (← mkCongrArg function same) proof
    return (v, ← mkExpectedTypeHint proof (← mkEq (.app function (at' k)) v))
  let first ← value 0 s start
  let (rule, companion, kind) ← match f with
    | ``Real.cos => pure (``CAS.GeneratingFunction.cos_rule, ``Real.cos, RuleKind.circular)
    | ``Real.sin => pure (``CAS.GeneratingFunction.sin_rule, ``Real.cos, RuleKind.circular)
    | ``Real.cosh => pure (``CAS.GeneratingFunction.cosh_rule, ``Real.cosh, RuleKind.hyperbolic t)
    | ``Real.sinh => pure (``CAS.GeneratingFunction.sinh_rule, ``Real.cosh, RuleKind.hyperbolic t)
    | ``Real.exp => pure (``CAS.GeneratingFunction.exp_rule, ``Real.exp, RuleKind.general)
    | _ => throwError "internal error"
  let (c, hc) ← evaluated companion (.app (mkConst companion) t)
  let proof ← mkAppOptM rule #[line, t, c, step, hc]
  let read (e : Lean.Expr) : RuleM (Lean.Expr × Verified.Expr ℕ) := do
    return (e, ← (readWithReciprocals e : AtomM _))
  let sequence ← mkLambdaFVars #[scope.n] e
  let common : Rule := {
    sequence, source? := some e, kind, rest := #[], rest? := none, proof, coefficients := #[]
    initial := #[], initialProofs := #[] }
  if f == ``Real.exp then
    return { common with
      coefficients := #[← read c], initial := #[← read first.1], initialProofs := #[first.2] }
  let second ← value 1 (← if s.nat? == some 0 then pure t else mkAppM ``HAdd.hAdd #[t, s]) next
  let minusOne ← mkAppOptM ``Neg.neg #[real, none, ← realNumeral 1]
  return { common with
    coefficients := #[← read minusOne, ← read (← mkAppM ``HMul.hMul #[← realNumeral 2, c])]
    initial := #[← read first.1, ← read second.1]
    initialProofs := #[first.2, second.2] }

/-- The Fibonacci numbers `F (α n + β)`. `Nat.fib` is the only sequence of Mathlib with a recurrence
that the parser of `#cas` reads, so its rule is built in. Other sequences come with their
recurrence. -/
private def fibonacciRule (scope : Scope) (e k : Lean.Expr) : RuleM Rule := do
  let nat := mkConst ``Nat
  let some (α, β) ← progression? scope.n k
    | throwError "the index{indentExpr k}\nof the Fibonacci numbers is not of the form α n + β"
  let some β := β.nat?
    | throwError "the index{indentExpr k}\nof the Fibonacci numbers contains a parameter"
  unless α ≤ 40 && β ≤ 200 do throwError "the index{indentExpr k}\nis too large"
  let a := α - 1
  let line ← mkLambdaFVars #[scope.n] k
  let numeral (q : ℤ) : MetaM Lean.Expr := do
    let k ← realNumeral q.natAbs
    if q < 0 then mkAppM ``Neg.neg #[k] else return k
  let first : ℤ := (-1) ^ a
  let second : ℤ := 2 * Nat.fib a + Nat.fib (a + 1)
  let c₀ ← numeral first
  let c₁ ← numeral second
  let evaluate ← `(tactic| (norm_num; done))
  let some proof ← withLocalDeclD `n nat fun n ↦ do
      let next := line.beta #[← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]]
      let right ← mkAppM ``HAdd.hAdd #[line.beta #[n],
        ← mkAppM ``HAdd.hAdd #[mkNatLit a, mkNatLit 1]]
      let some step ← prove? (← mkEq next right) (← `(tactic| ring)) | return none
      let step ← mkLambdaFVars #[n] step
      let step ← mkExpectedTypeHint step (← mkForallFVars #[n] (← mkEq
        (.app line (← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]))
        (← mkAppM ``HAdd.hAdd #[.app line n, ← mkAppM ``HAdd.hAdd #[mkNatLit a, mkNatLit 1]])))
      let partially ← mkAppOptM ``CAS.GeneratingFunction.fib_rule
        #[line, mkNatLit a, c₀, c₁, step]
      let .forallE _ d₀ (.forallE _ d₁ _ _) _ ← inferType partially | return none
      let some h₀ ← prove? d₀ evaluate | return none
      let some h₁ ← prove? d₁ evaluate | return none
      return some (mkApp2 partially h₀ h₁)
    | throwError "internal error: no recurrence for{indentExpr e}"
  let initial (i : ℕ) : MetaM (Lean.Expr × Lean.Expr) := do
    let v ← realNumeral (Nat.fib (α * i + β))
    let sequence ← mkLambdaFVars #[scope.n] e
    let some proof ← prove? (← mkEq (sequence.beta #[mkNatLit i]) v) evaluate
      | throwError "internal error: no value of{indentExpr e}"
    return (v, proof)
  let read (e : Lean.Expr) : RuleM (Lean.Expr × Verified.Expr ℕ) := do
    return (e, ← (readWithReciprocals e : AtomM _))
  let v₀ ← initial 0
  let v₁ ← initial 1
  return {
    sequence := ← mkLambdaFVars #[scope.n] e
    source? := some e, kind := .general, rest := #[], rest? := none, proof
    coefficients := #[← read c₀, ← read c₁]
    initial := #[← read v₀.1, ← read v₁.1]
    initialProofs := #[v₀.2, v₁.2] }

/-- The number of the rule for the term `e`, which `make` finds. -/
private def ruleIndex (e : Lean.Expr) (make : RuleM Rule) : RuleM ℕ := do
  for (rule, i) in (← getThe (Array Rule)).zipIdx do
    if rule.source? == some e then return i
  let rule ← make
  modifyGetThe (Array Rule) fun rules ↦ (rules.size, rules.push rule)

/-- The product of two terms. -/
private def Monomial.mul (a b : Monomial) : MetaM Monomial := do
  let factor? ← match a.factor?, b.factor? with
    | some _, some _ =>
        throwError "a product of two sequences that are given by recurrences is not read"
    | some f, none | none, some f => pure (some f)
    | none, none => pure none
  let times (a b : Verified.Expr ℕ) : Verified.Expr ℕ := match a, b with
    | .nat 1, b => b
    | a, .nat 1 => a
    | a, b => .mul a b
  return {
    coefficient := times a.coefficient b.coefficient, degree := a.degree + b.degree
    rate := times a.rate b.rate, factor? }

/-- Read a function of the index as a sum of monomials. -/
partial def readMonomials (scope : Scope) (e : Lean.Expr) : RuleM (Array Monomial) := do
  let e := (← instantiateMVars e).consumeMData
  let parameter (e : Lean.Expr) : RuleM (Verified.Expr ℕ) := (readWithReciprocals e : AtomM _)
  let depends (e : Lean.Expr) : Bool := e.containsFVar scope.n.fvarId!
  if !depends e then return #[{ coefficient := ← parameter e }]
  let read := readMonomials scope
  let product (p q : Array Monomial) : RuleM (Array Monomial) := do
    let mut result := #[]
    for a in p do for b in q do result := result.push (← a.mul b)
    return result
  let negate (p : Array Monomial) : Array Monomial :=
    p.map fun a ↦ { a with coefficient := .neg a.coefficient }
  let power (p : Array Monomial) (k : ℕ) : RuleM (Array Monomial) := do
    unless k ≤ 20 do throwError "an exponent is over 20"
    let mut result := #[{}]
    for _ in [0:k] do result ← product result p
    return result
  let unread {α : Type} : RuleM α := throwError "the term{indentExpr e}\nis not read next to a \
    sequence with a linear recurrence, only polynomials in the index and powers r ^ n are"
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← read a) ++ (← read b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← read a) ++ negate (← read b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => product (← read a) (← read b)
  | (``Neg.neg, #[_, _, a]) => return negate (← read a)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      product (← read a) (← read (← mkAppM ``Inv.inv #[b]))
  | (``Inv.inv, #[_, _, a]) =>
      if let (``HMul.hMul, #[_, _, _, _, b, c]) := a.getAppFnArgs then
        return ← product (← read (← mkAppM ``Inv.inv #[b])) (← read (← mkAppM ``Inv.inv #[c]))
      let (``HPow.hPow, #[_, _, _, _, b, k]) := a.getAppFnArgs | unread
      if depends b then unread
      read (← mkAppM ``HPow.hPow #[← mkAppM ``Inv.inv #[b], k])
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      if let some k := k.nat? then return ← power (← read a) k
      if depends a then unread
      let some (α, β) ← progression? scope.n k | unread
      let base ← parameter a
      let coefficient ← match β.nat? with
        | some 0 => pure (.nat 1)
        | some b => pure (.pow base b)
        | none => parameter (← mkAppM ``HPow.hPow #[a, β])
      return #[{ coefficient, rate := if α = 1 then base else .pow base α }]
  | (``Nat.cast, #[_, _, k]) =>
      if k == scope.n then return #[{ degree := 1 }]
      match k.getAppFnArgs with
      | (``Nat.fib, #[j]) =>
          return #[{ factor? := some (← ruleIndex e (fibonacciRule scope e j), 0) }]
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← read (← realNatCast a)) ++
          (← read (← realNatCast b))
      | (``HMul.hMul, #[_, _, _, _, a, b]) =>
          product (← read (← realNatCast a)) (← read (← realNatCast b))
      | _ => unread
  | (name, #[a]) =>
      if [``Real.cos, ``Real.sin, ``Real.cosh, ``Real.sinh, ``Real.exp].contains name then
        return #[{ factor? := some (← ruleIndex e (functionRule scope name e a), 0) }]
      match scope.given?, e with
      | some a, .app f k =>
          unless f == a do unread
          let some (1, i) ← progression? scope.n k
            | throwError "the index of{indentExpr e}\nis not {scope.n} + i"
          let some i := i.nat? | throwError "the index of{indentExpr e}\nis not {scope.n} + i"
          return #[{ factor? := some (0, i) }]
      | _, _ => unread
  | _ =>
      match scope.given?, e with
      | some a, .app f k =>
          unless f == a do unread
          let some (1, i) ← progression? scope.n k
            | throwError "the index of{indentExpr e}\nis not {scope.n} + i"
          let some i := i.nat? | throwError "the index of{indentExpr e}\nis not {scope.n} + i"
          return #[{ factor? := some (0, i) }]
      | _, _ => unread

/-- Whether the coefficients of the recurrence `h : ∀ n, left = right` for `a` do not depend on the
index. -/
def hasConstantCoefficients (a h : Lean.Expr) : MetaM Bool :=
  withLocalDeclD `n (mkConst ``Nat) fun n ↦ do
    let equation ← Core.betaReduce (← instantiateForall (← inferType h) #[n])
    let some (_, left, right) := equation.eq? | throwError "internal error"
    let reader := readMonomials { n, given? := some a } (← mkAppM ``HSub.hSub #[left, right])
    let (terms, _) ← ((reader.run' #[]) : AtomM _).run #[← realNatCast n]
    return terms.all fun t ↦ t.factor?.isNone || t.degree = 0

/-- The rule of the sequence `a` with the hypothesis `h : ∀ n, left = right`, a linear recurrence
with constant coefficients, and some first values, given as indices with the values and their
proofs. The other first values are parameters. -/
def recurrenceRule (a h : Lean.Expr) (initial : Array (ℕ × Lean.Expr × Lean.Expr))
    (scope : Scope) : RuleM Rule := do
  let nat := mkConst ``Nat
  let equation ← Core.betaReduce (← instantiateForall (← inferType h) #[scope.n])
  let some (_, left, right) := equation.eq? | throwError "internal error"
  let monomials ← readMonomials scope (← mkAppM ``HSub.hSub #[left, right])
  unless (← getThe (Array Rule)).isEmpty do
    throwError "the part of the recurrence without the sequence may contain only terms \
      c * n ^ k * r ^ n"
  let atoms ← getThe (Array Lean.Expr)
  let N := atoms.size
  let polynomial (reading : Verified.Expr ℕ) : RuleM (MvPoly N) := do
    let some p := polynomialOf? (N := N) reading
      | throwError "a coefficient of the recurrence is not a polynomial in the parameters and \
          their reciprocals"
    return p
  let term (p : MvPoly N) : MetaM Lean.Expr := Expectation.ratFunTerm atoms (.ofPoly p)
  let mut parts : Array (MvPoly N) := #[]
  let mut rest : Array Monomial := #[]
  for m in monomials do
    match m.factor? with
    | none => rest := rest.push m
    | some (_, i) =>
        unless m.degree = 0 && (polynomialOf? (N := N) m.rate).bind mvConstant? == some 1 do
          throwError "the coefficients of the recurrence depend on the index"
        while parts.size ≤ i do parts := parts.push []
        parts := parts.modify i (mvNormalize <| mvAdd · (← polynomial m.coefficient))
  while (parts.back?.any (·.isEmpty)) do parts := parts.pop
  let some last := parts.back? | throwError "the recurrence does not contain the sequence"
  let some lead := mvConstant? last
    | throwError "the leading coefficient of the recurrence, {← term last}, is not a number"
  let d := parts.size - 1
  let mut coefficients := #[]
  for c in parts.pop do
    let c ← term (mvNormalize (Sparse.scale (-lead⁻¹) c))
    coefficients := coefficients.push (c, ← (readWithReciprocals c : AtomM _))
  let factor := -lead⁻¹
  rest := rest.map fun m ↦ { m with coefficient := .mul (.rat factor.num factor.den) m.coefficient }
  let mut sum? : Option Lean.Expr := none
  for m in rest do
    let c ← term (mvNormalize (← polynomial m.coefficient))
    let rate ← term (mvNormalize (← polynomial m.rate))
    let c ← if m.degree = 0 then pure c else
      mkAppM ``HMul.hMul #[c, ← realPower (← realNatCast scope.n) m.degree]
    let c ← if rate.nat? == some 1 then pure c else
      mkAppM ``HMul.hMul #[c, ← mkAppM ``HPow.hPow #[rate, scope.n]]
    sum? := some (← match sum? with
      | none => pure c
      | some sum => mkAppM ``HAdd.hAdd #[sum, c])
  let rest? ← sum?.mapM fun sum ↦ mkLambdaFVars #[scope.n] sum
  let mut firsts := #[]
  let mut proofs := #[]
  for i in [0:d] do
    match initial.find? (·.1 = i) with
    | some (_, value, proof) =>
        firsts := firsts.push (value, ← (readWithReciprocals value : AtomM _))
        proofs := proofs.push proof
    | none =>
        let value := Lean.Expr.app a (mkNatLit i)
        firsts := firsts.push (value, ← (atom value : AtomM _))
  for (i, _, _) in initial do
    unless i < d do
      throwError "the recurrence has the order {d}, so an initial value has an index below {d}"
  let rule : Rule := {
    sequence := a, source? := none, kind := .general, coefficients, rest, rest?
    initial := firsts, initialProofs := proofs, proof := h }
  let proof ← withLocalDeclD `n nat fun n ↦ do
    let equation ← Core.betaReduce (← instantiateForall (← inferType h) #[n])
    let some (_, left, right) := equation.eq? | throwError "internal error"
    let value ← rule.right a (some n) 0
    let next := Lean.Expr.app a (← index (some n) d)
    let scale ← term (Algebra.constPoly N lead⁻¹)
    let goal ← mkEq (← mkAppM ``HSub.hSub #[next, ← Core.betaReduce value])
      (← mkAppM ``HMul.hMul #[← mkAppM ``HSub.hSub #[left, right], scale])
    let proof ← mkAppM ``Analysis.eq_of_sub_eq_mul #[← proveEquation goal, .app h n]
    mkLambdaFVars #[n] (← mkExpectedTypeHint proof (← mkEq next value))
  return { rule with proof }

/-- Whether a sequence contains a function with a linear recurrence. -/
def isRecurrent (sequence : Lean.Expr) : Bool :=
  sequence.isFVar || (sequence.find? fun e ↦ e.isConst && [``Nat.fib, ``Real.cos, ``Real.sin,
    ``Real.cosh, ``Real.sinh].contains e.constName! ||
    e.isAppOfArity ``Real.exp 1 && e.appArg!.hasLooseBVars).isSome

/-! ## The denominator -/

/-- A factor of the denominator with the condition under which it has no zero in the disc. -/
inductive Base (N : ℕ) where
  /-- `1 - r x`. -/
  | linear (r : MvPoly N)
  /-- `1 - 2 r c x + r² x²` with `c = cos t`. -/
  | circular (r c : MvPoly N)
  /-- `1 - 2 r c x + r² x²` with `c = cosh t`. -/
  | hyperbolic (r c : MvPoly N) (t : Lean.Expr)
  /-- `1 + q₁ x + ⋯`, by the coefficients. -/
  | general (q : List (MvPoly N))

/-- The coefficients of a factor, the constant one first. -/
def Base.coefficients {N : ℕ} : Base N → List (MvPoly N)
  | .linear r => [pOne, pSub [] r]
  | .circular r c | .hyperbolic r c _ => [pOne, pSub [] (Sparse.scale 2 (pMul r c)), pMul r r]
  | .general q => q

/-- The polynomial `∑ qᵢ xⁱ`. -/
def polynomialIn {N : ℕ} [NeZero N] (q : List (MvPoly N)) : MvPoly N :=
  substituteRate pOne q

/-- The coefficients of the powers of `x`. -/
def coefficientsIn {N : ℕ} [NeZero N] (p : MvPoly N) : List (MvPoly N) :=
  if p.isEmpty then [] else
  (List.range (Multivariate.degreeIn 1 p + 1)).map fun d ↦
    storeExponents (Multivariate.coefficientIn 1 d p)

/-- The factors of `1 + q₁ x + ⋯`, each with the constant coefficient `1`. -/
def splitBase {N : ℕ} [NeZero N] (p : MvPoly N) : List (Base N × ℕ) := Id.run do
  let (_, list) := factored p
  let mut result := []
  for (f, k) in list do
    let q := coefficientsIn f
    -- A factor without a constant at `x = 0` is not split.
    let some c := q.head?.bind mvConstant? | return [(.general (coefficientsIn p), 1)]
    if c = 0 then return [(.general (coefficientsIn p), 1)]
    let q := q.map (Sparse.scale c⁻¹)
    match q with
    | [_] => continue
    | [_, r] => result := result ++ [(.linear (pSub [] r), k)]
    | q => result := result ++ [(.general q, k)]
  return result

/-- Add a factor to a product. -/
private def insertBase {N : ℕ} [NeZero N] (list : List (Base N × ℕ)) (b : Base N) (k : ℕ)
    (join : ℕ → ℕ → ℕ) : List (Base N × ℕ) :=
  let same (c : Base N) : Bool :=
    (pSub (polynomialIn b.coefficients) (polynomialIn c.coefficients)).isEmpty
  if list.any fun (c, _) ↦ same c then
    list.map fun (c, m) ↦ if same c then (c, join m k) else (c, m)
  else list ++ [(b, k)]

/-! ## The solution -/

/-- The reading of a polynomial in the atoms. -/
def polynomialOf (N : ℕ) (reading : Verified.Expr ℕ) : MetaM (MvPoly N) := do
  let some p := polynomialOf? (N := N) reading
    | throwError "a coefficient is not a polynomial in the parameters and their reciprocals"
  return storeExponents p

/-- A monomial with polynomials as coefficient and rate. -/
structure Reading (N : ℕ) where
  /-- The coefficient. -/
  coefficient : MvPoly N
  /-- The exponent of `n`. -/
  degree : ℕ
  /-- The base of the power. -/
  rate : MvPoly N
  /-- The number of the sequence and its shift. -/
  factor? : Option (ℕ × ℕ)

/-- The polynomials of a monomial. -/
def Monomial.reading (N : ℕ) (m : Monomial) : MetaM (Reading N) := do
  return { m with coefficient := ← polynomialOf N m.coefficient, rate := ← polynomialOf N m.rate }

/-- The value of a sum of monomials at the index `k`, from the values `w i j` of the sequences. -/
private def valueAt {N : ℕ} (w : ℕ → ℕ → MvPoly N) (terms : Array (Reading N)) (k : ℕ) : MvPoly N :=
  terms.foldl (init := []) fun sum t ↦
    let scalar := Sparse.scale ((k : ℚ) ^ t.degree) (pMul t.coefficient
      (pProd (List.replicate k t.rate)))
    pAdd sum <| storeExponents <| mvNormalize <| match t.factor? with
      | none => scalar
      | some (i, shift) => pMul scalar (w i (k + shift))

/-- The denominator of the generating function of a sum of monomials. -/
private def denominator {N : ℕ} [NeZero N] (rules : Array (Rule × Array (MvPoly N) ×
    Array (Reading N))) (terms : Array (Reading N)) : List (Base N × ℕ) := Id.run do
  let mut result := []
  for t in terms do
    let k := t.degree + 1
    let own : List (Base N × ℕ) := match t.factor?.bind fun (i, _) ↦ rules[i]? with
      | none => [(.linear t.rate, k)]
      | some (rule, coefficients, rest) =>
          let d := coefficients.size
          let factors := match rule.kind with
            | .circular =>
                let base := Base.circular t.rate (Sparse.scale (1 / 2) coefficients[1]!)
                -- The polynomial has rational roots for `cos t = 1` and `cos t = -1`.
                let pieces := splitBase (polynomialIn base.coefficients)
                if pieces.length = 1 && pieces.all (·.2 = 1) then [(base, 1)] else pieces
            | .hyperbolic s =>
                [(Base.hyperbolic t.rate (Sparse.scale (1 / 2) coefficients[1]!) s, 1)]
            | .general =>
                -- `1 - ∑ cᵢ (r x) ^ (d - i)`
                let q := pOne :: (List.range d).map fun j ↦
                  pSub [] (pMul (coefficients[d - 1 - j]!) (pProd (List.replicate (j + 1) t.rate)))
                splitBase (polynomialIn q)
          let own := factors.foldl (init := []) fun list (b, m) ↦ insertBase list b (m * k) (· + ·)
          rest.foldl (init := own) fun list r ↦
            insertBase list (.linear (pMul r.rate t.rate)) (r.degree + k) (· + ·)
    for (b, m) in own do
      if (polynomialIn b.coefficients).length ≤ 1 then continue
      result := insertBase result b m max
  return result

/-- The conditions under which a factor has no zero in the disc of radius `|x|`. For a factor of
degree 1 or 2 and for the hyperbolic functions they are also necessary, and for a factor of a higher
degree they are when no `qᵢ` is positive. -/
private def Context.baseConditions (context : Context) (b : Base context.dimension) :
    MetaM (Array Lean.Expr) := do
  let x := context.point
  let one ← realNumeral 1
  let absolute (e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``abs #[none, none, none, e]
  let small (e : Lean.Expr) : MetaM Lean.Expr := mkAppM ``LT.lt #[e, one]
  match b with
  | .linear r | .circular r _ => return #[← small (← context.absoluteLine r)]
  | .hyperbolic r _ t =>
      return #[← small (← mkAppM ``HMul.hMul #[← mkAppM ``Real.exp #[← absolute t],
        ← context.absoluteLine r])]
  | .general q =>
      let size ← absolute x
      -- The condition is multiplied by the common denominator.
      let common : ℕ := q.foldl (init := 1) fun d c ↦ Nat.lcm d (rationalContent [c]).den
      let bound ← realNumeral common
      let term (c : MvPoly context.dimension) (k : ℕ) : MetaM (Option Lean.Expr) := do
        if c.isEmpty then return none
        -- An even power needs no absolute value.
        let power ← if k % 2 = 0 then realPower x k else realPower size k
        -- The absolute value of a rational multiple of a primitive polynomial.
        let own := rationalContent [c]
        let content := common * own
        let primitive := Sparse.scale own⁻¹ c
        let positive := storeExponents (if primitive.head?.any (·.1 < 0) then mvNeg primitive
          else primitive)
        let mut factors := []
        unless content = 1 do factors := [← context.term (constant content)]
        if (mvConstant? positive).isNone then
          factors := factors ++ [← absolute (← context.term positive)]
        let first :: rest := factors ++ [power] | throwError "internal error"
        some <$> rest.foldlM (init := first) fun p q ↦ mkAppM ``HMul.hMul #[p, q]
      match q with
      | [_, b, c] =>
          let symbolic := (mvConstant? c).isNone || (mvConstant? b).isNone
          let nonneg := (mvConstant? c).any (0 ≤ ·)
          if symbolic || nonneg then
            let some power ← term c 2 | throwError "internal error"
            let first ← mkAppM ``LT.lt #[power, bound]
            let some left ← term b 1 | return #[first]
            if let (some b, some c) := (mvConstant? b, mvConstant? c) then
              if b ^ 2 < 4 * c then return #[first]
            let square ← context.term (Sparse.scale common (pMul c (Multivariate.shiftIn 1 2 pOne)))
            return #[first, ← mkAppM ``LT.lt #[left, ← mkAppM ``HAdd.hAdd #[bound, square]]]
      | _ => pure ()
      let terms ← (q.drop 1).zipIdx.filterMapM fun (c, i) ↦ term c (i + 1)
      let first :: rest := terms | return #[]
      let sum ← rest.foldlM (init := first) fun s t ↦ mkAppM ``HAdd.hAdd #[s, t]
      return #[← mkAppM ``LT.lt #[sum, bound]]

/-- Prove a goal from the hypotheses and `facts` with one of the tactics, or fail. -/
def proveWith (facts : Array Lean.Expr) (goal : Lean.Expr) (tactic : TSyntax `tactic) :
    MetaM Lean.Expr := do
  let some proof ← Expectation.prove? goal tactic facts
    | throwError "internal error: no proof of{indentExpr goal}"
  return proof

/-- Prove `∀ y : ℝ, goal y` for an identity of polynomials that are given by lists of
coefficients. -/
def proveForReal (goal : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `y (mkConst ``Real) fun y ↦ do
    let goal ← goal y
    let proof ← proveWith #[] goal (← `(tactic|
      (simp only [CAS.GeneratingFunction.horner, CAS.GeneratingFunction.slope]) <;> ring))
    mkLambdaFVars #[y] (← mkExpectedTypeHint proof goal)

/-- The conditions of all factors: one condition `|x| < r` for the numeric rates, and the conditions
that do not follow from the hypotheses. -/
def Context.recurrentConditions (context : Context)
    (bases : List (Base context.dimension)) : MetaM (Array Lean.Expr) := do
  let x := context.point
  let size ← mkAppOptM ``abs #[none, none, none, x]
  let numeric? (b : Base context.dimension) : Option ℚ := match b with
    | .linear r | .circular r _ => (mvConstant? r).map (|·|)
    | _ => none
  let mut conditions := #[]
  let largest? := (bases.filterMap numeric?).max?
  if let some largest := largest? then
    conditions := conditions.push
      (← mkAppM ``LT.lt #[size, ← context.product { scale := largest⁻¹ }])
  for b in bases do
    if (numeric? b).isSome then continue
    -- The condition `c x ^ 2 < 1` follows from `|x| < 1 / s` for `c ≤ s ^ 2`.
    if let .general [_, b, c] := b then
      let b? := if b.isEmpty then some 0 else mvConstant? b
      if let (some b, some c, some s) := (b?, mvConstant? c, largest?) then
        if b ^ 2 < 4 * c && c ≤ s ^ 2 then continue
    for condition in ← context.baseConditions b do
      unless conditions.contains condition do conditions := conditions.push condition
  conditions.filterM fun condition ↦ return (← Expectation.prove? condition (← `(tactic| first
    | assumption | positivity | linarith))).isNone

/-- The proof that a factor has no value in `(-∞, 0]` in the disc of radius `|x|`, from the
conditions among the hypotheses. The result is the list of the coefficients with the proof of
`InSlitPlane`. -/
def Context.baseInSlitPlane (context : Context) (b : Base context.dimension)
    (cosineBound : Lean.Expr → MetaM Lean.Expr) : MetaM (List Lean.Expr × Lean.Expr) := do
  let real := mkConst ``Real
  let x := context.point
  let one ← realNumeral 1
  let absolute (e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``abs #[none, none, none, e]
  let small (e : Lean.Expr) : MetaM Lean.Expr := mkAppM ``LT.lt #[e, one]
  let radius ← absolute x
  let list (q : List (MvPoly context.dimension)) : MetaM (List Lean.Expr) := q.mapM context.term
  -- The theorem states the coefficients in its own form.
  let adapt (proof : Lean.Expr) : MetaM (List Lean.Expr × Lean.Expr) := do
    let terms ← list b.coefficients
    let written ← mkListLit real terms
    let type ← instantiateMVars (← inferType proof)
    let some own := type.getAppArgs[0]? | throwError "internal error"
    let same ← proveForReal fun y ↦ do
      mkEq (← mkAppM ``CAS.GeneratingFunction.horner #[own, y])
        (← mkAppM ``CAS.GeneratingFunction.horner #[written, y])
    return (terms, ← mkExpectedTypeHint
      (← mkAppM ``CAS.GeneratingFunction.InSlitPlane.congr #[proof, same])
      (← mkAppM ``CAS.GeneratingFunction.InSlitPlane #[written, radius]))
  -- `|r x| < 1`, where the condition may have the form `|x| < ρ`.
  let rateSmall (r : MvPoly context.dimension) : MetaM (Lean.Expr × Lean.Expr) := do
    let rate ← context.term r
    let y ← mkAppM ``HMul.hMul #[rate, x]
    return (rate, ← context.proveSmall r y)
  match b with
  | .linear r =>
      let (rate, h) ← rateSmall r
      adapt (← mkAppOptM ``CAS.GeneratingFunction.inSlitPlane_linear #[rate, x, h])
  | .circular r c =>
      let (rate, h) ← rateSmall r
      let c ← context.term c
      adapt (← mkAppOptM ``CAS.GeneratingFunction.inSlitPlane_cos
        #[rate, c, x, ← cosineBound c, h])
  | .hyperbolic r c t =>
      let rate ← context.term r
      let c ← context.term c
      let equation ← proveWith #[] (← mkEq (.app (mkConst ``Real.cosh) t) c)
        (← `(tactic| first | rfl | simp))
      let (short, same) ← context.absoluteEq r (← mkAppM ``HMul.hMul #[rate, x])
      let grow ← mkAppOptM ``HMul.hMul
        #[real, real, real, none, ← mkAppM ``Real.exp #[← absolute t]]
      let h ← proveWith #[] (← small (.app grow short)) (← `(tactic| assumption))
      let h ← mkAppM ``lt_of_eq_of_lt #[← mkCongrArg grow same, h]
      adapt (← mkAppOptM ``CAS.GeneratingFunction.inSlitPlane_cosh #[rate, t, c, x, equation, h])
  | .general q => do
      -- With these facts the conditions are linear in the powers of `|x|`.
      let mut known := #[← mkAppM ``abs_nonneg #[x]]
      for k in [1:q.length] do
        known := known.push (← mkAppM ``pow_nonneg #[← mkAppM ``abs_nonneg #[x], mkNatLit k])
        if k % 2 = 0 then
          let same ← mkEq (← mkAppM ``HPow.hPow #[x, mkNatLit k])
            (← mkAppM ``HPow.hPow #[radius, mkNatLit k])
          known := known.push (← proveWith #[] same (← `(tactic|
            exact (Even.pow_abs (by decide) _).symm)))
      if let [_, b, c] := q then
        for h in ← getLocalHyps do
          let (``LT.lt, #[_, _, left, _]) := (← inferType h).getAppFnArgs | continue
          if left == radius then
            known := known.push (← mkAppM ``CAS.GeneratingFunction.sq_lt_sq_of_lt
              #[h, ← mkAppM ``abs_nonneg #[x]])
        if let (some b, some c) := (mvConstant? b, mvConstant? c) then
          let center ← context.term (constant (|b| / (2 * |c|)))
          known := known.push
            (← mkAppM ``sq_nonneg #[← mkAppM ``HSub.hSub #[radius, center]])
      let evaluate ← `(tactic|
        (try simp only [CAS.GeneratingFunction.horner, List.map, abs_neg, abs_mul, abs_pow, abs_div,
          abs_inv, abs_one, abs_two, abs_zero, abs_abs, Nat.abs_ofNat] at *
         linarith))
      if let [_, b, c] := q then
        let b ← context.term (pSub [] b)
        let c ← context.term c
        let square ← mkAppM ``HPow.hPow #[x, mkNatLit 2]
        let first ← small (← mkAppM ``HMul.hMul #[← absolute c, square])
        let second ← mkAppM ``LT.lt #[← mkAppM ``HMul.hMul #[← absolute b, radius],
          ← mkAppM ``HAdd.hAdd #[one, ← mkAppM ``HMul.hMul #[c, square]]]
        return ← adapt (← mkAppOptM ``CAS.GeneratingFunction.inSlitPlane_quadratic
          #[b, c, x, ← proveWith known first evaluate, ← proveWith known second evaluate])
      let rest ← mkListLit real (← list (q.drop 1))
      let nonneg ← mkAppM ``abs_nonneg #[x]
      let partially ← mkAppOptM ``CAS.GeneratingFunction.inSlitPlane_of_sum_lt
        #[rest, radius, nonneg]
      let .forallE _ goal _ _ ← whnf (← inferType partially) | throwError "internal error"
      let h ← proveWith known goal evaluate
      adapt (.app partially h)

/-- The proof of `∀ n, convolve Q a n = P.getD n 0`. The rules give the values `w (n + j)` for
`j ≥ d` from those before, and the first values. The number `shift` is the largest `i` of the terms
`w (n + i)`. -/
private def proveCoefficients (rules : Array Rule) (sequence : Lean.Expr) (Q P : List Lean.Expr)
    (shift : ℕ) : MetaM Lean.Expr := do
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  let zero ← realNumeral 0
  let start := Q.length
  let functions ← mkArrow nat real
  let foreign := rules.filter (·.source?.isSome)
  -- The sequences that are not local variables are replaced by variables with the same rules.
  withLocalDeclsDND (foreign.zipIdx.map fun (_, i) ↦ (.num `w i, functions)) fun ws ↦ do
    let name (rule : Rule) : Lean.Expr :=
      ((foreign.zip ws).find? (·.1.sequence == rule.sequence)).elim rule.sequence (·.2)
    let replaced ← withLocalDeclD `n nat fun n ↦ do
      let body := (sequence.beta #[n]).replace fun e ↦
        ((foreign.zip ws).find? fun (rule, _) ↦ rule.sequence.beta #[n] == e).map fun (_, w) ↦
          .app w n
      mkLambdaFVars #[n] body
    let ruleTypes ← foreign.mapM fun rule ↦ do
      let w := name rule
      withLocalDeclD `n nat fun n ↦ do
        mkForallFVars #[n] (← mkEq (.app w (← index (some n) rule.coefficients.size))
          (← rule.right w (some n) 0))
    let valueTypes ← foreign.mapM fun rule ↦ do
      rule.initial.zipIdx.mapM fun ((v, _), i) ↦ do mkEq (.app (name rule) (mkNatLit i)) v
    withLocalDeclsDND (ruleTypes.map (`rule, ·)) fun hs ↦ do
    withLocalDeclsDND (valueTypes.flatten.map (`value, ·)) fun vs ↦ do
      let ruleProof (rule : Rule) : Lean.Expr :=
        ((foreign.zip hs).find? (·.1.sequence == rule.sequence)).elim rule.proof (·.2)
      -- The equations `w (n + j) = …`.
      let facts (n? : Option Lean.Expr) (last : ℕ) : MetaM (Array Lean.Expr) := do
        let mut facts := #[]
        for rule in rules do
          let d := rule.coefficients.size
          for j in [d:last + 1] do
            let base := match n? with
              | some n => index (some n) (j - d)
              | none => pure (mkNatLit (j - d))
            let equation ← mkEq (.app (name rule) (← index n? j))
              (← rule.right (name rule) n? (j - d))
            facts := facts.push (← mkExpectedTypeHint (.app (ruleProof rule) (← base)) equation)
          if n?.isNone && rule.source?.isNone then facts := facts ++ rule.initialProofs
        return if n?.isNone then facts ++ vs else facts
      let tactic ← `(tactic| (try simp only [*, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_zero]) <;> ring1)
      let last ← `(tactic| first
        | ((try norm_num [*]) <;> ring1)
        | ((try simp only [*, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              Nat.cast_zero])
            <;> simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, ← inv_pow] <;> ring1))
      let list ← mkListLit real Q
      let values ← mkListLit real P
      let statement ← withLocalDeclD `n nat fun n ↦ do
        mkLambdaFVars #[n] (← mkEq
          (← mkAppM ``CAS.GeneratingFunction.convolve #[list, sequence, n])
          (← mkAppM ``List.getD #[values, n, zero]))
      let prove (n? : Option Lean.Expr) (offset : ℕ) (right : Lean.Expr) : MetaM Lean.Expr := do
        let left ← Core.betaReduce (← unfoldConvolution replaced n? Q offset)
        let goal ← mkEq left right
        let facts ← facts n? (offset + shift)
        if let some proof ← Expectation.prove? goal tactic facts then return proof
        proveWith facts goal last
      -- A proof with the variables, applied to the sequences.
      let close (proof : Lean.Expr) : MetaM Lean.Expr := do
        let proof ← mkLambdaFVars (ws ++ hs ++ vs) proof
        return mkAppN proof (foreign.map (·.sequence) ++ foreign.map (·.proof) ++
          (foreign.map (·.initialProofs)).flatten)
      fromCases statement start (fun n ↦ do close (← prove (some n) start zero))
        fun k ↦ do close (← prove none k (P.getD k zero))

/-- Find and prove the generating function of a sum of monomials in sequences with recurrences. The
rule of a sequence that is given by a recurrence comes first in `given`, with the local variable. -/
def solveRecurrent (sequence x : Lean.Expr)
    (given? : Option (Lean.Expr × (Scope → RuleM Rule))) : MetaM Solution := do
  let nat := mkConst ``Nat
  let real := mkConst ``Real
  -- The atoms `n` and `x` come first, as in a `Context`.
  let ((terms, rules), atoms) ← withLocalDeclD `n nat fun n ↦ do
    let scope : Scope := { n, given? := given?.map (·.1) }
    let reader : RuleM (Array Monomial) := do
      if let some (_, make) := given? then
        let rule ← make scope
        modifyGetThe (Array Rule) fun rules ↦ ((), rules.push rule)
      readMonomials scope (← Core.betaReduce (sequence.beta #[n]))
    let (result, atoms) ← ((reader.run #[]) : AtomM _).run #[← realNatCast n, x]
    for atom in atoms.toList.drop 1 do
      if atom.containsFVar n.fvarId! then
        throwError "the term{indentExpr atom}\nis not read next to a sequence with a linear \
          recurrence, only polynomials in the index and powers r ^ n are"
    return (result, atoms.extract 1)
  let setting ← mkSetting ((atoms.extract 1).map fun value ↦ { value, natural? := none })
  let context : Context := { sequence, point := x, setting }
  let N := context.dimension
  let terms ← terms.mapM (·.reading N)
  let terms := terms.filter (!·.coefficient.isEmpty)
  let readings ← rules.mapM fun rule ↦ do
    return (rule, ← rule.coefficients.mapM (polynomialOf N ·.2), ← rule.rest.mapM (·.reading N))
  let bases := denominator readings terms
  let degree : ℕ := (bases.map fun (b, k) ↦ (b.coefficients.length - 1) * k).sum
  unless degree ≤ 24 do throwError "the denominator has the degree {degree}, which is over 24"
  -- A characteristic root `0` changes the first values only. Its multiplicity is the number of
  -- zeros that the denominator gets as further coefficients.
  let vanishing : ℕ := (readings.map fun (_, coefficients, _) ↦
    (coefficients.takeWhile (·.isEmpty)).size).foldl max 0
  let degree : ℕ := degree + vanishing
  -- The first values.
  let largest := degree + (terms.map fun t ↦ t.factor?.elim 0 (·.2)).foldl max 0
  let mut tables : Array (Array (MvPoly N)) := #[]
  for (rule, coefficients, rest) in readings do
    let mut table ← rule.initial.mapM (polynomialOf N ·.2)
    for j in [table.size:largest + 1] do
      let d := coefficients.size
      let own := coefficients.zipIdx.foldl (init := []) fun sum (c, i) ↦
        pAdd sum (pMul c (table.getD (j - d + i) []))
      table := table.push (pAdd own (valueAt (fun _ _ ↦ []) rest (j - d)))
    tables := tables.push table
  let w (i j : ℕ) : MvPoly N := (tables.getD i #[]).getD j []
  let full := pProd (bases.flatMap fun (b, k) ↦ List.replicate k (polynomialIn b.coefficients))
  let series := (List.range degree).map fun k ↦ valueAt w terms k
  let numerator := (coefficientsIn (pMul full (polynomialIn series))).take degree
  let numerator := polynomialIn numerator
  -- Cancel the common factors.
  let mut top := numerator
  let mut kept : List (Base N × ℕ) := []
  let mut removed : MvPoly N := pOne
  for (b, k) in bases do
    let p := polynomialIn b.coefficients
    let mut m := k
    while 0 < m do
      if top.isEmpty then
        removed := pMul removed p
      else
        let some q := Multivariate.exactQuotient? top p | break
        top := storeExponents q
        removed := pMul removed p
      m := m - 1
    if 0 < m then kept := kept ++ [(b, m)]
  let conditions ← context.recurrentConditions (kept.map (·.1))
  withLocalDeclsDND (conditions.map (`h, ·)) fun hypotheses ↦ do
    let list (p : MvPoly N) : MetaM (List Lean.Expr) := (coefficientsIn p).mapM context.term
    let Q := (← list full) ++ List.replicate vanishing (← realNumeral 0)
    let P ← list numerator
    let coefficients ← proveCoefficients rules sequence Q P (largest - degree)
    -- The denominator has no zero in the disc.
    let cosineBound (c : Lean.Expr) : MetaM Lean.Expr := do
      let goal ← mkAppM ``LE.le #[← mkAppOptM ``abs #[none, none, none, c], ← realNumeral 1]
      proveWith #[] goal (← `(tactic| first
        | exact Real.abs_cos_le_one _
        | (norm_num [abs_le]; done)
        | (rw [abs_le]; constructor <;> norm_num)))
    let radius ← mkAppOptM ``abs #[none, none, none, x]
    let value (l : List Lean.Expr) (y : Lean.Expr) : MetaM Lean.Expr := do
      mkAppM ``CAS.GeneratingFunction.horner #[← mkListLit real l, y]
    let productProof (l a b : List Lean.Expr) : MetaM Lean.Expr := proveForReal fun y ↦ do
      mkEq (← value l y) (← mkAppM ``HMul.hMul #[← value a y, ← value b y])
    let one ← realNumeral 1
    let mut current : MvPoly N := pOne
    let mut currentList := [one]
    let mut noZero ← mkAppM ``CAS.GeneratingFunction.noZero_one #[radius]
    let mut nonzero : Array (Lean.Expr × Lean.Expr) := #[]
    for (b, k) in kept do
      let (terms, proof) ← context.baseInSlitPlane b cosineBound
      let proof ← mkAppM ``CAS.GeneratingFunction.InSlitPlane.noZero #[proof]
      let p := polynomialIn b.coefficients
      let short ← context.ascending p
      let atPoint ← mkAppM ``CAS.GeneratingFunction.NoZero.horner_ne_zero #[proof]
      let same ← proveEquation (← mkEq (← unfoldHorner x terms) short)
      let motive ← withLocalDeclD `e real fun e ↦ do
        mkLambdaFVars #[e] (← mkAppM ``Ne #[e, ← realNumeral 0])
      let atPoint ← mkExpectedTypeHint atPoint (motive.beta #[← unfoldHorner x terms])
      nonzero := nonzero.push (short, ← mkEqNDRec motive atPoint same)
      for _ in [0:k] do
        let next := pMul current p
        let nextList ← list next
        noZero ← mkAppM ``CAS.GeneratingFunction.NoZero.mul
          #[noZero, proof, ← productProof nextList currentList terms]
        current := next
        currentList := nextList
    let reduced ← list top
    let common ← list removed
    let nonzeroCommon ← do
      let goal ← mkAppM ``Ne #[← mkAppM ``List.headD #[← mkListLit real common, ← realNumeral 0],
        ← realNumeral 0]
      proveWith #[] goal (← `(tactic| norm_num [List.headD]))
    let proof ← mkAppOptM ``CAS.GeneratingFunction.hasSum_rational_of_mul
      #[← mkListLit real reduced, ← mkListLit real currentList, ← mkListLit real common,
        ← mkListLit real P, ← mkListLit real Q, sequence, x, noZero, nonzeroCommon,
        ← productProof Q common currentList, ← productProof P common reduced, coefficients]
    nonzero := nonzero.push (← unfoldHorner x currentList,
      ← mkAppM ``CAS.GeneratingFunction.NoZero.horner_ne_zero #[noZero])
    let long ← mkAppM ``HDiv.hDiv #[← unfoldHorner x reduced, ← unfoldHorner x currentList]
    -- The short form.
    let (constant, tops) := factors top
    let mut scale := constant
    let mut bottoms := []
    for (b, k) in kept do
      let (c, factors) := factors (polynomialIn b.coefficients)
      scale := scale / c ^ k
      bottoms := bottoms ++ factors.map fun (f, m) ↦ (f, m * k)
    let short ← if top.isEmpty then realNumeral 0
      else if bottoms.isEmpty then context.ascending top
      else context.product { scale, top := tops, bottom := bottoms }
    finish context long short proof hypotheses conditions nonzero

/-- Find and prove the generating function of a sequence that is a term in the index. -/
def solveTerm (sequence x : Lean.Expr) : MetaM Solution := do
  if isRecurrent sequence then return ← solveRecurrent sequence x none
  let saved ← saveState
  try solve sequence x
  catch error =>
    -- A polynomial times powers may have divisors with parameters, which are read as reciprocals.
    saved.restore
    try solveRecurrent sequence x none
    catch _ => throw error

end CAS.Command.GeneratingFunction
end
