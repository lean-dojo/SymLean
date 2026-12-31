/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.MarkovChain
public import CAS.Command.PiecewiseIntegralGoals
public meta import CAS.Command.MarkovChain
public meta import CAS.Command.PiecewiseIntegralGoals

/-!
# Finite Markov chains in a proof

Bare `cas` proves statements about a chain with a transition matrix `P` that is written out:

* `μ.real {ω | ∃ n, X n ω ∈ A} = p` and `∫⁻ ω, hittingTime A (X · ω) ∂μ = t` and inequalities with
  these, from hypotheses `IsMarkovChain P X μ` and `∀ᵐ ω ∂μ, X 0 ω = i`;
* `q = ![…]`, and relations between the values of `q`, from `q ᵥ* P = q` and `∑ i, q i = 1`;
* `∃! q, q ᵥ* P = q ∧ ∑ i, q i = 1`, also with `∀ i, 0 ≤ q i`;
* `Tendsto (fun n ↦ P ^ n) atTop (𝓝 L)`, the same for the averages of the powers and for the
  distribution of `X n`, and that the powers have no limit;
* for a rate matrix `G`, whose rows have the sum `0`, the same with `q ᵥ* G = 0`, the limit of
  `exp (t • G)`, and the limit of `p t` from `∀ t, HasDerivAt p (p t ᵥ* G) t`;
* the other theorems that `#cas [stationary] P` prints.

The hypotheses have to give the signs of the entries. The route `route` is registered under
`markovChain`.

## Implementation notes

The chain is solved as for the commands. A goal of the form of a theorem of the solver follows from
it when the two differ only in terms of real numbers, vectors and matrices, which are compared entry
by entry (`Goals.same`). In the other goals the probabilities, the times and the values of `q` are
replaced by their values.
-/

public section

namespace CAS.Command.MarkovChain.Goals

/-- One solution from an equivalence. -/
theorem existsUnique_of_forall_iff {α : Type*} {p : α → Prop} {a : α} (h : ∀ q, p q ↔ q = a) :
    ∃! q, p q :=
  ⟨a, (h a).mpr rfl, fun q hq ↦ (h q).mp hq⟩

/-- One solution that also satisfies a condition. -/
theorem existsUnique_and_of_forall_iff {α : Type*} {c p : α → Prop} {a : α} (hc : c a)
    (h : ∀ q, p q ↔ q = a) : ∃! q, c q ∧ p q :=
  ⟨a, ⟨hc, (h a).mpr rfl⟩, fun q hq ↦ (h q).mp hq.2⟩

meta section

open Lean Elab Tactic Meta
open CAS.Elaboration
open CAS.Probability (Markov.IsMarkovChain Markov.hittingTime Markov.IsLongRun.nonneg_and_iff)
open CAS.Tactic.RealExpression (finLiteral matrixEntries?)
open CAS.Command.Expectation (prove?)
open CAS.Command.ExpectationGoals (conjuncts withoutConditions)
open CAS.Command.ProbabilityGoals (proveByValues)

/-! ## Comparing statements -/

/-- The rules that give an entry of a vector or of a matrix. -/
private def entryRules : List Name :=
  [``Matrix.of_apply, ``Matrix.cons_val', ``Matrix.cons_val_zero, ``Matrix.cons_val_succ,
    ``Matrix.cons_val_one, ``Matrix.cons_val_fin_one, ``Matrix.mul_apply, ``Matrix.transpose_apply,
    ``Matrix.smul_apply, ``Matrix.vecMul, ``dotProduct, ``Fin.sum_univ_succ, ``Fin.sum_univ_zero,
    ``Finset.sum_const_zero, ``Finset.univ_unique, ``Finset.sum_singleton, ``mul_zero, ``zero_mul,
    ``mul_one, ``one_mul, ``add_zero, ``zero_add]

/-- A term without vectors and matrices, with the proof. -/
def withoutVectors (e : Expr) : MetaM Simp.Result := do
  let theorems ← entryRules.foldlM (fun (theorems : SimpTheorems) name ↦ do
    if (← getConstInfo name).isDefinition then theorems.addDeclToUnfold name
    else theorems.addConst name) {}
  let context ← Simp.mkContext (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e context #[← Simp.getSimprocs]).1

/-- The number `n` of a type `Fin n`. -/
private def finSize? (type : Expr) : MetaM (Option ℕ) := do
  let .app (.const ``Fin []) n := (← whnfR type) | return none
  (← instantiateMVars n).nat?.elim (return (← whnf n).rawNatLit?) (return some ·)

/-- A proof of `a = b` for two terms that differ in real numbers, in vectors and in matrices. When
an unknown of `a` is needed that the comparison didn't assign, `assign` runs. -/
partial def same (a b : Expr) (assign : MetaM Unit := pure ()) : MetaM Expr := do
  let (a, b) := ((← instantiateMVars a).consumeMData, (← instantiateMVars b).consumeMData)
  if ← withReducibleAndInstances <| isDefEq a b then return ← mkEqRefl a
  let type ← whnfR (← inferType a)
  if type.isConstOf ``Real then return ← sameNumbers a b
  if type.isConstOf ``ENNReal then return ← sameExtended a b
  if type.isAppOf ``Matrix then
    let ext ← mkAppOptM ``Matrix.ext #[none, none, none, a, b]
    let .forallE _ statement _ _ ← whnfR (← inferType ext) | throwError "internal error: a matrix"
    return mkApp ext (← everyEntry statement)
  if let .forallE _ index value _ := type then
    if value.isConstOf ``Real && (← finSize? index).isSome then
      let statement ← withLocalDeclD `i index fun i ↦ do
        mkForallFVars #[i] (← mkEq (mkApp a i).headBeta (mkApp b i).headBeta)
      return ← mkAppM ``funext #[← everyEntry statement]
    if a.isLambda && b.isLambda then
      return ← withLocalDeclD a.bindingName! index fun x ↦ do
        mkAppM ``funext #[← mkLambdaFVars #[x] (← same (a.beta #[x]) (b.beta #[x]) assign)]
  if let (.forallE name s body _, .forallE _ s' body' _) := (a, b) then
    if body.hasLooseBVars || body'.hasLooseBVars then
      unless ← withReducible <| isDefEq s s' do throwError "different types"
      return ← withLocalDeclD name s fun x ↦ do
        mkAppM ``forall_congr #[← mkLambdaFVars #[x]
          (← same (body.instantiate1 x) (body'.instantiate1 x) assign)]
  let (f, xs, ys) := (a.getAppFn, a.getAppArgs, b.getAppArgs)
  unless xs.size = ys.size && !xs.isEmpty && (← withReducible <| isDefEq f b.getAppFn) do
    throwError "{a}\nis different from{indentExpr b}"
  let mut proof ← mkEqRefl a
  let mut current := xs
  for h : i in [0:xs.size] do
    let (x, y) := (xs[i], ys[i]!)
    if ← withReducibleAndInstances <| isDefEq x y then continue
    let equation ← same x y assign
    let function ← withLocalDeclD `x (← inferType x) fun z ↦ do
      mkLambdaFVars #[z] (mkAppN f (current.set! i z))
    proof ← mkEqTrans proof (← mkCongrArg function equation)
    current := current.set! i y
  return proof
where
  /-- Prove a statement about all entries of vectors or matrices. -/
  everyEntry (statement : Expr) : MetaM Expr := do
    let .forallE _ index body _ ← whnfR statement
      | let some (_, a, b) := statement.eq? | throwError "internal error: an entry"
        return ← sameNumbers a b
    let some n ← finSize? index | throwError "a vector or a matrix without a size"
    forallFin statement (← (Array.range n).mapM fun i ↦ do
      everyEntry (body.instantiate1 (← finLiteral i n)))
  /-- Prove that two vectors have the same entry at a variable state. -/
  sameEntry? (a b : Expr) : MetaM (Option Expr) := do
    unless a.isApp && b.isApp && b.appArg!.isFVar do return none
    unless (← finSize? (← inferType b.appArg!)).isSome do return none
    unless ← isDefEq a.appArg! b.appArg! do return none
    mkAppM ``congrFun #[← same a.appFn! b.appFn! assign, b.appArg!]
  /-- Prove an equation between real numbers. -/
  sameNumbers (a b : Expr) : MetaM Expr := do
    if let some proof ← sameEntry? a b then return proof
    if a.hasExprMVar then assign
    let a ← instantiateMVars a
    let (a', b') := (← withoutVectors a, ← withoutVectors b)
    let equation ← withoutConditions (Quadratic.proveIdentity · a'.expr b'.expr)
    mkEqTrans (← a'.getProof) (← mkEqTrans equation (← mkEqSymm (← b'.getProof)))
  /-- Prove an equation between numbers of the type `ℝ≥0∞`. -/
  sameExtended (a b : Expr) : MetaM Expr := do
    if let some proof ← sameEntry? a b then return proof
    if a.isAppOfArity ``ENNReal.ofReal 1 && b.isAppOfArity ``ENNReal.ofReal 1 then
      return ← mkCongrArg (mkConst ``ENNReal.ofReal) (← same a.appArg! b.appArg! assign)
    let some proof ← prove? (← mkEq a b) (← `(tactic| first
        | norm_num [ENNReal.ofReal_div_of_pos]
        | (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; norm_num; done)))
      | throwError "{a}\nis not identified with{indentExpr b}"
    return proof

/-! ## The chain of a goal -/

/-- The subterms of a term that satisfy `p`, also those under binders. -/
private partial def occurrences (p : Expr → Bool) (e : Expr) (found : Array Expr := #[]) :
    Array Expr :=
  let found := if p e && !found.contains e then found.push e else found
  match e with
  | .app f a => occurrences p a (occurrences p f found)
  | .lam _ s b _ | .forallE _ s b _ => occurrences p b (occurrences p s found)
  | .mdata _ e => occurrences p e found
  | _ => found

/-- The proof of a result, for processes on a space in any universe. -/
private def proofOf (result : Result) : MetaM Expr := do
  return result.proof.instantiateLevelParams [`u] [← mkFreshLevelMVar]

/-- The hypotheses with their proofs, conjunctions as several ones. -/
private def hypotheses : MetaM (Array (Expr × Expr)) := do
  (← getLocalHyps).flatMapM fun h ↦ do
    let statement ← instantiateMVars (← inferType h)
    if ← isProp statement then conjuncts statement h else return #[]

/-- The matrices of chains in a term: those of `IsMarkovChain P X μ`, of powers `P ^ n`, of products
`q ᵥ* P` and of the exponentials `exp (t • G)`. -/
private def matricesIn (e : Expr) : Array Expr :=
  let relevant := occurrences (e := e) fun e ↦
    [``Markov.IsMarkovChain, ``Matrix.vecMul, ``HPow.hPow, ``HSMul.hSMul].any (e.isAppOf ·)
  relevant.filterMap fun e ↦ do
    let P ← match e.getAppFnArgs with
      | (``Markov.IsMarkovChain, arguments) => arguments.find? (matrixEntries? · |>.isSome)
      | (``Matrix.vecMul, arguments) => arguments.back?
      | (``HPow.hPow, arguments) => arguments[4]?
      | (_, arguments) => arguments[5]?
    guard (!P.hasLooseBVars)
    let entries ← matrixEntries? P
    guard (entries.all (·.size = entries.size) && !entries.isEmpty)
    return P

/-- Read the matrix `P` as a transition matrix, where the hypotheses give the signs. -/
private def withMatrix {α : Type} (P : Expr) (k : {N : ℕ} → Chain N → MetaM α) : MetaM α := do
  let some entries := matrixEntries? P | throwError "the transition matrix is not written out"
  withoutConditions fun unmet ↦ withChain unmet P entries k

/-- The theorems about the long run, a conjunction as several ones. -/
private def longRun (P : Expr) : MetaM (Array (Expr × Expr)) := do
  let results ← withMatrix P fun chain ↦ return (← chain.stationary).results
  results.flatMapM fun result ↦ do
    let proof ← proofOf result
    conjuncts (← instantiateMVars (← inferType proof)) proof

/-- The proof of a statement that is a hypothesis. A property that holds almost everywhere can also
be one that holds everywhere. -/
private def hypothesis? (type : Expr) : MetaM (Option Expr) := do
  for (statement, proof) in ← hypotheses do
    if ← withReducibleAndInstances <| isDefEq type statement then return some proof
    let (``Filter.Eventually, #[space, _, _]) := type.getAppFnArgs | continue
    let .forallE _ points _ _ := statement | continue
    if ← withReducibleAndInstances <| isDefEq space points then
      let always ← mkAppOptM ``Filter.Eventually.of_forall #[none, none, type.appArg!, proof]
      if ← isDefEq type (← inferType always) then return some always
  return none

/-- Assign the unknowns of a theorem that the comparison did not assign, from the hypotheses. -/
private def assignRest (arguments : Array Expr) : MetaM Unit := do
  for x in arguments do
    if ← x.mvarId!.isAssigned then continue
    let type ← instantiateMVars (← inferType x)
    if (← isClass? type).isSome then x.mvarId!.assign (← synthInstance type)
    else if ← isProp type then
      if let some proof ← hypothesis? type then x.mvarId!.assign proof
      else if let some proof ← prove? type (← `(tactic| (simp [Fin.sum_univ_succ, *]; done))) then
        x.mvarId!.assign proof
      else throwError "the hypothesis{indentExpr type}\nis missing"
  -- A hypothesis assigns the unknowns that occur in it, for example the first state.
  for x in arguments do
    unless ← x.mvarId!.isAssigned do throwError "no hypothesis determines an unknown"

/-- Prove a goal that has the form of one of the theorems. -/
private def fromTheorems (facts : Array (Expr × Expr)) (target : Expr) : MetaM Expr := do
  for (statement, proof) in facts do
    let saved ← saveState
    try
      let (arguments, _, body) ← forallMetaTelescope statement
      let equation ← same body target (assignRest arguments)
      assignRest arguments
      return ← instantiateMVars (← mkEqMP equation (mkAppN proof arguments))
    catch _ => saved.restore
  let shown := facts.map fun (statement, _) ↦ m!"{indentExpr statement}"
  throwError "the goal is not one of the statements that hold for this chain:{
    MessageData.joinSep shown.toList ""}"

/-! ## Values -/

/-- The set of the states that a statement about `X n ω` describes. -/
private def setOfStatement (state statement : Expr) : MetaM Expr := do
  if let (``Membership.mem, #[_, _, _, A, x]) := statement.getAppFnArgs then
    if x == state then return A
  let type ← inferType state
  let p := Expr.lam `x type (← kabstract statement state) .default
  mkAppOptM ``Set.ofPred #[type, p]

/-- The bits of the states in a set. -/
private def bitsOf (n : ℕ) (A : Expr) : MetaM ℕ := do
  let mut mask := 0
  for i in [0:n] do
    let statement ← mkAppM ``Membership.mem #[A, ← finLiteral i n]
    if (← prove? statement (← stateTactic)).isSome then mask := mask ||| 1 <<< i
    else if (← prove? (mkNot statement) (← stateTactic)).isNone then
      throwError "it is not known whether the state {i} is in{indentExpr A}"
  return mask

/-- The value of the probability to hit a set or of the expected time until then, with the proof, or
`none` for other terms. -/
private def hittingValue? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let time := e.isAppOf ``MeasureTheory.lintegral
  for (statement, chainProof) in ← hypotheses do
    unless statement.isAppOf ``Markov.IsMarkovChain do continue
    let arguments := statement.getAppArgs
    let some P := arguments.find? (matrixEntries? · |>.isSome) | continue
    let some entries := matrixEntries? P | continue
    let X := arguments[arguments.size - 2]!
    -- A process that is written as a function, such as `fun n x ↦ x n`, does not occur as a term.
    unless (e.find? (· == arguments.back!)).isSome do continue
    unless X.isLambda || (e.find? (· == X)).isSome do continue
    let A? ← if time then
        pure ((occurrences (·.isAppOf ``Markov.hittingTime) e)[0]?.bind fun e ↦
          e.getAppArgs[e.getAppNumArgs - 2]?)
      else lambdaBoundedTelescope e.appArg!.appArg! 1 fun path body ↦ do
        let (``Exists, #[_, .lam name type body _]) := body.getAppFnArgs | return none
        withLocalDeclD name type fun n ↦ do
          let body := body.instantiate1 n
          let state := X.beta (#[n] ++ path)
          unless (body.find? (· == state)).isSome do return none
          let A ← setOfStatement state body
          return if A.containsFVar n.fvarId! then none else some A
    let some A := A? | continue
    let mask ← bitsOf entries.size A
    let answer ← withMatrix P fun chain ↦
      if time then chain.hittingTime mask A else chain.hittingProbability mask A
    let theorem' ← proofOf answer.result
    let (unknowns, _, body) ← forallMetaTelescope (← instantiateMVars (← inferType theorem'))
    let some (_, left, right) := body.eq? | throwError "internal error: a value"
    unless ← isDefEq left e do continue
    for x in unknowns do
      if ← isDefEq (← inferType x) statement then
        unless ← x.mvarId!.isAssigned do x.mvarId!.assign chainProof
    -- The first state.
    let some first := unknowns.back? | throwError "internal error: the first state"
    let wanted ← inferType first
    unless ← first.mvarId!.isAssigned do
      let some proof ← hypothesis? wanted
        | throwError "a hypothesis ∀ᵐ ω ∂μ, X 0 ω = i about the first state is missing"
      first.mvarId!.assign proof
    assignRest unknowns
    let proof ← mkExpectedTypeHint (mkAppN theorem' unknowns) (← mkEq e right)
    return some (← instantiateMVars right, ← instantiateMVars proof)
  return none

/-- The probabilities and the times in a goal. -/
private def hittingTerms (e : Expr) : Array Expr :=
  occurrences (e := e) fun e ↦ !e.hasLooseBVars &&
    (e.isAppOf ``MeasureTheory.Measure.real && (e.find? (·.isConstOf ``Exists)).isSome ||
      e.isAppOf ``MeasureTheory.lintegral && (e.find? (·.isConstOf ``Markov.hittingTime)).isSome)

/-- Prove a relation from the values of terms `(term, value, proof of term = value)`. -/
private def fromValues (values : Array (Expr × Expr × Expr)) (target : Expr) : MetaM Expr := do
  if let some (_, a, b) := target.eq? then
    for (term, value, proof) in values do
      let equation? ← if a == term then some <$> pure (false, b) else
        if b == term then some <$> pure (true, a) else pure none
      let some (reversed, other) := equation? | continue
      let equation ← try same value other catch error =>
        let real := (← whnfR (← inferType value)).isConstOf ``Real
        let reason := if real then m!"\n{error.toMessageData}" else m!""
        throwError "the value of{indentExpr term}\nis{indentExpr (← withoutVectors value).expr}\n\
          and this is not identified with{indentExpr other}{reason}"
      let proof ← mkEqTrans proof equation
      return ← if reversed then mkEqSymm proof else pure proof
  let mut equations := #[]
  let mut extended := false
  for (term, value, proof) in values do
    let short ← withoutVectors value
    extended := extended || (← whnfR (← inferType value)).isConstOf ``ENNReal
    equations := equations.push (term, short.expr, ← mkEqTrans proof (← short.getProof))
  unless extended do
    return ← proveByValues (equations.map fun (term, _, proof) ↦ (term, proof)) "chain" target
  let (changed, step) ← rewriteTerms equations target
  let some proof ← prove? changed (← `(tactic| first
      | finiteness
      | (norm_num [ENNReal.ofReal_lt_ofReal_iff, ENNReal.ofReal_le_ofReal_iff]; done)
      | (simp only [ENNReal.one_lt_ofReal, ENNReal.one_le_ofReal, ENNReal.ofReal_lt_one,
          ENNReal.ofReal_le_one, ENNReal.ofNat_lt_ofReal, ENNReal.ofNat_le_ofReal,
          ENNReal.ofReal_lt_ofNat, ENNReal.ofReal_le_ofNat]
         first | bound | (field_simp; first | done | cas) | cas)))
    | throwError "the values give{indentExpr changed}\nwhich is not proved"
  mkEqMPR step proof
where
  /-- Rewrite a proposition with equations. -/
  rewriteTerms (equations : Array (Expr × Expr × Expr)) (e : Expr) : MetaM (Expr × Expr) := do
    let mut current := e
    let mut proof ← mkEqRefl e
    for (a, b, equation) in equations do
      let motive := Expr.lam `x (← inferType a) (← kabstract current a) .default
      let next := motive.beta #[b]
      proof ← mkEqTrans proof (← mkExpectedTypeHint (← mkCongrArg motive equation)
        (← mkEq current next))
      current := next
    return (current, proof)

/-- A row vector `q` in the context with a proof of `q = π`, from `q ᵥ* P = q` and
`∑ i, q i = 1`, or from `q ᵥ* G = 0` for a rate matrix `G`. -/
private def stationaryVector? (target : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  for (statement, proof) in ← hypotheses do
    let some (_, product, _) := statement.eq? | continue
    let (``Matrix.vecMul, factors) := product.getAppFnArgs | continue
    let (P, q) := (factors[factors.size - 1]!, factors[factors.size - 2]!)
    unless q.isFVar && target.containsFVar q.fvarId! do continue
    for (fact, factProof) in ← longRun P do
      let .forallE _ _ (.app (.app (.const ``Iff _) _) _) _ := fact | continue
      let some (conditions, equation) := (fact.bindingBody!.instantiate1 q).iff? | continue
      let some (_, _, value) := equation.eq? | continue
      let some (balance, total) := conditions.and? | continue
      unless ← withReducibleAndInstances <| isDefEq statement balance do continue
      let some (_, sumProof) ← (← hypotheses).findM? fun (statement, _) ↦
          withReducibleAndInstances <| isDefEq statement total
        | throwError "the hypothesis{indentExpr total}\nis missing"
      return some (q, value, ← mkAppM ``Iff.mp
        #[mkApp factProof q, ← mkAppM ``And.intro #[proof, sumProof]])
    throwError "the equation{indentExpr statement}\ndoesn't determine the vector"
  return none

/-- Prove a goal about a chain, one of the statements in the description of the module. The
`matrices` are those of the whole goal, of which `target` can be a part. -/
partial def proveStatement (target : Expr) (matrices : Array Expr := #[]) : MetaM Expr := do
  let target := target.consumeMData
  if target.isForall then
    return ← forallTelescope target fun xs body ↦ do
      mkLambdaFVars xs (← proveStatement body matrices)
  if let (``And, #[p, q]) := target.getAppFnArgs then
    let matrices := matrices ++ matricesIn target
    return ← mkAppM ``And.intro #[← proveStatement p matrices, ← proveStatement q matrices]
  let terms := hittingTerms target
  let proof ← if !terms.isEmpty then do
      let mut values := #[]
      for e in terms do
        let some (value, proof) ← hittingValue? e | continue
        let finite := mkApp (mkConst ``ENNReal.toReal) e
        let mut rest := target
        if (target.find? (· == finite)).isSome then
          if let some (number, step) ← finiteValue? value then
            let proof ← mkEqTrans (← mkCongrArg (mkConst ``ENNReal.toReal) proof) step
            values := values.push (finite, number, proof)
            rest := target.replace fun e ↦ if e == finite then some number else none
        if (rest.find? (· == e)).isSome then values := values.push (e, value, proof)
      if values.isEmpty then
        throwError "a hypothesis IsMarkovChain P X μ with the entries of P written out is missing"
      fromValues values target
    else if let some (q, value, proof) ← stationaryVector? target then do
      if target.eq?.any fun (_, a, b) ↦ a == q || b == q then
        fromValues #[(q, value, proof)] target
      else
        let entries := occurrences (e := target) fun e ↦
          e.isApp && e.appFn! == q && !e.hasLooseBVars
        let values ← entries.mapM fun e ↦ do
          return (e, mkApp value e.appArg!, ← mkCongrFun proof e.appArg!)
        fromValues values target
    else do
      let matrices := matricesIn target ++ matrices ++ (← hypotheses).flatMap fun (statement, _) ↦
        matricesIn statement
      if matrices.isEmpty then throwError "no transition matrix"
      if let some (_, a, b) := target.eq? then return ← same a b
      let prove (P : Expr) : MetaM Expr := do
        let facts ← longRun P
        if target.isAppOf ``ExistsUnique then existsUnique facts target
        else fromTheorems facts target
      matrices.toList.eraseDups.tail.foldl (init := prove matrices[0]!) fun first P ↦
        tryCatch first fun error ↦ tryCatch (prove P) fun _ ↦ throw error
  mkExpectedTypeHint proof target
where
  /-- The real number of a finite time. -/
  finiteValue? (value : Expr) : MetaM (Option (Expr × Expr)) := do
    let short ← withoutVectors value
    unless short.expr.isAppOfArity ``ENNReal.ofReal 1 do return none
    let x := short.expr.appArg!
    let some nonneg ← withoutConditions (Quadratic.nonnegative? · false x) | return none
    return some (x, ← mkEqTrans (← mkCongrArg (mkConst ``ENNReal.toReal) (← short.getProof))
      (← mkAppM ``ENNReal.toReal_ofReal #[nonneg]))
  /-- Prove that there is exactly one stationary distribution. -/
  existsUnique (facts : Array (Expr × Expr)) (target : Expr) : MetaM Expr := do
    let some (_, unique) := facts.find? fun (fact, _) ↦
        fact.isForall && (fact.bindingBody!.iff?.any (·.2.isAppOf ``Eq))
      | throwError "the chain has several stationary distributions"
    let some (_, nonneg) := facts[0]? | throwError "internal error: no theorem"
    for proof in #[← mkAppM ``existsUnique_of_forall_iff #[unique],
        ← mkAppOptM ``existsUnique_and_of_forall_iff #[none,
          some (← withLocalDeclD `q (← inferType unique).bindingDomain! fun q ↦ do
            let index := (← inferType nonneg).bindingDomain!
            mkLambdaFVars #[q] (← withLocalDeclD `i index fun i ↦ do
              mkForallFVars #[i] (← mkAppM ``LE.le
                #[← RealExpression.realNumeral 0, mkApp q i]))), none, none, nonneg, unique]] do
      if ← withReducibleAndInstances <| isDefEq (← inferType proof) target then return proof
    throwError "expected ∃! q, q ᵥ* P = q ∧ ∑ i, q i = 1, also with ∀ i, 0 ≤ q i in front"

/-! ## The route -/

/-- The goal predicate of `route`: a statement about a power, a stationary vector, or a random
process that is a Markov chain. -/
def isMarkovGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let relevant (e : Expr) : Bool := (e.find? fun e ↦ e.isConstOf ``Markov.IsMarkovChain ||
    e.isConstOf ``Matrix.vecMul).isSome
  if relevant target then return true
  if (target.find? (·.isConstOf ``Filter.Tendsto)).isSome &&
      (target.find? (·.isConstOf ``Matrix)).isSome && !(matricesIn target).isEmpty then return true
  if target.hasFVar || !(hittingTerms target).isEmpty then
    return ← (← getLocalHyps).anyM fun h ↦ return relevant (← instantiateMVars (← inferType h))
  return false

/-- The route of bare `cas` for finite Markov chains, registered under `markovChain`. -/
@[cas_route markovChain (priority := 1255) (goal := isMarkovGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  try goal.assign (← proveStatement target)
  catch error => throwError "cas Markov chain route: {error.toMessageData}"
  replaceMainGoal []
  return {
    replay := ← `(tactic| cas)
    finalAttribution? := some ``Markov.IsLongRun.nonneg_and_iff }

end

end CAS.Command.MarkovChain.Goals
