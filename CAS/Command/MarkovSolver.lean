/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.PositiveElimination
public import CAS.Command.QuadraticProgram
public import CAS.Probability.Markov.Rates
public meta import CAS.Command.PositiveElimination
public meta import CAS.Command.QuadraticProgram
public meta import CAS.Probability.Markov.Rates

/-!
# The solver for finite Markov chains

From the entries of a transition matrix, which can contain parameters, this file computes the
stationary distributions, the probabilities to hit a set of states and the expected times until
then, and proves them with the theorems of `CAS.Probability.Markov.Certificate`. A matrix whose rows
have the sum `0` is the rate matrix of a chain in continuous time (`CAS.Probability.Markov.Rates`).

The search reads the entries as rational functions of the parameters. Every entry has to be zero or
positive, and a condition for this that the hypotheses don't give is recorded. The positions of the
positive entries give the closed classes, their periods and the states that can't reach a set. The
values then solve linear systems over the rational functions.

## Main definitions

* `Chain`: a matrix that is read, with the proof that it is stochastic or a rate matrix.
* `closedClasses`: the closed classes with their periods.
* `Chain.stationary`: the stationary distributions with the theorems about them.
* `Chain.hittingProbability`, `Chain.hittingTime`: the values for all states with their theorem.

## Implementation notes

`certify` applies a theorem to its data, and proves the hypotheses about bits by `decide`.
Statements about all `i : Fin n` are put together from the proofs for each `i` by `forall_fin_succ`.
The linear equations are identities between rational functions (`Quadratic.proveIdentity`). -/

public meta section

namespace CAS.Command.MarkovChain

open Lean Meta
open CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Command.Algebra (RatFun constPoly)
open CAS.Command.Expectation (Unmet expandedTerm)
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Tactic.RealExpression (vectorLiteral finLiteral)
open CAS.Command.InfoView
open CAS.Probability (Markov.absorbingBits Markov.lazyBits Markov.squareBits Markov.unionBits)

/-! ## The graph of the positive entries -/

/-- The states at the bits of a number. -/
def statesOf (n mask : ℕ) : Array ℕ := (Array.range n).filter mask.testBit

/-- The number with the bits of the states. -/
def maskOf (states : Array ℕ) : ℕ := states.foldl (fun mask i ↦ mask ||| 1 <<< i) 0

/-- The states that can be reached from each state, also in no step. -/
def closure (pattern : List ℕ) : List ℕ :=
  let start := pattern.mapIdx fun i r ↦ r ||| 1 <<< i
  Markov.squareBits start (Nat.log2 pattern.length + 1)

/-- A closed class of states. -/
structure ClosedClass where
  /-- The bits of its states. -/
  mask : ℕ
  /-- The greatest common divisor of the lengths of the cycles. -/
  period : ℕ
  /-- The states where the chain can be after `0, 1, …` steps from the least state, up to the
  period. -/
  cycle : List ℕ
  deriving Inhabited

/-- The class with the given states, from the distances to its least state. -/
private def closedClass (pattern : List ℕ) (mask : ℕ) : ClosedClass := Id.run do
  let n := pattern.length
  let states := statesOf n mask
  let mut distance : Array (Option ℕ) := Array.replicate n none
  let mut front := 1 <<< states[0]!
  for k in [0:n] do
    for i in statesOf n front do
      if (distance.getD i none).isNone then distance := distance.set! i (some k)
    front := Markov.unionBits front pattern
  let at' (i : ℕ) : ℕ := (distance.getD i none).getD 0
  let mut period := 0
  for i in states do
    for j in statesOf n (pattern.getD i 0) do
      period := Nat.gcd period (at' i + 1 - at' j : ℤ).natAbs
  let cycle := (List.range period).map fun k ↦ maskOf (states.filter fun i ↦ at' i % period = k)
  return { mask, period, cycle }

/-- The closed classes, in the order of their least states. -/
def closedClasses (pattern : List ℕ) : Array ClosedClass := Id.run do
  let n := pattern.length
  let reached := closure pattern
  let mut classes := #[]
  let mut seen := 0
  for i in [0:n] do
    let mask := reached.getD i 0
    if seen.testBit i then continue
    if (statesOf n mask).all fun j ↦ (reached.getD j 0).testBit i then
      classes := classes.push (closedClass pattern mask)
      seen := seen ||| mask
  return classes

/-- The least `k` for which `accept` holds for the pattern of the power `2 ^ k`, with the patterns
of the powers up to it. -/
def powersUntil (pattern : List ℕ) (accept : List ℕ → Bool) : Option (Array (List ℕ)) := Id.run do
  let mut powers := #[pattern]
  -- The exponent of a primitive matrix is less than `n ^ 2`.
  for _ in [0:2 * Nat.log2 (pattern.length + 1) + 3] do
    let last := powers.back!
    if accept last then return some powers
    powers := powers.push (last.map (Markov.unionBits · last))
  return none

/-! ## Applying the theorems -/

/-- The proof of `∀ i : Fin n, p i` from the proofs for each `i`. The kernel identifies the
statements. -/
partial def forallFin (statement : Lean.Expr) (proofs : Array Lean.Expr) : MetaM Lean.Expr := do
  let .forallE name (.app (.const ``Fin []) _) body _ ← whnfR statement
    | throwError "internal error: a statement about all states"
  let fin (k : ℕ) := mkApp (mkConst ``Fin) (mkNatLit k)
  let n := proofs.size
  let rec build (k : ℕ) (p : Lean.Expr) (proofs : List Lean.Expr) : MetaM Lean.Expr := do
    match proofs with
    | [] =>
        let none := mkApp2 (.const ``Fin.elim0 [.zero]) (p.beta #[.bvar 0]) (.bvar 0)
        return Lean.Expr.lam name (fin 0) none .default
    | proof :: rest =>
        let next := Lean.Expr.lam name (fin (k - 1))
          (p.beta #[mkApp2 (mkConst ``Fin.succ) (mkNatLit (k - 1)) (.bvar 0)]) .default
        return mkApp4 (mkConst ``Probability.Markov.forall_fin_succ) (mkNatLit (k - 1)) p proof
          (← build (k - 1) next rest)
  build n (.lam name (fin n) body .default) proofs.toList

/-- Apply a theorem about chains with `size` states to the arguments with the given names, and prove
its other hypotheses with `prove`. Hypotheses without variables are decided when `prove` returns
`none`. The arguments end before a variable named `Ω` or `p`, so a statement about all processes or
all solutions stays as it is. -/
def certify (size : ℕ) (name : Name) (values : List (Name × Lean.Expr))
    (prove : Name → Lean.Expr → MetaM (Option Lean.Expr) := fun _ _ ↦ return none) :
    MetaM Lean.Expr := do
  let constant ← mkConstWithFreshMVarLevels name
  let type ← inferType constant
  let rec count : Lean.Expr → ℕ
    | .forallE name _ body _ =>
        if [`Ω, `p].contains name.eraseMacroScopes then 0 else count body + 1
    | _ => 0
  let (arguments, infos, _) ← forallMetaBoundedTelescope type (count type)
  let names ← arguments.mapM fun x ↦ return (← x.mvarId!.getDecl).userName.eraseMacroScopes
  -- With the number `n` of the states given first, it stays a numeral.
  if let some i := names.idxOf? `n then discard <| isDefEq arguments[i]! (mkNatLit size)
  for (key, value) in values do
    let some i := names.idxOf? key | throwError "internal error: {name} has no argument {key}"
    unless ← isDefEq arguments[i]! value do
      throwError "internal error: the argument {key} of {name}"
  for h : i in [0:arguments.size] do
    let x := arguments[i]
    if ← x.mvarId!.isAssigned then continue
    let type ← instantiateMVars (← inferType x)
    if infos[i]!.isInstImplicit then
      x.mvarId!.assign (← synthInstance type)
    else if infos[i]!.isExplicit then
      let proof ← match ← prove names[i]! type with
        | some proof => pure proof
        | none => mkDecideProof type.headBeta
      x.mvarId!.assign proof
  let result ← instantiateMVars (mkAppN constant arguments)
  return result.replace fun e ↦ match e with
    | .const c levels => if levels.any (·.hasMVar) then
        some (.const c (levels.map fun l ↦ l.replace fun
          | .mvar _ => some (.param `u)
          | _ => none)) else none
    | .sort l => if l.hasMVar then some (.sort (l.replace fun
        | .mvar _ => some (.param `u)
        | _ => none)) else none
    | _ => none

/-! ## Reading a chain -/

private instance {N : ℕ} : Inhabited (RatFun N) := ⟨.ofPoly []⟩

/-- A finite chain that is read: the transition matrix of a chain in discrete time, or the rate
matrix of a chain in continuous time. -/
structure Chain (N : ℕ) where
  /-- The number of states. -/
  size : ℕ
  /-- The parameters and the other terms that are not rational operations. -/
  atoms : Array Lean.Expr
  /-- The entries as terms. -/
  entries : Array (Array Lean.Expr)
  /-- The entries as rational functions of the atoms. -/
  values : Array (Array (RatFun N))
  /-- The matrix. -/
  matrix : Lean.Expr
  /-- Whether it is a rate matrix. -/
  rates : Bool
  /-- The bits of the positive entries, for a rate matrix without the diagonal. -/
  pattern : List ℕ
  /-- The proof of `Pattern pattern matrix`, or for a rate matrix `G` that of
  `Pattern (lazyBits pattern) (uniform G)`. -/
  positive : Lean.Expr
  /-- The proof that the matrix is stochastic, or that it is a rate matrix. -/
  valid : Lean.Expr
  /-- The proofs that the entries are positive, where they are. -/
  signs : Array (Array (Option (Positive N)))
  /-- The polynomials that are known to be different from zero. -/
  nonzero : Nonzero N
  /-- Values of the atoms for which the entries have these signs. They decide how the answers are
  written, for example with `1 - p` and not with `p - 1`. -/
  point : Fin N → ℚ
  /-- The conditions that are recorded. -/
  unmet : Unmet

/-- The sum of a list of real terms, nested to the right as `List.sum` computes it. -/
private def listSum (terms : Array Lean.Expr) : MetaM Lean.Expr := do
  let real := mkConst ``Real
  terms.foldrM (init := ← realNumeral 0) fun (a b : Lean.Expr) ↦
    mkAppOptM ``HAdd.hAdd #[real, real, real, none, a, b]

/-- The matrix with the rows of a term of the type `Fin m → Fin n → ℝ`. -/
private def ofRows (m n : ℕ) (rows : Lean.Expr) : MetaM Lean.Expr := do
  let fin (k : ℕ) := mkApp (mkConst ``Fin) (mkNatLit k)
  mkAppM ``DFunLike.coe #[← mkAppOptM ``Matrix.of #[fin m, fin n, mkConst ``Real], rows]

/-- The proof that the entries of a row or a matrix are positive at the bits and zero elsewhere. -/
private def patternProof (matrix : Lean.Expr) (rows : Array (Array (Bool × Lean.Expr)))
    (width : ℕ) : MetaM (List ℕ × Lean.Expr) := do
  let some literal := matrixRows? matrix | throwError "internal error: the matrix"
  let mut patterns := []
  let mut proof ← mkAppOptM ``Probability.Markov.Pattern.nil
    #[mkNatLit width, some (← ofRows 0 width literal.2)]
  for (row, vector) in (rows.zip literal.1).reverse do
    let mut mask := 0
    let mut rowProof ← mkAppM ``Probability.Markov.RowPattern.nil #[vector.back!]
    for ((positive, h), k) in row.zipIdx.reverse do
      let tail := vector[k + 1]!
      let some entry := vector[k]!.getAppArgs[2]? | throwError "internal error: a row"
      rowProof := mkAppN (mkConst (if positive then ``Probability.Markov.RowPattern.pos
          else ``Probability.Markov.RowPattern.zero))
        #[mkNatLit (width - k - 1), mkNatLit mask, entry, tail, h, rowProof]
      mask := if positive then 2 * mask + 1 else 2 * mask
    let (_, #[_, _, _, rest]) := (← instantiateMVars (← inferType proof)).getAppFnArgs
      | throwError "internal error: the pattern"
    let some rest := rest.getAppArgs.back? | throwError "internal error: the rows"
    proof := mkAppN (mkConst ``Probability.Markov.Pattern.cons)
      #[mkNatLit patterns.length, mkNatLit width, mkNatLit mask, toExpr patterns, vector[0]!, rest,
        rowProof, proof]
    patterns := mask :: patterns
  return (patterns, proof)
where
  /-- The rows of `!![…]`, each with its tails, and the empty vector of rows. -/
  matrixRows? (matrix : Lean.Expr) : Option (Array (Array Lean.Expr) × Lean.Expr) := do
    let mut rows := #[]
    let mut current ← matrix.getAppArgs.back?
    while current.isAppOfArity ``Matrix.vecCons 4 do
      let mut tails := #[]
      let mut vector := current.getArg! 2
      while vector.isAppOfArity ``Matrix.vecCons 4 do
        tails := tails.push vector
        vector := vector.appArg!
      rows := rows.push (tails.push vector)
      current := current.appArg!
    return (rows, current)

/-- The matrix literal with the given entries. -/
def matrixLiteral (rows : Array (Array Lean.Expr)) (width : ℕ) : MetaM Lean.Expr := do
  let real := mkConst ``Real
  let fin (k : ℕ) := mkApp (mkConst ``Fin) (mkNatLit k)
  ofRows rows.size width <|
    ← vectorLiteral (← mkArrow (fin width) real) (← rows.mapM (vectorLiteral real))

/-- Read `matrix`, a literal with the given entries, and prove that it is stochastic, or a rate
matrix when its rows have the sum `0`. -/
def withChain {α : Type} (unmet : Unmet) (matrix : Lean.Expr) (entries : Array (Array Lean.Expr))
    (k : {N : ℕ} → Chain N → MetaM α) : MetaM α := do
  let n := entries.size
  unless entries.all (·.size = n) do
    throwError "a transition matrix is square, and this matrix is {n} × {entries[0]!.size}"
  let (readings, atoms) ← Quadratic.readTerms #[] entries.flatten
  let N := atoms.size
  let values : Array (RatFun N) ← readings.mapM (Quadratic.overAtoms [])
  let values := (Array.range n).map fun i ↦ values.extract (i * n) ((i + 1) * n)
  let one : RatFun N := .ofPoly (constPoly N 1)
  let total (terms : Array (RatFun N)) : RatFun N :=
    (terms.foldl (fun a b ↦ (a.add b).reduce) (.ofPoly []))
  let sums := values.map total
  let rates := sums.all (·.isZero)
  unless rates do
    for (sum, i) in sums.zipIdx do
      unless (sum.add one.neg).reduce.isZero do
        let hint := if (List.range n).all fun j ↦
            ((total (values.map (·[j]!))).add one.neg).reduce.isZero then
          "\nThe columns have sum 1: here the entry in the row i and the column j is the \
            probability to go from i to j, so use the transposed matrix" else ""
        let sum ← renderTerm (← expandedTerm atoms sum)
        throwError "the row {i} has the sum {sum}, and the rows of a transition matrix have the \
          sum 1{hint}"
  -- The sign of each entry.
  let mut rows := #[]
  let mut complete := true
  for (row, i) in values.zipIdx do
    let mut proofs := #[]
    for (r, j) in row.zipIdx do
      let entry := (entries[i]!)[j]!
      if rates && i = j then
        let zero ← realNumeral 0
        proofs := proofs.push (false, ← mkEqRefl zero)
      else if r.isZero then
        proofs := proofs.push (false, ← Quadratic.proveIdentity unmet entry (← realNumeral 0))
      else
        let shown ← renderTerm entry
        let read : MetaM (Option Lean.Expr) :=
          tryCatch (Quadratic.nonnegative? unmet true entry) fun _ ↦ do
            let kind := if rates then "rate" else "probability"
            let negative ← mkAppM ``LT.lt #[entry, ← realNumeral 0]
            if (← Expectation.prove? negative (← Expectation.signTactic)).isSome then
              throwError "the entry {shown} in the row {i} is negative, and it should be a {kind}"
            throwError "it was not decided whether the entry {shown} in the row {i} is negative, \
              and it should be a {kind}"
        match ← read with
        | some proof => proofs := proofs.push (true, proof)
        | none => complete := false
    rows := rows.push proofs
  unless complete do throwError "conditions are missing"
  -- The matrix with zeros in the diagonal has the pattern of the rates.
  let zero ← realNumeral 0
  let shown ← if rates then
      matrixLiteral (entries.mapIdx fun i row ↦ row.set! i zero) n
    else pure matrix
  let (pattern, positive) ← patternProof shown rows n
  let sums ← entries.mapM fun row ↦ do
    Quadratic.proveIdentity unmet (← listSum row) (← realNumeral (if rates then 0 else 1))
  let (positive, valid) ← if rates then do
      let off (statement : Lean.Expr) : MetaM Lean.Expr := do
        let .forallE _ _ body _ := statement | throwError "internal error: the rates"
        forallFin statement (← entries.mapIdxM fun i row ↦ do
          forallFin (body.instantiate1 (← finLiteral i n)) (← row.mapIdxM fun j entry ↦ do
            if i = j then pure (mkConst ``True.intro) else mkEqRefl entry))
      let length := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)
      let data := [(`h, positive), (`G, matrix)]
      pure (← certify n ``Probability.Markov.Pattern.uniform (data ++ [(`hM, length)])
          fun _ type ↦ some <$> off type,
        ← certify n ``Probability.Markov.Pattern.isRateMatrix data fun name type ↦
          some <$> if name == `off then off type else forallFin type sums)
    else pure (positive, ← certify n ``Probability.Markov.Pattern.mem_rowStochastic
      [(`h, positive)] fun _ type ↦ some <$> forallFin type sums)
  let signs := (Array.range n).map fun i ↦ (Array.range n).map fun j ↦
    match rows[i]?.bind (·[j]?) with
    | some (true, proof) =>
        some { value := (values[i]!)[j]!, term := (entries[i]!)[j]!, proof }
    | _ => none
  let nonzero : Nonzero N := { atoms, known := ← IO.mkRef #[] }
  let facts := (signs.flatten.filterMap id).map fun entry ↦ (``LT.lt, entry.value)
  let sample (scales : Array ℕ) := Quadratic.sampleFor atoms 0 facts (scales := scales)
  let point ← try sample #[1] catch _ =>
    try sample #[1, 7, 50] catch _ => pure fun _ ↦ 0
  k { size := n, atoms, entries, values, matrix, rates, pattern, positive, valid, signs, nonzero
      point, unmet }

variable {N : ℕ}

/-- The proof of an identity between rational functions of the parameters. -/
private def Chain.identity (chain : Chain N) (left right : Lean.Expr) : MetaM Lean.Expr :=
  Expectation.proveRational chain.unmet left right #[] fun c facts ↦
    chain.nonzero.proveTerm? c facts

/-- Prove that the denominators of the solution of a linear system are not zero. When their signs
don't follow from the hypotheses, the elimination without subtractions in the given states gives
the proofs. -/
private def Chain.withDenominators (chain : Chain N) (states : Array ℕ) (stationary : Bool)
    (values : Array (RatFun N)) : MetaM Unit := do
  let clear ← values.allM fun r ↦ do
    if r.isPoly then return true
    return (← chain.nonzero.proveTerm? (← expandedTerm chain.atoms (.ofPoly r.den))).isSome
  if clear then return
  let sign (i j : ℕ) := (chain.signs[i]!)[j]!
  let others := (Array.range chain.size).filter (!states.contains ·)
  -- The denominators of the entries come first.
  for i in states do
    for r in chain.values[i]! do
      unless r.isPoly do
        let c ← expandedTerm chain.atoms (.ofPoly r.den)
        if let some proof ← Quadratic.nonzeroBySign? c then chain.nonzero.insert r.den proof
  let rows ← states.mapM fun i ↦ do
    let outside ← chain.nonzero.sum? (others.filterMap (sign i))
    return (states.map (sign i)).push outside
  discard <| eliminate chain.nonzero rows stationary

/-- The number of the states. -/
private def Chain.fin (chain : Chain N) : Lean.Expr :=
  mkApp (mkConst ``Fin) (mkNatLit chain.size)

/-- The proof of `pattern.length = n`. -/
private def Chain.length (chain : Chain N) : Lean.Expr := mkApp2 (.const ``Eq.refl [1])
  (mkConst ``Nat) (mkNatLit chain.size)

/-- The proof of `squareBits start k = powers[k]` for the pattern `start`, a term that computes to
`powers[0]`. -/
private def powerProof (start : Lean.Expr) (powers : Array (List ℕ)) : MetaM Lean.Expr := do
  let list := mkApp (.const ``List [0]) (mkConst ``Nat)
  let first := toExpr powers[0]!
  let mut proof ← mkExpectedTypeHint (mkApp2 (.const ``Eq.refl [1]) list first)
    (← mkEq (mkApp2 (mkConst ``Probability.Markov.squareBits) start (mkNatLit 0)) first)
  for h : k in [1:powers.size] do
    let next := toExpr powers[k]
    proof := mkAppN (mkConst ``Probability.Markov.squareBits_succ_eq)
      #[start, toExpr powers[k - 1]!, next, mkNatLit (k - 1), proof,
        mkApp2 (.const ``Eq.refl [1]) list next]
  return proof

/-- The combination `∑ i, x i * y i` as `List.sum` computes it. -/
private def combination (xs ys : Array Lean.Expr) : MetaM Lean.Expr := do
  listSum (← (xs.zip ys).mapM fun (x, y) ↦ mkAppM ``HMul.hMul #[x, y])

/-- The solution of a linear system over the rational functions of the parameters. -/
private def solveOver (rows : List (List (RatFun N) × RatFun N)) (unknowns : ℕ) :
    MetaM (Array (RatFun N)) := do
  let some solution := RatFun.solveSystem rows unknowns
    | throwError "internal error: the linear system has no unique solution"
  return solution.toArray

private def number (N : ℕ) (q : ℚ) : RatFun N := .ofPoly (constPoly N q)

/-! ## Stationary distributions -/

/-- A theorem about a chain with its proof. -/
structure Result where
  /-- What it says. -/
  label : String
  /-- The proof. -/
  proof : Lean.Expr
  /-- The theorem behind it. -/
  theoremName : Name

/-- The stationary distributions of a chain. -/
structure Stationary where
  /-- The closed classes. -/
  classes : Array ClosedClass
  /-- The states outside the closed classes. -/
  transient : ℕ
  /-- The stationary distribution of each class. -/
  distributions : Array (Array Lean.Expr)
  /-- The probabilities to reach the classes, for each state. For a transition matrix with several
  classes `results` has the theorem about each column. -/
  probabilities : Array (Array Lean.Expr)
  /-- The theorems. -/
  results : Array Result

/-- The stationary distribution of a class: the solution of `π P = π`, or of `π G = 0` for a rate
matrix `G`, with the sum `1`. -/
private def Chain.distributionOf (chain : Chain N) (class' : ClosedClass) :
    MetaM (Array (RatFun N)) := do
  let states := statesOf chain.size class'.mask
  let one := number N 1
  let entry (i j : ℕ) : RatFun N := (chain.values[i]!)[j]!
  let balance (j : ℕ) : List (RatFun N) × RatFun N :=
    (states.toList.map fun i ↦
      if i = j && !chain.rates then ((entry i j).add one.neg).reduce else entry i j,
      number N 0)
  let solution ← solveOver ((states.toList.drop 1).map balance ++
    [(states.toList.map fun _ ↦ one, one)]) states.size
  chain.withDenominators states true solution
  return (Array.range chain.size).map fun i ↦
    ((states.idxOf? i).map (solution[·]!)).getD (number N 0)

/-- The function that is given in the states of `known`, and in each other state the average after
one step plus `constant`. For a rate matrix `G` it is the solution of `G f = -constant` there. -/
private def Chain.harmonic (chain : Chain N) (known : ℕ → Option ℚ) (constant : ℚ) :
    MetaM (Array (RatFun N)) := do
  let states := (Array.range chain.size).filter fun i ↦ (known i).isNone
  let one := number N 1
  let equation (i : ℕ) : List (RatFun N) × RatFun N := Id.run do
    let row := chain.values[i]!
    let mut right := number N constant
    for (r, j) in row.zipIdx do
      if let some value := known j then right := (right.add (r.mul (number N value))).reduce
    return (states.toList.map fun j ↦
      if i = j && !chain.rates then (one.add (row[j]!).neg).reduce else (row[j]!).neg, right)
  let solution ← solveOver (states.toList.map equation) states.size
  chain.withDenominators states false solution
  return (Array.range chain.size).map fun i ↦ match known i with
    | some value => number N value
    | none => ((states.idxOf? i).map (solution[·]!)).getD (number N 0)

/-- The terms of rational functions of the parameters. -/
private def Chain.terms (chain : Chain N) (values : Array (RatFun N)) :
    MetaM (Array Lean.Expr) :=
  values.mapM fun r ↦ do
    let r := r.reduce
    if r.isPoly then expandedTerm chain.atoms r
    else Expectation.ratFunTerm chain.atoms r (negative := fun p ↦
      Quadratic.valueAt chain.point (.ofPoly p) < 0)

/-- The proof that a power leads from every state to a whole class, for the chain or for the lazy
chain. A chain with rates can always stay where it is. -/
private def Chain.reaches? (chain : Chain N) (classes : Array ClosedClass) (rows : Lean.Expr)
    (lazy : Bool) : MetaM (Option Lean.Expr) := do
  let masks := classes.toList.map (·.mask)
  let stays := lazy || chain.rates
  let start := if stays then Markov.lazyBits chain.pattern else chain.pattern
  let some powers := powersUntil start fun power ↦
      power.all fun row ↦ masks.any fun mask ↦ mask &&& row = mask | return none
  let term := toExpr chain.pattern
  let term := if stays then mkApp (mkConst ``Probability.Markov.lazyBits) term else term
  let power ← powerProof term powers
  let zero ← mkEqRefl (← realNumeral 0)
  let entries (c : ℕ) (class' : ClosedClass) (statement : Lean.Expr) : MetaM Lean.Expr := do
    let .forallE _ _ body _ := statement | throwError "internal error: the distributions"
    forallFin (body.instantiate1 (← finLiteral c classes.size)) <|
      (Array.range chain.size).map fun j ↦
        if class'.mask.testBit j then mkConst ``True.intro else zero
  some <$> certify chain.size
    (if lazy && !chain.rates then ``Probability.Markov.Pattern.reaches_lazy
      else ``Probability.Markov.Pattern.reaches)
    [(`Q, rows), (`hM, chain.positive), (`hn, chain.length), (`B, toExpr masks),
      (`N, toExpr powers.back!), (`k, mkNatLit (powers.size - 1)), (`power, power)]
    fun name type ↦ do
      unless name == `zero do return none
      some <$> forallFin type (← classes.zipIdx.mapM fun (class', c) ↦ entries c class' type)

/-! ## Hitting -/

/-- The values for all states with the theorem about them. -/
structure Hitting where
  /-- The value for each state, and `none` for an infinite time. -/
  values : Array (Option Lean.Expr)
  /-- The theorem. -/
  result : Result

/-- The text of the set of the states at the bits of `mask`. -/
def setText (n mask : ℕ) : String :=
  "{" ++ ", ".intercalate ((statesOf n mask).map toString).toList ++ "}"

/-- The set of the states at the bits of `mask`, as it is written. -/
def setLiteral (n mask : ℕ) : MetaM Lean.Expr := do
  let fin := mkApp (mkConst ``Fin) (mkNatLit n)
  let type := mkApp (.const ``Set [0]) fin
  let states ← (statesOf n mask).mapM (finLiteral · n)
  let some last := states.back? | mkAppOptM ``EmptyCollection.emptyCollection #[type, none]
  states.pop.foldrM (init := ← mkAppOptM ``Singleton.singleton #[fin, type, none, last])
    fun i set ↦ mkAppM ``Insert.insert #[i, set]

/-- The tactic for statements about states in a set. -/
def stateTactic : MetaM (TSyntax `tactic) :=
  `(tactic| first
    | (simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_compl_iff]; decide)
    | (simp; done))

/-- The proof that the bits are those of the set. -/
private def bitsOfSet (statement : Lean.Expr) : MetaM Lean.Expr := do
  Stability.proveFrom #[] statement (← stateTactic) "internal error: the set of states"

/-- The data and the proofs that both theorems about hitting need. The chain also stops in the
states `rest`. -/
private def Chain.hittingData (chain : Chain N) (target rest : ℕ) (set : Lean.Expr) :
    MetaM (List (Name × Lean.Expr)) := do
  let stopped := target ||| rest
  let start := Markov.absorbingBits stopped chain.pattern
  let some powers := powersUntil start fun power ↦ power.all fun row ↦ row &&& stopped != 0
    | throwError "internal error: the states that are reached"
  let union ← mkAppM ``HOr.hOr #[mkNatLit target, mkNatLit rest]
  let term := mkApp2 (mkConst ``Probability.Markov.absorbingBits) union (toExpr chain.pattern)
  return [(`hP, chain.valid), (`hM, chain.positive), (`hn, chain.length), (`A, set),
    (`a, mkNatLit target), (`k, mkNatLit (powers.size - 1)), (`N, toExpr powers.back!),
    (`power, ← powerProof term powers)]

/-- An error for a rate matrix. -/
private def Chain.requireSteps (chain : Chain N) : MetaM Unit := do
  if chain.rates then throwError "the rows have the sum 0, so this is a rate matrix, and here a \
    matrix of transition probabilities is needed, whose rows have the sum 1"

/-- The states that can't reach `target`. -/
private def Chain.never (chain : Chain N) (target : ℕ) : ℕ :=
  maskOf <| (closure chain.pattern).toArray.zipIdx.filterMap fun (row, i) ↦
    if row &&& target = 0 then some i else none

/-- The probabilities to be in one of the states at the bits of `target` at some time, for each
first state, as the solution of a linear system. For a rate matrix they are those of the chain in
continuous time. `Chain.hittingResult` proves them for a transition matrix. -/
private def Chain.reachProbabilities (chain : Chain N) (target : ℕ) :
    MetaM (Array Lean.Expr) := do
  let never := chain.never target
  chain.terms (← chain.harmonic (constant := 0) fun i ↦
    if target.testBit i then some 1 else if never.testBit i then some 0 else none)

/-- The theorem that `values` are the probabilities to be in `set` at some time, the set of the
states at the bits of `target`. -/
private def Chain.hittingResult (chain : Chain N) (label : String) (target : ℕ) (set : Lean.Expr)
    (values : Array Lean.Expr) : MetaM Result := do
  let n := chain.size
  let never := chain.never target
  let name := ``Probability.Markov.hittingProbability_eq
  let proof ← certify n name ((← chain.hittingData target never set) ++
      [(`z, mkNatLit never), (`h, ← vectorLiteral (mkConst ``Real) values)]) fun name type ↦ do
    match name with
    | `hA => some <$> bitsOfSet type
    | `value => some <$> forallFin type (← (Array.range n).mapM fun i ↦ do
        if target.testBit i || never.testBit i then mkEqRefl values[i]!
        else chain.identity (← combination chain.entries[i]! values) values[i]!)
    | _ => return none
  return { label, theoremName := name, proof }

/-- The probabilities to be in one of the states at the bits of `target` at some time. -/
def Chain.hittingProbability (chain : Chain N) (target : ℕ) (set : Lean.Expr) :
    MetaM Hitting := do
  chain.requireSteps
  let values ← chain.reachProbabilities target
  return { values := values.map some
           result := ← chain.hittingResult "The hitting probabilities" target set values }

/-! ## The long run -/

/-- The stationary distributions, with the theorems about them. -/
def Chain.stationary (chain : Chain N) : MetaM Stationary := do
  let n := chain.size
  let classes := closedClasses chain.pattern
  let recurrent := classes.foldl (fun mask c ↦ mask ||| c.mask) 0
  let transient := maskOf ((Array.range n).filter fun i ↦ !recurrent.testBit i)
  let distributions ← classes.mapM fun c ↦ do chain.terms (← chain.distributionOf c)
  let columns ← classes.mapM fun c ↦ chain.reachProbabilities c.mask
  let probabilities := (Array.range n).map fun i ↦ columns.map (·[i]!)
  let column (j : ℕ) : Array Lean.Expr := chain.entries.map (·[j]!)
  let one ← realNumeral 1
  let zero ← realNumeral 0
  let real := mkConst ``Real
  let mut results := #[]
  let rates := chain.rates
  let periodic := if rates then none else classes.find? (·.period > 1)
  -- The right sides of the equations `π P = π` and `π G = 0`.
  let side (value : Lean.Expr) := if rates then zero else value
  let valid := (if rates then `hG else `hP, chain.valid)
  -- The states that are reached, by the chain and by the lazy chain.
  let reach (rows : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    if periodic.isNone then
      let some power ← chain.reaches? classes rows false
        | throwError "internal error: the powers of the chain"
      let lazy ← if rates then pure power
        else mkAppM ``Probability.Markov.Reaches.lazy #[chain.valid, power]
      return (power, lazy)
    let some lazy ← chain.reaches? classes rows true
      | throwError "internal error: the lazy chain"
    return (lazy, lazy)
  if classes.size = 1 then
    let distribution := distributions[0]!
    let vector ← vectorLiteral real distribution
    let run ← certify n (if rates then ``Probability.Markov.isLongRun_uniform_of_stationary
        else ``Probability.Markov.isLongRun_of_stationary)
      [valid, (`π, vector)] fun name type ↦ do
        if name == `stationary then
          some <$> forallFin type (← (Array.range n).mapM fun j ↦ do
            chain.identity (← combination distribution (column j)) (side distribution[j]!))
        else some <$> chain.identity (← listSum distribution) one
    let rows ← ofRows 1 n (.lam `c (mkApp (mkConst ``Fin) (mkNatLit 1)) vector .default)
    let (power, lazy) ← reach rows
    let add (label : String) (name : Name) (reached : Lean.Expr) : MetaM Result :=
      return { label, theoremName := name
               proof := ← certify n name [(`h, run), valid, (`hm, reached)] }
    if rates then
      return { classes, transient, distributions, probabilities, results := #[
        ← add "The stationary distribution" ``Probability.Markov.rates_nonneg_and_iff power,
        ← add "The transition probabilities" ``Probability.Markov.tendsto_exp_of_stationary power,
        ← add "The differential equation"
          ``Probability.Markov.tendsto_of_hasDerivAt_of_stationary power] }
    results := results.push <| ← add "The stationary distribution"
      ``Probability.Markov.IsLongRun.nonneg_and_iff lazy
    if periodic.isSome then
      results := results.push <| ← add "The average over time"
        ``Probability.Markov.IsLongRun.tendsto_average_of_stationary lazy
    else
      results := results.push <| ← add "The powers of the matrix"
        ``Probability.Markov.IsLongRun.tendsto_pow_of_stationary power
      results := results.push <| ← add "The distribution of the chain"
        ``Probability.Markov.IsLongRun.tendsto_real_of_stationary power
  else
    let count := classes.size
    let left ← matrixLiteral probabilities count
    let rows ← matrixLiteral distributions n
    let run ← certify n (if rates then ``Probability.Markov.isLongRun_uniform_of_forall
        else ``Probability.Markov.isLongRun_of_forall)
      [(if rates then `G else `P, chain.matrix), (`H, left), (`Q, rows)] fun name type ↦ do
        let .forallE _ _ body _ := type | throwError "internal error: the equations"
        let each (outer inner : ℕ) (proof : ℕ → ℕ → MetaM Lean.Expr) : MetaM Lean.Expr := do
          forallFin type (← (Array.range outer).mapM fun i ↦ do
            forallFin (body.instantiate1 (← finLiteral i outer))
              (← (Array.range inner).mapM (proof i)))
        match name with
        | `left => some <$> each n count fun i c ↦ do
            chain.identity (← combination chain.entries[i]! columns[c]!) (side (columns[c]!)[i]!)
        | `right => some <$> each count n fun c j ↦ do
            chain.identity (← combination distributions[c]! (column j))
              (side (distributions[c]!)[j]!)
        | `orthogonal => some <$> each count count fun c d ↦ do
            chain.identity (← combination distributions[c]! columns[d]!)
              (if c = d then one else zero)
        | _ => some <$> forallFin type (← distributions.mapM fun distribution ↦ do
            chain.identity (← listSum distribution) one)
    let (power, lazy) ← reach rows
    let states ← classes.mapM fun c ↦ finLiteral (statesOf n c.mask)[0]! n
    let same (c d : ℕ) : MetaM Lean.Expr := mkEqRefl (if c = d then one else zero)
    let name := if rates then ``Probability.Markov.rates_nonneg_and_iff_exists
      else ``Probability.Markov.IsLongRun.nonneg_and_iff_exists
    results := results.push {
      label := "The stationary distributions", theoremName := name
      proof := ← certify n name [(`h, run), valid, (`hm, lazy),
          (`a, ← vectorLiteral chain.fin states)] fun _ type ↦ do
        let .forallE _ _ body _ := type | throwError "internal error: the classes"
        some <$> forallFin type (← (Array.range count).mapM fun c ↦ do
          forallFin (body.instantiate1 (← finLiteral c count))
            (← (Array.range count).mapM (same c))) }
    let (label, name) := if rates then
        ("The transition probabilities", ``Probability.Markov.IsLongRun.tendsto_exp)
      else if periodic.isSome then
        ("The average over time", ``Probability.Markov.IsLongRun.tendsto_average)
      else ("The powers of the matrix", ``Probability.Markov.IsLongRun.tendsto_pow)
    results := results.push {
      label, theoremName := name
      proof := ← certify n name [(`h, run), valid, (`hm, power)] }
    unless rates || periodic.isSome do
      let name := ``Probability.Markov.IsLongRun.tendsto_real
      results := results.push {
        label := "The distribution of the chain", theoremName := name
        proof := ← certify n name [(`h, run), valid, (`hm, power)] }
  if let some class' := periodic then
    let name := ``Probability.Markov.Pattern.not_tendsto_pow
    results := results.push {
      label := "The powers have no limit", theoremName := name
      proof := ← certify n name [(`hM, chain.positive), (`hP, chain.valid),
        (`i, ← finLiteral (statesOf n class'.mask)[0]! n), (`d, mkNatLit class'.period),
        (`U, toExpr class'.cycle)] }
  -- The columns of `H`, as they are printed.
  unless rates || classes.size = 1 do
    for c in classes, column in columns do
      results := results.push <| ← chain.hittingResult
        s!"The probability to reach {setText n c.mask}" c.mask
          (← setLiteral n c.mask) column
  return { classes, transient, distributions, probabilities, results }

/-! ## Expected times -/

/-- The expected times until the chain is in one of the states at the bits of `target`. -/
def Chain.hittingTime (chain : Chain N) (target : ℕ) (set : Lean.Expr) : MetaM Hitting := do
  chain.requireSteps
  let n := chain.size
  let never := chain.never target
  -- The states from which the chain can miss the target forever.
  let stopped := closure (Markov.absorbingBits target chain.pattern)
  let missing := maskOf <| stopped.toArray.zipIdx.filterMap fun (row, i) ↦
    if row &&& never = 0 then none else some i
  let values ← chain.terms (← chain.harmonic (constant := 1) fun i ↦
    if target.testBit i || missing.testBit i then some 0 else none)
  let extended := mkConst ``ENNReal
  let top ← mkAppOptM ``Top.top #[extended, none]
  let vector ← vectorLiteral (mkConst ``Real) values
  let values? := values.mapIdx fun i value ↦ if missing.testBit i then none else some value
  let result ← if missing = 0 then
      withLocalDeclD `i chain.fin fun i ↦ do
        mkLambdaFVars #[i] (mkApp (mkConst ``ENNReal.ofReal) (mkApp vector i))
    else vectorLiteral extended (values?.map fun value? ↦
      value?.elim top (mkApp (mkConst ``ENNReal.ofReal)))
  let name := ``Probability.Markov.hittingTime_eq
  let start := Markov.absorbingBits target chain.pattern
  let some powers := powersUntil start fun power ↦ power.zipIdx.all fun (row, i) ↦
      !missing.testBit i || row &&& never != 0
    | throwError "internal error: the states from which the time is infinite"
  let term := mkApp2 (mkConst ``Probability.Markov.absorbingBits) (mkNatLit target)
    (toExpr chain.pattern)
  let proof ← certify n name ((← chain.hittingData target missing set) ++ [(`z, mkNatLit never),
      (`u, mkNatLit missing), (`t, vector), (`v, result), (`l, mkNatLit (powers.size - 1)),
      (`L, toExpr powers.back!), (`powerTop, ← powerProof term powers)]) fun name type ↦ do
    match name with
    | `hA => some <$> bitsOfSet type
    | `value => some <$> forallFin type (← (Array.range n).mapM fun i ↦ do
        if target.testBit i then mkEqRefl values[i]!
        else if missing.testBit i then return mkConst ``True.intro
        else
          let sum ← mkAppM ``HAdd.hAdd
            #[← realNumeral 1, ← combination chain.entries[i]! values]
          chain.identity sum values[i]!)
    | `extended => some <$> forallFin type (← (Array.range n).mapM fun i ↦
        mkEqRefl (if missing.testBit i then top
          else mkApp (mkConst ``ENNReal.ofReal) values[i]!))
    | _ => return none
  return {
    values := values?
    result := { label := "The expected hitting times", theoremName := name, proof } }

end CAS.Command.MarkovChain
