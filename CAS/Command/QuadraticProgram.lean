/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.QuadraticProgram
public import CAS.Command.ActiveSet
public import CAS.Command.ProbabilityDigits
public import CAS.Command.QuadraticSolver
public meta import CAS.Command.ActiveSet
public meta import CAS.Command.ProbabilityDigits
public meta import CAS.Command.QuadraticSolver

/-!
# Quadratic functions under linear inequalities

`solveProgram` finds the minimum of a quadratic function of several real unknowns under linear
equations and inequalities between them, with all minimizers, and proves it. The function need not
be convex, and linear functions are included. When there is no minimum, the result is a proof that
the constraints contradict each other, or a line or half-line on which the function goes to `-∞`.

## Main definitions

* `ProgramResult`: what the search can find.
* `solveProgram`: the search with its proof.

## Implementation notes

The search goes through faces of the polyhedron, each given by the constraints that are equations on
it. On a face where the function is convex, `CAS.Command.ActiveSet` finds the active constraints and
the multipliers, and `CAS.Analysis.AttainedOnlyWhen.multiplier` proves the minimum. On any other
face there is a direction in which the function has a negative second coefficient, and
`CAS.Analysis.AttainedOnlyWhen.of_facets` reduces the face to its facets in this direction.

The coefficients can have parameters. The choices of the search are then made for one sample of
values of the parameters that satisfies the hypotheses, the multipliers and the values are computed
with the parameters, and the signs that the proof needs are proved from the hypotheses or recorded
as conditions.
-/

public meta section

namespace CAS.Command.Quadratic

open Lean Meta Elab
open CAS.Analysis
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Verified.Expr.Alg
open CAS.Elaboration.RealExpression (realNumeral)
open CAS.Command.Algebra (RatFun constPoly)
open CAS.Command.LinearAlgebra (QMatrix)
open CAS.Command.Expectation

/-- What the search for the minimum of a function under inequalities finds. -/
inductive ProgramResult where
  /-- The minimum, the sets of minimizers, each given by values of some of the unknowns, and a proof
  of `AttainedWhen J m p`, where `p` says that the point is in one of these sets. For a maximum it
  is a proof of `J ≤ m ∧ (J = m ↔ p)`. The last part gives a point at which all constraints hold and
  `J` is equal to `m`: its coordinates, the statement that there is one, and the proof. -/
  | minimum (value : Lean.Expr) (sets : Array (Array (Lean.Expr × Lean.Expr)))
      (condition proof : Lean.Expr) (attained : MetaM (Array Lean.Expr × Lean.Expr × Lean.Expr))
  /-- The infimum, which the strict constraints exclude, with a proof of `m < J`. The last part is
  the statement that there are points where `J < m + ε` for all `0 < ε`, and its proof. For a
  maximum the inequalities are reversed, with `m - ε < J`. -/
  | infimum (value proof : Lean.Expr) (approached : MetaM (Lean.Expr × Lean.Expr))
  /-- A proof of `False` from the constraints. -/
  | infeasible (proof : Lean.Expr)
  /-- A line or a half-line, as in `Outcome.unbounded`. -/
  | unbounded (line : Array Lean.Expr) (half : Bool) (proposition proof : Lean.Expr)

instance : Inhabited ProgramResult := ⟨.infeasible default⟩

private instance {N : ℕ} : Inhabited (RatFun N) := ⟨.ofPoly []⟩

/-- A constraint `left ≤ right` or `left < right`. -/
private structure Inequality where
  /-- The proof, a local variable. -/
  proof : Lean.Expr
  /-- The smaller side. -/
  left : Lean.Expr
  /-- The larger side. -/
  right : Lean.Expr
  /-- Whether it is strict. -/
  strict : Bool
  /-- The difference `right - left`. -/
  slack : Lean.Expr
  deriving Inhabited

/-- Read the statement of a constraint. -/
private def Inequality.of (proof : Lean.Expr) : MetaM Inequality := do
  let (left, right, strict) ← match (← instantiateMVars (← inferType proof)).getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => pure (a, b, false)
    | (``GE.ge, #[_, _, a, b]) => pure (b, a, false)
    | (``LT.lt, #[_, _, a, b]) => pure (a, b, true)
    | (``GT.gt, #[_, _, a, b]) => pure (b, a, true)
    | _ => throwError "a constraint on the unknowns is an equation or an inequality"
  return { proof, left, right, strict, slack := ← mkAppM ``HSub.hSub #[right, left] }

/-- The proof of `0 ≤ right - left`. -/
private def Inequality.nonneg (c : Inequality) : MetaM Lean.Expr := do
  mkAppM ``sub_nonneg_of_le #[← if c.strict then mkAppM ``le_of_lt #[c.proof] else pure c.proof]

/-! ## Values at a sample -/

/-- The value of a rational function at a point. -/
def valueAt {N : ℕ} (point : Fin N → ℚ) (r : RatFun N) : ℚ :=
  let value (p : MvPoly N) : ℚ := p.foldl (init := 0) fun s (c, m) ↦
    s + (List.finRange N).foldl (fun t i ↦ if m i = 0 then t else t * point i ^ m i) c
  value r.num / value r.den

/-- The number of samples that are tried. -/
private def maxSamples : ℕ := 1200

/-- Whether a relation between `0` and a rational function holds at a point. -/
private def holdsAt {N : ℕ} (point : Fin N → ℚ) (relation : Name) (r : RatFun N) : Bool :=
  let value := valueAt point r
  if relation == ``LE.le then decide (0 ≤ value)
  else if relation == ``LT.lt then decide (0 < value)
  -- The value of a number such as `π` has a small error.
  else if relation == ``Eq then decide (|value| < 1 / 10 ^ 20) else decide (value ≠ 0)

/-- Change one of the coordinates `free` in each equation `r = 0` among the facts, where it is
linear, so that the equation holds at the point. An equation that contains the coordinate that a
later one changes needs a second pass. -/
private def solveEquations {N : ℕ} (free : List (Fin N)) (facts : Array (Name × RatFun N))
    (point : Fin N → ℚ) : Fin N → ℚ :=
  let equations := facts.filterMap fun (relation, r) ↦ do
    guard (relation == ``Eq)
    return (r, ← free.find? fun i ↦ dependsOn r i && (coefficient i 2 r).isZero)
  (equations ++ equations).foldl (init := point) fun point (r, i) ↦
    let slope := valueAt point (coefficient i 1 r)
    if slope = 0 then point else
      Function.update point i (-valueAt point (coefficient i 0 r) / slope)

/-- The error of `solveProgram` when all samples are in the excluded regions. -/
initialize exhaustedId : InternalExceptionId ← registerInternalExceptionId `exhausted

/-- Values of the atoms from the first parameter on for which the hypotheses about the parameters
hold, and that are in none of the `excluded` regions. A number such as `π` has its own value, up to
a small error. The values are random numbers up to one of the `scales`. -/
def sampleFor {N : ℕ} (atoms : Array Lean.Expr) (unknowns : ℕ)
    (facts : Array (Name × RatFun N)) (excluded : Array (Array (Name × RatFun N)) := #[])
    (scales : Array ℕ := #[1, 7, 50]) : MetaM (Fin N → ℚ) := do
  let mut known : Array (Option ℚ) := #[]
  for h : i in [0:atoms.size] do
    let atom := atoms[i]
    known := known.push <| ← if i < unknowns then pure (some 0)
      else if atom.hasFVar then pure none
      else do
        let some constant ← Probability.Constant.read? atom | pure none
        pure ((constant.enclose 120).map fun I ↦ (I.lo + I.hi) / 2)
  if known.all Option.isSome then return fun i ↦ (known.getD i none).getD 0
  let mut state : ℕ := 20261223
  for round in [0:maxSamples] do
    let mut values := #[]
    for value in known do
      if let some value := value then values := values.push value
      else
        -- A number of a random size, positive in every second round.
        state := (state * 1103515245 + 12345) % 2147483648
        let digits := state / 65536
        let scale := scales[digits % scales.size]!
        let (draw, range, bound) := (digits / scales.size, 32768 / scales.size, scale * 997)
        let draw := if range < bound then draw * bound / range else draw % bound
        let value : ℚ := (draw + 1 : ℕ) / (997 : ℚ)
        state := (state * 1103515245 + 12345) % 2147483648
        values := values.push (if round % 2 = 1 && (state / 65536) % 2 = 0 then -value else value)
    let free := (List.finRange N).filter fun i : Fin N ↦ (known.getD i none).isNone
    let point := solveEquations free facts fun i ↦ values.getD i 0
    if facts.all (fun (relation, r) ↦ holdsAt point relation r) &&
        excluded.all (!·.all fun (relation, r) ↦ holdsAt point relation r) then return point
  unless excluded.isEmpty do throw (.internal exhaustedId)
  throwError "no values of the parameters that satisfy the assumptions were found"

/-! ## Faces -/

/-- The data of a problem that is read. -/
private structure Setting (N : ℕ) extends Context N where
  /-- The unknowns, the function to minimize and the equations. -/
  problem : Problem
  /-- The inequalities. -/
  inequalities : Array Inequality
  /-- The proofs of `0 ≤ slack`, local variables. -/
  nonneg : Array Lean.Expr
  /-- The function. -/
  objective : RatFun N
  /-- The differences of the sides of the equations. -/
  equations : Array (RatFun N)
  /-- The slacks of the inequalities. -/
  slacks : Array (RatFun N)
  /-- The sample. The values of the unknowns are `0`. -/
  sample : Fin N → ℚ

/-- A face of the polyhedron: the points where the constraints `active` are equations. -/
private structure Face (N : ℕ) where
  /-- The active constraints. -/
  active : List ℕ
  /-- The unknowns that the equations determine, with their values in terms of the others. -/
  steps : Array (Fin N × RatFun N)
  /-- The other unknowns. -/
  free : List (Fin N)
  /-- The function on the face. -/
  objective : RatFun N
  /-- The slacks on the face. -/
  slacks : Array (RatFun N)

/-- Substitute the values of a face into a rational function. -/
private def restrict {N : ℕ} (steps : Array (Fin N × RatFun N)) (r : RatFun N) : RatFun N :=
  steps.foldl (fun r (i, value) ↦ if dependsOn r i then substituteIn i value r else r) r

/-- The face with the given active constraints, `none` when their equations contradict each other.
The equations of the problem that are left without unknowns hold, by `eliminateConstraints`. -/
private def Setting.face? {N : ℕ} (s : Setting N) (active : List ℕ) : Option (Face N) := do
  let mut steps := #[]
  for (equation, isGiven) in s.equations.toList.map (·, true) ++
      active.map (s.slacks[·]!, false) do
    let r := restrict steps equation
    let candidates := s.unknowns.filter (dependsOn r)
    if r.isZero || (isGiven && candidates.isEmpty) then continue
    let i ← candidates.find? (fun i ↦ (coefficient i 1 r).isPoly &&
      Algebra.isConstant (coefficient i 1 r).num) <|> candidates.head?
    steps := steps.push (i, ((coefficient i 0 r).neg.div (coefficient i 1 r)).reduce)
  return { active, steps
           free := s.unknowns.filter fun i ↦ steps.all (·.1 != i)
           objective := restrict steps s.objective, slacks := s.slacks.map (restrict steps) }

/-- A rational function where the unknowns are `0`. -/
private def Face.atOrigin {N : ℕ} (face : Face N) (r : RatFun N) : RatFun N :=
  face.free.foldl (fun r i ↦ coefficient i 0 r) r

/-- The derivative of a function of degree at most 2 by an unknown. -/
private def derivative {N : ℕ} (i : Fin N) (r : RatFun N) : RatFun N :=
  (coefficient i 1 r).add
    ((RatFun.ofPoly (Algebra.scalePoly 2 (Algebra.varPoly i))).mul (coefficient i 2 r))

/-- The program of a face at the sample, in the free unknowns. -/
private def Setting.programOf {N : ℕ} (s : Setting N) (face : Face N) : ActiveSet.Program :=
  let value (r : RatFun N) : ℚ := valueAt s.sample r
  let gradient (r : RatFun N) : Array ℚ :=
    (face.free.map fun i ↦ value (coefficient i 1 r)).toArray
  { hessian := (face.free.map fun i ↦ gradient (derivative i face.objective)).toArray
    gradient := gradient face.objective
    constraints := face.slacks.map fun g ↦ { gradient := gradient g, constant := value g } }

/-- The values of all unknowns from those of the free ones. -/
private def Setting.completed {N : ℕ} (s : Setting N) (face : Face N)
    (values : List (Fin N × RatFun N)) : Array (RatFun N) :=
  let known := face.steps.foldr (init := values) fun (i, value) known ↦
    (i, restrict known.toArray value) :: known
  s.unknowns.toArray.map fun i ↦ ((known.find? (·.1 = i)).map (·.2)).getD (.ofPoly [])

/-- The direction of all unknowns from that of the free ones. -/
private def Setting.directionOf {N : ℕ} (s : Setting N) (face : Face N)
    (values : List (Fin N × RatFun N)) : Array (RatFun N) :=
  let origin := s.completed face (face.free.map (·, .ofPoly []))
  (s.completed face values).zipWith (fun a b ↦ (a.add b.neg).reduce) origin

/-- The derivative of a function in a direction. -/
private def Setting.slope {N : ℕ} (s : Setting N) (direction : Array (RatFun N)) (r : RatFun N) :
    RatFun N :=
  (s.unknowns.zip direction.toList).foldl (init := .ofPoly []) fun sum (i, d) ↦
    if d.isZero then sum else (sum.add (d.mul (derivative i r))).reduce

/-- The constant rational function. -/
private def number (N : ℕ) (q : ℚ) : RatFun N := .ofPoly (constPoly N q)

/-- The affine functions at the sample, in the free unknowns of a face. -/
private def Setting.numeric {N : ℕ} (s : Setting N) (face : Face N) (functions : Array (RatFun N)) :
    Array ActiveSet.Affine :=
  functions.map fun r ↦ {
    gradient := (face.free.map fun i ↦ valueAt s.sample (coefficient i 1 r)).toArray
    constant := valueAt s.sample r }

/-- The numbers of the strict constraints. -/
private def Setting.strict {N : ℕ} (s : Setting N) : Array ℕ :=
  (Array.range s.inequalities.size).filter fun i ↦ s.inequalities[i]!.strict

/-- The point of a face, in all unknowns, where the affine functions `equations` are zero. A
coordinate that they leave open is `0`. -/
private def Setting.pointOf {N : ℕ} (s : Setting N) (face : Face N) (equations : Array (RatFun N)) :
    MetaM (Array (RatFun N)) := do
  let rows := equations.toList.map fun r ↦
    (face.free.map fun i ↦ coefficient i 1 r, (face.atOrigin r).neg)
  let some values := RatFun.solveSystem rows face.free.length true
    | throwError "internal error: a point of a face"
  return s.completed face (face.free.zip values)

/-- A point of a face, in all unknowns, where all constraints hold and the affine functions
`equations` are zero, near the point `start` at the sample. It is a vertex when there is one. With
constraints `strict` that have to be strict it is the mean of such points, each with one of them as
large as possible, and the result is `none` when there is no such point. -/
private def Setting.pointInside? {N : ℕ} (s : Setting N) (face : Face N)
    (equations : Array (RatFun N)) (strict : Array ℕ) (start : Array ℚ) :
    MetaM (Option (Array (RatFun N))) := do
  let constraints := s.numeric face face.slacks
  let zeros := s.numeric face equations
  let vertexAt (active : Array ℕ) (x : Array ℚ) : MetaM (Array (RatFun N)) := do
    let rows := zeros.map (·.gradient) ++ active.map (constraints[·]!.gradient)
    let (_, further) := ActiveSet.vertex constraints rows x
    s.pointOf face (equations ++ (active ++ further).map (face.slacks[·]!))
  if strict.isEmpty then return some (← vertexAt #[] start)
  let opposite := zeros.map fun f ↦ { gradient := f.gradient.map (- ·), constant := -f.constant }
  let mut sum : Array (RatFun N) := #[]
  for i in strict do
    let program : ActiveSet.Program := {
      hessian := #[], gradient := constraints[i]!.gradient.map (- ·)
      constraints := constraints ++ zeros ++ opposite }
    let point ← match program.solve with
      | some (.optimal x multipliers) =>
          if constraints[i]!.at x ≤ 0 then return none
          vertexAt ((multipliers.map (·.1)).filter (· < constraints.size)) x
      | some (.unbounded x direction) => do
          let direction := s.directionOf face (face.free.zip (direction.toList.map (number N)))
          pure ((← vertexAt #[] x).zipWith (fun a b ↦ (a.add b).reduce) direction)
      | _ => return none
    sum := if sum.isEmpty then point else sum.zipWith (fun a b ↦ (a.add b).reduce) point
  return some (sum.map fun r ↦ (r.mul (number N (1 / strict.size))).reduce)

/-! ## The tree of faces -/

/-- What is known about a face. -/
private inductive Node (N : ℕ) where
  /-- It has no point. A combination of the constraints with these multipliers is a negative
  constant. -/
  | empty (multipliers : Array (ℕ × RatFun N))
  /-- The function is convex on it. The minimizer at the sample, in the free unknowns, and the
  multipliers of the active constraints. -/
  | convex (point : Array ℚ) (multipliers : Array (ℕ × RatFun N))
  /-- The function is concave in the direction, with the second coefficient `curvature` and a proof
  that it is negative, and `facets` are the constraints with a slope in this direction. -/
  | concave (direction : Array (RatFun N)) (curvature proof : Lean.Expr) (facets : List ℕ)

/-- A half-line on which the function goes to `-∞`: a point at the sample, in the free unknowns of a
face, and a direction in all unknowns. -/
private structure Ray (N : ℕ) where
  /-- The face. -/
  face : Face N
  /-- The first point. -/
  point : Array ℚ
  /-- The direction. -/
  direction : Array (RatFun N)

/-- The faces that were visited, each after the facets that it needs. -/
private structure Tree (N : ℕ) where
  /-- The faces with their nodes. -/
  nodes : Array (Face N × Node N) := #[]
  /-- A half-line that ends the search. -/
  ray? : Option (Ray N) := none

/-- The largest number of faces. -/
private def maxFaces : ℕ := 400

/-- Multipliers `λ` with `∑ λ ∇g = 0` for constraints whose combination is a constant. The sum of
those of `normalized` is `1`. -/
private def farkasMultipliers {N : ℕ} (face : Face N) (support normalized : Array ℕ) :
    MetaM (Array (ℕ × RatFun N)) := do
  let zero := number N 0
  let rows := face.free.map fun u ↦
    (support.toList.map fun i ↦ coefficient u 1 face.slacks[i]!, zero)
  let sum := (support.toList.map fun i ↦ if normalized.contains i then number N 1 else zero,
    number N 1)
  let some values := RatFun.solveSystem (rows ++ [sum]) support.size true
    | throwError "internal error: the multipliers of a contradiction"
  return support.zip values.toArray

/-- The multipliers of the active constraints at the minimizers of a convex function. -/
private def convexMultipliers {N : ℕ} (face : Face N) (support : Array ℕ) :
    MetaM (Array (ℕ × RatFun N)) := do
  if support.isEmpty then return #[]
  let zero := number N 0
  -- The unknowns are the multipliers and the coordinates of a minimizer.
  let stationary := face.free.map fun u ↦
    let slope := derivative u face.objective
    (support.toList.map (fun i ↦ coefficient u 1 face.slacks[i]!) ++
      face.free.map (fun v ↦ (coefficient v 1 slope).neg), face.atOrigin slope)
  let active := support.toList.map fun i ↦
    (support.toList.map (fun _ ↦ zero) ++ face.free.map (fun v ↦ coefficient v 1 face.slacks[i]!),
      (face.atOrigin face.slacks[i]!).neg)
  let count := support.size + face.free.length
  let some values := RatFun.solveSystem (stationary ++ active) count true
    | throwError "internal error: the multipliers of the active constraints"
  return support.zip (values.take support.size).toArray

/-- Visit a face, and the facets that it needs. -/
private partial def Setting.visit {N : ℕ} (s : Setting N) (active : List ℕ) :
    StateRefT (Tree N) MetaM Unit := do
  let tree ← get
  if tree.ray?.isSome || tree.nodes.any (·.1.active == active) then return
  if maxFaces ≤ tree.nodes.size then
    throwError "the function is not convex, and the proof needs more than {maxFaces} faces"
  let some face := s.face? active | throwError "internal error: the equations of a face"
  let done (node : Node N) : StateRefT (Tree N) MetaM Unit :=
    modify fun tree ↦ { tree with nodes := tree.nodes.push (face, node) }
  let program := s.programOf face
  let start ← match ActiveSet.feasible program.constraints #[] face.free.length with
    | none => throwError "the search for a point with all constraints gave up"
    | some (.inr multipliers) =>
        let support := multipliers.map (·.1)
        return ← done (.empty (← farkasMultipliers face support support))
    | some (.inl start) => pure start
  -- The second-order part of the function on the face.
  let second := RatFun.mk (face.objective.num.filter fun (_, m) ↦
    (face.free.map m).foldl (· + ·) 0 = 2) face.objective.den
  let state ← completeSquares s.toContext {
    steps := face.steps.map fun (index, value) ↦ { index, value, square? := none, rest := second }
    current := second }
  if let some descent := state.descent? then
    let some (curvature, _) := descent.second? | throwError "internal error: a quadratic form"
    -- The squares before the descent determine their unknowns, which move along.
    let squares := state.steps[face.steps.size:].toArray.map fun step ↦ (step.index, step.value)
    let slopes := descent.slopes ++ (face.free.filter fun i ↦
      descent.slopes.all (·.1 != i) && squares.all (·.1 != i)).map (·, number N 0)
    let slopes := squares.foldr (init := slopes) fun (i, value) known ↦
      (i, restrict known.toArray value) :: known
    let direction := s.directionOf face slopes
    let along := s.slacks.map (s.slope direction)
    let sides := along.map (valueAt s.sample)
    for flip in [false, true] do
      if sides.all fun c ↦ if flip then c ≤ 0 else 0 ≤ c then
        let direction := if flip then direction.map RatFun.neg else direction
        modify fun tree ↦ { tree with ray? := some { face, point := start, direction } }
        return
    let facets := (List.range along.size).filter (!along[·]!.isZero)
    for i in facets do s.visit ((i :: active).mergeSort (· ≤ ·))
    return ← done (.concave direction curvature descent.sign facets)
  match program.solve with
  | none => throwError "the search for the minimum gave up"
  | some (.infeasible _) => throwError "internal error: a face without points"
  | some (.unbounded point direction) =>
      let direction := s.directionOf face
        (face.free.zip (direction.toList.map (number N)))
      modify fun tree ↦ { tree with ray? := some { face, point, direction } }
  | some (.optimal point multipliers) =>
      done (.convex point (← convexMultipliers face (multipliers.map (·.1))))

/-! ## Proofs -/

/-- Run `k` with proofs of `slack = 0` for the active constraints, as local variables. -/
private def Setting.withActive {N : ℕ} {α : Type} [Inhabited α] (s : Setting N) (active : List ℕ)
    (k : Array Lean.Expr → MetaM α) : MetaM α := do
  let zero ← realNumeral 0
  let types ← active.toArray.mapM fun i ↦ return (`h, ← mkEq s.inequalities[i]!.slack zero)
  withLocalDeclsDND types k

/-- Stop when conditions were recorded. -/
private def Setting.requireAll {N : ℕ} {α : Type} (_ : Setting N) (proofs : Array (Option α)) :
    MetaM (Array α) := do
  let some found := proofs.mapM id | throwError "conditions are missing"
  return found

/-- The terms of multipliers, with the proofs that they are positive. -/
private def Setting.multiplierTerms {N : ℕ} (s : Setting N)
    (multipliers : Array (ℕ × RatFun N)) : MetaM (Array (Inequality × Lean.Expr × Lean.Expr × ℕ)) :=
  do
  s.requireAll <| ← multipliers.mapM fun (i, l) ↦ do
    let term ← s.term l
    let some proof ← nonnegative? s.unmet true term | return none
    return some (s.inequalities[i]!, term, proof, i)

/-- A proof of `False` from multipliers for which the combination of the constraints is a constant.
The constraints are given by proofs of `0 ≤ slack` or `0 < slack`. -/
private def Setting.contradiction {N : ℕ} (s : Setting N) (active : Array Lean.Expr)
    (multipliers : Array (ℕ × RatFun N)) (slackProof : ℕ → MetaM (Lean.Expr × Bool)) :
    MetaM Lean.Expr := do
  -- `0 ≤ ∑ λ g`, or `0 < ∑ λ g` when a constraint is strict.
  let mut sum? : Option (Lean.Expr × Lean.Expr × Bool) := none
  for (c, l, hl, i) in ← s.multiplierTerms multipliers do
    let (hg, strict) ← slackProof i
    let term ← mkAppM ``HMul.hMul #[l, c.slack]
    let proof ← if strict then mkAppM ``mul_pos #[hl, hg]
      else mkAppM ``mul_nonneg #[← mkAppM ``le_of_lt #[hl], hg]
    sum? := some <| ← match sum? with
      | none => pure (term, proof, strict)
      | some (sum, proof', strict') => do
          let rule := match strict', strict with
            | true, true => ``add_pos
            | true, false => ``add_pos_of_pos_of_nonneg
            | false, true => ``add_pos_of_nonneg_of_pos
            | false, false => ``add_nonneg
          pure (← mkAppM ``HAdd.hAdd #[sum, term], ← mkAppM rule #[proof', proof],
            strict || strict')
  let some (sum, proof, strict) := sum? | throwError "internal error: no multipliers"
  let problem := { s.problem with
    objective := sum, constraints := s.problem.constraints ++ active, maximize := true }
  let .minimum value _ bound ← minimize s.unmet problem
    | throwError "internal error: the combination of the constraints"
  let some sign ← nonnegative? s.unmet (!strict) (← mkAppM ``Neg.neg #[value])
    | throwError "conditions are missing"
  let bound ← mkAppM ``And.left #[bound]
  if strict then
    mkAppM ``not_lt_of_ge #[← mkAppM ``Iff.mp #[← mkAppOptM ``neg_nonneg #[none, none, none, none,
      value], sign], ← mkAppM ``lt_of_lt_of_le #[proof, bound]]
  else
    mkAppM ``not_le_of_gt #[← mkAppM ``Iff.mp #[← mkAppOptM ``neg_pos #[none, none, none, none,
      value], sign], ← mkAppM ``le_trans #[proof, bound]]

/-- The minimum of a function that is convex on a face. -/
private structure Minimum where
  /-- The minimum. -/
  value : Lean.Expr
  /-- The values of the unknowns at the minimizers. -/
  equations : Array (Lean.Expr × Lean.Expr)
  /-- The proof of `AttainedOnlyWhen J m p` from the proofs that the constraints of the face are
  active. -/
  proof : Lean.Expr
  deriving Inhabited

/-- The conjunction of equations. -/
private def conditionOf (equations : Array (Lean.Expr × Lean.Expr)) : MetaM Lean.Expr :=
  return mkAndN (← equations.mapM fun (x, s) ↦ mkEq x s).toList

/-- The minimum on a face where the function is convex. -/
private def Setting.minimumOn {N : ℕ} (s : Setting N) (face : Face N)
    (multipliers : Array (ℕ × RatFun N)) : MetaM Minimum :=
  s.withActive face.active fun active ↦ do
    let J := s.problem.objective
    let problem := { s.problem with constraints := s.problem.constraints ++ active }
    let parts ← s.multiplierTerms multipliers
    let solve (problem : Problem) := do
      let .minimum value equations proof ← minimize s.unmet problem
        | throwError "internal error: a convex function without a minimum"
      return (value, equations, proof)
    if parts.isEmpty then
      let (value, equations, proof) ← solve problem
      let proof ← mkAppM ``AttainedOnlyWhen.of_attainedWhen #[proof]
      return { value, equations, proof := ← mkLambdaFVars active proof }
    let lagrangian ← parts.foldlM (init := J) fun J (c, l, _, _) ↦ do
      mkAppM ``HSub.hSub #[J, ← mkAppM ``HMul.hMul #[l, c.slack]]
    let (bound, _, proof) ← solve { problem with objective := lagrangian }
    let mut proof ← mkAppM ``AttainedOnlyWhen.of_attainedWhen #[proof]
    for (_, _, hl, i) in parts.reverse do
      proof ← mkAppM ``AttainedOnlyWhen.multiplier #[hl, s.nonneg[i]!, proof]
    -- The minimizers are those where the constraints with a multiplier are active too.
    s.withActive (parts.map (·.2.2.2)).toList fun further ↦ do
      let (value, equations, exact) ←
        solve { problem with constraints := problem.constraints ++ further }
      let equal ← proveIdentity s.unmet bound value
      let some (_, _, condition) := (← inferType proof).app3? ``AttainedOnlyWhen
        | throwError "internal error: a bound"
      let step ← withLocalDeclD `e (← mkEq J bound) fun e ↦
        withLocalDeclD `h condition fun h ↦ do
          let mut rest := h
          let mut found := #[]
          for _ in parts do
            found := found.push (← mkAppM ``And.left #[rest])
            rest ← mkAppM ``And.right #[rest]
          let equation ← mkEqTrans e equal
          mkLambdaFVars #[e, h] (← mkAppM ``Iff.mp
            #[← mkAppM ``And.right #[exact.replaceFVars further found], equation])
      let proof ← mkAppM ``AttainedOnlyWhen.imp #[proof, step]
      let motive ← withLocalDeclD `m (mkConst ``Real) fun m ↦ do
        mkLambdaFVars #[m] (← mkAppM ``AttainedOnlyWhen #[J, m, ← conditionOf equations])
      let proof ← mkEqMP (← mkCongrArg motive equal) proof
      return { value, equations, proof := ← mkLambdaFVars active proof }

/-- Replace the left sides of equations `(x, s)`, given a proof of their conjunction. -/
private def replaceWith (h : Lean.Expr) (equations : Array (Lean.Expr × Lean.Expr))
    (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let proofs ← parts h equations.size
  replaceTerms ((equations.toList.zip proofs).toArray.map fun ((x, s), h) ↦ (x, s, h)) e

/-- A proof that one conjunction of equations implies another one, `none` when it is not found. -/
private def implication? (known wanted : Array (Lean.Expr × Lean.Expr)) :
    MetaM (Option Lean.Expr) := do
  withLocalDeclD `h (← conditionOf known) fun h ↦ do
    let mut proofs := []
    for (x, s) in wanted do
      let (x', hx) ← replaceWith h known x
      let (s', hs) ← replaceWith h known s
      let some equal ← if ← withReducible <| isDefEq x' s' then some <$> mkEqRefl x'
          else RationalIdentity.prove x' s' (nonzeroBySign? ·) | return none
      proofs := proofs ++ [← mkEqTrans hx (← mkEqTrans equal (← mkEqSymm hs))]
    return some (← mkLambdaFVars #[h] (← mkAndIntroN proofs))

/-- The bound and the condition that are proved on all faces. -/
private structure Claim where
  /-- The minimum. -/
  value : Lean.Expr
  /-- The condition for the minimizers. -/
  condition : Lean.Expr

/-- The statement about a face, for all values of the unknowns. -/
private def Setting.faceStatement {N : ℕ} (s : Setting N) (claim : Claim) (active : List ℕ) :
    MetaM Lean.Expr :=
  s.withActive active fun hactive ↦ do
    mkForallFVars (s.problem.unknowns ++ s.problem.constraints ++ s.nonneg ++ hactive)
      (← mkAppM ``AttainedOnlyWhen #[s.problem.objective, claim.value, claim.condition])

/-- The proof for a face in which the function is concave in a direction, from the statements about
its facets. The result is a function of the proofs that the constraints of the face are active. -/
private def Setting.concaveProof {N : ℕ} (s : Setting N) (claim : Claim) (face : Face N)
    (direction : Array (RatFun N)) (curvature negative : Lean.Expr)
    (facetProof : ℕ → MetaM Lean.Expr) : MetaM Lean.Expr :=
  s.withActive face.active fun hactive ↦ do
    let real := mkConst ``Real
    let zero ← realNumeral 0
    let J := s.problem.objective
    let unknowns := s.problem.unknowns
    let slopes ← direction.mapM fun d ↦ do
      if d.isZero then return none else return some (← s.term d)
    let line (t : Lean.Expr) : MetaM (Array Lean.Expr) :=
      (unknowns.zip slopes).mapM fun (x, slope?) ↦ do
        let some slope := slope? | return x
        mkAppM ``HAdd.hAdd #[x, ← mkAppM ``HMul.hMul #[slope, t]]
    let first ← s.term (s.slope direction s.objective)
    let inactive := (List.range s.inequalities.size).filter (!face.active.contains ·)
    let constraints ← inactive.mapM fun i ↦ do
      let slope := s.slope direction s.slacks[i]!
      let c ← s.term slope
      return (i, s.inequalities[i]!.slack, c, slope)
    let pairType ← mkAppM ``Prod #[real, real]
    let pairs ← constraints.mapM fun (_, g, c, _) ↦ mkAppM ``Prod.mk #[g, c]
    let list ← mkListLit pairType pairs
    -- A constraint with a negative slope, and one with a positive slope.
    let slopeProof (positive : Bool) : MetaM Lean.Expr := do
      let some k := constraints.findIdx? fun (_, _, _, c) ↦
          if positive then 0 < valueAt s.sample c else valueAt s.sample c < 0
        | throwError "internal error: a slope"
      let some (_, _, c, _) := constraints[k]? | throwError "internal error: a slope"
      let e ← if positive then pure c else mkAppM ``Neg.neg #[c]
      let some sign ← nonnegative? s.unmet true e | throwError "conditions are missing"
      let sign ← if positive then pure sign else
        mkAppM ``Iff.mp #[← mkAppOptM ``neg_pos #[none, none, none, none, c], sign]
      let mut member ← mkAppOptM ``List.mem_cons_self
        #[pairType, pairs[k]!, ← mkListLit pairType (pairs.drop (k + 1))]
      for pair in (pairs.take k).reverse do
        member ← mkAppM ``List.mem_cons_of_mem #[pair, member]
      let predicate ← withLocalDeclD `q pairType fun q ↦ do
        let second ← mkAppM ``Prod.snd #[q]
        mkLambdaFVars #[q] (mkAnd (← mkAppM ``Membership.mem #[list, q])
          (← mkAppM ``LT.lt (if positive then #[zero, second] else #[second, zero])))
      mkAppOptM ``Exists.intro
        #[pairType, predicate, pairs[k]!, ← mkAppM ``And.intro #[member, sign]]
    let hneg ← slopeProof false
    let hpos ← slopeProof true
    let nonneg ← mkAndIntroN (inactive.map (s.nonneg[·]!))
    let hl ← mkExpectedTypeHint nonneg <| ← mkAppM ``List.Forall #[← withLocalDeclD `q pairType
      fun q ↦ do mkLambdaFVars #[q] (← mkAppM ``LE.le #[zero, ← mkAppM ``Prod.fst #[q]]), list]
    let at' (values : Array Lean.Expr) (e : Lean.Expr) := e.replaceFVars unknowns values
    let condition ← withLocalDeclD `t real fun t ↦ do
      mkLambdaFVars #[t] (at' (← line t) claim.condition)
    let quadratic (t : Lean.Expr) : MetaM Lean.Expr := do
      let square ← mkAppM ``HMul.hMul #[curvature, ← mkAppM ``HPow.hPow #[t, mkNatLit 2]]
      mkAppM ``HAdd.hAdd
        #[← mkAppM ``HAdd.hAdd #[square, ← mkAppM ``HMul.hMul #[first, t]], J]
    let facet ← withLocalDeclD `t real fun t ↦ do
      let values ← line t
      -- `g + c * t` for each constraint, and the proof that it is the slack at the new point.
      let moved ← constraints.mapM fun (i, g, c, slope) ↦ do
        let value ← mkAppM ``HAdd.hAdd #[g, ← mkAppM ``HMul.hMul #[c, t]]
        return (i, value, ← proveIdentity s.unmet (at' values g) value, c, slope)
      let feasible := mkAndN (← moved.mapM fun (_, value, _) ↦ mkAppM ``LE.le #[zero, value])
      withLocalDeclD `ht feasible fun ht ↦ do
        let still ← parts ht moved.length
        let moves (h left right : Lean.Expr) : MetaM Lean.Expr := do
          let some (_, a, b) := (← inferType h).eq? | throwError "internal error: an equation"
          let equation ← proveIdentity s.unmet (← mkAppM ``HSub.hSub #[left, right])
            (← mkAppM ``HSub.hSub #[a, b])
          mkAppM ``RationalIdentity.eq_of_sub_eq_sub #[equation, h]
        let equations ← s.problem.constraints.mapM fun h ↦ do
          let (a, b) ← sidesOf h
          moves h (at' values a) (at' values b)
        let active ← (face.active.toArray.zip hactive).mapM fun (i, h) ↦ do
          return (i, ← moves h (at' values s.inequalities[i]!.slack) zero)
        let nonneg ← (Array.range s.inequalities.size).mapM fun i ↦ do
          if let some (_, h) := active.find? (·.1 = i) then
            return ← mkAppM ``le_of_eq #[← mkEqSymm h]
          let some ((_, _, equation, _), h) := (moved.zip still).find? (·.1.1 = i)
            | throwError "internal error: a constraint"
          mkAppM ``le_of_le_of_eq #[h, ← mkEqSymm equation]
        let target ← mkAppM ``AttainedOnlyWhen
          #[← quadratic t, claim.value, condition.beta #[t]]
        let onLine ← proveIdentity s.unmet (at' values J) (← quadratic t)
        let motive ← withLocalDeclD `J real fun J ↦ do
          mkLambdaFVars #[J] (← mkAppM ``AttainedOnlyWhen #[J, claim.value, condition.beta #[t]])
        let transport ← mkCongrArg motive onLine
        let cases ← moved.mapM fun (i, value, equation, c, slope) ↦ do
          withLocalDeclD `hc (← mkAppM ``Ne #[c, zero]) fun hc ↦ do
            withLocalDeclD `h (← mkEq value zero) fun h ↦ do
              let proof ← if slope.isZero then
                  mkAppOptM ``absurd #[none, target, ← mkEqRefl c, hc]
                else do
                  let all := (active.push (i, ← mkEqTrans equation h)).toList.mergeSort
                    fun (i, _) (j, _) ↦ i ≤ j
                  let proof := mkAppN (← facetProof i)
                    (values ++ equations ++ nonneg ++ (all.map (·.2)).toArray)
                  mkEqMP transport proof
              mkLambdaFVars #[hc, h] (← mkExpectedTypeHint proof target)
        mkLambdaFVars #[t, ht] (← mkAndIntroN cases)
    let proof ← mkAppOptM ``AttainedOnlyWhen.of_facets
      #[J, claim.value, curvature, first, condition, list, negative, hl, hneg, hpos, facet]
    -- The point with the parameter `0`.
    let origin ← line zero
    let mut equal ← mkEqRefl (← mkLambdaFVars unknowns claim.condition)
    for x in unknowns, x' in origin do
      let some coordinate ← if x == x' then some <$> mkEqRefl x
          else prove? (← mkEq x' x) (← `(tactic| simp))
        | throwError "internal error: the first point of a line"
      equal ← mkCongr equal coordinate
    let same ← mkExpectedTypeHint equal (← mkEq (at' origin claim.condition) claim.condition)
    let step ← withLocalDeclD `e (← mkEq J claim.value) fun e ↦
      withLocalDeclD `h (condition.beta #[zero]) fun h ↦ do
        mkLambdaFVars #[e, h] (← mkEqMP same h)
    mkLambdaFVars hactive (← mkAppM ``AttainedOnlyWhen.imp #[proof, step])

/-- The statements of the constraints. -/
private def Setting.statements {N : ℕ} (s : Setting N) : MetaM (Array Lean.Expr) :=
  (s.problem.constraints ++ s.inequalities.map (·.proof)).mapM fun h ↦ do
    instantiateMVars (← inferType h)

/-- The statement that the function has its minimum at some point of the constraints, with its
proof from the coordinates of such a point. The statement and the proof are about the problem as it
was given. -/
private def Setting.attained {N : ℕ} (s : Setting N) (original : Problem) (value : Lean.Expr)
    (values : Array (RatFun N)) :
    MetaM (Array Lean.Expr × Lean.Expr × Lean.Expr) := do
  let statements ← s.statements
  let sides ← s.problem.constraints.mapM sidesOf
  withoutConstraints s.problem.unknowns do
  let point ← values.mapM fun r ↦ s.term r
  let at' (e : Lean.Expr) := e.replaceFVars original.unknowns point
  let equations ← sides.mapM fun (a, b) ↦ proveEquation s.unmet (at' a) (at' b)
  let inequalities ← s.requireAll <| ← s.inequalities.mapM fun c ↦ do
    let some proof ← nonnegative? s.unmet c.strict (at' c.slack) | return none
    return some (← mkAppM (if c.strict then ``lt_of_sub_pos else ``le_of_sub_nonneg) #[proof])
  let equation ← mkEq original.objective value
  let last ← proveIdentity s.unmet (at' original.objective) value
  let (statement, proof) ← existsValues original.unknowns point
    (mkAndN (statements.push equation).toList)
    (← mkAndIntroN ((equations ++ inequalities).push last).toList)
  return (point, statement, proof)

/-- A minimizer on a face where the constraints `strict` are strict, `none` when there is none. -/
private def Setting.minimizer? {N : ℕ} (s : Setting N) (face : Face N) (point : Array ℚ)
    (multipliers : Array (ℕ × RatFun N)) (strict : Array ℕ) :
    MetaM (Option (Array (RatFun N))) := do
  let stationary := face.free.toArray.map fun u ↦
    multipliers.foldl (init := derivative u face.objective) fun r (i, l) ↦
      (r.add (l.mul (coefficient u 1 face.slacks[i]!)).neg).reduce
  s.pointInside? face (stationary ++ multipliers.map fun (i, _) ↦ face.slacks[i]!) strict point

/-- Points of the constraints where the function is close to its infimum, on the segment from a
point where it has this value and some strict constraints fail to a point with all constraints. -/
private def Setting.approached {N : ℕ} (s : Setting N) (original : Problem) (value : Lean.Expr)
    (face : Face N) (point : Array ℚ) (multipliers : Array (ℕ × RatFun N)) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let statements ← s.statements
  let sides ← s.problem.constraints.mapM sidesOf
  withoutConstraints s.problem.unknowns do
  let some start ← s.minimizer? face point multipliers #[]
    | throwError "internal error: a minimizer"
  let some whole := s.face? [] | throwError "internal error: the equations"
  let some finish ← s.pointInside? whole #[] s.strict #[]
    | throwError "internal error: a point with all constraints"
  let direction := finish.zipWith (fun a b ↦ (a.add b.neg).reduce) start
  let at' (point : Array (RatFun N)) (r : RatFun N) : RatFun N :=
    (s.unknowns.zip point.toList).foldl (fun r (i, value) ↦ substituteIn i value r) r
  let first := s.slope direction s.objective
  let second ← s.term ((s.slope direction first).mul (number N (1 / 2)))
  let first ← s.term (at' start first)
  let ends ← s.requireAll <| ← (s.inequalities.zip s.slacks).mapM fun (c, g) ↦ do
    let a ← s.term (at' start g)
    let b ← s.term (at' finish g)
    let ha? ← nonnegative? s.unmet false a
    let hb? ← nonnegative? s.unmet c.strict b
    return do return (c, a, b, ← ha?, ← hb?)
  let start ← start.mapM fun r ↦ s.term r
  let direction ← direction.mapM fun r ↦ s.term r
  let real := mkConst ``Real
  withLocalDeclD `ε real fun e ↦ do
  withLocalDeclD `hε (← mkAppM ``LT.lt #[← realNumeral 0, e]) fun he ↦ do
    let least ← if original.maximize then mkAppM ``Neg.neg #[value] else pure value
    let existence ← mkAppOptM ``exists_mem_segment_lt #[second, first, least, e, he]
    let some predicate := (← whnfR (← inferType existence)).getAppArgs[1]?
      | throwError "internal error: a segment"
    let last ← if original.maximize then
        mkAppM ``LT.lt #[← mkAppM ``HSub.hSub #[value, e], original.objective]
      else mkAppM ``LT.lt #[original.objective, ← mkAppM ``HAdd.hAdd #[value, e]]
    let body := mkAndN (statements.push last).toList
    let statement := (← existsValues original.unknowns #[] body body).1
    let proof ← withLocalDeclD `t real fun t ↦ do
      withLocalDeclD `ht (predicate.beta #[t]) fun h ↦ do
      let ht ← mkAppM ``And.left #[h]
      let close ← mkAppM ``And.right #[h]
      let values ← (start.zip direction).mapM fun (a, d) ↦ affineTerm t a d
      let at' (e : Lean.Expr) := e.replaceFVars original.unknowns values
      let equations ← sides.mapM fun (a, b) ↦ proveEquation s.unmet (at' a) (at' b)
      let one ← realNumeral 1
      let inequalities ← ends.mapM fun (c, a, b, ha, hb) ↦ do
        let value ← mkAppM ``HAdd.hAdd
          #[← mkAppM ``HMul.hMul #[← mkAppM ``HSub.hSub #[one, t], a],
            ← mkAppM ``HMul.hMul #[t, b]]
        let equation ← proveIdentity s.unmet (at' c.slack) value
        mkAppM (if c.strict then ``lt_of_mem_segment else ``le_of_mem_segment)
          #[equation, ha, hb, ht]
      let (``LT.lt, #[_, _, polynomial, _]) := (← inferType close).getAppFnArgs
        | throwError "internal error: a segment"
      let equal ← proveIdentity s.unmet (at' s.problem.objective) polynomial
      let mut last ← mkAppM ``lt_of_eq_of_lt #[equal, close]
      if original.maximize then last ← mkAppM ``sub_lt_of_neg_lt_neg_add #[last]
      let (_, proof) ← existsValues original.unknowns values body
        (← mkAndIntroN ((equations ++ inequalities).push last).toList)
      mkLambdaFVars #[t, h] proof
    let whole ← mkAppM ``Exists.elim #[existence, proof]
    return (← mkForallFVars #[e, he] statement, ← mkLambdaFVars #[e, he] whole)

/-- The minimum from the tree of faces. -/
private def Setting.minimumOf {N : ℕ} (s : Setting N) (original : Problem)
    (nodes : Array (Face N × Node N)) : MetaM ProgramResult := do
  let mut found := #[]
  for (face, node) in nodes do
    if let .convex point multipliers := node then
      let values := face.free.zip (point.toList.map (number N))
      let size := valueAt s.sample (restrict values.toArray face.objective)
      found := found.push (face, point, multipliers, size, ← s.minimumOn face multipliers)
  let some least := (found.map fun (_, _, _, size, _) ↦ size).min?
    | throwError "internal error: no minimum"
  let some (lowest, _, _, _, first) := found.find? fun (_, _, _, size, _) ↦ size = least
    | throwError "internal error: no minimum"
  -- The sets of minimizers that are not in another one.
  let mut sets : Array (Array (Lean.Expr × Lean.Expr) × Option (Array (RatFun N))) := #[]
  for (face, point, multipliers, size, minimum) in found do
    unless size = least do continue
    if ← sets.anyM fun (set, _) ↦ return (← implication? minimum.equations set).isSome then
      continue
    let place? ← s.minimizer? face point multipliers s.strict
    sets := (← sets.filterM fun (set, _) ↦
      return (← implication? set minimum.equations).isNone).push (minimum.equations, place?)
  let conditions ← sets.toList.mapM fun (set, _) ↦ conditionOf set
  let claim : Claim := { value := first.value, condition := disjunction conditions }
  -- The proofs on the faces, each from those of its facets.
  let proofOn (face : Face N) (node : Node N) (facet : ℕ → MetaM Lean.Expr) : MetaM Lean.Expr := do
    match node with
    | .concave direction curvature proof _ =>
        s.concaveProof claim face direction curvature proof facet
    | .empty multipliers =>
        s.withActive face.active fun active ↦ do
          let contradiction ← s.contradiction active multipliers fun i ↦
            return (s.nonneg[i]!, false)
          let statement ← mkAppM ``AttainedOnlyWhen
            #[s.problem.objective, claim.value, claim.condition]
          mkLambdaFVars active (← mkAppOptM ``False.elim #[statement, contradiction])
    | .convex .. => do
        let some (_, _, _, size, minimum) := found.find? (·.1.active == face.active)
          | throwError "internal error: a face"
        s.withActive face.active fun active ↦ do
          let proof := minimum.proof.beta active
          if size ≠ least then
            let difference ← mkAppM ``HSub.hSub #[minimum.value, claim.value]
            let some sign ← nonnegative? s.unmet true difference
              | throwError "conditions are missing"
            return ← mkLambdaFVars active (← mkAppOptM ``AttainedOnlyWhen.of_lt
              #[none, none, claim.condition, none, ← mkAppM ``And.left #[proof],
                ← mkAppM ``lt_of_sub_pos #[sign]])
          let equal ← proveIdentity s.unmet minimum.value claim.value
          let own ← conditionOf minimum.equations
          let motive ← withLocalDeclD `m (mkConst ``Real) fun m ↦ do
            mkLambdaFVars #[m] (← mkAppM ``AttainedOnlyWhen #[s.problem.objective, m, own])
          let proof ← mkEqMP (← mkCongrArg motive equal) proof
          for (set, _) in sets, k in [0:sets.size] do
            let some implies ← implication? minimum.equations set | continue
            let step ← withLocalDeclD `e (← mkEq s.problem.objective claim.value) fun e ↦
              withLocalDeclD `h own fun h ↦ do
                mkLambdaFVars #[e, h] (← disjunctionProof conditions k (implies.beta #[h]))
            return ← mkLambdaFVars active (← mkAppM ``AttainedOnlyWhen.imp #[proof, step])
          throwError "internal error: a set of minimizers"
  let facts := s.problem.unknowns ++ s.problem.constraints ++ s.nonneg
  let rec assemble (rest : List (Face N × Node N)) (proved : Array (List ℕ × Lean.Expr)) :
      MetaM Lean.Expr := do
    match rest with
    | [] => throwError "internal error: no faces"
    | (face, node) :: rest =>
        let proof ← proofOn face node fun i ↦ do
          let some (_, h) := proved.find? (·.1 == (i :: face.active).mergeSort (· ≤ ·))
            | throwError "internal error: a facet"
          return h
        if rest.isEmpty then return proof
        let statement ← s.faceStatement claim face.active
        let proof ← mkLambdaFVars facts proof
        withLocalDeclD `face statement fun h ↦ do
          let whole ← assemble rest (proved.push (face.active, h))
          return mkApp (← mkLambdaFVars #[h] whole) proof
  let bound ← assemble nodes.toList #[]
  -- Leave out the sets that a strict constraint excludes.
  let kept := sets.filter (·.2.isSome)
  let keptConditions ← kept.toList.mapM fun (set, _) ↦ conditionOf set
  let condition := disjunction keptConditions
  let bound ← if kept.size = sets.size then pure bound else do
    let step ← withLocalDeclD `e (← mkEq s.problem.objective claim.value) fun e ↦
      withLocalDeclD `h claim.condition fun h ↦ do
        let cases ← sets.mapM fun (set, place?) ↦ do
          withLocalDeclD `h (← conditionOf set) fun h ↦ do
            if place?.isSome then
              let k := (kept.findIdx? fun (other, _) ↦ other == set).getD 0
              return ← mkLambdaFVars #[h] (← disjunctionProof keptConditions k h)
            for c in s.inequalities do
              unless c.strict do continue
              let (slack, equation) ← replaceWith h set c.slack
              let some zero ← RationalIdentity.prove slack (← realNumeral 0)
                  (nonzeroBySign? ·) | continue
              let positive ← mkAppM ``sub_pos_of_lt #[c.proof]
              let contradiction := mkApp (← mkAppM ``LT.lt.ne' #[positive])
                (← mkEqTrans equation zero)
              return ← mkLambdaFVars #[h] (← mkAppOptM ``False.elim #[condition, contradiction])
            throwError "the strict inequalities exclude some of the points where the infimum is \
              attained, and the others were not found"
        mkLambdaFVars #[e, h] (← eliminate conditions cases.toList h condition)
    mkAppM ``AttainedOnlyWhen.imp #[bound, step]
  let some (_, some place) := kept[0]? | do
    let bound ← mkAppM ``AttainedOnlyWhen.lt #[bound]
    let bound := bound.replaceFVars s.nonneg (← s.inequalities.mapM (·.nonneg))
    let some (face, node) := nodes.find? fun (other, _) ↦ other.active == lowest.active
      | throwError "internal error: a face"
    let .convex point multipliers := node | throwError "internal error: a face"
    let (value, proof) ← if original.maximize then do
        let (value, equation) ← simplifyValue s.unmet (← mkAppM ``Neg.neg #[claim.value]) s.atoms
        let proof ← mkAppM ``lt_of_lt_of_eq #[← mkAppM ``lt_neg_of_lt_neg #[bound], equation]
        pure (value, proof)
      else pure (claim.value, bound)
    return .infimum value proof (s.approached original value face point multipliers)
  -- The function has the value at these points.
  let converse ← withLocalDeclD `h condition fun h ↦ do
    let cases ← kept.mapM fun (set, _) ↦ do
      withLocalDeclD `h (← conditionOf set) fun h ↦ do
        let (J, equation) ← replaceWith h set s.problem.objective
        mkLambdaFVars #[h] (← mkEqTrans equation (← proveIdentity s.unmet J claim.value))
    mkLambdaFVars #[h] (← eliminate keptConditions cases.toList h
      (← mkEq s.problem.objective claim.value))
  let mut proof ← mkAppM ``AttainedOnlyWhen.attainedWhen #[bound, converse]
  proof := proof.replaceFVars s.nonneg (← s.inequalities.mapM (·.nonneg))
  let mut value := claim.value
  if original.maximize then
    let (value', equation) ← simplifyValue s.unmet (← mkAppM ``Neg.neg #[value]) s.atoms
    let equivalence ← mkAppOptM ``neg_eq_iff_eq_neg #[none, none, value, value']
    proof ← mkAppM ``AttainedWhen.of_neg_eq #[proof, ← mkAppM ``Iff.mp #[equivalence, equation]]
    value := value'
  return .minimum value (kept.map (·.1)) condition proof
    (s.attained original value place)
where
  /-- A proof of `goal` from a proof of a disjunction and proofs for its parts. -/
  eliminate (propositions cases : List Lean.Expr) (h goal : Lean.Expr) : MetaM Lean.Expr := do
    match propositions, cases with
    | [_], [step] => return step.beta #[h]
    | p :: rest, step :: steps => do
        let others ← withLocalDeclD `h (disjunction rest) fun h ↦ do
          mkLambdaFVars #[h] (← eliminate rest steps h goal)
        mkAppOptM ``Or.elim #[p, disjunction rest, goal, h, step, others]
    | _, _ => throwError "internal error: a disjunction"

/-- The half-line on which the function goes to `-∞`. -/
private def Setting.rayOf {N : ℕ} (s : Setting N) (original : Problem) (ray : Ray N) :
    MetaM ProgramResult := do
  let constraints ← s.statements
  let sides ← s.problem.constraints.mapM sidesOf
  withoutConstraints s.problem.unknowns do
  let some origin ← s.pointInside? ray.face #[] s.strict ray.point
    | let limit := if original.maximize then "∞" else "-∞"
      throwError "the function goes to {limit} on a face that the strict inequalities exclude"
  let atOrigin (r : RatFun N) : RatFun N :=
    (s.unknowns.zip origin.toList).foldl (fun r (i, value) ↦ substituteIn i value r) r
  let first := s.slope ray.direction s.objective
  let second := ((s.slope ray.direction first).mul (number N (1 / 2))).reduce
  let first := atOrigin first
  let constant ← s.term (atOrigin s.objective)
  let slope ← s.term first
  let negative (r : RatFun N) : MetaM Lean.Expr := do
    let c ← s.term r
    let some sign ← nonnegative? s.unmet true (← mkAppM ``Neg.neg #[c])
      | throwError "conditions are missing"
    mkAppM ``Iff.mp #[← mkAppOptM ``neg_pos #[none, none, none, none, c], sign]
  let existence ← if second.isZero then do
      mkAppOptM ``exists_nonneg_lt_of_slope_neg #[slope, constant, ← negative first]
    else do
      let curvature ← s.term second
      mkAppOptM ``exists_nonneg_lt_of_neg #[curvature, slope, constant, ← negative second]
  let points ← (origin.zip ray.direction).mapM fun (a, d) ↦ return (← s.term a, ← s.term d)
  -- The constraints at the first point, and their slopes.
  let parts ← s.requireAll <| ← (s.inequalities.zip s.slacks).mapM fun (c, g) ↦ do
    let start ← s.term (atOrigin g)
    let rate ← s.term (s.slope ray.direction g)
    let hstart? ← nonnegative? s.unmet c.strict start
    let hrate? ← nonnegative? s.unmet false rate
    return do return (c, start, rate, ← hstart?, ← hrate?)
  let constraintsAt (values : Array Lean.Expr) (positive? : Option Lean.Expr) := do
    let some ht := positive? | throwError "internal error: a half-line"
    let some (_, _, _, t) := (← inferType ht).app4? ``LE.le | throwError "internal error: a line"
    let at' (e : Lean.Expr) := e.replaceFVars original.unknowns values
    let equations ← sides.mapM fun (a, b) ↦ proveEquation s.unmet (at' a) (at' b)
    let inequalities ← parts.mapM fun (c, start, rate, hstart, hrate) ↦ do
      let value ← mkAppM ``HAdd.hAdd #[start, ← mkAppM ``HMul.hMul #[rate, t]]
      let equation ← proveIdentity s.unmet (at' c.slack) value
      mkAppM (if c.strict then ``lt_of_sub_eq_add_mul else ``le_of_sub_eq_add_mul)
        #[equation, hstart, hrate, ht]
    return equations ++ inequalities
  match ← original.unboundedOn s.unmet points existence constraints constraintsAt #[] with
  | .unbounded line proposition proof => return .unbounded line true proposition proof
  | _ => throwError "internal error: a half-line"

/-! ## The search -/

/-- A relation between real numbers as one between `0` and the difference of the sides. -/
private def relation? (proposition : Lean.Expr) : MetaM (Option (Name × Lean.Expr)) := do
  let (relation, a, b) ← match proposition.getAppFnArgs with
    | (``LT.lt, #[real, _, a, b]) =>
        if real.isConstOf ``Real then pure (``LT.lt, a, b) else return none
    | (``LE.le, #[real, _, a, b]) =>
        if real.isConstOf ``Real then pure (``LE.le, a, b) else return none
    | (relation@``Ne, #[real, a, b]) | (relation@``Eq, #[real, a, b]) =>
        if real.isConstOf ``Real then pure (relation, a, b) else return none
    | _ => return none
  return some (relation, ← mkAppM ``HSub.hSub #[b, a])

/-- The hypotheses about the parameters of a problem that restrict the samples. -/
private def parameterFacts (unknowns terms : Array Lean.Expr) :
    MetaM (Array (Name × Lean.Expr)) := do
  let known := terms.foldl (init := {}) fun state e ↦ collectFVars state e
  (← getLCtx).foldlM (init := #[]) fun facts decl ↦ do
    if decl.isImplementationDetail then return facts
    let type ← instantiateMVars decl.type
    let names := (collectFVars {} type).fvarIds
    if unknowns.any (·.occurs type) || !names.all known.fvarSet.contains then return facts
    return facts ++ (← relation? type).toArray

/-- Find the minimum of a problem under inequalities, given by their proofs, which are local
variables, as those of the equations of the problem are. The conditions on the parameters that do
not follow from the hypotheses are recorded in `unmet`. The regions `excluded`, each given by
conditions on the parameters, are left out: the result is for other values. When there are none, the
search throws `exhaustedId`. -/
def solveProgram (unmet : Unmet) (original : Problem) (inequalities : Array Lean.Expr)
    (excluded : Array (Array Lean.Expr) := #[]) : MetaM ProgramResult := do
  let objective ← original.toMinimize
  let problem := { original with objective, maximize := false }
  let inequalities ← inequalities.mapM Inequality.of
  let differences ← problem.constraints.mapM fun h ↦ do
    let (a, b) ← sidesOf h
    mkAppM ``HSub.hSub #[a, b]
  let slacks := inequalities.map (·.slack)
  let facts ← parameterFacts problem.unknowns (#[objective] ++ differences ++ slacks)
  let regions ← excluded.mapM fun conditions ↦ return (← conditions.mapM relation?).filterMap id
  let (readings, atoms) ← readTerms problem.unknowns
    (#[objective] ++ differences ++ slacks ++ facts.map (·.2) ++ regions.flatten.map (·.2))
  let N := atoms.size
  let unknowns := (List.finRange N).filter (·.val < problem.unknowns.size)
  let readings ← readings.mapM (overAtoms (N := N) unknowns)
  let some J := readings[0]? | throwError "internal error: the function"
  requireQuadratic unknowns J
  let equations := readings.extract 1 (1 + differences.size)
  let slackFunctions := readings.extract (1 + differences.size) (1 + differences.size + slacks.size)
  for r in equations ++ slackFunctions, h in problem.constraints ++ inequalities.map (·.proof) do
    if degreeInAll unknowns r.num > 1 then
      throwError "the constraint {← renderProp (← inferType h)} is not linear in the unknowns"
  let state ← eliminateConstraints { atoms, unknowns, unmet } problem.constraints equations
    { current := J }
  if let some proof := state.contradiction? then return .infeasible proof
  let mut rest := readings.extract (1 + differences.size + slacks.size) readings.size
  let sampledFacts := (facts.map (·.1)).zip rest
  rest := rest.extract facts.size rest.size
  let mut sampledRegions := #[]
  for region in regions do
    sampledRegions := sampledRegions.push ((region.map (·.1)).zip rest)
    rest := rest.extract region.size rest.size
  let sample ← sampleFor atoms problem.unknowns.size sampledFacts sampledRegions
  let zero ← realNumeral 0
  let types ← inequalities.mapM fun c ↦ return (`h, ← mkAppM ``LE.le #[zero, c.slack])
  withLocalDeclsDND types fun nonneg ↦ do
    let isNegative (r : RatFun N) := valueAt sample r < 0
    let s : Setting N := {
      atoms, unknowns, unmet, isNegative, problem, inequalities, nonneg, objective := J, equations
      slacks := slackFunctions, sample }
    let some whole := s.face? [] | throwError "internal error: the equations"
    -- The constraints can contradict each other.
    let strict := s.strict
    match ActiveSet.feasible (s.programOf whole).constraints strict whole.free.length with
    | none => throwError "the search for a point with all constraints gave up"
    | some (.inr multipliers) =>
        let support := multipliers.map (·.1)
        let someStrict := support.filter strict.contains
        let multipliers ← farkasMultipliers whole support
          (if someStrict.isEmpty then support else someStrict)
        return .infeasible <| ← s.contradiction #[] multipliers fun i ↦ do
          let c := inequalities[i]!
          return (← if c.strict then mkAppM ``sub_pos_of_lt #[c.proof] else c.nonneg, c.strict)
    | some (.inl _) => pure ()
    let ((), tree) ← (s.visit []).run {}
    match tree.ray? with
    | some ray => s.rayOf original ray
    | none => s.minimumOf original tree.nodes

end CAS.Command.Quadratic
