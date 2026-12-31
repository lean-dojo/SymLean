/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.LinearAlgebra.Basic
public meta import CAS.Command.LinearAlgebra.Basic

/-!
# Convex quadratic programs with rational data

`Program.solve` minimizes a convex quadratic function under affine inequalities `0 ≤ a ⬝ x + b`, in
exact rational arithmetic, by the primal active set method. Linear functions are the case without a
second-order part. The result has the data of a proof: multipliers for the active constraints at a
minimizer, multipliers that show that the constraints contradict each other, or a half-line on which
the function goes to `-∞`. The search is not trusted. `CAS.Command.Quadratic` turns its result into
a proof.

## Implementation notes

The method keeps a point and a set of active constraints with independent gradients. It goes to the
minimum on the face of these constraints, or down along it, until a further constraint is active. At
the minimum of a face it leaves a constraint with a negative multiplier. The first index is taken in
all choices, as in Bland's rule for the simplex method. A first point comes from a program with one
more unknown, the largest violation of a constraint.
-/

public meta section

namespace CAS.Command.ActiveSet

open CAS.Command.LinearAlgebra

/-- An affine function `gradient ⬝ x + constant`. -/
structure Affine where
  /-- The coefficients of the unknowns. -/
  gradient : Array ℚ
  /-- The constant term. -/
  constant : ℚ
  deriving Inhabited

/-- The scalar product. -/
private def dot (a b : Array ℚ) : ℚ := (a.zip b).foldl (fun s (x, y) ↦ s + x * y) 0

/-- The value at a point. -/
def Affine.at (f : Affine) (x : Array ℚ) : ℚ := dot f.gradient x + f.constant

/-- The point `x + t * d`. -/
private def along (x d : Array ℚ) (t : ℚ) : Array ℚ := x.zipWith (fun a b ↦ a + t * b) d

/-- The program: minimize `x ⬝ hessian x / 2 + gradient ⬝ x` where all `constraints` are
nonnegative. The matrix `hessian` is symmetric and positive semidefinite. -/
structure Program where
  /-- The second derivatives. -/
  hessian : QMatrix
  /-- The gradient at the origin. -/
  gradient : Array ℚ
  /-- The affine functions that are nonnegative. -/
  constraints : Array Affine

/-- The number of unknowns. -/
def Program.unknowns (p : Program) : ℕ := p.gradient.size

/-- The result of the search. -/
inductive Result where
  /-- A minimizer, with the constraints that have a positive multiplier. The gradient of the
  function there is the sum of the gradients of these constraints times their multipliers. -/
  | optimal (point : Array ℚ) (multipliers : Array (ℕ × ℚ))
  /-- Positive multipliers for which the sum of the constraints is a constant that is negative, or
  zero when one of the constraints is strict. -/
  | infeasible (multipliers : Array (ℕ × ℚ))
  /-- A point with all constraints, and a direction in which they stay true and the function goes to
  `-∞`. -/
  | unbounded (point direction : Array ℚ)
  deriving Inhabited

/-- A basis of the vectors that are orthogonal to the rows. -/
private def orthogonal (rows : QMatrix) (n : ℕ) : QMatrix :=
  if rows.isEmpty then QMatrix.identity n
  else let (R, _, pivots) := QMatrix.rowReduce rows; QMatrix.nullBasis R pivots

/-- The first constraint that stops the way from `x` in the direction `d`, with the length of the
way. -/
private def firstStop (constraints : Array Affine) (x d : Array ℚ) : Option (ℕ × ℚ) := Id.run do
  let mut best := none
  for h : i in [0:constraints.size] do
    let slope := dot constraints[i].gradient d
    if slope < 0 then
      let t := constraints[i].at x / -slope
      if (best.map fun (_, s) ↦ t < s).getD true then best := some (i, t)
  return best

/-- The number of steps after which the search gives up. -/
private def fuel : ℕ := 2000

/-- Minimize from a point with all constraints. The result is `none` when the search gives up. -/
private def Program.solveFrom (p : Program) (start : Array ℚ) : Option Result := Id.run do
  let n := p.unknowns
  let mut x := start
  let mut active : Array ℕ := #[]
  for _ in [0:fuel] do
    let gradients : QMatrix := active.map (p.constraints[·]!.gradient)
    let slope := (p.hessian.mulVec x).zipWith (· + ·) p.gradient
    let slope := if p.hessian.isEmpty then p.gradient else slope
    -- The directions in the face, and the function on it.
    let basis := orthogonal gradients n
    let reduced := basis.map (dot · slope)
    if reduced.all (· == 0) then
      if active.isEmpty then return some (.optimal x #[])
      let some multipliers := gradients.transpose.solve? slope active.size | return none
      let pairs := active.zip multipliers
      let some leave := ((pairs.filter (·.2 < 0)).map (·.1)).min?
        | return some (.optimal x (pairs.filter (0 < ·.2)))
      active := active.filter (· != leave)
      continue
    let images := basis.map p.hessian.mulVec
    let second : QMatrix := basis.map fun u ↦ images.map (dot u)
    let combine (c : Array ℚ) : Array ℚ :=
      (c.zip basis).foldl (fun d (a, u) ↦ along d u a) (Array.replicate n 0)
    let toMinimum? := second.solve? (reduced.map (- ·)) basis.size
    let direction ← match toMinimum? with
      | some c => combine c
      | none =>
          -- A direction without curvature in which the function decreases.
          let (R, _, pivots) := QMatrix.rowReduce second
          let some flat := (QMatrix.nullBasis R pivots).find? (dot · reduced ≠ 0) | return none
          let sign : ℚ := if dot flat reduced < 0 then 1 else -1
          combine (flat.map (sign * ·))
    match firstStop p.constraints x direction with
    | some (i, t) =>
        if toMinimum?.isSome && 1 ≤ t then x := along x direction 1
        else
          x := along x direction t
          active := active.push i
    | none =>
        if toMinimum?.isSome then x := along x direction 1
        else return some (.unbounded x direction)
  return none

/-- A point with all constraints, or multipliers that show that there is none. The constraints
`strict` are positive at the point. -/
def feasible (constraints : Array Affine) (strict : Array ℕ) (n : ℕ) :
    Option (Array ℚ ⊕ Array (ℕ × ℚ)) := do
  let origin := Array.replicate n (0 : ℚ)
  -- The largest violation is one more unknown.
  let violation := constraints.foldl (fun s f ↦ max s (-f.constant)) 0
  let last : Array ℚ := origin.push 1
  let relaxed := constraints.map fun f ↦ { f with gradient := f.gradient.push 1 }
  let .optimal x multipliers ← Program.solveFrom
      { hessian := #[], gradient := last, constraints := relaxed.push ⟨last, 0⟩ }
      (origin.push violation) | none
  if 0 < x.back! then return .inr (multipliers.filter (·.1 < constraints.size))
  let x := x.pop
  if strict.isEmpty then return .inl x
  -- The least value of the strict constraints is as large as possible, and at most `1`.
  let shifted := constraints.mapIdx fun i f ↦
    { f with gradient := f.gradient.push (if strict.contains i then -1 else 0) }
  let .optimal x multipliers ← Program.solveFrom
      { hessian := #[], gradient := origin.push (-1)
        constraints := shifted.push ⟨origin.push (-1), 1⟩ } (x.push 0) | none
  if 0 < x.back! then return .inl x.pop
  return .inr (multipliers.filter (·.1 < constraints.size))

/-- Solve the program. The result is `none` when the search gives up. -/
def Program.solve (p : Program) : Option Result := do
  match ← feasible p.constraints #[] p.unknowns with
  | .inl x => p.solveFrom x
  | .inr multipliers => return .infeasible multipliers

/-- Further constraints that are active at a point with the active constraints `equations`, chosen
until the point is a vertex of the polyhedron. The point moves for this, and its new position is
part of the result. When the polyhedron contains a line through the point,
some directions stay free. -/
def vertex (constraints : Array Affine) (equations : Array (Array ℚ)) (start : Array ℚ) :
    Array ℚ × Array ℕ := Id.run do
  let n := start.size
  let mut x := start
  let mut rows := equations
  let mut added := #[]
  for _ in [0:n] do
    let directions := orthogonal rows n
    let candidates := directions ++ directions.map (·.map (- ·))
    let some (d, i, t) := candidates.findSome? fun d ↦
        (firstStop constraints x d).map fun (i, t) ↦ (d, i, t)
      | return (x, added)
    x := along x d t
    rows := rows.push constraints[i]!.gradient
    added := added.push i
  return (x, added)

end CAS.Command.ActiveSet
