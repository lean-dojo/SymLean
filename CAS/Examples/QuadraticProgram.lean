/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Quadratic functions under linear inequalities

`#cas [minimize x y, …]` and `#cas [maximize x y, …]` with inequalities between the unknowns: linear
programs, quadratic programs, functions that are not convex, and parameters. The refusals and the
theorems in a proof are at the end.
-/

@[expose] public section

namespace CAS.Examples.QuadraticProgram

set_option linter.hashCommand false

/-! ## Linear functions -/

/-! A linear program with its only maximizer. -/

/--
Output (exact maximum): max = 34 at x = 6, y = 4
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, x + 2*y ≤ 14, 3*x - y ≥ 0, x - y ≤ 2] (3*x + 4*y)

/-! The maximum can be attained on an edge. -/

/--
Output (exact maximum): max = 4 where x = 4 - y
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, x + y ≤ 4, x ≤ 3, x ≥ 0, y ≥ 0] (x + y)

/-! The value of a matrix game: the best mixed strategy for rock, paper and scissors. -/

/--
Output (exact maximum): max = 0 at v = 0, p = 1/3, q = 1/3, r = 1/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize v p q r, p + q + r = 1, p ≥ 0, q ≥ 0, r ≥ 0, v ≤ q - r, v ≤ r - p, v ≤ p - q] (v)

/-! The line `a + b*x` with the smallest maximal distance from the points `(0, 0)`, `(1, 1)`, `(2,
4)`. -/

/--
Output (exact minimum): min = 1/2 at a = -(1/2), b = 2, t = 1/2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize a b t, a ≤ t, -a ≤ t, a + b - 1 ≤ t, 1 - a - b ≤ t, a + 2*b - 4 ≤ t,
  4 - a - 2*b ≤ t] (t)

/-! ## Convex functions -/

/-! Example 16.4 of Nocedal and Wright, *Numerical Optimization*. -/

/--
Output (exact minimum): min = 4/5 at x = 7/5, y = 17/10
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x - 2*y + 2 ≥ 0, -x - 2*y + 6 ≥ 0, -x + 2*y + 2 ≥ 0, x ≥ 0, y ≥ 0]
  ((x - 1)^2 + (y - 5/2)^2)

/-! The point of the simplex that is nearest to `(1, 1/2, -1)`. -/

/--
Output (exact minimum): min = 9/8 at x = 3/4, y = 1/4, z = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y z, x + y + z = 1, x ≥ 0, y ≥ 0, z ≥ 0] ((x - 1)^2 + (y - 1/2)^2 + (z + 1)^2)

/-! The separating line with the largest margin for the points `(1, 0)`, `(2, 1)` of one class and
`(0, 1)`, `(-1, -2)` of the other one. -/

/--
Output (exact minimum): min = 5/4 at w = 3/2, v = -(1/2), b = -(1/2)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize w v b, w + b ≥ 1, 2*w + v + b ≥ 1, -v - b ≥ 1, w + 2*v - b ≥ 1] ((w^2 + v^2)/2)

/-! A constraint that is not active does not change the minimum, and coefficients can be other
numbers. -/

/--
Output (exact minimum): min = -(pi^2/4) at x = pi/2, y = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≤ 10] (x^2 + y^2 - pi*x)

/-! The minimizers of a convex function can form a segment. -/

/--
Output (exact minimum): min = 1 where x = 1 - y
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≥ 1, x ≥ 0, y ≥ 0] ((x + y)^2)

/-! ## Functions that are not convex -/

/-! A maximum at two corners. -/

/--
Output (exact maximum): max = 1 at x = 0, y = 1 or x = 1, y = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, x + y ≤ 1, x ≥ 0, y ≥ 0] (x^2 + y^2)

/-! A bilinear function on a square. -/

/--
Output (exact minimum): min = -1 at x = 1, y = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, 0 ≤ x, x ≤ 1, 0 ≤ y, y ≤ 1] (x*y - x - y/2)

/-! By the theorem of Motzkin and Straus the maximum is `1 - 1/3`, where 3 is the size of the
largest cliques of the graph, here the triangles `x`, `y`, `z` and `y`, `z`, `w`. -/

/--
Output (exact maximum): max = 2/3 where x = (1 - 3*w)/3, y = 1/3, z = 1/3
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y z w, x + y + z + w = 1, x ≥ 0, y ≥ 0, z ≥ 0, w ≥ 0]
  (2*(x*y + x*z + y*z + y*w + z*w))

/-! A saddle with its minimum inside an edge. -/

/--
Output (exact minimum): min = -(5/4) at x = 1/2, y = -1 or x = -(1/2), y = 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, -1 ≤ y, y ≤ 1] (x^2 + x*y - y^2)

/-! ## Parameters -/

/-! The two goods with the largest utility for a budget. -/

/--
Output (exact maximum): max = w^2/(4*p*q) at x = w/(2*p), y = w/(2*q)
Conditions: 0 < p, 0 < q, 0 < w
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, p*x + q*y ≤ w, x ≥ 0, y ≥ 0, p > 0, q > 0, w > 0] (x*y)

/-! The point of an interval that is nearest to `a`. -/

/--
Output (exact minimum): min = (a - 1)^2 at x = 1 if 1 < a; min = a^2 at x = 0 if a < 0; min = 0 at x
= a if 0 ≤ a, a ≤ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x, 0 ≤ x, x ≤ 1] ((x - a)^2)

/-! Soft thresholding on the half-line. -/

/--
Output (exact minimum): min = (2*a - l)*l/2 at x = a - l if l ≤ a; min = a^2/2 at x = 0 if a < l
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)

/-! Some cases can have no solution. -/

/--
Output (minimum by cases): min = s^2/2 at x = s/2, y = s/2 if 0 ≤ s; no values of the unknowns
satisfy the constraints if s < 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y = s, x ≥ 0, y ≥ 0] (x^2 + y^2)

/-! The case `p = q`, where all points of the budget line are maximizers, is left out, and the
output says so. -/

/--
Output (exact maximum): max = w/q at x = 0, y = w/q if q < p; max = w/p at x = w/p, y = 0 if p < q;
the cases can leave out some values of the parameters
Conditions: 0 < p, 0 < q, 0 < w
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, p*x + q*y ≤ w, x ≥ 0, y ≥ 0, p > 0, q > 0, w > 0] (x + y)

/-! The shares of a portfolio of two assets, without short selling. -/

/--
Output (exact minimum): min = s^2*t^2*(1 - r)*(r + 1)/(s^2 + t^2 - 2*s*t*r) at u = t*(t - s*r)/(s^2
+ t^2 - 2*s*t*r), v = s*(s - t*r)/(s^2 + t^2 - 2*s*t*r) if s*r ≤ t, t*r ≤ s; min = s^2 at u = 1, v =
0 if s < r*t; min = t^2 at u = 0, v = 1 if t < r*s
Conditions: 0 < s, 0 < t, -1 < r, r < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize u v, u + v = 1, u ≥ 0, v ≥ 0, 0 < s, 0 < t, -1 < r, r < 1]
  (s^2*u^2 + 2*r*s*t*u*v + t^2*v^2)

/-! ## No minimum -/

/-! The function is unbounded on a half-line. -/

/--
Output (no minimum): no minimum, unbounded below along x = 0, y = 1 + t for t ≥ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≥ 1, x ≥ 0] (x - y)

/-! A strict inequality can leave out the minimizer. -/

/--
Output (no minimum): inf = 0, not attained
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x > 0, y ≥ 0] (x + y)

/--
Output (no maximum): sup = a, not attained
Conditions: 0 < a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x, 0 < x, x < a, a > 0] (x)

/-! A strict inequality that leaves the minimizer inside does no harm. -/

/--
Output (exact minimum): min = -1 at x = 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x, 0 < x, x < 2] (x^2 - 2*x)

/-! No values of the unknowns satisfy the constraints. -/

/--
Output (no minimum): no values of the unknowns satisfy the constraints
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≤ 1, x ≥ 1, y ≥ 1/2] (x^2 + y^2)

/-! ## Refusals -/

/--
minimize: the constraint x^2 + y^2 ≤ 1 is not linear in the unknowns
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y, x^2 + y^2 ≤ 1] (x + y)

/--
minimize: a constraint on x is an equation or an inequality, such as x + y = 1 or 0 ≤ x
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y, x ≠ 0] (x^2 + y^2)

/--
minimize: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x e, x + e ≥ 1] (x^2 + e^2)

/--
minimize: the function has the degree 3 in the unknowns, and only quadratic functions are read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y, x ≥ 0] (x^3 + y)

/-! ## Theorems -/

/-- The minimum with its only minimizer, and a point that attains it. -/
theorem nearest_point :
    (∀ x y : ℝ, 1 ≤ x + y → 2 / 3 ≤ x →
      5 / 9 ≤ x ^ 2 + y ^ 2 ∧ (x ^ 2 + y ^ 2 = 5 / 9 ↔ x = 2 / 3 ∧ y = 1 / 3)) ∧
    ∃ x y : ℝ, 1 ≤ x + y ∧ 2 / 3 ≤ x ∧ x ^ 2 + y ^ 2 = 5 / 9 := by
  cas

/-- The two maximizers, in the other order. -/
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    x ^ 2 + y ^ 2 ≤ 1 ∧ (x ^ 2 + y ^ 2 = 1 ↔ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1) := by
  cas

/-- The infimum of a function that does not attain it. -/
example : (∀ x : ℝ, 0 < x → 0 < x) ∧ ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ x < 0 + ε := by cas

/-- Constraints that contradict each other. -/
example : ∀ x y : ℝ, x + y ≤ 1 → 1 ≤ x → 1 / 2 ≤ y → False := by cas

/-- A function that is unbounded on a half-line. -/
example : ∀ B, ∃ x y : ℝ, 1 ≤ x + y ∧ 0 ≤ x ∧ x - y < B := by cas

/-- Soft thresholding with a parameter. -/
example (a l x : ℝ) (h : a < l) (hx : 0 ≤ x) :
    a ^ 2 / 2 ≤ (x - a) ^ 2 / 2 + l * x ∧
      ((x - a) ^ 2 / 2 + l * x = a ^ 2 / 2 ↔ x = 0) := by
  cas

/-! Inequalities between functions, with linear hypotheses. -/

example (x y : ℝ) (h : 1 ≤ x + y) : 1 / 2 ≤ x ^ 2 + y ^ 2 := by cas

example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : x * y ≤ 1 / 4 := by cas

example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    0 ≤ x + y - 2 * x * y := by
  cas

example (x a : ℝ) (ha : 0 < a) (h : a ≤ x) : a ^ 2 ≤ x ^ 2 := by cas

/-! The unknowns are variables in which the difference is quadratic and the hypotheses are linear.
The others are parameters. -/

example (p q w x y : ℝ) (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : p * x + q * y ≤ w) : x * y ≤ w ^ 2 / (4 * p * q) := by
  cas

example (s t r u v : ℝ) (hs : 0 < s) (ht : 0 < t) (hr : r < 1) (h : t < s * r)
    (huv : u + v = 1) (hu : 0 ≤ u) :
    t ^ 2 ≤ s ^ 2 * u ^ 2 + 2 * r * s * t * u * v + t ^ 2 * v ^ 2 := by
  cas

/--
error: this goal is false: cas proved
  -(1 / 20) ≤ 1 / 5 - x * y ∧ (1 / 5 - x * y = -(1 / 20) ↔ x = 1 / 2 ∧ y = 1 / 2)
-/
#guard_msgs in
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : x * y ≤ 1 / 5 := by cas

/--
error: this goal is false: cas proved
  x ^ 2 + y ^ 2 ≤ 1 ∧ (x ^ 2 + y ^ 2 = 1 ↔ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)
-/
#guard_msgs in
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    x ^ 2 + y ^ 2 ≤ 1 ∧ (x ^ 2 + y ^ 2 = 1 ↔ x = 1 ∧ y = 0) := by
  cas

/--
error: this goal is false: cas proved
  ∀ (B : ℝ), ∃ y x, 0 ≤ x ∧ 0 ≤ y ∧ y - x < B
-/
#guard_msgs in
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ y := by cas

/--
info: 'CAS.Examples.QuadraticProgram.nearest_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nearest_point

end CAS.Examples.QuadraticProgram
