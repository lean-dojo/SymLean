/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Differential equations

The compiled examples of the docstrings of the DifferentialEquations family: linear differential
equations solved exactly, certified numerical solutions of initial-value problems, and equilibria
and fixed points with their stability. Each section pins the report lines that a docstring shows and
proves its theorem, and checks the axioms of that proof. -/

@[expose] public section

namespace CAS.Examples.Reference.DifferentialEquations

set_option linter.hashCommand false

/-! ## dsolve -/

/--
Output (order 2, characteristic roots: ±i): y(x) = c₁*cos(x) + c₂*sin(x)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x] (y'' + y = 0)

/--
Output (order 1, characteristic roots: -2): y(x) = -(1/4) + 1/2*x + c₁*exp(-(2*x))
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x] (y' + 2*y = x)

/--
Output (order 2, characteristic roots: ±i): y(x) = cos(x)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x, y 0 = 1, y' 0 = 0] (y'' + y = 0)

/-- For every real `c₁`, the function `-(1 / 4) + 1 / 2 * x + c₁ * exp (-(2 * x))` of the second
example satisfies `y' = x - 2 * y` at every real `x`. -/
theorem dsolve_solution (c₁ x : ℝ) :
    HasDerivAt (fun x ↦ -(1 / 4) + 1 / 2 * x + c₁ * Real.exp (-(2 * x)))
      (x - 2 * (-(1 / 4) + 1 / 2 * x + c₁ * Real.exp (-(2 * x)))) x := by
  cas

/--
info: 'CAS.Examples.Reference.DifferentialEquations.dsolve_solution' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsolve_solution

/--
dsolve: the equation is not linear in y and its derivatives
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x] (y' * y = 1)

/--
dsolve: the equation has no derivative of y
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x] (z'' + z = 0)

/--
dsolve: the initial values must be given at one point
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [dsolve y x, y 0 = 1, y 1 = 2] (y'' + y = 0)

/-! ## ndsolve -/

/--
Output (certified enclosures of width at most 10^-6; the solution exists and is unique on [0, 1]
(5 pieces)): y(1) ∈ [1.5574077, 1.5574078]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ndsolve y t in [0, 1], y 0 = 0] (y' = 1 + y ^ 2)

/--
Output (certified enclosures of width at most 10^-10; the solution exists and is unique on
[0, 1] (5 pieces)): y(1/2) ∈ [1.64872127070, 1.64872127071],
y(1) ∈ [2.71828182845, 2.71828182846]
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (digits := 10) [ndsolve y t in [0, 1], y 0 = 1, at [1/2, 1]] (y' = y)

/-- `exp 1`, the value at `1` of the solution of `y' = y`, `y 0 = 1`, lies in
`[2.7182818, 2.7182819]`. -/
theorem ndsolve_exp_bounds : 2.7182818 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.7182819 := by
  cas

/--
info: 'CAS.Examples.Reference.DifferentialEquations.ndsolve_exp_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ndsolve_exp_bounds

/--
ndsolve: no certified step at t = 49841/50000; the solution may blow up there
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ndsolve y t in [0, 2], y 0 = 1] (y' = y ^ 2)

/--
ndsolve: f must be a polynomial in t and y with rational coefficients
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ndsolve y t in [0, 1], y 0 = 1] (y' = sin y)

/--
ndsolve: the initial condition must be at t₀ = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [ndsolve y t in [0, 1], y 1 = 1] (y' = y)

/-! ## equilibria -/

/--
Output (equilibria): 0, K
Stability of 0: unstable
Stability of K: stable
Conditions: 0 < r, 0 < K
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x, 0 < r, 0 < K] (x' = r*x*(1 - x/K))

/--
Output (equilibria): (1, 0), ((m + g)/b, m*(b - m - g)/((m + g)*b))
Stability of (1, 0): stable when b < m + g, unstable when m + g < b
Stability of ((m + g)/b, m*(b - m - g)/((m + g)*b)): stable when m + g < b, unstable when b < m + g
Conditions: 0 < b, 0 < g, 0 < m
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x y, 0 < b, 0 < g, 0 < m] (x' = m - b*x*y - m*x ∧ y' = b*x*y - g*y - m*y)

/--
Output (equilibrium): (0, 0)
Stability of (0, 0): stable
Conditions: 0 < d
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x y, x = 0, y = 0, 0 < d] (x' = y ∧ y' = -sin x - d*y)

/-- A pendulum with friction `d` falls from its highest point. -/
theorem pendulum_top (d : ℝ) :
    CAS.Dynamics.UnstableEquilibrium (fun v : Fin 2 → ℝ ↦ ![v 1, -Real.sin (v 0) - d * v 1])
      ![Real.pi, 0] := by
  cas

/--
info: 'CAS.Examples.Reference.DifferentialEquations.pendulum_top' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pendulum_top

/-- equilibria: the term sin(x) is not a polynomial in x -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x y] (x' = y ∧ y' = -sin x - d*y)

/-! ## fixedPoints -/

/--
Output (fixed points): 0, (r - 1)/r
Stability of 0: stable when r < 1, unstable when 1 < r
Stability of (r - 1)/r: stable when 1 < r ∧ r < 3, unstable when 3 < r ∨ r < 1
Conditions: 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fixedPoints x, 0 < r] (x' = r*x*(1 - x))

/--
Output (fixed points): -sqrt(2), sqrt(2)
Stability of -sqrt(2): stable
Stability of sqrt(2): stable
Conditions: x ≠ 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fixedPoints x] (x' = x - (x^2 - 2)/(2*x))

/-- The fixed point of the logistic map that isn't zero. -/
theorem logistic_map (r : ℝ) (h1 : 1 < r) (h3 : r < 3) :
    CAS.Dynamics.StableFixedPoint (fun x : ℝ ↦ r * x * (1 - x)) (1 - 1 / r) := by
  cas

/--
info: 'CAS.Examples.Reference.DifferentialEquations.logistic_map' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logistic_map

/--
fixedPoints: no condition for the stability or the instability of 0 was found from the eigenvalues
of the matrix of the partial derivatives
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fixedPoints x, x = 0] (x' = x*(1 - x))

end CAS.Examples.Reference.DifferentialEquations
