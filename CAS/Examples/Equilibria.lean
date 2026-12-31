/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Equilibria and fixed points

`#cas [equilibria x y] (x' = f ∧ y' = g)` and `#cas [fixedPoints x y] (x' = f ∧ y' = g)`: models
with known answers, square roots of parameters, divisors, given points, points that the linear part
doesn't decide, and the refusals. The goals that bare `cas` proves, and what follows from them for
the solutions, are at the end.
-/

@[expose] public section

namespace CAS.Examples.Equilibria

open CAS.Dynamics Filter Topology Set

set_option linter.hashCommand false

/-! ## One unknown -/

/-! Two equilibria appear at `m = 0`, one stable and one unstable. -/

/--
Output (equilibria): -sqrt(m) if 0 ≤ m; sqrt(m) if 0 ≤ m
Stability of -sqrt(m) for 0 < m: unstable
Stability of sqrt(m) for 0 < m: stable
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = m - x^2)

/-! At `m = 0` the equilibrium zero loses its stability to two new ones. -/

/--
Output (equilibria): 0; -sqrt(m) if 0 ≤ m; sqrt(m) if 0 ≤ m
Stability of 0: stable when m < 0, unstable when 0 < m
Stability of -sqrt(m) for 0 < m: stable
Stability of sqrt(m) for 0 < m: stable
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = m*x - x^3)

/-- Output (equilibria): sqrt(3), -sqrt(3), sqrt(2), -sqrt(2) -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = x^4 - 5*x^2 + 6)

/-! A divisor, and a condition on a parameter. -/

/--
Output (equilibrium): a/(1 - a)
Stability of a/(1 - a) for a ≠ 1: unstable
Conditions: x + 1 ≠ 0, a ≠ 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = x/(1 + x) - a)

/-! No equilibrium, a line of them, and one that the linear part doesn't decide. -/

/-- Output (equilibria): none -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = x^2 + 1)

/--
Output (equilibrium): (x, 0) for every x
Stability of (x, 0) for every x: no condition found from the linear part
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y] (x' = x*y ∧ y' = -y)

/--
Output (equilibrium): 0
Stability of 0: no condition found from the linear part
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x] (x' = -x^3)

/-! ## Systems -/

/-! Points that are not isolated. An arbitrary unknown is a parameter of the linear part. -/

/--
Output (equilibrium): (x, 0) for every x
Stability of (x, 0) for every x: unstable
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y] (x' = x*y ∧ y' = y)

/-! An epidemic without births: the infection grows from every state with `g < b * x`. -/

/--
Output (equilibrium): (x, 0) for every x
Stability of (x, 0) for every x: unstable when g < x*b
Conditions: 0 < b, 0 < g
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, 0 < b, 0 < g] (x' = -b*x*y ∧ y' = b*x*y - g*y)

/--
Stability of (x, 0) for every x: unstable when x*b + 2 < g ∨ g < x*b
Conditions: 0 < b, 0 < g
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fixedPoints x y, 0 < b, 0 < g] (x' = x - b*x*y ∧ y' = y + b*x*y - g*y)

/-! Next to the root `0` the characteristic polynomial has a factor of degree three. -/

/--
Stability of (x, 0, 0, 0) for every x: unstable when x < a
Conditions: 0 < a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y z w, 0 < a] (x' = 0*x ∧ y' = z ∧ z' = w ∧ w' = -a*y - x*z - w)

/-! An equation between the unknowns is one more equation of the system. -/

/--
Output (equilibrium): (l/(l + k), k/(l + k))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, x + y = 1, 0 < k, 0 < l] (x' = l*y - k*x ∧ y' = k*x - l*y)

/--
Output (equilibria): (1, 1), (-1, -1)
Stability of (1, 1): unstable
Stability of (-1, -1): unstable
Conditions: x = y
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, x = y] (x' = x*y - 1 ∧ y' = x^2 - y^2)

/--
Output (equilibrium): (0, 0)
Stability of (0, 0): unstable
Conditions: x = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, x = 0] (x' = y ∧ y' = x)

/-! The eigenvalues are `-1` and two with the real part `1/2`, which the test misses. -/

/--
Stability of (0, 0, 0): no condition found from the linear part
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y z] (x' = y ∧ y' = z ∧ z' = -x)

/-! Predators and prey (Lotka and Volterra). The solutions near the second point are closed curves.
-/

/--
Output (equilibria): (0, 0), (c/d, a/b)
Stability of (0, 0): unstable
Stability of (c/d, a/b): no condition found from the linear part
Conditions: 0 < a, 0 < b, 0 < c, 0 < d
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, 0 < a, 0 < b, 0 < c, 0 < d] (x' = a*x - b*x*y ∧ y' = -c*y + d*x*y)

/-! The Brusselator, a chemical reaction that starts to oscillate at `b = 1 + a ^ 2`. -/

/--
Output (equilibrium): (a, b/a)
Stability of (a, b/a): stable when b < a^2 + 1, unstable when a^2 + 1 < b
Conditions: 0 < a, 0 < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, 0 < a, 0 < b] (x' = a - (b + 1)*x + x^2*y ∧ y' = b*x - x^2*y)

/-! The Lorenz system. The last condition is the one of the Hopf bifurcation, at `r = 470 / 19` for
`s = 10` and `b = 8 / 3`. -/

/--
Stability of (0, 0, 0): stable when r < 1, unstable when 1 < r
Stability of (-sqrt((r - 1)*b), -sqrt((r - 1)*b), r - 1) for 1 < r: stable when
s*r < s^2 + s*b + b*r + 3*s + r, unstable when s^2 + s*b + b*r + 3*s + r < s*r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y z, 0 < s, 0 < b] (x' = s*(y - x) ∧ y' = x*(r - z) - y ∧ z' = x*y - b*z)

/-! The oscillator of van der Pol. -/

/--
Output (equilibrium): (0, 0)
Stability of (0, 0): stable when m < 0, unstable when 0 < m
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y] (x' = y ∧ y' = m*(1 - x^2)*y - x)

/-! ## Given points -/

/-! A nerve cell (FitzHugh and Nagumo). The point is given by its equations. -/

/--
Output (equilibrium): (V, W)
Stability of (V, W): stable when 1 < t*b + V^2 ∧ b < b*V^2 + 1,
unstable when t*b + V^2 < 1 ∨ b*V^2 + 1 < b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria v w, v = V, w = W, V - V^3/3 - W + J = 0, V + a - b*W = 0, 0 < t]
  (v' = v - v^3/3 - w + J ∧ w' = t*(v + a - b*w))

/-! Capital in the growth model of Solow, with a real exponent. -/

/--
Output (equilibrium): K
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria k, k = K, 0 < K, 0 < d, s*K^a = d*K] (k' = s*k^a - d*k)

/-! Two neurons with a symmetric weight. -/

/-- Stability of (0, 0): stable when w^2 < 1, unstable when 1 < w^2 -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [equilibria x y, x = 0, y = 0] (x' = -x + tanh (w*y) ∧ y' = -y + tanh (w*x))

/-! ## Maps -/

/--
Output (fixed points): (sqrt(1 - 4*c) + 1)/2 if c ≤ 1/4; (1 - sqrt(1 - 4*c))/2 if c ≤ 1/4
Stability of (sqrt(1 - 4*c) + 1)/2 for c < 1/4: unstable
Stability of (1 - sqrt(1 - 4*c))/2 for c < 1/4: stable when -(3/4) < c, unstable when c < -(3/4)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fixedPoints x] (x' = x^2 + c)

/-! The map of Ricker for the size of a population. -/

/-- Stability of 1: stable when 0 < r ∧ r < 2, unstable when 2 < r ∨ r < 0 -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fixedPoints x, x = 1] (x' = x*exp (r*(1 - x)))

/-! Two firms that answer each other in the model of Cournot. -/

/--
Output (fixed point): ((1 - c)/(3*b), (1 - c)/(3*b))
Stability of ((1 - c)/(3*b), (1 - c)/(3*b)): stable
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fixedPoints x y, 0 < c, 0 < b] (x' = (1 - c - b*y)/(2*b) ∧ y' = (1 - c - b*x)/(2*b))

/-! ## Refusals -/

/--
equilibria: the conditions contradict each other: a = 1, a ≠ 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [equilibria x, a = 1] (x' = (a - 1)*x)

/--
error: equilibria: the solutions of x^3 - x - 1 = 0 are not rational functions of the parameters and
of square roots that this search finds. The command can decide the stability of a given point, such
as x = 0 in the brackets
-/
#guard_msgs (whitespace := lax) in
#cas [equilibria x] (x' = x^3 - x - 1)

/--
error: equilibria: the point does not solve the system: 1^2 + 1 is not 0 for the given assumptions
-/
#guard_msgs (whitespace := lax) in
#cas [equilibria x, x = 1] (x' = x^2 + 1)

/-- error: equilibria: there is no equation for y' -/
#guard_msgs (whitespace := lax) in
#cas [equilibria x y] (x' = y)

/-- error: equilibria: x' has two equations -/
#guard_msgs (whitespace := lax) in
#cas [equilibria x] (x' = x ∧ x' = 2*x)

/-- error: equilibria: the left side of an equation is one of x' -/
#guard_msgs (whitespace := lax) in
#cas [equilibria x] (y' = x)

/-- error: equilibria: there is no rule for the derivative of |x| -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [equilibria x, x = 0] (x' = |x|)

/-! ## Goals -/

/-- The equilibrium with a disease, in a population with births and deaths at the rate `m`. -/
example (b g m : ℝ) (hb : 0 < b) (hg : 0 < g) (hm : 0 < m) (h : m + g < b) :
    StableEquilibrium (fun v : Fin 2 → ℝ ↦
      ![m - b * v 0 * v 1 - m * v 0, b * v 0 * v 1 - g * v 1 - m * v 1])
      ![(m + g) / b, m * (b - m - g) / ((m + g) * b)] := by
  cas

example (r : ℝ) (h : 3 < r) : ¬ StableFixedPoint (fun x : ℝ ↦ r * x * (1 - x)) (1 - 1 / r) := by
  cas

example (a b c d x y : ℝ) (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) (_ : 0 < d) :
    a * x - b * x * y = 0 ∧ -c * y + d * x * y = 0 ↔ x = 0 ∧ y = 0 ∨ x = c / d ∧ y = a / b := by
  cas

/-- The orbits of the logistic map near its fixed point tend to it. -/
theorem logistic_tendsto (r : ℝ) (h1 : 1 < r) (h3 : r < 3) :
    ∀ᶠ x in 𝓝 (1 - 1 / r), Tendsto (fun n ↦ (fun x ↦ r * x * (1 - x))^[n] x) atTop
      (𝓝 (1 - 1 / r)) := by
  have h : StableFixedPoint (fun x : ℝ ↦ r * x * (1 - x)) (1 - 1 / r) := by cas
  exact h.tendsto

/-- A pendulum with friction comes to rest from every start near its lowest point. -/
theorem pendulum_tendsto (d : ℝ) (hd : 0 < d) : ∃ r > 0, ∀ x : ℝ → Fin 2 → ℝ, ‖x 0‖ < r →
    IsIntegralCurveOn x (fun _ v ↦ ![v 1, -Real.sin (v 0) - d * v 1]) (Ici 0) →
      Tendsto x atTop (𝓝 0) := by
  have h : StableEquilibrium (fun v : Fin 2 → ℝ ↦ ![v 1, -Real.sin (v 0) - d * v 1]) ![0, 0] := by
    cas
  have h0 : (![0, 0] : Fin 2 → ℝ) = 0 := by simp
  simpa [h0] using h.tendsto

/-! The hypotheses have to give the condition. -/

/--
the point is stable when r < 3, and the hypotheses do not give this
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (r : ℝ) (_ : 1 < r) (_ : r < 4) :
    StableFixedPoint (fun x : ℝ ↦ r * x * (1 - x)) (1 - 1 / r) := by
  cas

end CAS.Examples.Equilibria
