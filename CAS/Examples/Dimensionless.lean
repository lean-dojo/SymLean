/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Dimensional analysis: `#cas [dimensionless …]`

The command with its refusals, and the route `dimensionless` of `cas`. Each command runs in the
build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.Dimensionless

set_option linter.hashCommand false

/-! ## Laws -/

/--
Output (in dimensionless products): F = ρ*v^2*d^2*h(μ/(ρ*v*d), d*g/v^2)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T), g : L/T^2] (F : M*L/T^2)

/-! The pressure drop in a rough pipe, for each unit of its length. -/

/--
Output (in dimensionless products): p = v^2*ρ/d*g(μ/(d*v*ρ), ε/d)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless d : L, v : L/T, ρ : M/L^3, μ : M/(L*T), ε : L] (p : M/(L^2*T^2))

/-! The radius of a blast wave. -/

/--
Output (up to a constant): R = c*E^(1/5)*t^(2/5)/ρ^(1/5)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless E : M*L^2/T^2, ρ : M/L^3, t : T] (R : L)

/-! The names of quantities and of base dimensions can agree. -/

/--
Output (up to a constant): T = c*a*sqrt(a/(G*M))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless G : L^3/(M*T^2), M : M, a : L] (T : T)

/-! Any names are base dimensions, and exponents can be fractions. -/

/--
Output (up to a constant): d = c*v*t
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless v : m/s, t : s] (d : m)

/--
Output (in dimensionless products): E = sqrt(x)*g(y/(x*sqrt(x)))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless x : L^2, y : L^3] (E : L)

/--
Output (up to a constant): E = c*x*y^2*sqrt(x)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless x : L^(2/3), y : T^(1/2)] (E : L*T)

/-! ## Quantities of any sign

An angle has the dimension `1`, and a component of a velocity can be negative. -/

/--
Domain: ℓ, g, m > 0, θ ∈ ℝ
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ℓ : L, g : L/T^2, m : M, θ : 1] (t : T)

/--
Output (in dimensionless products): t = sqrt(ℓ/g)*h(θ)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ℓ : L, g : L/T^2, m : M, θ : 1] (t : T)

/--
Output (in dimensionless products): E = v^2*m*g(x/v)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless v x : L/T, m : M, x ∈ ℝ] (E : M*L^2/T^2)

/-! ## Products alone -/

/--
Output (independent dimensionless products): ε₀*ħ*c/q^2
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless q : I*T, ε₀ : I^2*T^4/(M*L^3), ħ : M*L^2/T, c : L/T]

/--
Output (independent dimensionless products): none
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless x : L, y : T]

/-! ## No law -/

/--
Output (its dimension is not a product of powers of those of the quantities): m = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ℓ : L, g : L/T^2] (m : M)

/-! ## Refusals -/

/--
dimensionless: the dimension L + T is not a product of powers of base dimensions
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L + T] (E : L^2)

/--
dimensionless: the dimension 2*L is not a product of powers of base dimensions
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : 2*L] (E : L^2)

/--
dimensionless: the dimension L^a is not a product of powers of base dimensions
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L^a] (E : L)

/--
dimensionless: all quantities have the dimension 1, so there is nothing to find
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : 1] (E : 1)

/--
dimensionless: x has two dimensions
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L, x : T] (E : 1)

/--
dimensionless: y may be negative, and its dimension T is not a product of powers of those of the
positive quantities; without y ∈ ℝ it is positive
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L, y : T, y ∈ ℝ] (E : L)

/--
dimensionless: z has no dimension
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L, z ∈ ℝ] (E : L)

/--
dimensionless: expected ℝ, for quantities that may be negative
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L, x ∈ ℚ] (E : L)

/--
dimensionless: expected a quantity with its dimension, such as (F : M*L/T^2)
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [dimensionless x : L] E

/-! ## In a proof

The printed theorems. -/

example : ∀ F : ℝ → ℝ → ℝ → ℝ → ℝ,
    (∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ) ↔
    ∃ g : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      F ρ v d μ = ρ * v ^ 2 * d ^ 2 * g (μ / (ρ * v * d)) := by
  cas

example : ∀ R : ℝ → ℝ → ℝ → ℝ → Prop,
    (∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      (R (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) ↔ R ρ v d μ)) ↔
    ∃ g : ℝ → Prop, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
      (R ρ v d μ ↔ g (μ / (ρ * v * d))) := by
  cas

example (t : ℝ → ℝ → ℝ) :
    (∀ L T : ℝ, 0 < L → 0 < T → ∀ ℓ g : ℝ, 0 < ℓ → 0 < g →
      t (L * ℓ) (L / T ^ 2 * g) = T * t ℓ g) ↔
    ∃ c : ℝ, ∀ ℓ g : ℝ, 0 < ℓ → 0 < g → t ℓ g = 2 * Real.pi * c * √(ℓ / g) := by
  cas

/-! The drag force on a body, from the hypothesis that it changes with the units as a force. -/

section Drag

variable {F : ℝ → ℝ → ℝ → ℝ → ℝ}
  (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ)
  {ρ v d μ ρ' v' d' μ' : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (hd : 0 < d) (hμ : 0 < μ)
  (hρ' : 0 < ρ') (hv' : 0 < v') (hd' : 0 < d') (hμ' : 0 < μ')
include h

/-- The usual drag coefficient, as a function of the Reynolds number. -/
theorem drag_coefficient : ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F ρ v d μ = C (ρ * v * d / μ) * (ρ * v ^ 2 / 2) * (Real.pi * d ^ 2 / 4) := by
  cas

/-! The factor can contain the viscosity. -/

example : ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F ρ v d μ = μ ^ 2 / ρ * C (ρ * v * d / μ) := by
  cas

include hρ hv hd hμ

example : F ρ v d μ = ρ * v ^ 2 * d ^ 2 * F 1 1 1 (μ / (ρ * v * d)) := by
  cas

/-- A model of a tenth of the size, at ten times the speed in the same fluid, has the same drag. -/
theorem drag_model : F ρ (10 * v) (d / 10) μ = F ρ v d μ := by
  cas

/-! At another speed the model has another Reynolds number. -/

/--
Registered route dimensionless:
  cas dimensionless route: the values of the function have different dimensionless products:
  μ/(ρ*v*d) = μ/(ρ*10*v*d/5) was not proved
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : F ρ (10 * v) (d / 5) μ = F ρ v d μ := by
  cas

include hρ' hv' hd' hμ'

/-- Flows with the same Reynolds number have the same drag coefficient. -/
theorem drag_similar (same : ρ * v * d / μ = ρ' * v' * d' / μ') :
    F ρ v d μ / (ρ * v ^ 2 * d ^ 2) = F ρ' v' d' μ' / (ρ' * v' ^ 2 * d' ^ 2) := by
  cas

end Drag

/-! What the goal must not claim. -/

section Refused

variable {F : ℝ → ℝ → ℝ → ℝ → ℝ}
  (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) = M * L / T ^ 2 * F ρ v d μ)
include h

/--
cas dimensionless route: ρ*v/μ is not dimensionless
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F ρ v d μ = ρ * v ^ 2 * d ^ 2 * C (ρ * v / μ) := by
  cas

/--
cas dimensionless route: the monomial ρ*v^2*d does not have the dimension of the function
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F ρ v d μ = ρ * v ^ 2 * d * C (ρ * v * d / μ) := by
  cas

/--
cas dimensionless route: the function can also depend on μ/(ρ*v*d), which is dimensionless and not a
product of powers of the products in the goal
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ C : ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ →
    F ρ v d μ = ρ * v ^ 2 * d ^ 2 * C := by
  cas

/--
cas dimensionless route: the goal does not say that v > 0, and this form of the function is only
proved for positive numbers
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∃ C : ℝ → ℝ, ∀ ρ v d μ : ℝ, 0 < ρ → 0 < d → 0 < μ →
    F ρ v d μ = ρ * v ^ 2 * d ^ 2 * C (ρ * v * d / μ) := by
  cas

end Refused

/-! Two products, a quantity of any sign, and a constant. -/

example (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ ρ v d μ l : ℝ,
      0 < ρ → 0 < v → 0 < d → 0 < μ → 0 < l →
      P (M / L ^ 3 * ρ) (L / T * v) (L * d) (M / (L * T) * μ) (L * l) =
        M / (L * T ^ 2) * P ρ v d μ l) :
    ∃ f : ℝ → ℝ → ℝ, ∀ ρ v d μ l : ℝ, 0 < ρ → 0 < v → 0 < d → 0 < μ → 0 < l →
      P ρ v d μ l = ρ * v ^ 2 * f (ρ * v * d / μ) (l / d) := by
  cas

example (E : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ v m x : ℝ, 0 < v → 0 < m →
      E (L / T * v) (M * m) (L / T * x) = M * L ^ 2 / T ^ 2 * E v m x) :
    ∃ g : ℝ → ℝ, ∀ v m x : ℝ, 0 < v → 0 < m → E v m x = m * v ^ 2 * g (x / v) := by
  cas

example (A : ℝ → ℝ → ℝ) (h : ∀ L : ℝ, 0 < L → ∀ c θ : ℝ, 0 < c → A (L * c) θ = L ^ 2 * A c θ) :
    ∃ f : ℝ → ℝ, ∀ c θ : ℝ, 0 < c → A c θ = c ^ 2 * f θ := by
  cas

/-! Values of the function: Kepler's third law, the energy of a blast wave, a homogeneous function,
and a function that is `0`. -/

example (P : ℝ → ℝ → ℝ)
    (h : ∀ L T : ℝ, 0 < L → 0 < T → ∀ a k : ℝ, 0 < a → 0 < k →
      P (L * a) (L ^ 3 / T ^ 2 * k) = T * P a k) (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    P (4 * a) k = 8 * P a k := by
  cas

example (R : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ E ρ t : ℝ, 0 < E → 0 < ρ → 0 < t →
      R (M * L ^ 2 / T ^ 2 * E) (M / L ^ 3 * ρ) (T * t) = L * R E ρ t)
    (E ρ t : ℝ) (hE : 0 < E) (hρ : 0 < ρ) (ht : 0 < t) : R (32 * E) ρ t = 2 * R E ρ t := by
  cas

example (f : ℝ → ℝ → ℝ)
    (h : ∀ c : ℝ, 0 < c → ∀ x y : ℝ, 0 < x → 0 < y → f (c * x) (c * y) = c ^ 2 * f x y)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : f x y = x ^ 2 * f 1 (y / x) := by
  cas

example (F : ℝ → ℝ → ℝ)
    (h : ∀ M L T : ℝ, 0 < M → 0 < L → 0 < T → ∀ v d : ℝ, 0 < v → 0 < d →
      F (L / T * v) (L * d) = M * L / T ^ 2 * F v d) (v d : ℝ) (hv : 0 < v) (hd : 0 < d) :
    F v d = 0 := by
  cas

end CAS.Examples.Dimensionless
