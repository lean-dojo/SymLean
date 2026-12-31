/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Dimensional analysis

The compiled examples of the docstring of `#cas [dimensionless …]`: its report lines, its theorem
and the axioms of the proof.
-/

@[expose] public section

namespace CAS.Examples.Reference.Dimensionless

set_option linter.hashCommand false

/--
Output (in dimensionless products): F = ρ*v^2*d^2*g(μ/(ρ*v*d))
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T)] (F : M*L/T^2)

/--
Output (up to a constant): t = c*sqrt(ℓ/g)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ℓ : L, g : L/T^2, m : M] (t : T)

/--
Output (independent dimensionless products): μ/(ρ*v*d)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless ρ : M/L^3, v : L/T, d : L, μ : M/(L*T)]

/-- The theorem of the docstring. -/
theorem pendulum (t : ℝ → ℝ → ℝ)
    (h : ∀ L T : ℝ, 0 < L → 0 < T → ∀ ℓ g : ℝ, 0 < ℓ → 0 < g →
      t (L * ℓ) (L / T ^ 2 * g) = T * t ℓ g) :
    ∃ c : ℝ, ∀ ℓ g : ℝ, 0 < ℓ → 0 < g → t ℓ g = 2 * Real.pi * c * √(ℓ / g) := by
  cas

/--
info: 'CAS.Examples.Reference.Dimensionless.pendulum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pendulum

/--
Output (its dimension is not a product of powers of those of the quantities): F = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [dimensionless v : L/T, d : L] (F : M*L/T^2)

end CAS.Examples.Reference.Dimensionless
