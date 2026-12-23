/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CASHex.Annihilator
public meta import CASHex.Annihilator

/-!
# The sum of squares of the annihilator provider

When several branches of `CASHex.Annihilator.towerAnnihilator` succeed, it proposes the sum of the
squares of their multipliers. The provider `all` of this file, registered at a higher priority,
runs it with a test `nonzero` that proves nothing nonzero, so that it keeps every factor: for
`(u ^ 2 - 2 u - 1) w` with `u = ∛(7 + 5 √2)` and `w = √(11 + 6 √2)`, both `w = 3 + √2` and
`w = -(3 + √2)` succeed, with `u = 1 + √2`, and the search certifies the sign of the sum.
-/

public meta section

namespace CASHex.Examples.Squares

/-- The provider of `CASHex.Annihilator` with every factor kept. -/
@[cas_route annihilator (priority := high)]
def all : CAS.Tactic.RouteRegistry.AnnihilatorProvider := fun n _ ↦
  CASHex.Annihilator.towerAnnihilator n fun _ ↦ false

end CASHex.Examples.Squares

end

namespace CASHex.Examples.Squares

open Real

set_option linter.hashCommand false

-- With every factor kept, both branches succeed, and the search certifies the sum of squares.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((((7 + 5 * sqrt 2) ^ (1/3 : ℝ)) ^ 2 - 2 * (7 + 5 * sqrt 2) ^ (1/3 : ℝ) - 1) *
  sqrt (11 + 6 * sqrt 2))
Output (certified sign): zero
Theorem: (((7 + 5 * √2) ^ (1 / 3)) ^ 2 - 2 * (7 + 5 * √2) ^ (1 / 3) - 1) * √(11 + 6 * √2) = 0
Certificate: 3 atoms, 3 facts, a multiplier of 34 terms, 45 cofactor terms
Annihilator: `CASHex.Examples.Squares.all`
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((((7 + 5 * sqrt 2) ^ (1/3 : ℝ)) ^ 2 - 2 * (7 + 5 * sqrt 2) ^ (1/3 : ℝ) - 1) *
  sqrt (11 + 6 * sqrt 2))

end CASHex.Examples.Squares
