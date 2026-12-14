/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CASHex.Annihilator
public meta import CASHex.Annihilator

/-!
# Examples of the annihilator provider through Hex

The zero search with the annihilator provider of `CASHex.Annihilator`: `#cas [sign]` and `cas`
prove Cardano's `∛(√5 + 2) - ∛(√5 - 2) = 1`, which the default build refuses
(`CAS/Examples/Constant/Zero.lean`), also times `√2`, over a tower of two levels, times `exp √2`, an
atom without facts, and over a denominator whose atoms the provider leaves out, and
`2 ^ (1/3) = 4 ^ (1/6)` in the order that the default build refuses. The provider `wrong`,
registered here at a higher priority than Hex's, proposes the multiplier `1` without cofactors for
every input, so each answer also shows that the search checks a proposal and drops it, and names
Hex's provider. When no provider proves the zero, as for `2 ^ (1/12) = 4 ^ (1/24)`, beyond the
bounds of the provider, and Machin's `4 atan (1/5) - atan (1/239) = π / 4`, whose atoms have no
facts, the refusal gives the reason of each provider by its name.

## References

* The Lean FRO and the Hex contributors, *hex: Verified computational algebra in Lean 4*,
  release v0.14.0, 2026, <https://github.com/leanprover/hex/tree/v0.14.0>.
  The factorizations over number fields are Hex's; the provider that calls it is
  `CASHex.Annihilator.towerAnnihilator`.
-/

public meta section

namespace CASHex.Examples.Constant

/-- A wrong membership: the multiplier `1` without cofactors, for every input. -/
@[cas_route annihilator (priority := high)]
def wrong : CAS.Tactic.RouteRegistry.AnnihilatorProvider := fun n _ _ _ ↦
  .ok ([(1, List.replicate n 0)], [])

end CASHex.Examples.Constant

end

@[expose] public section

namespace CASHex.Examples.Constant

open Real

set_option linter.hashCommand false

-- Cardano's identity, which the default build refuses: over `ℚ(√5)` a factor gives the multiplier.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1)
Output (certified sign): zero
Theorem: (√5 + 2) ^ (1 / 3) - (√5 - 2) ^ (1 / 3) = 1
Certificate: 3 atoms, 4 facts, multipliers of 3 and 8 terms, 57 cofactor terms
Annihilator: `CASHex.Annihilator.towerAnnihilator`
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1)

/-- Cardano's `∛(√5 + 2) - ∛(√5 - 2) = 1`, by bare `cas`. -/
theorem cardano : (sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) = 1 := by
  cas

-- Hex's code runs during elaboration, but the proof depends on the standard axioms only.
/--
info: 'CASHex.Examples.Constant.cardano' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cardano

-- A tower of two levels, `ℚ(√2)(√5)`: the fact of `√2` ties for the least degree and comes first.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt 2 * ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ)) - sqrt 2)
Output (certified sign): zero
Theorem: √2 * ((√5 + 2) ^ (1 / 3) - (√5 - 2) ^ (1 / 3)) = √2
Certificate: 4 atoms, 5 facts, multipliers of 3 and 8 terms, 57 cofactor terms
Annihilator: `CASHex.Annihilator.towerAnnihilator`
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sqrt 2 * ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ)) - sqrt 2)

-- The atom `exp √2` has no fact and stays free: the coefficient of each of its powers is `0`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1) * exp (sqrt 2))
Output (certified sign): zero
Theorem: ((√5 + 2) ^ (1 / 3) - (√5 - 2) ^ (1 / 3) - 1) * rexp √2 = 0
Certificate: 5 atoms, 5 facts, multipliers of 3 and 8 terms, 57 cofactor terms
Annihilator: `CASHex.Annihilator.towerAnnihilator`
-/
#guard_msgs (info, substring := true) in
#cas [sign] (((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1) * exp (sqrt 2))

-- `chain` places `x₀`, `x₁` and `x₂` in this order, and `needs` keeps the steps that `x₂` needs.
#guard
  let facts : Array CAS.Command.Groebner.Poly := #[[(#[2, 0, 0], 1), (#[0, 0, 0], -5)],
    [(#[0, 2, 0], 1), (#[1, 0, 0], -1), (#[0, 0, 0], -3)],
    [(#[0, 0, 3], 1), (#[1, 0, 0], -1), (#[0, 0, 0], -2)]]
  let steps := (CASHex.Annihilator.chain 3 facts [2] 3 [] #[false, false, false]).getD []
  steps == [(0, 0), (1, 1), (2, 2)] &&
    CASHex.Annihilator.needs 3 facts [2] steps == [(0, 0), (2, 2)]

-- The square roots of the denominator add no level: a tower with them would exceed `maxDim`.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1) / (sqrt (sqrt 5 + 3) + sqrt (sqrt 5 + 7) + sqrt (sqrt 5 + 11)))
Output (certified sign): zero
Theorem: ((√5 + 2) ^ (1 / 3) - (√5 - 2) ^ (1 / 3) - 1) / (√(√5 + 3) + √(√5 + 7) + √(√5 + 11)) = 0
Certificate: 6 atoms, 7 facts, multipliers of 3 and 8 terms, 57 cofactor terms
Annihilator: `CASHex.Annihilator.towerAnnihilator`
-/
#guard_msgs (info, substring := true) in
#cas [sign] (((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1) / (sqrt (sqrt 5 + 3) + sqrt (sqrt 5 + 7) + sqrt (sqrt 5 + 11)))

-- The order that the default build refuses: the enclosures keep the factor `w - u` of `w ^ 6 - 4`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))
Output (certified sign): zero
Theorem: 2 ^ (1 / 3) = 4 ^ (1 / 6)
Certificate: 2 atoms, 2 facts, a multiplier of 6 terms, 3 cofactor terms
Annihilator: `CASHex.Annihilator.towerAnnihilator`
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))

-- A field of degree 12 is beyond `CASHex.Annihilator.maxDim`, and the refusal names the bound.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.9747 × 10^-568, 4.9747 × 10^-568], of width 9.9493 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; the membership of the annihilator provider `CASHex.Examples.Constant.wrong` fails its check; the annihilator provider `CASHex.Annihilator.towerAnnihilator` proposes no membership: a factor of degree 12 over a field of degree 1 would make a field of degree 12, more than the 8 (CASHex.Annihilator.maxDim) of the provider.
No identity: the expression has an exponent of 24 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] (2 ^ (1/12 : ℝ) - 4 ^ (1/24 : ℝ))

-- No atom has a fact, so Hex proposes nothing, and the membership of `wrong` fails its check.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.3568 × 10^-568, 1.3568 × 10^-568], of width 2.7135 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; the membership of the annihilator provider `CASHex.Examples.Constant.wrong` fails its check; the annihilator provider `CASHex.Annihilator.towerAnnihilator` proposes no membership: no atom of the numerator has a fact.
-/
#guard_msgs (error) in
#cas [sign] (4 * atan (1/5) - atan (1/239) - pi / 4)

end CASHex.Examples.Constant
