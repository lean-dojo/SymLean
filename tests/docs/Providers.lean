/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/
import CAS

/-!
# Registered providers of the zero search

The zero search of closed constants (`CAS.Constant.Search.zero`) takes the relations between
logarithms of every provider registered under `relation`, and the memberships of the providers
registered under `annihilator`, highest priority first, and checks each one before it uses it
(`CAS/Tactic/RouteRegistry.lean`). The library registers the built-in enumeration under
`relation` and nothing under `annihilator`, so this file registers one relation provider and two
annihilator providers, which must stay out of the library; `tests/docs/run.sh` elaborates it
against the built library.

The relation provider proposes the vectors with entries `0` and `1`, at most 32: more than
`maxCandidates` of height 1, which the zero search takes first, since the provider runs before the
built-in enumeration. Only one is a relation, `∛(√5 + 2) ∛(√5 - 2) = 1` between Cardano's atoms.
The search drops the others by their enclosures before the cap, so Ramanujan's cube roots and
`log 6 = log 2 + log 3` get the answers of the default build (`CAS/Examples/Constant/Zero.lean`,
`CAS/Examples/Constant/Relations.lean`). Its vector of ones gives
`log 2 + log 3 + log 5 + log (1/30) = 0`, whose support 4 is above the enumeration's
`maxSupport = 3`, and where such a vector is false but inside the enclosures, the search refuses
`exp (1 + exp (-3000)) exp (-1) - 1` and `log 2 + log 3 + log 5 + log (1/30 + exp (-3000))`, which
are not `0`.

The annihilator provider `cubeRoot` is written by hand for one input: for the table
`u = (7 + 5 √2) ^ (1/3)`, `w = √2` (variables `0` and `1`), the facts `u ^ 3 - 5 w - 7` and
`w ^ 2 - 2` and the numerator `u ^ 2 - 2 u - 1`, which is `0` since `u = 1 + √2`, it proposes the
multiplier `M = u ^ 4 + 2 u ^ 3 + 5 u ^ 2 - 2 u + 1` and the cofactors `u ^ 3 + 5 w - 7` and `25`,
since `(u ^ 2 - 2 u - 1) M = u ^ 6 - 14 u ^ 3 - 1`, and for any other input the reason that it is
not this one. The provider `wrong`, which runs first, proposes the multiplier `1` without cofactors
for that input, which fails the check, the numerator itself, which has no certified sign, for any
other input with facts, and the reason `no facts` without facts. So the search proves
`u ^ 2 - 2 u - 1 = 0` with the second provider, which the default build refuses
(`CAS/Examples/Constant/Zero.lean`) and whose name the report gives, and it gives the reason of each
stage, with the name of each provider, when it refuses Cardano's `∛(√5 + 2) - ∛(√5 - 2) = 1`. The
membership is data, not a computation: the provider of `CASHex.Annihilator`, which the optional Hex
build registers, computes memberships by factoring over number fields and proves Cardano's.
-/

open CAS.Tactic.RouteRegistry

/-- The vectors with entries `0` and `1` other than `0`, at most 32 of them. -/
@[cas_route relation]
def ones : RelationProvider := fun logs ↦
  (List.range (min 32 (2 ^ logs.size - 1))).map fun m ↦
    (Array.range logs.size).map fun i ↦ if (m + 1).testBit i then 1 else 0

/-- Whether the input of an annihilator provider is the table `(7 + 5 √2) ^ (1/3)`, `√2` with their
root facts and the numerator `u ^ 2 - 2 u - 1`. -/
def cubeRootInput (n : ℕ) (facts : List (List (ℚ × List ℕ))) (h : List (ℚ × List ℕ)) : Bool :=
  n = 2 && facts.take 2 ==
      [[(1, [3, 0]), (-5, [0, 1]), (-7, [0, 0])], [(1, [0, 2]), (-2, [0, 0])]] &&
    h == [(1, [2, 0]), (-2, [1, 0]), (-1, [0, 0])]

/-- The membership of `u ^ 2 - 2 u - 1` for `u = (7 + 5 √2) ^ (1/3)` over the two root facts, and a
reason for any other input. -/
@[cas_route annihilator (priority := low)]
def cubeRoot : AnnihilatorProvider := fun n _ facts h ↦
  if cubeRootInput n facts h then
    .ok ([(1, [4, 0]), (2, [3, 0]), (5, [2, 0]), (-2, [1, 0]), (1, [0, 0])],
      [[(1, [3, 0]), (5, [0, 1]), (-7, [0, 0])], [(25, [0, 0])]] ++
        List.replicate (facts.length - 2) [])
  else .error "not the input of ∛(7 + 5 √2)"

/-- A wrong membership: the multiplier `1` for the input of `cubeRoot`, the numerator for any
other input with facts, and a reason without facts. -/
@[cas_route annihilator]
def wrong : AnnihilatorProvider := fun n _ facts h ↦
  if cubeRootInput n facts h then .ok ([(1, List.replicate n 0)], [])
  else if facts.isEmpty then .error "no facts"
  else .ok (h, [])

-- The registry checks the type of a provider against the kind it is registered under.
/-- error: a declaration of type `RelationProvider` is registered under the name `relation` -/
#guard_msgs (error) in
@[cas_route annihilator]
def misnamed : RelationProvider := fun _ ↦ []

-- The test provider runs next to the built-in enumeration.
/-- info: 2 -/
#guard_msgs in
run_meta do
  Lean.logInfo m!"{(← relationProviders).length}"

open Real

-- Once crowded out by a provider's many proposals: the false ones now go before the cap.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))
Output (certified sign): zero
Theorem: (2 ^ (1 / 3) - 1) ^ (1 / 3) = (1 / 9) ^ (1 / 3) - (2 / 9) ^ (1 / 3) + (4 / 9) ^ (1 / 3)
Certificate: 5 atoms, 7 facts, multipliers of 3, 3 and 9 terms, 39 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))

-- The same for the relations between logarithms.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log 6 - log 2 - log 3)
Output (certified sign): zero
Theorem: log 6 - log 2 = log 3
Certificate: 3 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log 6 - log 2 - log 3)

-- `wrong` fails its check, and the membership of `cubeRoot` proves what the default build refuses.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (((7 + 5 * sqrt 2) ^ (1/3 : ℝ)) ^ 2 - 2 * (7 + 5 * sqrt 2) ^ (1/3 : ℝ) - 1)
Output (certified sign): zero
Theorem: ((7 + 5 * √2) ^ (1 / 3)) ^ 2 - 2 * (7 + 5 * √2) ^ (1 / 3) = 1
Certificate: 2 atoms, 2 facts, a multiplier of 5 terms, 4 cofactor terms
Annihilator: `cubeRoot`
-/
#guard_msgs (info, substring := true) in
#cas [sign] (((7 + 5 * sqrt 2) ^ (1/3 : ℝ)) ^ 2 - 2 * (7 + 5 * sqrt 2) ^ (1/3 : ℝ) - 1)

-- Once a provider's failure hid the reasons of the earlier stages: each now gives its own.
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.8542 × 10^-567, 1.7186 × 10^-567], of width 3.5727 × 10^-567
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; the multiplier of the annihilator provider `wrong` has no certified sign; the annihilator provider `cubeRoot` proposes no membership: not the input of ∛(7 + 5 √2).
-/
#guard_msgs (error) in
#cas [sign] ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1)

-- A provider can go beyond the budget of the built-in enumeration: this relation has support 4.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log 2 + log 3 + log 5 + log (1/30))
Output (certified sign): zero
Theorem: log 2 + log 3 + log 5 + log (1 / 30) = 0
Certificate: 4 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log 2 + log 3 + log 5 + log (1/30))

-- A false relation inside the enclosures: its linear side does not reduce to `0`, so it is dropped.
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-3.6180 × 10^-568, 6.3314 × 10^-568], of width 9.9493 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; the annihilator provider `wrong` proposes no membership: no facts; the annihilator provider `cubeRoot` proposes no membership: not the input of ∛(7 + 5 √2).
-/
#guard_msgs (error) in
#cas [sign] (exp (1 + exp (-3000)) * exp (-1) - 1)

-- The same on the product side, for the false support-4 vector that only this provider proposes.
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-8.2308 × 10^-567, 9.4066 × 10^-567], of width 1.7638 × 10^-566
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; the annihilator provider `wrong` proposes no membership: no facts; the annihilator provider `cubeRoot` proposes no membership: not the input of ∛(7 + 5 √2).
-/
#guard_msgs (error) in
#cas [sign] (log 2 + log 3 + log 5 + log (1/30 + exp (-3000)))
