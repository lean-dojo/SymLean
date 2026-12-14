/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Certified zeros of closed constants

Tests of the zero search (`CAS.Constant.Search.zero`) through `#cas [sign]` and bare `cas`: chains
of conjugates over square and cube roots, relations between roots, zero numerators, quotients, the
checker on hand-written certificates, and the refusals of the search with their reasons. Each
command runs in the build inside `#guard_msgs`, which checks its report.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

public section

namespace CAS.Examples.Constant.Zero

open CAS CAS.Continuum CAS.Constant Real

/-! ## Zero answers -/

-- Showcase row 5, pinned whole: a denesting that needs a chain of two conjugates.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))
Output (certified sign): zero
Theorem: √(5 + 2 * √6) = √2 + √3
Certificate: 4 atoms, 5 facts, multipliers of 2 and 3 terms, 7 cofactor terms

[CAS.Command.details] More details
  [CAS.Command.computation] Certified zero search
    The sign search found no enclosure that excludes 0; the zero search reduced the numerator over the relations of the radicals, rational powers, exponentials and logarithms
    Guarantee: the kernel checked the relation of each root step, that the numerator, each canceled polynomial, each difference of the arguments of a congruence step and the proved side of each exp-log step, times its multiplier, lie in the ideal of the facts before them, and the sign of each multiplier
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified zero
        Proposition: √(5 + 2 * √6) = √2 + √3
        Validation: proof term checked by the kernel against this proposition
        Theorem: ZeroCert.eval_eq_zero
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sign] (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))

-- Real cube roots: `rpowRoot` steps, and a conjugate of degree 3.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 ^ (1/3 : ℝ) * 4 ^ (1/3 : ℝ) - 2)
Output (certified sign): zero
Theorem: 2 ^ (1 / 3) * 4 ^ (1 / 3) = 2
Certificate: 2 atoms, 2 facts, a multiplier of 3 terms, 2 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 ^ (1/3 : ℝ) * 4 ^ (1/3 : ℝ) - 2)

-- Showcase row 6: the relation search finds `∛(2/9) = ∛2 ∛(1/9)` and `∛(4/9) = ∛2 ^ 2 ∛(1/9)`.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))
Output (certified sign): zero
Theorem: (2 ^ (1 / 3) - 1) ^ (1 / 3) = (1 / 9) ^ (1 / 3) - (2 / 9) ^ (1 / 3) + (4 / 9) ^ (1 / 3)
Certificate: 5 atoms, 7 facts, multipliers of 3, 3 and 9 terms, 46 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))

-- The chain closes in this order of the atoms; it does not backtrack, and the reverse is refused.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (4 ^ (1/6 : ℝ) - 2 ^ (1/3 : ℝ))
Output (certified sign): zero
Theorem: 4 ^ (1 / 6) = 2 ^ (1 / 3)
Certificate: 2 atoms, 2 facts, a multiplier of 6 terms, 3 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (4 ^ (1/6 : ℝ) - 2 ^ (1/3 : ℝ))

-- Once refused by an early negative-base check: a zero numerator is `0` whatever its atom is.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((-8) ^ (1/3 : ℝ) - (-8) ^ (1/3 : ℝ))
Output (certified sign): zero
Theorem: (-8) ^ (1 / 3) = (-8) ^ (1 / 3)
Certificate: 1 atom, 0 facts, a multiplier of 1 term, 0 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((-8) ^ (1/3 : ℝ) - (-8) ^ (1/3 : ℝ))

-- The certificate carries a sign certificate of the divisor `π + 3`, which the quotient needs.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((pi^2 - 9) / (pi + 3) - (pi - 3))
Output (certified sign): zero
Theorem: (π ^ 2 - 9) / (π + 3) = π - 3
Certificate: 1 atom, 0 facts, a multiplier of 1 term, 0 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((pi^2 - 9) / (pi + 3) - (pi - 3))

-- A divisor that the facts prove `0` gives `0`, since `x / 0 = 0` in Lean.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 2 * sqrt 2 - 2) / (sqrt 2 * sqrt 2 - 2))
Output (certified sign): zero
Theorem: (√2 * √2 - 2) / (√2 * √2 - 2) = 0
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((sqrt 2 * sqrt 2 - 2) / (sqrt 2 * sqrt 2 - 2))

/-! ## In a proof -/

-- Showcase rows 5 and 6 as goals of bare `cas`.
example : √(5 + 2 * √6) = √2 + √3 := by cas

example : ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) ^ (1 / 3 : ℝ) =
    (1 / 9) ^ (1 / 3 : ℝ) - (2 / 9) ^ (1 / 3 : ℝ) + (4 / 9) ^ (1 / 3 : ℝ) := by
  cas

-- `≤` that holds with equality, by `le_of_eq`.
example : √2 * √8 ≤ 4 := by cas

-- A hypothesis in the context does not stop the route from proving the goal.
example (_h : π < 3) : √2 * √8 = 4 := by cas

-- An equation whose sides the sign search separates is refuted.
/-- error: this goal is false: cas proved
  rexp (π * √163) < 640320 ^ 3 + 744 -/
#guard_msgs (error) in
example : exp (π * √163) = 640320 ^ 3 + 744 := by cas

-- A zero refutes `<` and `≠`.
/-- error: this goal is false: cas proved
  √2 * √8 = 4 -/
#guard_msgs (error) in
example : √2 * √8 < 4 := by cas

/-- error: this goal is false: cas proved
  √2 * √8 = 4 -/
#guard_msgs (error) in
example : √2 * √8 ≠ 4 := by cas

/-! ## Certificates by hand

The checker (`ZeroCert.check`) accepts a correct certificate and rejects each corrupted part: a
cofactor, the sign certificate of a step, the sign of a multiplier and a congruence step. -/

/-- A zero certificate of `√2 · √2 - 2`: the atom `√2`, the fact `(√2) ^ 2 - 2` of the step
`sqrtSq` with a sign certificate of the radicand `2`, and the membership `h = 1 · ((√2) ^ 2 - 2)`
of the numerator `h = (√2) ^ 2 - 2`, with the multiplier `1`. -/
def sqrtTwo : ZeroCert where
  table := [.sqrt (.nat 2)]
  steps := [(.sqrtSq 0 ⟨ladder 0, 1, 3⟩, [])]
  sides := []
  target := ⟨1, [(1, [0])], none, [[(1, [0])]]⟩

/-- `√2 · √2 - 2`, as a checked expression. -/
abbrev sqrtTwoExpr : Verified.Expr (Fin 0) := .sub (.mul (.sqrt (.nat 2)) (.sqrt (.nat 2))) (.nat 2)

-- A correct certificate checks, and proves the zero.
example : sqrtTwoExpr.eval Fin.elim0 = 0 := ZeroCert.eval_eq_zero (c := sqrtTwo) (by decide +kernel)

-- With the cofactor `2` instead of `1`, the combination does not hold and the check fails.
example : { sqrtTwo with target := ⟨1, [(1, [0])], none, [[(2, [0])]]⟩ }.check sqrtTwoExpr =
    false := by
  decide +kernel

-- With bounds `[3, 4]` for the radicand `2`, the sign certificate of the step fails.
example : { sqrtTwo with steps := [(.sqrtSq 0 ⟨ladder 0, 3, 4⟩, [])] }.check sqrtTwoExpr =
    false := by
  decide +kernel

-- A membership of a power of the numerator, here `h ^ 2`, checks too.
example : sqrtTwoExpr.eval Fin.elim0 = 0 := ZeroCert.eval_eq_zero
  (c := { sqrtTwo with target := ⟨2, [(1, [0])], none, [[(1, [2]), (-2, [0])]]⟩ })
  (by decide +kernel)

/-- The membership `h · u = u · ((√2) ^ 2 - 2)` of `sqrtTwo` with the multiplier `u = √2`, whose
sign `positive` is checked at round 0. -/
def signedTarget (positive : Bool) : Membership :=
  ⟨1, [(1, [1])], some ⟨ladder 0, positive⟩, [[(1, [1])]]⟩

-- A multiplier with a certified sign checks.
example : sqrtTwoExpr.eval Fin.elim0 = 0 :=
  ZeroCert.eval_eq_zero (c := { sqrtTwo with target := signedTarget true }) (by decide +kernel)

-- The multiplier `√2` is positive, so the claim that it is negative fails.
example : { sqrtTwo with target := signedTarget false }.check sqrtTwoExpr = false := by
  decide +kernel

/-- A zero certificate of `exp (√2 · √2) - exp 2` with a `congr` step: the atoms
`exp (√2 · √2)`, `exp 2` and `√2`, the fact of `sqrtSq` for `√2`, and `exp (√2 · √2) = exp 2`
from the membership of the difference `u₂ ^ 2 - 2` of the arguments over that fact. -/
def expCongr (cofactor : ℚ) : ZeroCert where
  table := [.exp (.mul (.sqrt (.nat 2)) (.sqrt (.nat 2))), .exp (.nat 2), .sqrt (.nat 2)]
  steps := [(.sqrtSq 2 ⟨ladder 0, 1, 3⟩, []),
    (.congr 0 1 [⟨1, [(1, [0, 0, 0])], none, [[(cofactor, [0, 0, 0])]]⟩], [])]
  sides := []
  target := ⟨1, [(1, [0, 0, 0])], none, [[], [(1, [0, 0, 0])]]⟩

/-- `exp (√2 · √2) - exp 2`, as a checked expression. -/
abbrev expCongrExpr : Verified.Expr (Fin 0) :=
  .sub (.exp (.mul (.sqrt (.nat 2)) (.sqrt (.nat 2)))) (.exp (.nat 2))

-- A `congr` step from a membership of the difference of the arguments checks.
example : expCongrExpr.eval Fin.elim0 = 0 :=
  ZeroCert.eval_eq_zero (c := expCongr 1) (by decide +kernel)

-- With the cofactor `2`, the membership of the arguments fails, and so does the check.
example : (expCongr 2).check expCongrExpr = false := by
  decide +kernel

/-! ## Refusals -/

-- Once a raw recursion error of the kernel: a certificate of 3481 terms is not given to it.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-2.7135 × 10^-567, 7.6881 × 10^-568], of width 3.4823 × 10^-567
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the certificate found has 3481 terms, more than the 400 (Search.maxTerms) that the search gives the kernel.
No identity: a node may build a polynomial of more than 12 terms (Search.deepExpansion, Search.maxIdentityExpansion), which the identity path does not normalize.
-/
#guard_msgs (error) in
#cas [sign] (2 * (sqrt 6 + sqrt 10 + sqrt 14 + sqrt 15 + sqrt 21 + sqrt 35) + 17 -
  (sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 2)

-- Cardano's identity needs an elimination over `ℚ(√5)`, which `CASHex` adds; here it is refused.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.8542 × 10^-567, 1.7186 × 10^-567], of width 3.5727 × 10^-567
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] ((sqrt 5 + 2) ^ (1/3 : ℝ) - (sqrt 5 - 2) ^ (1/3 : ℝ) - 1)

-- The reverse order: after `2 ^ (1/3)`, the remainder `2 - (4 ^ (1/6)) ^ 3` has no linear atom.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.1759 × 10^-567, 1.1759 × 10^-567], of width 2.3517 × 10^-567
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))

-- Once 47 s before its refusal: a root of degree above `Search.maxDegree` now stops the search.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.9747 × 10^-568, 4.9747 × 10^-568], of width 9.9493 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the expression has an exponent of 2000 (Search.exponent), more than the 120 (Search.maxDegree) that the search gives the kernel.
No identity: the expression has an exponent of 2000 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] (2 ^ (1/1000 : ℝ) - 4 ^ (1/2000 : ℝ))

end CAS.Examples.Constant.Zero
