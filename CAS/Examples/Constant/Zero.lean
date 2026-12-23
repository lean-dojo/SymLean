/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS
public meta import CAS.Constant.Search.Zero

/-!
# Certified zeros of closed constants

Tests of the zero search (`CAS.Constant.Search.zero`) through `#cas [sign]` and bare `cas`: chains
of conjugates over square and cube roots, every order of the terms, relations between roots, zero
numerators, quotients, the checker on hand-written certificates, and the refusals of the search with
their reasons. Each command runs in the build inside `#guard_msgs`, which checks its report.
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
Certificate: 5 atoms, 7 facts, multipliers of 3, 3 and 9 terms, 39 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((2^(1/3 : ℝ) - 1)^(1/3 : ℝ) - ((1/9)^(1/3 : ℝ) - (2/9)^(1/3 : ℝ) + (4/9)^(1/3 : ℝ)))

-- One root with two exponents: a conjugate for the root `4 ^ (1/6)` gives `0`.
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

-- Once refused in this order: the atom table is now the same for both, and so is the certificate.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))
Output (certified sign): zero
Theorem: 2 ^ (1 / 3) = 4 ^ (1 / 6)
Certificate: 2 atoms, 2 facts, a multiplier of 6 terms, 3 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 ^ (1/3 : ℝ) - 4 ^ (1/6 : ℝ))

-- The certificate of 3521 terms over the root facts alone is too large; the relations
-- `√6 = √2 √3`, … give a small one.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 * (sqrt 6 + sqrt 10 + sqrt 14 + sqrt 15 + sqrt 21 + sqrt 35) + 17 -
  (sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 2)
Output (certified sign): zero
Theorem: 2 * (√6 + √10 + √14 + √15 + √21 + √35) + 17 = (√2 + √3 + √5 + √7) ^ 2
Certificate: 10 atoms, 16 facts, multipliers of 2, 2, 2, 2, 2, 2 and 1 term, 28 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 * (sqrt 6 + sqrt 10 + sqrt 14 + sqrt 15 + sqrt 21 + sqrt 35) + 17 -
  (sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 2)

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

/-! ## Every order of the terms

`everyOrder` runs the zero search on the sum of a list of terms in each order of the list, which has
to find the same certificate every time. The lists are equal roots with different exponents, in
pairs whose degrees divide each other or not, negative exponents, a product of roots, and logarithms
and exponentials of such roots. -/

/-- Runs the zero search on the sum of `terms` in every order, and fails on an order in which it
finds no certificate or another one than for the first order. -/
meta def everyOrder (terms : List (Verified.Expr (Fin 0))) : Lean.CoreM Unit := do
  let mut first : Option ZeroCert := none
  for order in terms.permutations do
    match ← Lean.withCurrHeartbeats (Search.zero (Verified.Expr.addList order) 2048) with
    | .error reason => throwError "no certificate for the order {repr order}: {reason}"
    | .ok c =>
      unless c = first.getD c do throwError "another certificate for the order {repr order}"
      first := some c

/-- The real power `a ^ (p / q)`. -/
meta def root (a : ℕ) (p : ℤ) (q : ℕ) : Verified.Expr (Fin 0) := .rpow (.nat a) (.rat p q)

-- Two roots of degrees `3` and `6`, and of degrees `6` and `9`, where neither divides the other.
run_meta everyOrder [root 2 1 3, .neg (root 4 1 6)]
run_meta everyOrder [root 4 1 6, .neg (root 8 1 9)]

-- Two such pairs in one sum, with square roots and with negative exponents.
run_meta everyOrder [.sqrt (.nat 2), root 2 1 3, .neg (root 4 1 6), .neg (root 4 1 4)]
run_meta everyOrder [root 2 (-1) 3, .neg (root 4 (-1) 6), root 3 (-1) 2, .neg (root 9 (-1) 4)]

-- A product of roots, and Ramanujan's identity, which needs relations between the roots.
run_meta everyOrder [.mul (.sqrt (.nat 2)) (root 2 1 3), .neg (root 2 5 6)]
run_meta everyOrder [.rpow (.sub (root 2 1 3) (.nat 1)) (.rat 1 3),
  .neg (.rpow (.rat 1 9) (.rat 1 3)), .rpow (.rat 2 9) (.rat 1 3),
  .neg (.rpow (.rat 4 9) (.rat 1 3))]

-- The same roots inside logarithms and exponentials.
run_meta everyOrder [.log (root 2 1 3), .neg (.log (root 4 1 6)), .log (.nat 6),
  .neg (.add (.log (.nat 2)) (.log (.nat 3)))]
run_meta everyOrder [.exp (root 2 1 3), .neg (.exp (root 4 1 6))]

/-! ## Powers of sums -/

-- The kernel computes the 276 terms of `(x + y + z) ^ 22` within its recursion limit: it multiplies
-- up from the 11th power, whose square has 6084 products of terms.
example : (Verified.Expr.Alg.mvPowPoly (Polynomial.Sparse.ofTerms
    [(1, [1, 0, 0]), (1, [0, 1, 0]), (1, [0, 0, 1])] : Verified.Expr.Alg.MvPoly 3) 22).length =
    276 := by
  decide +kernel

/-! ## Large exponents

Powers of one term take the step `power`, which raises the relation of a root to a power, and roots
of a large degree take the step `root`, `p = s` from `p ^ k = s ^ k` for positive `p` and `s`. -/

-- `u ^ 1000 = 2 ^ 500` in one step from `u ^ 2 = 2`, and an odd power with a remainder.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt 2 ^ 1000 - 2 ^ 500)
Output (certified sign): zero
Theorem: √2 ^ 1000 = 2 ^ 500
Certificate: 1 atom, 2 facts, a multiplier of 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sqrt 2 ^ 1000 - 2 ^ 500)

/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt 2 ^ 10000 * sqrt 2 - 2 ^ 5000 * sqrt 2)
Output (certified sign): zero
Theorem: √2 ^ 10000 * √2 = 2 ^ 5000 * √2
Certificate: 1 atom, 2 facts, a multiplier of 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sqrt 2 ^ 10000 * sqrt 2 - 2 ^ 5000 * sqrt 2)

-- The relation of a root of degree 10000, the largest that the search takes.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((2 ^ (1/10000 : ℝ)) ^ 10000 - 2)
Output (certified sign): zero
Theorem: (2 ^ (1 / 10000)) ^ 10000 = 2
Certificate: 1 atom, 1 fact, a multiplier of 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((2 ^ (1/10000 : ℝ)) ^ 10000 - 2)

-- Once 24 s in the kernel with a conjugate of 300 terms.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (4 ^ (1/300 : ℝ) - 2 ^ (1/150 : ℝ))
Output (certified sign): zero
Theorem: 4 ^ (1 / 300) = 2 ^ (1 / 150)
Certificate: 2 atoms, 3 facts, multipliers of 1 and 1 term, 4 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (4 ^ (1/300 : ℝ) - 2 ^ (1/150 : ℝ))

-- Once refused after 47 s, and later for its exponent.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 ^ (1/1000 : ℝ) - 4 ^ (1/2000 : ℝ))
Output (certified sign): zero
Theorem: 2 ^ (1 / 1000) = 4 ^ (1 / 2000)
Certificate: 2 atoms, 3 facts, multipliers of 1 and 1 term, 4 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 ^ (1/1000 : ℝ) - 4 ^ (1/2000 : ℝ))

-- Roots of large degrees where neither divides the other, and a product of two such roots.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (4 ^ (1/6000 : ℝ) - 8 ^ (1/9000 : ℝ))
Output (certified sign): zero
Theorem: 4 ^ (1 / 6000) = 8 ^ (1 / 9000)
Certificate: 2 atoms, 3 facts, multipliers of 2 and 1 term, 6 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (4 ^ (1/6000 : ℝ) - 8 ^ (1/9000 : ℝ))

/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 ^ (1/1000 : ℝ) * 2 ^ (999/1000 : ℝ) - 2)
Output (certified sign): zero
Theorem: 2 ^ (1 / 1000) * 2 ^ (999 / 1000) = 2
Certificate: 2 atoms, 3 facts, multipliers of 1 and 1 term, 3 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 ^ (1/1000 : ℝ) * 2 ^ (999/1000 : ℝ) - 2)

-- Every order of the terms with such roots.
run_meta everyOrder [root 4 1 6000, .neg (root 8 1 9000)]
run_meta everyOrder [.mul (root 2 1 1000) (root 3 1 1000), .neg (root 6 1 1000)]

/-! ## In a proof -/

example : √2 ^ 1000 = 2 ^ 500 := by cas

-- Both orders of the root with two exponents, as goals of bare `cas`.
example : (4 : ℝ) ^ (1 / 6 : ℝ) = 2 ^ (1 / 3 : ℝ) := by cas

example : (2 : ℝ) ^ (1 / 3 : ℝ) = 4 ^ (1 / 6 : ℝ) := by cas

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

/-- A zero certificate of `√2 ^ (2 t) - 2 ^ t` with a `power` step from the fact of `√2`. -/
def sqrtPower (t : ℕ) : ZeroCert where
  table := [.sqrt (.nat 2)]
  steps := [(.sqrtSq 0 ⟨ladder 0, 1, 3⟩, []), (.power 0 t, [])]
  sides := []
  target := ⟨1, [(1, [0])], none, [[], [(1, [0])]]⟩

/-- `√2 ^ 1000000 - 2 ^ 500000`, as a checked expression. -/
abbrev sqrtPowerExpr : Verified.Expr (Fin 0) :=
  .sub (.pow (.sqrt (.nat 2)) 1000000) (.pow (.nat 2) 500000)

-- The kernel checks the exponent `1000000` too, above the bound `Search.maxDegree` of the search.
example : sqrtPowerExpr.eval Fin.elim0 = 0 :=
  ZeroCert.eval_eq_zero (c := sqrtPower 500000) (by decide +kernel)

-- The power `499999` of the relation is another polynomial, and the check fails.
example : (sqrtPower 499999).check sqrtPowerExpr = false := by
  decide +kernel

/-- A zero certificate of `√2 · √2 - 2` with a `root` step: `p = s` for the given `p` and `s` from
`p ^ 2 = s ^ 2`, whose difference has the given cofactor over the fact of `√2`. -/
def rootStep (p s : Terms) (cofactor : ℚ) : ZeroCert where
  table := [.sqrt (.nat 2)]
  steps := [(.sqrtSq 0 ⟨ladder 0, 1, 3⟩, []),
    (.root p s 2 (ladder 0) ⟨1, [(1, [0])], none, [[(cofactor, [2]), (2 * cofactor, [0])]]⟩, [])]
  sides := []
  target := ⟨1, [(1, [0])], none, [[], [(1, [0])]]⟩

-- `(√2) ^ 2 = 2` from the squares `(√2) ^ 4 = 4`, since both sides are positive.
example : sqrtTwoExpr.eval Fin.elim0 = 0 :=
  ZeroCert.eval_eq_zero (c := rootStep [(1, [2])] [(2, [0])] 1) (by decide +kernel)

-- `(√2) ^ 2` and `-2` have equal squares, but `-2` is not positive, so the step gives no fact.
example : runSteps [.sqrt (.nat 2)] (rootStep [(1, [2])] [(-2, [0])] 1).steps [] = none := by
  decide +kernel

/-! ## Refusals -/

-- A certificate of 440 terms, above `Search.maxTerms`, is not given to the kernel.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-6.2186 × 10^-548, 9.1336 × 10^-548], of width 1.5353 × 10^-547
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the certificate found has 440 terms, more than the 400 (Search.maxTerms) that the search gives the kernel.
No identity: the expression has an exponent of 40 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] ((sqrt 2 + sqrt 3) ^ 40 - (5 + 2 * sqrt 2 * sqrt 3) ^ 20)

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

-- `u ^ 2 - 2 u - 1` for `u = ∛(7 + 5 √2) = 1 + √2`: three degrees of `u` occur, so no conjugate
-- removes it. A provider can prove it (`tests/docs/Providers.lean`).
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.8361 × 10^-566, 1.8452 × 10^-566], of width 3.6813 × 10^-566
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (((7 + 5 * sqrt 2) ^ (1/3 : ℝ)) ^ 2 - 2 * (7 + 5 * sqrt 2) ^ (1/3 : ℝ) - 1)

-- An exponent above `Search.maxDegree` stops the search before it starts.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.0702 × 10^-568, 4.0702 × 10^-568], of width 8.1404 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the expression has an exponent of 20000 (Search.exponent), more than the 10000 (Search.maxDegree) that the search takes.
No identity: the expression has an exponent of 20000 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] (2 ^ (1/10000 : ℝ) - 4 ^ (1/20000 : ℝ))

-- A sum to a power above `Search.maxSumDegree`, whose many terms would take the kernel over a
-- minute.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-6.7157 × 10^-491, 1.2308 × 10^-490], of width 1.9023 × 10^-490
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the expression has a sum to the power 200 (Search.sumExponent), more than the 120 (Search.maxSumDegree) that the search gives the kernel.
No identity: the expression has an exponent of 200 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] ((1 + sqrt 2) ^ 200 - (3 + 2 * sqrt 2) ^ 100)

end CAS.Examples.Constant.Zero
