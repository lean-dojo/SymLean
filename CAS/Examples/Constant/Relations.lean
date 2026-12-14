/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Zeros from the functional equations of `exp` and `log`

The zero search proves relations `∑ kᵢ xᵢ = 0` between the arguments `x` of the exponentials of the
table, where `log a` is `exp (log a) = a`, `a ^ b` is `exp (log a * b)` and `e` is `exp 1`, by
proving one side and adding the other with the step `expLog` (`CAS.Constant.Search.expSteps`,
`CAS.Constant.linearSide_eq_zero_iff`). The tests take each side, relations that need root facts,
cancel steps or a retry, the checker on hand-written `expLog` steps, and the refusals of a value
near `0`, of a relation above the height of the search and of Machin's formula. Each command runs
in the build inside `#guard_msgs`, which checks its report.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

public section

namespace CAS.Examples.Constant.Relations

open CAS CAS.Continuum CAS.Constant Real

/-! ## Zeros -/

-- Showcase row 7: the product side `(1 + √2) (√2 - 1) = 1`, over the root fact of `√2`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (1 + sqrt 2) + log (sqrt 2 - 1))
Output (certified sign): zero
Theorem: log (1 + √2) + log (√2 - 1) = 0
Certificate: 3 atoms, 2 facts, multipliers of 1 and 1 term, 2 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log (1 + sqrt 2) + log (sqrt 2 - 1))

-- The side `(√2 + √3) ^ 2 = 5 + 2√6` needs a cancel step of its own, before the `expLog` step.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (2 * log (sqrt 2 + sqrt 3) - log (5 + 2 * sqrt 6))
Output (certified sign): zero
Theorem: 2 * log (√2 + √3) = log (5 + 2 * √6)
Certificate: 5 atoms, 5 facts, multipliers of 2, 2 and 1 term, 11 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (2 * log (sqrt 2 + sqrt 3) - log (5 + 2 * sqrt 6))

-- Showcase row 8: the linear side `2 √3 = √12` gives the product side of the exponentials.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (sqrt 3) ^ 2 - exp (sqrt 12))
Output (certified sign): zero
Theorem: rexp √3 ^ 2 = rexp √12
Certificate: 4 atoms, 3 facts, multipliers of 2 and 1 term, 3 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp (sqrt 3) ^ 2 - exp (sqrt 12))

-- Logarithms of rationals; tests/docs/Providers.lean checks that a provider keeps this answer.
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

-- One relation between an exponential and two logarithms, pairs of both kinds.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (log 2 + log 3) - 6)
Output (certified sign): zero
Theorem: rexp (log 2 + log 3) = 6
Certificate: 3 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp (log 2 + log 3) - 6)

-- Nested real powers with irrational exponents, each `exp (log a * b)`, with `log a` added.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 2 ^ sqrt 2) ^ sqrt 2 - 2)
Output (certified sign): zero
Theorem: (√2 ^ √2) ^ √2 = 2
Certificate: 5 atoms, 3 facts, multipliers of 1, 1 and 1 term, 4 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((sqrt 2 ^ sqrt 2) ^ sqrt 2 - 2)

-- `exp (π e) = exp π ^ e` needs `log (exp π) = π` first; the failed proposal is retried after it.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (pi * E) - exp pi ^ E)
Output (certified sign): zero
Theorem: rexp (π * rexp 1) = rexp π ^ rexp 1
Certificate: 6 atoms, 2 facts, multipliers of 1, 1 and 1 term, 2 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp (pi * E) - exp pi ^ E)

-- The product side `exp (log 2 / 2) ^ 2 = 2` then enters a chain with the root fact of `√2`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (log 2 / 2) - sqrt 2)
Output (certified sign): zero
Theorem: rexp (log 2 / 2) = √2
Certificate: 3 atoms, 2 facts, multipliers of 1 and 2 terms, 2 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp (log 2 / 2) - sqrt 2)

-- An exponent that is `0` but no literal: a relation of one entry, not the rewrite `b ^ 0 = 1`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (pi ^ (sqrt 2 * sqrt 2 - 2) - 1)
Output (certified sign): zero
Theorem: π ^ (√2 * √2 - 2) = 1
Certificate: 4 atoms, 2 facts, multipliers of 1 and 1 term, 2 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (pi ^ (sqrt 2 * sqrt 2 - 2) - 1)

/-! ## Certificates by hand

The checker (`ZeroCert.check`) accepts a correct `expLog` step and rejects the pair of `log a` for a
negative `a` and a step whose sides are swapped. -/

/-- A zero certificate of `exp (log a) - a` with one `expLog` step, given the certificate `c` of
the sign of `a`: the atoms `exp (log a)` and `log a` have the pairs `(log a, exp (log a))` and
`(log a, a)`, the membership with the multiplier `1` and no facts proves the linear side
`log a - log a`, and for `toProduct` the step adds the product side `exp (log a) - a`, which is
the numerator. -/
def expOfLog (a : Verified.Expr (Fin 0)) (c : SignCert) (toProduct : Bool) : ZeroCert where
  table := [.exp (.log a), .log a]
  steps := [(.expLog [(0, 1, none), (1, -1, some c)] toProduct ⟨1, [(1, [0, 0])], none, []⟩, [])]
  sides := []
  target := ⟨1, [(1, [0, 0])], none, [[(1, [0, 0])]]⟩

/-- `exp (log a) - a`, as a checked expression. -/
abbrev expOfLogExpr (a : Verified.Expr (Fin 0)) : Verified.Expr (Fin 0) := .sub (.exp (.log a)) a

-- A correct certificate checks, and proves `exp (log 2) = 2`.
example : (expOfLogExpr (.nat 2)).eval Fin.elim0 = 0 :=
  ZeroCert.eval_eq_zero (c := expOfLog (.nat 2) ⟨ladder 0, 1, 3⟩ true) (by decide +kernel)

-- The pair of `log (-2)` needs `-2` positive; its certificate encloses `-2`, so the check fails.
example : (expOfLog (.int (-2)) ⟨ladder 0, -3, -1⟩ true).check (expOfLogExpr (.int (-2))) =
    false := by
  decide +kernel

-- With `toProduct` flipped, the membership has to prove the product side, and the check fails.
example : (expOfLog (.nat 2) ⟨ladder 0, 1, 3⟩ false).check (expOfLogExpr (.nat 2)) = false := by
  decide +kernel

/-! ## Refusals -/

-- A true relation among some atoms does not make the value `0`: `exp (-10000)` is left over.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.8842 × 10^-567, 5.2008 × 10^-567], of width 1.0085 × 10^-566
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (log 9 - 2 * log 3 + exp (-10000))

-- A relation of height 64 is beyond the height `Search.maxHeight = 4` of the relation search.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-9.2619 × 10^-566, 9.2619 × 10^-566], of width 1.8524 × 10^-565
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (log 18446744073709551616 - 64 * log 2)

-- Machin's formula needs a relation between arctangents, which the search does not have.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.3568 × 10^-568, 1.3568 × 10^-568], of width 2.7135 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (4 * atan (1/5) - atan (1/239) - pi / 4)

end CAS.Examples.Constant.Relations
