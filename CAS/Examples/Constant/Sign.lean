/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Certified signs of closed constants

Tests of `#cas [sign] e` and of the sign route of bare `cas`: the showcase rows, the precision
ladder, real powers, the relations `<`, `≤`, `>`, `≥` and `≠` with their refutations, literal
integer powers, the contexts in which `cas` must not refute, and the refusals with their messages.
Each command runs in the build inside `#guard_msgs`, which checks its report.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

public section

namespace CAS.Examples.Constant.Sign

open CAS CAS.Continuum CAS.Constant Real

/-! ## The showcase rows

The four signs of the showcase, with the inputs that `tests/constants/measure.py` times. The first
report is pinned whole, so a change to its evidence or guarantee lines shows. -/

set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (pi * sqrt 163) - (640320^3 + 744))
Output (certified sign): negative
Theorem: rexp (π * √163) < 640320 ^ 3 + 744
Certified enclosure (118 bits): -7.5004 × 10^-13 ≤ rexp (π * √163) - (640320 ^ 3 + 744) ≤ -7.4986 × 10^-13

[CAS.Command.details] More details
  [CAS.Command.computation] Certified sign search
    Round 1 of the precision ladder: 118 bits, 60 series terms, 106 logarithm terms
    Guarantee: the kernel checked that the enclosure at this precision lies between the printed bounds, which exclude 0
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified sign
        Proposition: rexp (π * √163) < 640320 ^ 3 + 744
        Validation: proof term checked by the kernel against this proposition
        Theorem: SignCert.neg
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))

set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (pi - log (640320^3 + 744) / sqrt 163)
Output (certified sign): negative
Theorem: π < log (640320 ^ 3 + 744) / √163
Certified enclosure (118 bits): -2.2386 × 10^-31 ≤ π - log (640320 ^ 3 + 744) / √163 ≤ -2.2360 × 10^-31

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (pi - log (640320^3 + 744) / sqrt 163)

/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp pi - pi - 20)
Output (certified sign): negative
Theorem: rexp π - π < 20
Certified enclosure (59 bits): -0.00090003 ≤ rexp π - π - 20 ≤ -0.00090002

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp pi - pi - 20)

/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp pi - pi ^ E)
Output (certified sign): positive
Theorem: π ^ rexp 1 < rexp π
Certified enclosure (59 bits): 0.68153 ≤ rexp π - π ^ rexp 1 ≤ 0.68154

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp pi - pi ^ E)

-- The same rows as goals of bare `cas`, whose proofs are theorems about Mathlib's functions.
example : exp (π * √163) < 640320 ^ 3 + 744 := by cas

example : π < log (640320 ^ 3 + 744) / √163 := by cas

example : exp π - π < 20 := by cas

example : π ^ exp 1 < exp π := by cas

/-! ## The precision ladder -/

-- A decimal literal is read as the exact rational it writes, which the theorem states.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sin 1 - 0.8414709848)
Output (certified sign): positive
Theorem: 1051838731 / 1250000000 < sin 1
Certified enclosure (59 bits): 7.8965 × 10^-12 ≤ sin 1 - 1051838731 / 1250000000 ≤ 7.8966 × 10^-12

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sin 1 - 0.8414709848)

-- A round without an enclosure goes on to the next: at 59 bits the argument has no sign.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (sqrt (1 + 1/10^30) - 1))
Output (certified sign): negative
Theorem: log (√(1 + 1 / 10 ^ 30) - 1) < 0
Certified enclosure (118 bits): -69.771 ≤ log (√(1 + 1 / 10 ^ 30) - 1) ≤ -69.770

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log (sqrt (1 + 1/10^30) - 1))

/-! ## The recursion depth of the kernel check

`Command.Digits.withSeriesRecDepth` raises `maxRecDepth` around the kernel check, since FloatLib's
exponential sums its series by a recursion whose depth grows with the series degree. -/

-- The sign needs 944 bits, with 480 series terms, past the 400 that the default depth checks.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (1/10^100) - (1 + 1/10^100))
Output (certified sign): positive
Theorem: 1 + 1 / 10 ^ 100 < rexp (1 / 10 ^ 100)
Certified enclosure (944 bits): 4.9999 × 10^-201 ≤ rexp (1 / 10 ^ 100) - (1 + 1 / 10 ^ 100) ≤ 5.0001 × 10^-201

[CAS.Command.details] More details
  [CAS.Command.computation] Certified sign search
    Round 4 of the precision ladder: 944 bits, 480 series terms, 848 logarithm terms
    Guarantee: the kernel checked that the enclosure at this precision lies between the printed bounds, which exclude 0
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified sign
        Proposition: 1 + 1 / 10 ^ 100 < rexp (1 / 10 ^ 100)
        Validation: proof term checked by the kernel against this proposition
        Theorem: SignCert.pos
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sign] (exp (1/10^100) - (1 + 1/10^100))

/-! ## Real powers

The search encloses `a ^ b` as `exp (log a * b)` (`CAS.Constant.expLog`), and the certificate
checks that every base is positive (`CAS.Constant.basesPositive`). -/

-- The checker itself rejects a negative base, whatever certificate the search proposes.
example : basesPositive (ladder 0) (.rpow (.neg (.nat 2)) .pi) = false := by decide +kernel

-- A negative base with a real exponent is refused, and the message gives its value in Mathlib.
/--
error: sign: no enclosure within cas.constant.maxBits = 2048 bits, up to the round of 1888 bits
A logarithm or a real power has an argument or a base not certified positive, or a divisor is not certified nonzero.
No zero certificate: Real.rpow of a negative base is exp (log |x| * y) * cos (π * y) (Real.rpow_def_of_neg), which the search does not use; write -(8 ^ (1/3)) for the real cube root of -8.
-/
#guard_msgs (error) in
#cas [sign] ((-2) ^ pi)

-- This used to hang in the sign search of `π ^ e - π ^ e`; its zero numerator now answers it.
example : π ^ exp 1 ≤ π ^ exp 1 := by cas

/-! ## Goals of bare `cas`

`≤`, `≥`, `>`, `≠` and `¬ (a = b)` between closed terms, each from a sign by its own lemma, and
goals with literal integer powers. -/

example : π ≤ 355 / 113 := by cas

example : exp 1 ≥ 2 := by cas

example : exp π > 23 := by cas

example : exp π ≠ 23 := by cas

example : π ≠ 355 / 113 := by cas

example : ¬ (π = 3) := by cas

-- Local definitions are unfolded before the two sides are read.
example : let x := π; x < 4 := by intro x; cas

-- The route does not read casts, so it must leave these goals to later routes of `cas`.
example : ((2 : ℕ) : ℝ) < π := by cas

example : ((355 / 113 : ℚ) : ℝ) > π := by cas

-- This once ran past 240 s; the route now declines it at once, and a later route proves it.
example : 0 < exp (exp 20) := by cas

-- A literal integer power, which the reification writes `1 / 2 ^ 53`, in a rational goal.
example : (2 : ℝ) ^ (-53 : ℤ) < 1 := by cas

-- A zero with the same power: the bridge proves that `2 ^ (-53 : ℤ)` is its reification.
example : exp (log (1 + (2 : ℝ) ^ (-53 : ℤ))) = 1 + 2 ^ (-53 : ℤ) := by cas

/-! ## Refutations

A sign that contradicts the goal makes `cas` fail with "this goal is false", but only under the
standard order of `ℝ` and when every local is a local definition. -/

-- A false `<` is refuted with the statement that `cas` proved.
/--
error: this goal is false: cas proved
  rexp (π * √163) < 640320 ^ 3 + 744
-/
#guard_msgs (error) in
example : 640320 ^ 3 + 744 < exp (π * √163) := by cas

-- A false `≤` too, by `not_le_of_gt`.
/--
error: this goal is false: cas proved
  3 < π
-/
#guard_msgs (error) in
example : π ≤ 3 := by cas

-- Once wrongly refuted: a hypothesis can prove the goal, and here `arithmetic` does.
example (h : π < 3) : π < 3 := by cas

-- Once wrongly refuted: a local that is not a Prop can prove the goal too.
/-- error: cas could not -/
#guard_msgs (error, substring := true) in
example (h : PLift (π < 3)) : π < 3 := by cas

-- Once wrongly refuted: under this order instance the goal says `3 < π`, which is true.
/-- error: cas could not -/
#guard_msgs (error, substring := true) in
example : @LT.lt ℝ ⟨fun a b ↦ b < a⟩ π 3 := by cas

/-! ## Refusals -/

-- A value closer to `0` than the last round resolves is refused, with the last enclosure.
/--
error: sign: undecided within cas.constant.maxBits = 64 bits; raise the option
Last enclosure, at 59 bits: [-62.673, 58.229], of width 120.91
The value is 0, or closer to 0 than 59 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
set_option cas.constant.maxBits 64 in
#cas [sign] (exp (pi * sqrt 163) - (640320^3 + 744))

-- Below the first round of the ladder, the refusal says that nothing has a certified sign.
/--
error: sign: undecided within cas.constant.maxBits = 32 bits; raise the option
The first round has 59 bits.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms; cas.constant.maxBits = 32 is below the first round of the ladder (59 bits), so nothing has a certified sign.
-/
#guard_msgs (error) in
set_option cas.constant.maxBits 32 in
#cas [sign] (exp pi - pi - 20)

-- Only a closed expression has a sign; the refusal names the free symbols.
/--
error: sign needs a closed expression; free symbols: x
-/
#guard_msgs (error) in
#cas [sign] (x - 1)

-- An exponential with a huge logarithm is refused before its enclosure, whose bounds are huge.
set_option linter.style.longLine false in
/--
error: sign: at 59 bits, an exponential or a power has a logarithm in [4.8516 × 10^8, 4.8517 × 10^8], beyond ±32768 = 16 · cas.constant.maxBits
Its value has about 1.44 times as many binary digits before or after the point; raise the option to enclose it.
-/
#guard_msgs (error) in
#cas [sign] (exp (exp 20))

-- The same guard for a natural power, whose logarithm is `n · log |a|`.
set_option linter.style.longLine false in
/--
error: sign: at 59 bits, an exponential or a power has a logarithm in [1.1447 × 10^7, 1.1448 × 10^7], beyond ±32768 = 16 · cas.constant.maxBits
Its value has about 1.44 times as many binary digits before or after the point; raise the option to enclose it.
-/
#guard_msgs (error) in
#cas [sign] (pi ^ 10000000 - 1)

-- The guard runs at every round: this argument has an enclosure only from 118 bits on.
set_option linter.style.longLine false in
/--
error: sign: at 118 bits, an exponential or a power has a logarithm in [1.9999 × 10^5, 2.0001 × 10^5], beyond ±32768 = 16 · cas.constant.maxBits
Its value has about 1.44 times as many binary digits before or after the point; raise the option to enclose it.
-/
#guard_msgs (error) in
#cas [sign] (exp (1 / (sqrt (1 + 1/10^30) - 1) / 10^25))

/-! ## Values that the evaluator computes exactly -/

/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sin (acos 1))
Output (certified sign): zero
Theorem: sin (arccos 1) = 0
Certificate: the enclosure [0, 0] at 59 bits
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sin (acos 1))

/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (sin 0)
Output (correctly rounded binary64, nearest): 0x0000000000000000
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (sin 0)

/--
info: #cas [N 5]
Domain: closed real expression
Input (scalar ℝ): (acos 1)
Output (exact value): 0
Theorem: arccos 1 = 0
-/
#guard_msgs (info, substring := true) in
#cas [N 5] (acos 1)

example : Real.arccos 2 = 0 := by cas

/-! ## Digits of small values -/

/--
info: #cas [N 5]
Domain: closed real expression
Input (scalar ℝ): (exp (-1000))
Output (first 5 significant digits, truncated): 5.0759 × 10^-435
-/
#guard_msgs (info, substring := true) in
#cas [N 5] (exp (-1000))

/--
info: #cas [N 5]
Domain: closed real expression
Input (scalar ℝ): (-1/3 * 10^(-320))
Output (first 5 significant digits, truncated): -3.3333 × 10^-321
-/
#guard_msgs (info, substring := true) in
#cas [N 5] (-1/3 * 10^(-320))

/--
info: #cas [N 5]
Domain: closed real expression
Input (scalar ℝ): (10^(-320))
Output (exact value): 1 × 10^-320
-/
#guard_msgs (info, substring := true) in
#cas [N 5] (10^(-320))

end CAS.Examples.Constant.Sign
