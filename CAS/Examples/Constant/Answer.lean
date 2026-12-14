/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Answers with rewrites of degenerate nodes, and the identity path

`#cas [sign] e` and bare `cas` answer a closed expression with a degenerate node, which Mathlib's
total functions give a value: the answer search rewrites the node by its value and answers the
rewritten expression (`CAS.Constant.Search.answer`), and the kernel checks the answer
(`CAS.Constant.Answer.check`). The tests take each of the seven rewrites and a chain of five, the
checker on hand-written answers, the congruence steps and cost bounds of the zero search, and the
identity path (`CAS.Constant.Search.identity`) at its bounds, on inputs that it must refuse, under
bare `cas` and `cas?`, in refutations, and on a quotient and a square root of a zero. Each command
runs in the build inside `#guard_msgs`, which checks its report.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

public section

namespace CAS.Examples.Constant.Answer

open CAS CAS.Continuum CAS.Constant Real

/-! ## Rewrites -/

-- `log 0 = 0` (`Real.log_zero`), pinned whole: the report names each rewrite with its lemma.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (sqrt 2 * sqrt 2 - 2) + 1 - 1)
Output (certified sign): zero
Theorem: log (√2 * √2 - 2) + 1 = 1
Rewrites: log (√2 * √2 - 2) = 0 (Real.log_zero)
Certificate: 0 atoms, 0 facts, a multiplier of 1 term, 0 cofactor terms

[CAS.Command.details] More details
  [CAS.Command.computation] Certified answer search
    The sign and the zero search found no certificate; the answer search rewrote the degenerate nodes by the values of Mathlib's total functions and answered the rewritten expression
    Guarantee: the kernel checked the answers of the guards of each rewrite, that the rewritten node has the value given, and the certificate of the rewritten expression
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified answer
        Proposition: log (√2 * √2 - 2) + 1 = 1
        Validation: proof term checked by the kernel against this proposition
        Theorem: Answer.eval_eq_zero
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sign] (log (sqrt 2 * sqrt 2 - 2) + 1 - 1)

-- `√b = 0` for `b ≤ 0` (`Real.sqrt_eq_zero_of_nonpos`).
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt (2 - sqrt 2 * sqrt 2))
Output (certified sign): zero
Theorem: √(2 - √2 * √2) = 0
Rewrites: √(2 - √2 * √2) = 0 (Real.sqrt_eq_zero_of_nonpos)
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sqrt (2 - sqrt 2 * sqrt 2))

-- `x / 0 = 0` (`div_zero`), then a sign certificate of the rewritten expression.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (1 / (sqrt 2 * sqrt 2 - 2) + 1)
Output (certified sign): positive
Theorem: 0 < 1 / (√2 * √2 - 2) + 1
Rewrites: 1 / (√2 * √2 - 2) = 0 (div_zero)
Certificate: an enclosure [1.0000, 1.0000] at 59 bits
-/
#guard_msgs (info, substring := true) in
#cas [sign] (1 / (sqrt 2 * sqrt 2 - 2) + 1)

-- Once refused: five rewrites in a chain, one more than the depth of the guards.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (sqrt 2 * sqrt 2 - 2) + log (sqrt 3 * sqrt 3 - 3) + log (sqrt 5 * sqrt 5 - 5) + log (sqrt 6 * sqrt 6 - 6) + log (sqrt 7 * sqrt 7 - 7) + 1)
Output (certified sign): positive
Theorem: 0 < log (√2 * √2 - 2) + log (√3 * √3 - 3) + log (√5 * √5 - 5) + log (√6 * √6 - 6) + log (√7 * √7 - 7) + 1
Rewrites: log (√2 * √2 - 2) = 0 (Real.log_zero), log (√3 * √3 - 3) = 0 (Real.log_zero), log (√5 * √5 - 5) = 0 (Real.log_zero), log (√6 * √6 - 6) = 0 (Real.log_zero), log (√7 * √7 - 7) = 0 (Real.log_zero)
Certificate: an enclosure [1.0000, 1.0000] at 59 bits
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log (sqrt 2 * sqrt 2 - 2) + log (sqrt 3 * sqrt 3 - 3) + log (sqrt 5 * sqrt 5 - 5) + log (sqrt 6 * sqrt 6 - 6) + log (sqrt 7 * sqrt 7 - 7) + 1)

-- `log (-b) = log b` (`Real.log_neg_eq_log`), then a congruence step to `log 2`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (-2) - log 2)
Output (certified sign): zero
Theorem: log (-2) = log 2
Rewrites: log (-2) = log (- -2) (Real.log_neg_eq_log)
Certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log (-2) - log 2)

-- `b ^ (n : ℝ) = b ^ n` (`Real.rpow_intCast`) for an integer `n`, here with a negative base.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((-2) ^ (3 : ℝ) + 8)
Output (certified sign): zero
Theorem: (-2) ^ 3 + 8 = 0
Rewrites: (-(2 : ℝ)) ^ (3 : ℝ) = (-(2 : ℝ)) ^ (3 : ℕ) (Real.rpow_intCast)
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((-2) ^ (3 : ℝ) + 8)

-- Once refused: `rpowInt` asked for an answer of the base, which it never reads; this one has none.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((4 * atan (1/5) - atan (1/239) - pi / 4) ^ (0 : ℝ) - 1)
Output (certified sign): zero
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((4 * atan (1/5) - atan (1/239) - pi / 4) ^ (0 : ℝ) - 1)

-- `0 ^ c = 0` for `c ≠ 0` (`Real.zero_rpow`).
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 2 * sqrt 2 - 2) ^ pi)
Output (certified sign): zero
Theorem: (√2 * √2 - 2) ^ π = 0
Rewrites: (√2 * √2 - 2) ^ π = 0 (Real.zero_rpow)
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((sqrt 2 * sqrt 2 - 2) ^ pi)

-- `b ^ 0 = 1` (`Real.rpow_zero`), for an exponent whose answer is `0`.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((-pi) ^ (sqrt 2 * sqrt 2 - 2) - 1)
Output (certified sign): zero
Theorem: (-π) ^ (√2 * √2 - 2) = 1
Rewrites: (-π) ^ (√2 * √2 - 2) = 1 (Real.rpow_zero)
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((-pi) ^ (sqrt 2 * sqrt 2 - 2) - 1)

/-! ## In a proof -/

-- Bare `cas` proves an equation from an answer with rewrites (`Answer.eval_eq_zero`).
example : Real.log (√2 * √2 - 2) + 1 = 1 := by cas

-- Bare `cas` proves a strict inequality from an answer with rewrites (`Answer.pos`).
example : 0 < 1 / (√2 * √2 - 2) + 1 := by cas

/-! ## Answers by hand

The checker (`Answer.check`) accepts a correct answer and rejects each of the seven rewrites where
it does not apply, a rest whose answer fails, and a zero certificate with the multiplier `0`. -/

/-- `√2 · √2 - 2`, as a checked expression. -/
abbrev sqrtTwoExpr : Verified.Expr (Fin 0) := .sub (.mul (.sqrt (.nat 2)) (.sqrt (.nat 2))) (.nat 2)

/-- The zero certificate of `√2 · √2 - 2` of `CAS/Examples/Constant/Zero.lean`. -/
def sqrtTwo : ZeroCert where
  table := [.sqrt (.nat 2)]
  steps := [(.sqrtSq 0 ⟨ladder 0, 1, 3⟩, [])]
  sides := []
  target := ⟨1, [(1, [0])], none, [[(1, [0])]]⟩

/-- An answer for `log (√2 · √2 - 2)` with the rewrite `kind`: both premises are the zero
certificate of the argument, and the rewritten expression `0` has the answer `Answer.unread`. -/
def logAnswer (kind : Rewrite) : Answer :=
  .rewrite kind (.log sqrtTwoExpr) (.zero sqrtTwo) (.zero sqrtTwo) .unread

-- A correct answer checks.
example : (Verified.Expr.log sqrtTwoExpr).eval Fin.elim0 = 0 :=
  Answer.eval_eq_zero (a := logAnswer .logZero) (by decide +kernel) rfl

-- `logNeg` needs a negative argument, and the premise answers `0`.
example : (logAnswer .logNeg).check (.log sqrtTwoExpr) = false := by
  decide +kernel

-- `sqrtNonpos` accepts the sign `0`, but the node is a logarithm, not a square root.
example : (logAnswer .sqrtNonpos).check (.log sqrtTwoExpr) = false := by
  decide +kernel

-- The premise claims that the divisor `2` is `0`, and its certificate fails.
example : (Answer.rewrite .divZero (.div (.nat 1) (.nat 2)) .unread .unread
    .unread).check (.div (.nat 1) (.nat 2)) = false := by
  decide +kernel

-- `logZero` needs the sign `0`, and the premise claims a negative argument.
example : (Answer.rewrite .logZero (.log (.neg (.nat 1))) (.sign ⟨ladder 0, -2, -1/2⟩)
    (.sign ⟨ladder 0, -2, -1/2⟩) .unread).check (.log (.neg (.nat 1))) = false := by
  decide +kernel

-- The exponent `1/2` is no integer, so `rpowInt` gives the node no value.
example : (Answer.rewrite .rpowInt (.rpow (.nat 2) (.div (.nat 1) (.nat 2))) .unread
    .unread .unread).check (.rpow (.nat 2) (.div (.nat 1) (.nat 2))) = false := by
  decide +kernel

-- `Real.zero_rpow` needs an exponent other than `0`: `0 ^ 0` is `1`.
example : (Answer.rewrite .rpowZeroBase (.rpow (.nat 0) (.nat 0)) .unread .unread
    .unread).check (.rpow (.nat 0) (.nat 0)) = false := by
  decide +kernel

-- The premise claims that the exponent `1` is `0`, and its certificate fails.
example : (Answer.rewrite .rpowZeroExp (.rpow (.nat 2) (.nat 1)) .unread .unread
    .unread).check (.rpow (.nat 2) (.nat 1)) = false := by
  decide +kernel

-- The rewritten expression `0 + 1` is not `0`, and the answer of `rest` fails.
example : (logAnswer .logZero).check (.add (.log sqrtTwoExpr) (.nat 1)) = false := by
  decide +kernel

-- The multiplier `0` puts every numerator in the ideal, and the check rejects it.
example : ZeroCert.check ⟨[], [], [], ⟨1, [], none, []⟩⟩ (.nat 1) = false := by
  decide +kernel

/-! ## The zero search -/

-- Once refused: a congruence step whose arguments need the cancel step `√6 = √2 √3` first.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (exp (sqrt (5 + 2 * sqrt 6)) - exp (sqrt 2 + sqrt 3))
Output (certified sign): zero
Theorem: rexp √(5 + 2 * √6) = rexp (√2 + √3)
Certificate: 6 atoms, 6 facts, multipliers of 2, 3 and 1 term, 8 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] (exp (sqrt (5 + 2 * sqrt 6)) - exp (sqrt 2 + sqrt 3))

-- Once refused below the first round: a zero numerator needs no sign.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (pi - pi)
Output (certified sign): zero
Theorem: π = π
Certificate: 1 atom, 0 facts, a multiplier of 1 term, 0 cofactor terms
-/
#guard_msgs (info, substring := true) in
set_option cas.constant.maxBits 32 in
#cas [sign] (pi - pi)

-- Once ran 9 min 44 s to the heartbeat limit: the expansion is now bounded before compiling.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-9.2960 × 10^-541, 9.2960 × 10^-541], of width 1.8592 × 10^-540
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: compiling the expression builds a polynomial of more than 600 terms (Search.expansion, Search.maxExpansion), which the search does not give the kernel.
No identity: the expression has an exponent of 30 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] ((sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 30 - (sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 30)

-- Once ran past 600 s: the conjugate in `4 ^ (1/120)` is now bounded before it is built.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((1 + sqrt 2 + sqrt 3) * (4 ^ (1/120 : ℝ) - 2 ^ (1/60 : ℝ)))
Output (certified sign): zero
Theorem: (1 + √2 + √3) * (4 ^ (1 / 120) - 2 ^ (1 / 60)) = 0
Certificate: 4 atoms, 5 facts, multipliers of 120 and 1 term, 6 cofactor terms
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((1 + sqrt 2 + sqrt 3) * (4 ^ (1/120 : ℝ) - 2 ^ (1/60 : ℝ)))

-- Once refused: `log 1 = 0` is a value, which the zero search proves; then `log 0` is rewritten.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (log (log 1))
Output (certified sign): zero
Theorem: log (log 1) = 0
Rewrites: log (log 1) = 0 (Real.log_zero)
-/
#guard_msgs (info, substring := true) in
#cas [sign] (log (log 1))

/-! ## The identity path -/

-- The zero search does not relate `sin 1` and `cos 1`; the pipeline of the identity routes does.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sin 1 ^ 2 + cos 1 ^ 2 - 1)
Output (certified sign): zero
Theorem: sin 1 ^ 2 + cos 1 ^ 2 = 1
Side conditions: 0

[CAS.Command.details] More details
  [CAS.Command.computation] Certified identity
    The sign, zero and answer searches found no certificate; the side-conditioned pipeline of the identity routes reduced the expression to 0
    Guarantee: the kernel checked the run of the pipeline and the sign certificate of each side condition of the run
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sin 1 ^ 2 + cos 1 ^ 2 - 1)

-- The run divides by `sin 1`, whose side condition the sign search certifies.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((1 - cos 1 ^ 2) / sin 1 - sin 1)
Output (certified sign): zero
Theorem: (1 - cos 1 ^ 2) / sin 1 = sin 1
Side conditions: 1
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((1 - cos 1 ^ 2) / sin 1 - sin 1)

-- Bare `cas` reaches the identity path too.
example : sin 1 ^ 2 + cos 1 ^ 2 ≤ 1 := by cas

-- `cas?` names the route that proves it, the registered `constantOrder`.
set_option linter.style.longLine false in
/--
info: Try this:
  [apply] cas

Lean checked the suggested replacement against the original goal. Selected route: CAS route: constantOrder.
-/
#guard_msgs (info, substring := true) in
example : sin 1 ^ 2 + cos 1 ^ 2 ≤ 1 := by
  cas?

-- The identity path proves the equation, which refutes `<`.
/-- error: this goal is false: cas proved
  sin 1 ^ 2 + cos 1 ^ 2 = 1 -/
#guard_msgs (error, substring := true) in
example : sin 1 ^ 2 + cos 1 ^ 2 < 1 := by cas

-- A false identity: the checked identity route leaves a residual, and the sign search refutes it.
/-- error: this goal is false: cas proved
  sin 1 ^ 2 + cos 1 ^ 2 < 2 -/
#guard_msgs (error, substring := true) in
example : sin 1 ^ 2 + cos 1 ^ 2 = 2 := by cas

-- At the expansion bound, `Search.maxIdentityExpansion = 12`, the path still runs.
set_option linter.style.longLine false in
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 2 + sqrt 3) ^ 3 * sin 1 ^ 2 + (sqrt 2 + sqrt 3) ^ 3 * cos 1 ^ 2 - (sqrt 2 + sqrt 3) ^ 3)
Output (certified sign): zero
-/
#guard_msgs (info, substring := true) in
#cas [sign] ((sqrt 2 + sqrt 3) ^ 3 * sin 1 ^ 2 + (sqrt 2 + sqrt 3) ^ 3 * cos 1 ^ 2 - (sqrt 2 + sqrt 3) ^ 3)

-- One power more is refused before the pipeline, whose kernel run heartbeats do not stop.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-2.4693 × 10^-566, 1.5829 × 10^-566], of width 4.0521 × 10^-566
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
No identity: a node may build a polynomial of more than 12 terms (Search.deepExpansion, Search.maxIdentityExpansion), which the identity path does not normalize.
-/
#guard_msgs (error) in
#cas [sign] ((sqrt 2 + sqrt 3) ^ 4 * sin 1 ^ 2 + (sqrt 2 + sqrt 3) ^ 4 * cos 1 ^ 2 - (sqrt 2 + sqrt 3) ^ 4)

-- At the degree bound, `Search.maxIdentityDegree = 12`, the path still runs.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (cos 1 ^ 12 - cos 1 ^ 10 * (1 - sin 1 ^ 2))
Output (certified sign): zero
-/
#guard_msgs (info, substring := true) in
#cas [sign] (cos 1 ^ 12 - cos 1 ^ 10 * (1 - sin 1 ^ 2))

-- One degree more is refused, with the bound in the message.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.5224 × 10^-569, 4.5224 × 10^-569], of width 9.0448 × 10^-569
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
No identity: the expression has an exponent of 13 (Search.exponent), more than the 12 (Search.maxIdentityDegree) that the identity path normalizes.
-/
#guard_msgs (error) in
#cas [sign] (cos 1 ^ 13 - cos 1 ^ 11 * (1 - sin 1 ^ 2))

-- Once ran 2 min 5 s to a heartbeat timeout in the checked identity route, which now skips it.
example : (√2 + √3 + √5 + √7) ^ 2 * (Real.log 6 - Real.log 2 - Real.log 3) = 0 := by cas

-- `sin π / sin π` is `0` in Lean, not `1`, and the path must not prove the textbook identity.
set_option linter.style.longLine false in
/--
error: sign: no enclosure within cas.constant.maxBits = 2048 bits, up to the round of 1888 bits
A logarithm or a real power has an argument or a base not certified positive, or a divisor is not certified nonzero.
No zero certificate: a condition of the expression has no certified sign.
-/
#guard_msgs (error) in
#cas [sign] (sin pi / sin pi - 1)

-- `1 / 0` is `0` in Lean: the sign search certifies no divisor, and the identity path proves the
-- quotient `0` from the pipeline's reduction of the divisor, with no side condition.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (1 / (sin 1 ^ 2 + cos 1 ^ 2 - 1))
Output (certified sign): zero
Theorem: 1 / (sin 1 ^ 2 + cos 1 ^ 2 - 1) = 0
Side conditions: 0
-/
#guard_msgs (info, substring := true) in
#cas [sign] (1 / (sin 1 ^ 2 + cos 1 ^ 2 - 1))

-- The pipeline reduces the radicand to `0` and `√0` to `0`, with no side condition.
/--
info: #cas [sign]
Domain: closed real expression
Input (scalar ℝ): (sqrt (sin 1 ^ 2 + cos 1 ^ 2 - 1))
Output (certified sign): zero
-/
#guard_msgs (info, substring := true) in
#cas [sign] (sqrt (sin 1 ^ 2 + cos 1 ^ 2 - 1))

-- A value just above `0` is no identity, and the path refuses it.
set_option linter.style.longLine false in
/--
error: sign: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-1.3568 × 10^-568, 9.0448 × 10^-569], of width 2.2612 × 10^-568
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [sign] (sin 1 ^ 2 + cos 1 ^ 2 - 1 + exp (-10000))

end CAS.Examples.Constant.Answer
