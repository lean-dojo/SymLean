/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Symbolic sums

`#cas [sum k a n] f` gives the closed form of `∑ k ∈ Finset.Icc a n, f k` for polynomial and
geometric summands and their products, proved for every `n` by induction; a numeric upper bound
gives the value. Each command runs in the build inside `#guard_msgs`, which checks its report.

The outputs are `n*(n + 1)*(2*n + 1)/6`, `n^2*(n + 1)^2/4`, `2*2^n - 1`, `2*(n - 1)*2^n + 2`,
`-(1/2)^n + 2`, `1/2*(-1)^n + 1/2`, `(n - 2)*(n + 4) for n ≥ 2`, `«n-m»`, `385` and `7381/2520`. The
first theorem is `∀ (n : ℕ), ∑ k ∈ Finset.Icc 1 n, ↑k ^ 2 = ↑n * (↑n + 1) * (2 * ↑n + 1) / 6`; with
the lower bound `3` the statement carries `2 ≤ n`, below which the sum is empty and the closed form
is not `0`. An upper bound named `«n-m»` keeps its escapes, so that it does not read as `n - m`.
-/

/-! ## Executed checks -/

set_option linter.hashCommand false
set_option linter.privateModule false

/--
info: #cas [sum k 1 n]
Domain: k ∈ [1, n]
Input (summand): (k^2)
Output (closed form): n*(n + 1)*(2*n + 1)/6

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Closed form for every upper bound
        Proposition: ∀ (n : ℕ), ∑ k ∈ Finset.Icc 1 n, ↑k ^ 2 = ↑n * (↑n + 1) * (2 * ↑n + 1) / 6
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sum k 1 n] (k^2)

/--
info: #cas [sum k 1 n]
Domain: k ∈ [1, n]
Input (summand): (k^3)
Output (closed form): n^2*(n + 1)^2/4

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 n] (k^3)

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): (2^k)
Output (closed form): 2*2^n - 1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] (2^k)

/--
info: #cas [sum k 1 n]
Domain: k ∈ [1, n]
Input (summand): (k * 2^k)
Output (closed form): 2*(n - 1)*2^n + 2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 n] (k * 2^k)

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): ((1/2)^k)
Output (closed form): -(1/2)^n + 2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] ((1/2)^k)

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): ((-1)^k)
Output (closed form): 1/2*(-1)^n + 1/2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] ((-1)^k)

/--
info: #cas [sum k 3 n]
Domain: k ∈ [3, n]
Input (summand): (2*k + 1)
Output (closed form): (n - 2)*(n + 4) for n ≥ 2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 3 n] (2*k + 1)

/--
info: #cas [sum k 1 «n-m»]
Domain: k ∈ [1, «n-m»]
Input (summand): 1
Output (closed form): «n-m»

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 «n-m»] 1

/--
info: #cas [sum k 1 10]
Domain: k ∈ [1, 10]
Input (summand): (k^2)
Output (exact value): 385

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 10] (k^2)

/--
info: #cas [sum k 1 10]
Domain: k ∈ [1, 10]
Input (summand): (1/k)
Output (exact value): 7381/2520

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 10] (1/k)

/-! ## Powers in the summand

The terms may write the power `r ^ k` in any way: as a quotient or product of powers, and with an
exponent `m k + b`. With a numeral upper bound the summand is any expression with rational values,
also with powers in a denominator. -/

/--
info: #cas [sum k 0 5]
Domain: k ∈ [0, 5]
Input (summand): (2^k)
Output (exact value): 63

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 5] (2^k)

/--
info: #cas [sum k 0 5]
Domain: k ∈ [0, 5]
Input (summand): ((3/4)^k)
Output (exact value): 3367/1024

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 5] ((3/4)^k)

/--
info: #cas [sum k 0 5]
Domain: k ∈ [0, 5]
Input (summand): (1/2^k)
Output (exact value): 63/32

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 5] (1/2^k)

/--
info: #cas [sum k 0 5]
Domain: k ∈ [0, 5]
Input (summand): (k*2^k)
Output (exact value): 258

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 5] (k*2^k)

/--
info: #cas [sum k 0 5]
Domain: k ∈ [0, 5]
Input (summand): ((-1)^k)
Output (exact value): 0

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 5] ((-1)^k)

/--
info: #cas [sum k 1 5]
Domain: k ∈ [1, 5]
Input (summand): (2^k/k)
Output (exact value): 256/15

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 5] (2^k/k)

/--
info: #cas [sum k 1 5]
Domain: k ∈ [1, 5]
Input (summand): (1/(2^k + 1))
Output (exact value): 6173/8415

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 5] (1/(2^k + 1))

/--
info: #cas [sum k 1 5]
Domain: k ∈ [1, 5]
Input (summand): (2^(k^2))
Output (exact value): 33620498

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 5] (2^(k^2))

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): ((-1)^k/2^k)
Output (closed form): 1/3*(-(1/2))^n + 2/3

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] ((-1)^k/2^k)

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): (2^(k + 1))
Output (closed form): 4*2^n - 2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] (2^(k + 1))

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (summand): (2^(3 - 2*k))
Output (closed form): -(8/3*(1/4)^n) + 32/3

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 0 n] (2^(3 - 2*k))

/--
info: #cas [sum k 2 n]
Domain: k ∈ [2, n]
Input (summand): (3^k/4^k)
Output (closed form): -(3*(3/4)^n) + 9/4 for n ≥ 1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 2 n] (3^k/4^k)

/-- error: sum: the summand has no exact rational value at k = 2 -/
#guard_msgs (error, drop info) in
#cas [sum k 0 5] (1/(k - 2))

/--
info: #cas [sum k 1 3]
Domain: k ∈ [1, 3]
Input (summand): (sqrt (k ^ 2))
Output (exact value): 6

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 3] (sqrt (k ^ 2))

/--
info: #cas [sum k 1 4]
Domain: k ∈ [1, 4]
Input (summand): (sqrt (4 * k ^ 2))
Output (exact value): 20

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 4] (sqrt (4 * k ^ 2))

/--
info: #cas [sum k 1 3]
Domain: k ∈ [1, 3]
Input (summand):
(cos (0 * k) + sin (k - k) + exp (k - k) + log (k / k) + acos (k / k) + atan 0 + asin 0)
Output (exact value): 6

[CAS.Command.details] More details
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [sum k 1 3]
  (cos (0 * k) + sin (k - k) + exp (k - k) + log (k / k) + acos (k / k) + atan 0 + asin 0)

/--
info: #cas [sum k 1 3]
Domain: k ∈ [1, 3]
Input (summand): (2 ^ sqrt (k ^ 2) / sqrt (k ^ 2) + sqrt 4 ^ k)
Output (exact value): 62/3

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [sum k 1 3] (2 ^ sqrt (k ^ 2) / sqrt (k ^ 2) + sqrt 4 ^ k)

/-- error: sum: the summand has no exact rational value at k = 2 -/
#guard_msgs (error, drop info) in
#cas [sum k 1 3] (sqrt k)

/-- error: sum: the summand has no exact rational value at k = 0 -/
#guard_msgs (error, drop info) in
#cas [sum k 0 3] (sqrt (k ^ 2) / k)
