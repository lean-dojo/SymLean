/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Taylor series and limits

`#cas [series x a n] f` prints the Taylor polynomial of degree `n` at a rational point with exact
coefficients and proves the expansion with a little-o remainder; `#cas [limit x → a] f` computes
limits, for quotients through the leading terms of numerator and denominator. Each command runs in
the build inside `#guard_msgs`, which checks its report.

The series are `1 + x + 1/2*x^2 + 1/6*x^3 + 1/24*x^4 + 1/120*x^5 + 1/720*x^6 + o(x^6)`,
`x - 1/6*x^3 + 1/120*x^5 - 1/5040*x^7 + o(x^7)`, `1 + x + x^2 + x^3 + x^4 + x^5 + o(x^5)`,
`x - 1 - 1/2*(x - 1)^2 + 1/3*(x - 1)^3 - 1/4*(x - 1)^4 + o((x - 1)^4)`,
`1/100 + 50*(x - 1/10000) - 125000*(x - 1/10000)^2 + o((x - 1/10000)^2)`,
`1 + x + 1/2*x^2 - 1/8*x^4 - 1/15*x^5 - 1/240*x^6 + o(x^6)`, `x - 1/3*x^3 + 1/5*x^5 + o(x^5)` and,
at the center `-1/2`, `2/3 + 4/9*(x + 1/2) + 8/27*(x + 1/2)^2 + o((x + 1/2)^2)`; for the sine the
checked statement is

`(fun x ↦ Real.sin x - (x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - 1 / 5040 * x ^ 7)) =o[nhds 0]`
`fun x ↦ x ^ 7`.

The limits are `1`, `1/2`, `2`, `1/2`, `1`, `sin(1)`, `1/100` and `2/3`, the first stated as
`Filter.Tendsto (fun x ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1)`. The last three are limits
at points of continuity, such as `Tendsto (fun x ↦ Real.sin x) (nhds 1) (nhds (Real.sin 1))`; the
points `1/10000` and `-1/2` are written as fractions.

The coefficients come from arithmetic with truncated power series (`Verified.Expr.jet?`), which the
kernel repeats, so order 12 takes well under a second for `√(1 + x)`, `1 / (1 + x)` and
`exp (sin x)`. An expansion needs a rational value at the center alone, so the square root expands
at `1/10000`, and a real power expands where its base is `1`. A quotient whose denominator vanishes
at the center has a Laurent series (`CAS.Examples.Laurent`); Puiseux expansions are not available.
When there is no expansion, as for `|x|` at `0`, the command stops at once and names the
subexpression and the reason.

The compiled theorem below is the first limit, from the leading terms `1 · x` of `sin x` and of
`x`, which `cega` checks (`leading_of_jet`).
-/

public section

namespace CAS.Examples.Series

open Filter Topology CAS Verified.Expr

/-- `sin x / x → 1` as `x → 0`. -/
example :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_div_of_leading (leading_of_jet (.sin (.var 0)) 1 0 1 (by cega))
    (leading_of_jet (.var 0) 1 0 1 (by cega)) le_rfl 1 (by cega)
  simpa [univariateEval] using h

end CAS.Examples.Series

end

/-! ## Executed checks -/

set_option linter.hashCommand false
set_option linter.privateModule false

/--
info: #cas [series x 0 6]
Domain: x → 0
Input (scalar ℝ): (exp x)
Output (Taylor polynomial with exact coefficients): 1 + x + 1/2*x^2 + 1/6*x^3 + 1/24*x^4 + 1/120*x^5
+ 1/720*x^6 + o(x^6)

[CAS.Command.details] More details
  [CAS.Command.computation] Checked coefficients
    Coefficients of (x - 0)^0, …, ^6: [1, 1, 1/2, 1/6, 1/24, 1/120, 1/720]
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Taylor expansion with a little-o remainder
        Proposition: (fun x ↦
            Real.exp x -
              (1 + x + 1 / 2 * x ^ 2 + 1 / 6 * x ^ 3 + 1 / 24 * x ^ 4 + 1 / 120 * x ^ 5 + 1 / 720 *
x ^ 6)) =o[nhds 0]
          fun x ↦ x ^ 6
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [series x 0 6] (exp x)

/--
info: #cas [series x 0 7]
Domain: x → 0
Input (scalar ℝ): (sin x)
Output (Taylor polynomial with exact coefficients): x - 1/6*x^3 + 1/120*x^5 - 1/5040*x^7 + o(x^7)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 0 7] (sin x)

/--
info: #cas [series x 0 5]
Domain: x → 0
Input (scalar ℝ): (1 / (1 - x))
Output (Taylor polynomial with exact coefficients): 1 + x + x^2 + x^3 + x^4 + x^5 + o(x^5)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 0 5] (1 / (1 - x))

/--
info: #cas [series x 1 4]
Domain: x → 1
Input (scalar ℝ): (log x)
Output (Taylor polynomial with exact coefficients): x - 1 - 1/2*(x - 1)^2 + 1/3*(x - 1)^3 - 1/4*(x -
1)^4 + o((x - 1)^4)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 1 4] (log x)

/--
info: #cas [series x 1/10000 2]
Domain: x → 1/10000
Input (scalar ℝ): (sqrt x)
Output (Taylor polynomial with exact coefficients): 1/100 + 50*(x - 1/10000) - 125000*(x -
1/10000)^2 + o((x - 1/10000)^2)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 1/10000 2] (sqrt x)

/--
info: #cas [series x 0 6]
Domain: x → 0
Input (scalar ℝ): (exp (sin x))
Output (Taylor polynomial with exact coefficients): 1 + x + 1/2*x^2 - 1/8*x^4 - 1/15*x^5 - 1/240*x^6
+ o(x^6)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 0 6] (exp (sin x))

/--
info: #cas [series x 0 5]
Domain: x → 0
Input (scalar ℝ): (atan x)
Output (Taylor polynomial with exact coefficients): x - 1/3*x^3 + 1/5*x^5 + o(x^5)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [series x 0 5] (atan x)

/--
info: #cas [series x -1/2 2]
Domain: x → -1/2
Input (scalar ℝ): (1 / (1 - x))
Output (Taylor polynomial with exact coefficients): 2/3 + 4/9*(x + 1/2) + 8/27*(x + 1/2)^2 +
o((x + 1/2)^2)

[CAS.Command.details] More details
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x -1/2 2] (1 / (1 - x))

/--
info: #cas [limit x → 0]
Domain: x → 0, x ≠ 0
Input (scalar ℝ): (sin x / x)
Output (exact limit): 1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 0] (sin x / x)

/--
info: #cas [limit x → 0]
Domain: x → 0, x ≠ 0
Input (scalar ℝ): ((1 - cos x) / x^2)
Output (exact limit): 1/2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 0] ((1 - cos x) / x^2)

/--
info: #cas [limit x → 1]
Domain: x → 1, x ≠ 1
Input (scalar ℝ): ((x^2 - 1) / (x - 1))
Output (exact limit): 2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 1] ((x^2 - 1) / (x - 1))

/--
info: #cas [limit x → 0]
Domain: x → 0, x ≠ 0
Input (scalar ℝ): ((exp x - 1 - x) / x^2)
Output (exact limit): 1/2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 0] ((exp x - 1 - x) / x^2)

/--
info: #cas [limit x → 1]
Domain: x → 1, x ≠ 1
Input (scalar ℝ): (log x / (x - 1))
Output (exact limit): 1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 1] (log x / (x - 1))

/--
info: #cas [limit x → 1]
Domain: x → 1
Input (scalar ℝ): (sin x)
Output (limit, the value at the point): sin(1)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 1] (sin x)

/--
info: #cas [limit x → 1/10000]
Domain: x → 1/10000
Input (scalar ℝ): (sqrt x)
Output (limit, the value at the point): 1/100

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → 1/10000] (sqrt x)

/--
info: #cas [limit x → -1/2]
Domain: x → -1/2
Input (scalar ℝ): (1 / (1 - x))
Output (limit, the value at the point): 2/3

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [limit x → -1/2] (1 / (1 - x))

/-! ### Order 12, and real powers -/

/--
Output (Taylor polynomial with exact coefficients): 1 - x + x^2 - x^3 + x^4 - x^5 + x^6 - x^7 + x^8
- x^9 + x^10 - x^11 + x^12 + o(x^12)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 12] (1 / (1 + x))

/--
Output (Taylor polynomial with exact coefficients): 1 + 1/2*x - 1/8*x^2 + 1/16*x^3 - 5/128*x^4 +
7/256*x^5 - 21/1024*x^6 + 33/2048*x^7 - 429/32768*x^8 + 715/65536*x^9 - 2431/262144*x^10 +
4199/524288*x^11 - 29393/4194304*x^12 + o(x^12)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 12] (sqrt (1 + x))

/--
Output (Taylor polynomial with exact coefficients): 1 + x + 1/2*x^2 - 1/8*x^4 - 1/15*x^5 -
1/240*x^6 + 1/90*x^7 + 31/5760*x^8 + 1/5670*x^9 - 2951/3628800*x^10 - 1/3150*x^11 +
181/14515200*x^12 + o(x^12)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 12] (exp (sin x))

/--
Output (Taylor polynomial with exact coefficients): x + 1/6*x^3 + 3/40*x^5 + 5/112*x^7 +
35/1152*x^9 + 63/2816*x^11 + o(x^12)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 12] (asin x)

/--
Output (Taylor polynomial with exact coefficients): 1 + 1/3*x - 1/9*x^2 + 5/81*x^3 - 10/243*x^4 +
22/729*x^5 + o(x^5)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 5] ((1 + x)^(1/3))

/--
Output (Taylor polynomial with exact coefficients): 1 + x^2 - 1/2*x^3 + 5/6*x^4 + o(x^4)
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [series x 0 4] ((1 + x)^x)

/-! ### Denominators of high order, and denominators without an expansion -/

/--
Output (exact limit): 6
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [limit x → 0] (x^3 / (x - sin x))

/--
Output (infinite limit at a pole of order 12): ∞
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [limit x → 0] (1 / x^12)

/--
error: limit: the denominator vanishes at 0 to an order above 12
-/
#guard_msgs in
#cas [limit x → 0] (1 / x^13)

/--
error: limit: the denominator vanishes at 0 to an order above 12
-/
#guard_msgs in
#cas [limit x → 0] (x / (sin x)^20)

/--
error: limit: no Taylor expansion of |x| with rational coefficients at 0: its argument vanishes at 0
-/
#guard_msgs (whitespace := lax) in
#cas [limit x → 0] (x / abs x)

/--
error: limit: no Taylor expansion of |x| with rational coefficients at 0: its argument vanishes at 0
-/
#guard_msgs (whitespace := lax) in
#cas [limit x → 0 from above] (sin x / abs x)

/--
error: limit: no Taylor expansion of sqrt(x) with rational coefficients at 0: its argument vanishes
at 0
-/
#guard_msgs (whitespace := lax) in
#cas [limit x → 0] (x / sqrt x)

/--
error: limit: no Taylor expansion of sin(x + 1) with rational coefficients at 0: its argument must
be 0 at 0, and is 1
-/
#guard_msgs (whitespace := lax) in
#cas [limit x → 0] ((sin (x + 1) - sin 1) / x)
