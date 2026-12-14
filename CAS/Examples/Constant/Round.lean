/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Certified correct rounding of closed constants

Tests of `#cas [round fmt mode] e`, of the exact value of `N` and of rounding goals of bare `cas`.
The rows are the two showcase roundings of binary64, `e ^ (π √163)` and the midpoint
`exp (log (1 + 2 ^ (-53)))` in three directions; an exact value of the format and an exact `0`;
rewrites of degenerate nodes; a format as a string and as a term; ties of both parities and of a
negative value; a breakpoint inside an enclosure that the sign search separates from the value, for
a nearest and a directed mode; a decimal just below a power of ten; near `0`, the midpoint of `0`
and the least subnormal of binary16 on both sides, a subnormal and the sign that an enclosure
around `0` needs; the overflow of binary16; the exact value of `N`; and the refusals of a format
that is not IEEE, a direction that is not one, values that the last round does not separate from a
breakpoint, and an enclosure that meets too many encodings. Each command runs in the build inside
`#guard_msgs`, which checks its report.
-/

set_option linter.hashCommand false
set_option linter.privateModule false

public section

namespace CAS.Examples.Constant.Round

open CAS CAS.Continuum CAS.Constant Real
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The showcase rows -/

-- Showcase row 9, pinned whole: Ziv's loop settles the rounding at 118 bits.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (exp (pi * sqrt 163))
Output (correctly rounded binary64, nearest): 0x438D25C31625A017
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (π * √163)) = ofNatBits 4867588292077789207
Exact value: 8204294145024023 · 2^5
Decimal (17 digits): 2.6253741264076874 × 10^17
Certificate: an enclosure at 118 bits

[CAS.Command.details] More details
  [CAS.Command.computation] Certified rounding search
    Ziv's loop over the precision ladder with FloatLib's test settleRounding?, the sign search near 0 and at the breakpoints, and the zero search and the answer search at a breakpoint that no enclosure separates
    Guarantee: the kernel checked the certificate against FloatLib's rounding in the format and the direction: its enclosure, or its proof that the value is the breakpoint
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified rounding
        Proposition: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (π * √163)) =
          ofNatBits 4867588292077789207
        Validation: proof term checked by the kernel against this proposition
        Theorem: RoundCert.roundReal_eq
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [round binary64] (exp (pi * sqrt 163))

-- Showcase row 10, pinned whole: no round separates it from a midpoint; the zero search does.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (exp (log (1 + 2^(-53))))
Output (correctly rounded binary64, nearest): 0x3FF0000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (log (1 + 1 / 2 ^ 53))) = ofNatBits 4607182418800017408
Exact value: 1
Decimal (17 digits): 1.0000000000000000
Certificate: exact value 1 + 2^-53, the midpoint of 1 and 1 + 2^-52; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
  [CAS.Command.computation] Certified rounding search
    Ziv's loop over the precision ladder with FloatLib's test settleRounding?, the sign search near 0 and at the breakpoints, and the zero search and the answer search at a breakpoint that no enclosure separates
    Guarantee: the kernel checked the certificate against FloatLib's rounding in the format and the direction: its enclosure, or its proof that the value is the breakpoint
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified rounding
        Proposition: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (log (1 + 1 / 2 ^ 53))) =
          ofNatBits 4607182418800017408
        Validation: proof term checked by the kernel against this proposition
        Theorem: RoundCert.roundReal_eq
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [round binary64] (exp (log (1 + 2^(-53))))

-- Ties away from zero round the same midpoint up, to `1 + 2^-52`.
/--
info: #cas [round binary64 nearestAway]
Domain: closed real expression
Input (scalar ℝ): (exp (log (1 + 2^(-53))))
Output (correctly rounded binary64, nearestAway): 0x3FF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearestAway (rexp (log (1 + 1 / 2 ^ 53))) =
  ofNatBits 4607182418800017409
Exact value: 4503599627370497 · 2^-52
Decimal (17 digits): 1.0000000000000002
Certificate: exact value 1 + 2^-53, the midpoint of 1 and 1 + 2^-52; ties go away from zero
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 nearestAway] (exp (log (1 + 2^(-53))))

-- For `up` the midpoint is no breakpoint, so an enclosure settles it.
set_option linter.style.longLine false in
/--
info: #cas [round binary64 up]
Domain: closed real expression
Input (scalar ℝ): (exp (log (1 + 2^(-53))))
Output (correctly rounded binary64, up): 0x3FF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.up (rexp (log (1 + 1 / 2 ^ 53))) = ofNatBits 4607182418800017409
Exact value: 4503599627370497 · 2^-52
Decimal (17 digits): 1.0000000000000002
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 up] (exp (log (1 + 2^(-53))))

/-! ## Exact values -/

-- In a directed mode a value of the format is a breakpoint; the zero search proves it is `5`.
set_option linter.style.longLine false in
/--
info: #cas [round binary64 towardZero]
Domain: closed real expression
Input (scalar ℝ): ((sqrt 2 + sqrt 3)^2 - 2 * sqrt 6)
Output (correctly rounded binary64, towardZero): 0x4014000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.towardZero ((√2 + √3) ^ 2 - 2 * √6) = ofNatBits 4617315517961601024
Exact value: 5
Decimal (17 digits): 5.0000000000000000
Certificate: exact value 5, a value of the format
Zero certificate: 3 atoms, 3 facts, a multiplier of 2 terms, 7 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 towardZero] ((sqrt 2 + sqrt 3)^2 - 2 * sqrt 6)

-- An exact zero rounds to `+0`.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (log (1 + sqrt 2) + log (sqrt 2 - 1))
Output (correctly rounded binary64, nearest): 0x0000000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (log (1 + √2) + log (√2 - 1)) = ofNatBits 0
Exact value: +0
Decimal (17 digits): +0
Certificate: exact value 0, a value of the format
Zero certificate: 3 atoms, 2 facts, multipliers of 1 and 1 term, 2 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (log (1 + sqrt 2) + log (sqrt 2 - 1))

/-! ## Rewrites of degenerate nodes -/

-- No round encloses a quotient by `0`; the search rewrites it to `0` and rounds `π`.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (pi + 1 / (sqrt 2 * sqrt 2 - 2))
Output (correctly rounded binary64, nearest): 0x400921FB54442D18
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (π + 1 / (√2 * √2 - 2)) = ofNatBits 4614256656552045848
Exact value: 884279719003555 · 2^-48
Decimal (17 digits): 3.1415926535897931
Rewrites: 1 / (√2 * √2 - 2) = 0 (div_zero)
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (pi + 1 / (sqrt 2 * sqrt 2 - 2))

-- At a breakpoint, the answer of the value minus the breakpoint can rewrite too: `√0 = 0`.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (exp (log (1 + 2^(-53))) + sqrt (sqrt 2 * sqrt 2 - 2))
Output (correctly rounded binary64, nearest): 0x3FF0000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (log (1 + 1 / 2 ^ 53)) + √(√2 * √2 - 2)) =
  ofNatBits 4607182418800017408
Exact value: 1
Decimal (17 digits): 1.0000000000000000
Rewrites: √(√2 * √2 - 2) = 0 (Real.sqrt_eq_zero_of_nonpos)
Certificate: exact value 1 + 2^-53, the midpoint of 1 and 1 + 2^-52; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (exp (log (1 + 2^(-53))) + sqrt (sqrt 2 * sqrt 2 - 2))

/-! ## Formats -/

-- A format given as a string; binary128 needs 118 bits and 36 digits.
set_option linter.style.longLine false in
/--
info: #cas [round "binary(p := 113, emax := 16383)"]
Domain: closed real expression
Input (scalar ℝ): (pi)
Output (correctly rounded binary(p := 113, emax := 16383), nearest): 0x4000921FB54442D18469898CC51701B8
Theorem: roundReal (FloatFormat.ieee 15 112 ⋯ ⋯) IEEERoundingMode.nearest π = ofNatBits 85073555474209096226415955104694206904
Exact value: 1019505104126898525104217885171767 · 2^-108
Decimal (36 digits): 3.14159265358979323846264338327950280
Certificate: an enclosure at 118 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round "binary(p := 113, emax := 16383)"] (pi)

-- A format given as a term, stated over `FloatFormat.ieee` instead of a name of the catalog.
/--
info: #cas [round (ieee 5 10)]
Domain: closed real expression
Input (scalar ℝ): (pi)
Output (correctly rounded (ieee 5 10), nearest): 0x4248
Theorem: roundReal (FloatFormat.ieee 5 10 ⋯ ⋯) IEEERoundingMode.nearest π = ofNatBits 16968
Exact value: 201 · 2^-6
Decimal (5 digits): 3.1406
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round (ieee 5 10)] (pi)

/-! ## Directions -/

-- `down` of a negative value from an enclosure: the encoding of the larger magnitude.
/--
info: #cas [round binary64 down]
Domain: closed real expression
Input (scalar ℝ): (-pi)
Output (correctly rounded binary64, down): 0xC00921FB54442D19
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.down (-π) = ofNatBits 13837628693406821657
Exact value: -7074237752028441 · 2^-51
Decimal (17 digits): -3.1415926535897936
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 down] (-pi)

-- `away` rounds away from zero (MPFR's direction, not one of IEEE's); no other test reaches it.
/--
info: #cas [round binary64 away]
Domain: closed real expression
Input (scalar ℝ): (-pi)
Output (correctly rounded binary64, away): 0xC00921FB54442D19
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.away (-π) = ofNatBits 13837628693406821657
Exact value: -7074237752028441 · 2^-51
Decimal (17 digits): -3.1415926535897936
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 away] (-pi)

/-! ## Ties -/

-- A tie whose even neighbour is above it: ties to even round up here.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (exp (log (1 + 3 * 2^(-53))))
Output (correctly rounded binary64, nearest): 0x3FF0000000000002
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (rexp (log (1 + 3 * (1 / 2 ^ 53)))) =
  ofNatBits 4607182418800017410
Exact value: 2251799813685249 · 2^-51
Decimal (17 digits): 1.0000000000000004
Certificate: exact value 1 + 3 · 2^-53, the midpoint of 1 + 2^-52 and 1 + 2^-51; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (exp (log (1 + 3 * 2^(-53))))

-- A negative tie away from zero: below `0` the next encoding is the more negative value.
set_option linter.style.longLine false in
/--
info: #cas [round binary64 nearestAway]
Domain: closed real expression
Input (scalar ℝ): (-exp (log (1 + 2^(-53))))
Output (correctly rounded binary64, nearestAway): 0xBFF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearestAway (-rexp (log (1 + 1 / 2 ^ 53))) =
  ofNatBits 13830554455654793217
Exact value: -4503599627370497 · 2^-52
Decimal (17 digits): -1.0000000000000002
Certificate: exact value -1 - 2^-53, the midpoint of -1 - 2^-52 and -1; ties go away from zero
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 nearestAway] (-exp (log (1 + 2^(-53))))

/-! ## Breakpoints that a sign separates -/

-- The first enclosure holds the midpoint `1 + 2^-53`; the sign of the difference needs 236 bits.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (1 + 2^(-53) + exp (-100))
Output (correctly rounded binary64, nearest): 0x3FF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (1 + 1 / 2 ^ 53 + rexp (-100)) = ofNatBits 4607182418800017409
Exact value: 4503599627370497 · 2^-52
Decimal (17 digits): 1.0000000000000002
Certificate: an enclosure at 236 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (1 + 2^(-53) + exp (-100))

-- The same for the breakpoint `1` of `up`, a value of the format.
set_option linter.style.longLine false in
/--
info: #cas [round binary64 up]
Domain: closed real expression
Input (scalar ℝ): (1 + exp (-100))
Output (correctly rounded binary64, up): 0x3FF0000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.up (1 + rexp (-100)) = ofNatBits 4607182418800017409
Exact value: 4503599627370497 · 2^-52
Decimal (17 digits): 1.0000000000000002
Certificate: an enclosure at 236 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 up] (1 + exp (-100))

/-! ## Decimals -/

-- Once printed with 18 digits: just below `10^-14`, the 17 digits round up to a power of ten.
set_option linter.style.longLine false in
/--
info: #cas [round binary64]
Domain: closed real expression
Input (scalar ℝ): (10^(-14))
Output (correctly rounded binary64, nearest): 0x3D06849B86A12B9B
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.nearest (1 / 10 ^ 14) = ofNatBits 4397347889687374747
Exact value: 6338253001141147 · 2^-99
Decimal (17 digits): 1.0000000000000000 × 10^-14
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64] (10^(-14))

/-! ## Near zero -/

-- Once refused: the midpoint of `0` and the least subnormal came out as `1/2`. Ties give `+0`.
set_option linter.style.longLine false in
/--
info: #cas [round binary16]
Domain: closed real expression
Input (scalar ℝ): (exp (log (2^(-25))))
Output (correctly rounded binary16, nearest): 0x0000
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.nearest (rexp (log (1 / 2 ^ 25))) = ofNatBits 0
Exact value: +0
Decimal (5 digits): +0
Certificate: exact value 2^-25, the midpoint of 0 and 2^-24; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16] (exp (log (2^(-25))))

-- The same midpoint below `0`: ties to even give `-0`.
set_option linter.style.longLine false in
/--
info: #cas [round binary16]
Domain: closed real expression
Input (scalar ℝ): (-exp (log (2^(-25))))
Output (correctly rounded binary16, nearest): 0x8000
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.nearest (-rexp (log (1 / 2 ^ 25))) = ofNatBits 32768
Exact value: -0
Decimal (5 digits): -0
Certificate: exact value -2^-25, the midpoint of -2^-24 and 0; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16] (-exp (log (2^(-25))))

-- A subnormal of binary16, from an enclosure.
/--
info: #cas [round binary16]
Domain: closed real expression
Input (scalar ℝ): (exp (-10))
Output (correctly rounded binary16, nearest): 0x02FA
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.nearest (rexp (-10)) = ofNatBits 762
Exact value: 381 · 2^-23
Decimal (5 digits): 0.000045419
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16] (exp (-10))

-- An enclosure around `0` needs the sign of the value: `up` of a negative value is `-0`.
set_option linter.style.longLine false in
/--
info: #cas [round binary64 up]
Domain: closed real expression
Input (scalar ℝ): (-exp (-800))
Output (correctly rounded binary64, up): 0x8000000000000000
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.up (-rexp (-800)) = ofNatBits 9223372036854775808
Exact value: -0
Decimal (17 digits): -0
Certificate: an enclosure at 1888 bits, with the sign at 1888 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 up] (-exp (-800))

-- A positive sign instead: `up` gives the least subnormal, `2^-1074`.
/--
info: #cas [round binary64 up]
Domain: closed real expression
Input (scalar ℝ): (exp (-800))
Output (correctly rounded binary64, up): 0x0000000000000001
Theorem: roundReal FloatFormat.binary64 IEEERoundingMode.up (rexp (-800)) = ofNatBits 1
Exact value: 2^-1074
Decimal (17 digits): 4.9406564584124654 × 10^-324
Certificate: an enclosure at 1888 bits, with the sign at 1888 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary64 up] (exp (-800))

/-! ## Overflow -/

-- The overflow threshold `65520` is a breakpoint of the nearest modes, and its tie rounds to `+∞`.
set_option linter.style.longLine false in
/--
info: #cas [round binary16]
Domain: closed real expression
Input (scalar ℝ): (exp (log 65520))
Output (correctly rounded binary16, nearest): 0x7C00
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.nearest (rexp (log 65520)) = ofNatBits 31744
Exact value: +∞
Decimal (5 digits): +∞
Certificate: exact value 65520, the overflow threshold; ties go to the even encoding
Zero certificate: 2 atoms, 1 fact, multipliers of 1 and 1 term, 1 cofactor term

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16] (exp (log 65520))

-- Far above the largest finite value, `up` gives `+∞` from an enclosure.
/--
info: #cas [round binary16 up]
Domain: closed real expression
Input (scalar ℝ): (exp 12)
Output (correctly rounded binary16, up): 0x7C00
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.up (rexp 12) = ofNatBits 31744
Exact value: +∞
Decimal (5 digits): +∞
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16 up] (exp 12)

-- `towardZero` saturates instead, to the largest finite value `65504`.
/--
info: #cas [round binary16 towardZero]
Domain: closed real expression
Input (scalar ℝ): (exp 12)
Output (correctly rounded binary16, towardZero): 0x7BFF
Theorem: roundReal FloatFormat.binary16 IEEERoundingMode.towardZero (rexp 12) = ofNatBits 31743
Exact value: 2047 · 2^5
Decimal (5 digits): 65504
Certificate: an enclosure at 59 bits

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [round binary16 towardZero] (exp 12)

/-! ## The exact value of `N` -/

-- No round of `N` settles the digits of an exact `4`; the zero search proves the decimal.
set_option linter.style.longLine false in
/--
info: #cas [N 10]
Domain: closed real expression
Input (scalar ℝ): (sqrt 2 * sqrt 8)
Output (exact value): 4
Theorem: √2 * √8 = 4
Certificate: 2 atoms, 2 facts, a multiplier of 2 terms, 2 cofactor terms

[CAS.Command.details] More details
  [CAS.Command.computation] Certified exact value
    No round of the precision ladder resolves the digits; the certificate proves that the value is the nearest decimal of 10 significant digits
    Guarantee: the kernel checked the certificate that the value minus the decimal is 0
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Certified exact value
        Proposition: √2 * √8 = 4
        Validation: proof term checked by the kernel against this proposition
        Theorem: ZeroCert.eval_eq_zero
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [N 10] (sqrt 2 * sqrt 8)

-- Once printed an enclosure: `0` is now tried first when the first enclosure holds it.
/--
info: #cas [N 10]
Domain: closed real expression
Input (scalar ℝ): (sqrt 2 * sqrt 8 - 4)
Output (exact value): 0
Theorem: √2 * √8 - 4 = 0
Certificate: 2 atoms, 2 facts, a multiplier of 2 terms, 2 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [N 10] (sqrt 2 * sqrt 8 - 4)

-- A negative decimal, printed without trailing zeros.
/--
info: #cas [N 5]
Domain: closed real expression
Input (scalar ℝ): (-(sqrt 2 * sqrt 8) / 16)
Output (exact value): -0.25
Theorem: -(√2 * √8) / 16 = -1 / 4
Certificate: 2 atoms, 2 facts, a multiplier of 2 terms, 2 cofactor terms

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [N 5] (-(sqrt 2 * sqrt 8) / 16)

-- When the zero search proves nothing, `N` keeps its enclosure.
/--
info: #cas [N 10]
Domain: closed real expression
Input (scalar ℝ): (cos (pi / 3))
Output (certified decimal enclosure): [0.4999999999, 0.5000000001]

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [N 10] (cos (pi / 3))

/-! ## Bare `cas` -/

-- Bare `cas` proves a rounding goal over a format of FloatLib's catalog.
example : Model.roundReal FloatFormat.binary64 .nearest π =
    Model.ofNatBits 0x400921FB54442D18 := by
  cas

-- Bare `cas` over the term `FloatFormat.ieee 5 10`, whose `isIEEE` the kernel decides.
example : Model.roundReal (FloatFormat.ieee 5 10 (by decide) (by decide)) .nearest π =
    Model.ofNatBits 0x4248 := by
  cas

-- A rounding theorem of bare `cas` depends on the standard axioms only.
/-- Ramanujan's approximation of `π` rounds to the binary64 value of `π`. -/
theorem round_ramanujan : Model.roundReal FloatFormat.binary64 .nearest
    (log (640320 ^ 3 + 744) / √163) = Model.ofNatBits 0x400921FB54442D18 := by
  cas

/-- info: 'CAS.Examples.Constant.Round.round_ramanujan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_ramanujan

-- Another word fails without a refutation, since `ofNatBits` reads its word modulo the width.
/-- error: cas could not -/
#guard_msgs (error, substring := true) in
example : Model.roundReal FloatFormat.binary64 .nearest π =
    Model.ofNatBits 0x400921FB54442D19 := by
  cas

-- `zeroSign := true` is not the statement of a rounding certificate, so `cas` declines it.
/-- error: cas could not -/
#guard_msgs (error, substring := true) in
example : Model.roundReal FloatFormat.binary64 .nearest π true =
    Model.ofNatBits 0x400921FB54442D18 := by
  cas

/-! ## Refusals -/

-- A format that is not IEEE is refused: FloatLib's rounding test holds for IEEE formats only.
set_option linter.style.longLine false in
/--
error: the format `e4m3` is not an IEEE format (`FloatFormat.isIEEE` is false for it). The float arithmetic of `cega` and the rounding of `#cas [round]` take IEEE formats only; `FloatFormat.ieee 4 3` has the same widths
-/
#guard_msgs (error) in
#cas [round e4m3] (pi)

-- A direction that is not one is refused, with the list of the six.
set_option linter.style.longLine false in
/--
error: `sideways` is not a rounding direction; the directions are `nearest`, `nearestAway`, `towardZero`, `up`, `down`, `away`
-/
#guard_msgs (error) in
#cas [round binary64 sideways] (pi)

-- A free symbol is refused before any search: `round` needs a closed expression.
/--
error: round needs a closed expression; free symbols: x
-/
#guard_msgs (error) in
#cas [round binary64] (x)

-- About `-2.6 × 10^-869`, inside the last enclosure: without its sign no rounding is certified.
set_option linter.style.longLine false in
/--
error: round, the sign of the value: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [-4.5224 × 10^-569, 0], of width 4.5224 × 10^-569
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [round binary64 towardZero] (-exp (-2000))

-- The value minus the breakpoint `1`, about `10^-1303`, is inside the last enclosure.
set_option linter.style.longLine false in
/--
error: round, the sign of the value minus the breakpoint 1: undecided within cas.constant.maxBits = 2048 bits; raise the option
Last enclosure, at 1888 bits: [0, 4.5224 × 10^-569], of width 4.5224 × 10^-569
The value is 0, or closer to 0 than 1888 bits resolve.
No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error) in
#cas [round binary64 up] (1 + exp (-3000))

-- Bare `cas` refuses the same rounding with the same reason, in the report of its route.
set_option linter.style.longLine false in
/--
Registered route constantIdentity:
  cas, the sign of the value minus the breakpoint 1: undecided within cas.constant.maxBits = 2048 bits; raise the option
  Last enclosure, at 1888 bits: [0, 4.5224 × 10^-569], of width 4.5224 × 10^-569
  The value is 0, or closer to 0 than 1888 bits resolve.
  No zero certificate: the numerator does not reduce to 0 over the relations of the radicals, rational powers, exponentials and logarithms.
-/
#guard_msgs (error, substring := true) in
example : Model.roundReal FloatFormat.binary64 .up (1 + Real.exp (-3000)) =
    Model.ofNatBits 0x3FF0000000000001 := by
  cas

-- At 64 bits the enclosure of `π` meets more than five encodings of binary128.
set_option linter.style.longLine false in
/--
error: round: undecided within cas.constant.maxBits = 64 bits; raise the option
Last enclosure, at 59 bits: [3.1415, 3.1416], of width 1.7348 × 10^-18
The enclosure holds more than one breakpoint of the direction, or meets more than 5 encodings of the format.
-/
#guard_msgs (error) in
set_option cas.constant.maxBits 64 in
#cas [round binary128] (pi)

-- Under bare `cas` this refusal once ended with an empty reason line.
set_option linter.style.longLine false in
/--
Registered route constantIdentity:
  cas: undecided within cas.constant.maxBits = 64 bits; raise the option
  Last enclosure, at 59 bits: [3.1415, 3.1416], of width 1.7348 × 10^-18
  The enclosure holds more than one breakpoint of the direction, or meets more than 5 encodings of the format.
-/
#guard_msgs (error, substring := true) in
set_option cas.constant.maxBits 64 in
example : Model.roundReal FloatFormat.binary128 .nearest π =
    Model.ofNatBits 0x4000921FB54442D18469898CC51701B8 := by
  cas

end CAS.Examples.Constant.Round
