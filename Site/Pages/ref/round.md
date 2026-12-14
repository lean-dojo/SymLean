+++
id = "round"
kind = "mode"
title = "round"
summary = "The correctly rounded floating-point value of a closed real expression, with a theorem that it is right."
forms = ["CAS.Command.casRoundCommand"]
see_also = ["N", "sign", "cas", "cega", "options"]
guide = "numerics"
+++

::: usage
`#cas [round ‹fmt›] ‹e›`
: rounds the closed real expression ‹e› to the nearest value of the IEEE binary format ‹fmt›, ties to even, with a theorem that says so.
`#cas [round ‹fmt› ‹mode›] ‹e›`
: rounds in the direction ‹mode›: `nearest`, `nearestAway`, `towardZero`, `up`, `down` or `away`, FloatLib's six. The last is MPFR's rounding away from zero, which IEEE 754 doesn't have.
:::

`round` gives the storage word of the correctly rounded value in hexadecimal and proves `Model.roundReal fmt mode e = Model.ofNatBits w` in FloatLib's terms: the rounding of the real number ‹e› is the float whose bits are $w$. The theorem is about Mathlib's real functions and FloatLib's model of the format, and Lean's kernel checks its proof. For $e^{\pi\sqrt{163}}$, which is $640320^3 + 744 - 7.4993 \times 10^{-13}$ to five digits, binary64 gives `0x438D25C31625A017`, the value $262537412640768736$.

## Details and Options

- ‹fmt› is a format of FloatLib's catalog, `binary16`, `bfloat16`, `binary32`, `binary64`, `binary128` or `binary256`, a term `(ieee e f)` with $e$ exponent bits and $f$ fraction bits, or a string such as `"binary(p := 113, emax := 16383)"`, as for the arithmetic of [[cega]]. A format that is not IEEE, such as `e4m3`, is refused. The theorem is stated over the catalog's format when ‹fmt› names one, and over `FloatFormat.ieee e f` otherwise.
- The report gives the word, the exact value of the float as $m \cdot 2^k$ with $m$ odd, its decimal with as many significant digits as a round trip through the format needs ($17$ for binary64, $9$ for binary32, $4$ for bfloat16), and what the proof rests on: an enclosure and its precision, or, for a value on a rounding boundary, the boundary and the atoms, facts, multiplier terms and cofactor terms of the zero certificate that puts the value there. It also lists the rewrites of degenerate nodes of ‹e› that the proof uses. The theorem is FloatLib's rounding with `zeroSign := false`, so an exact zero rounds to $+0$. A value beyond the largest finite float rounds to $\pm\infty$ when the direction moves it away from $0$, and to the largest finite float of its sign when it moves it toward $0$ (`towardZero`, `down` for a positive value, `up` for a negative one); the nearest modes round to $\pm\infty$ from the overflow threshold on, the midpoint of the largest finite float and the next power of $2$.
- The search is Ziv's loop. It encloses ‹e› at 59, 118, 236, 472, 944 and 1888 bits, as [[sign]] does, and stops at the first interval that FloatLib's rounding test settles: every real number in it rounds to the same float. Near $0$ the test also uses the sign of ‹e›: an interval strictly within half the least positive float of $0$ settles, since every real number of that sign in it rounds to the same float. The sign comes from the sign search of [[sign]], and the kernel checks its certificate with the rest.
- An interval that holds a rounding boundary does not settle the rounding unless the boundary is an end that rounds with the rest: a float for a directed mode, the midpoint of two floats for a nearest mode. An interval with a boundary other than $0$ strictly inside settles nothing, at any precision, so for a value exactly on a boundary the loop alone may never stop. When an interval holds one boundary, `round` asks the sign search of [[sign]] for the sign of ‹e› minus the boundary. A sign settles the rounding at a later precision. Without one, the zero search and the answer search of [[sign]], without its identity path, can prove that ‹e› is the boundary, which FloatLib then rounds exactly. So $e^{\log(1 + 2^{-53})}$, the midpoint of $1$ and $1 + 2^{-52}$, rounds to $1$ ties to even and to $1 + 2^{-52}$ ties away from zero.
- A value that no interval separates from a boundary, and that neither the zero search nor the answer search proves equal to it, is refused with the last interval, as is a value closer to $0$ than the last interval resolves. So is a value whose interval at the last precision still holds more than one boundary or meets more than 5 floats.
- When no precision gives an interval, as for a quotient by $0$, `round` rewrites the degenerate node by the value that Lean's total functions give it, as [[sign]] does, and rounds the result: $\pi + 1/(\sqrt2\sqrt2 - 2)$ rounds as $\pi$, by `div_zero`.
- The option `cas.constant.maxBits`, 2048 unless you set it, is the largest working precision. The limits of [[sign]] on exponents and on the logarithms of exponentials and powers apply here too.
- Bare [[cas]] proves a goal `Model.roundReal fmt mode x = Model.ofNatBits w` for a closed real term $x$, an IEEE format `fmt` whose widths are numerals, a direction and a numeral $w$, with the same search. A goal with another word fails without being refuted, since `Model.ofNatBits` reads its word modulo the width of the format.

## Examples

### Basic Examples

The near-integer $e^{\pi\sqrt{163}}$ in binary64:

```lean
#cas [round binary64] (exp (pi * sqrt 163))
```

---

$\pi$ in binary64 and binary32, and $e$ in bfloat16:

```lean
#cas [round binary64] (pi)
```

```lean
#cas [round binary32] (pi)
```

```lean
#cas [round bfloat16] (E)
```

### Scope

A value at the midpoint of two floats goes to the zero search, and the direction decides the tie:

```lean
#cas [round binary64] (exp (log (1 + 2^(-53))))
```

```lean
#cas [round binary64 nearestAway] (exp (log (1 + 2^(-53))))
```

---

An exact value that is a float rounds to itself in every direction:

```lean
#cas [round binary64 down] ((sqrt 2 + sqrt 3)^2 - 2 * sqrt 6)
```

---

An exact zero rounds to $+0$:

```lean
#cas [round binary64] (log (1 + sqrt 2) + log (sqrt 2 - 1))
```

---

A value above the largest finite float of binary16 rounds up to $+\infty$:

```lean
#cas [round binary16 up] (exp 12)
```

---

A quotient by $0$ is rewritten before the rounding:

```lean
#cas [round binary64] (pi + 1 / (sqrt 2 * sqrt 2 - 2))
```

### Applications

The same search proves the rounding in a proof. Only the three standard axioms are used:

```lean
open FloatLib.Floats.Formats.BinaryInterchange in
theorem round_pi : Model.roundReal FloatFormat.binary64 .nearest Real.pi =
    Model.ofNatBits 0x400921FB54442D18 := by
  cas

#print axioms round_pi
```

### Properties and Relations

Ramanujan's $\log(640320^3 + 744)/\sqrt{163}$ differs from $\pi$ by about $2.2374 \times 10^{-31}$, which [[sign]] proves, and rounds to the same binary64 float:

```lean
#cas [round binary64] (log (640320^3 + 744) / sqrt 163)
```

---

[[N]] gives digits instead of a float, and the exact value of a short decimal:

```lean
#cas [N 10] (sqrt 2 * sqrt 8)
```

### Possible Issues

A format that is not IEEE is refused:

```lean error
#cas [round e4m3] (pi)
```

---

A value closer to $0$ than the last interval resolves is refused, so $-e^{-2000}$, about $-2.5765 \times 10^{-869}$, gets no rounding to $-0$:

```lean error
#cas [round binary64 towardZero] (-exp (-2000))
```

---

The same holds near a rounding boundary. $1 + e^{-3000}$ lies just above the float $1$, closer than 1888 bits resolve, and it isn't $1$, so neither the sign search nor the zero search settles it:

```lean error
#cas [round binary64 up] (1 + exp (-3000))
```
