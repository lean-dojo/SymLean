/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Pipeline.BottomUp
public import CAS.ClosedForm.Pipeline.Passes.NumericLiteral

/-!
# Numeral factors of square roots

The side pass that takes the largest square factor of a root's numeric content out of the root,
`sqrt (k * k * X) = k * sqrt X`:

* a perfect square leaves nothing under the root:
  * `sqrt 9` becomes `3`;
  * `sqrt (1 / 4)` becomes `1/2`;
  * `sqrt (rat 1 4)` becomes `1/2`;
* a square factor comes out:
  * `sqrt 8` becomes `2 * sqrt 2`;
  * `sqrt (4 * x)` becomes `2 * sqrt x`;
  * `sqrt (8 * x * a + 4 * v ^ 2)` becomes `2 * sqrt (2 * x * a + v ^ 2)`;
* a root with no square factor is left alone:
  * `sqrt 2`;
  * `sqrt (4 * x + 2)`.

The polynomial normalizer treats a root as an atom, so without this pass neither `sqrt 9 - 3`
nor `sqrt (4 * x) - 2 * sqrt x` normalizes to zero.

## Main definitions

* `perfectSquareRoot?`, `perfectSquareRootRat?`: checked perfect-square roots of numerals.
* `radicandContent`, `squarePart`: a guess at the square factor of a radicand's numeric content.
* `divideContent?`: the exact division of every coefficient of a radicand by a natural number.
* `sqrtSquareFactor`: a root with that square factor taken out.
* `sqrtNumeralCleanup`: the rewrite of one square-root node.
* `sqrtNumeralSidePass`: the pass, named `sqrt-numeral`; it records no obligation.

## Main results

* `sqrt_cast_eq_of_perfectSquareRootRat?`: an accepted root is the real square root of the
  radicand.
* `eval_of_divideContent?`: an exact division gives the radicand as the divisor times the quotient.
* `eval_sqrtSquareFactor`: taking the square factor out preserves evaluation, with no condition.
* `eval_sqrtNumeralCleanup`, `eval_sqrtNumeralDeepCleanup`: the rewrites preserve evaluation
  unconditionally.

## Implementation notes

We find the candidate root of a natural numeral by a fuel-bounded bisection
(`integerSqrtBisect`), which the kernel evaluates like every other step of the normalizer;
`Nat.sqrt` of the core library is defined by well-founded recursion, which the kernel does not
reduce reliably. The candidate `k` is accepted only when `k * k = n` holds, checked inside the
pass (`checkSquareRoot?`), so the search is untrusted and the soundness theorem depends only on
the check. A rational radicand is accepted when it is nonnegative and its numerator and
denominator are both perfect squares (`perfectSquareRootRat?`). The radicand may be a literal
`nat`, `int`, or `rat` node or a quotient of two such literals with nonzero denominator
(`radicandValue?`, through the numeric parser `NumericLiteral.parse?`). The real identity behind
the rewrite is `Real.sqrt_mul_self`.

A square factor is found the same way, by a search that is not trusted and a check that decides:

1. `radicandContent` guesses the numeric content of the radicand, the gcd of the coefficients of
   a sum;
2. `squarePart` finds the largest square factor `k * k` of that content by trial division by
   `p = 2, 3, ...`, in at most 100 steps, each of which divides by `p * p` or moves on to
   `p + 1`, so a factor `p * p` with `p` past about 100 may stay under the root;
3. `divideContent?` divides every coefficient of the radicand by `k * k` and fails unless each
   division is exact, so `sqrtSquareFactor` rewrites only a radicand that
   `eval_of_divideContent?` shows to be `k * k` times the quotient.

For `8 * x * a + 4 * v ^ 2`, the content is `4`, so `k = 2`, and the quotient is
`2 * x * a + v ^ 2`.

`sqrt (k * k * X) = k * sqrt X` holds for every real `X`, since `k ≥ 0`; where `X < 0` both sides
are `0` (`Real.sqrt_mul`, `Real.sqrt_mul_self`). So this rewrite records no condition either.

## References

* Aaron Meurer, Christopher P. Smith, Mateusz Paprocki, Ondřej Čertík, Sergey B. Kirpichev,
  Matthew Rocklin, AMiT Kumar, Sergiu Ivanov, Jason K. Moore, Sartaj Singh, Thilina Rathnayake,
  Sean Vig, Brian E. Granger, Richard P. Muller, Francesco Bonazzi, Harsh Gupta, Shivam Vats,
  Fredrik Johansson, Fabian Pedregosa, Matthew J. Curry, Andy R. Terrel, Štěpán Roučka,
  Ashutosh Saboo, Isuru Fernando, Sumith Kulal, Robert Cimrman and Anthony Scopatz, "SymPy:
  symbolic computing in Python", *PeerJ Computer Science* 3 (2017), e103,
  <https://doi.org/10.7717/peerj-cs.103>. Its `sqrt` takes the square factor of a numeral out of a
  root (`sqrt(8)` is `2*sqrt(2)`),
  <https://docs.sympy.org/latest/modules/functions/elementary.html#sympy.functions.elementary.miscellaneous.sqrt>.
  Compared with version 1.14.0, which gives `2*sqrt(2)*sqrt(x)` for `sqrt(8*x)`, not
  `2*sqrt(2*x)`, and keeps the factor in the root of a sum.
-/

@[expose] public section

namespace CAS.Verified.Expr

/-- Bisection for the integer square root of `n` on the bracket `[lo, hi)`, which the caller
starts with `lo * lo ≤ n < hi * hi`; the bracket is halved until it is a unit interval or the
fuel runs out. The result is checked by `checkSquareRoot?`, so no property is proved here. -/
def integerSqrtBisect (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then lo
      else
        let mid := (lo + hi) / 2
        if mid * mid ≤ n then integerSqrtBisect n fuel mid hi
        else integerSqrtBisect n fuel lo mid

/-- Accept `k` as the square root of `n` exactly when `k * k = n`. -/
def checkSquareRoot? (n k : Nat) : Option Nat :=
  if k * k = n then some k else none

/-- An accepted root squares to the radicand. -/
theorem mul_self_eq_of_checkSquareRoot? {n k k' : Nat} (h : checkSquareRoot? n k = some k') :
    k' * k' = n := by
  unfold checkSquareRoot? at h
  split_ifs at h with hk
  exact Option.some.inj h ▸ hk

/-- The square root of a natural numeral that is a perfect square: the bisection candidate,
accepted only if its square is `n`. The fuel `n + 1` exceeds the number of halvings of the
initial bracket `[0, n + 1)`. -/
def perfectSquareRoot? (n : Nat) : Option Nat :=
  checkSquareRoot? n (integerSqrtBisect n (n + 1) 0 (n + 1))

/-- An accepted natural root squares to the radicand. -/
theorem mul_self_eq_of_perfectSquareRoot? {n k : Nat} (h : perfectSquareRoot? n = some k) :
    k * k = n :=
  mul_self_eq_of_checkSquareRoot? h

/-- The square root of a rational numeral when it is nonnegative and its numerator and
denominator are perfect squares. -/
def perfectSquareRootRat? (q : Rat) : Option Rat :=
  if q < 0 then none
  else
    match perfectSquareRoot? q.num.toNat, perfectSquareRoot? q.den with
    | some k, some m => some ((k : Rat) / (m : Rat))
    | _, _ => none

/-- An accepted rational root is the real square root of the radicand
(`Real.sqrt_mul_self`). -/
theorem sqrt_cast_eq_of_perfectSquareRootRat? {q r : Rat}
    (h : perfectSquareRootRat? q = some r) : Real.sqrt (q : ℝ) = (r : ℝ) := by
  unfold perfectSquareRootRat? at h
  split_ifs at h with hq
  split at h
  · rename_i k m hk hm
    obtain rfl := Option.some.inj h
    have hnum : (q.num : ℝ) = k * k := by
      rw [← Int.toNat_of_nonneg (Rat.num_nonneg.mpr (not_lt.mp hq)),
        ← mul_self_eq_of_perfectSquareRoot? hk]
      push_cast
      ring
    have hden : (q.den : ℝ) = m * m := by
      exact_mod_cast (mul_self_eq_of_perfectSquareRoot? hm).symm
    rw [Rat.cast_def, hnum, hden, mul_div_mul_comm, Real.sqrt_mul_self (by positivity)]
    push_cast
    ring
  · cases h

/-- The exact rational value of a numeral radicand: a literal `nat`, `int`, or `rat` node, or a
quotient of two such literals with nonzero denominator. -/
def radicandValue? {ι : Type*} : Verified.Expr ι → Option Rat
  | .div a b =>
      match NumericLiteral.parse? a, NumericLiteral.parse? b with
      | some qa, some qb => if qb = 0 then none else some (qa / qb)
      | _, _ => none
  | expr => NumericLiteral.parse? expr

/-- A radicand with a recognized value evaluates to that value. -/
theorem eval_radicandValue? {ι : Type*} (ρ : ι → ℝ) (expr : Verified.Expr ι) (q : Rat)
    (h : radicandValue? expr = some q) : expr.eval ρ = (q : ℝ) := by
  cases expr
  case div a b =>
    simp only [radicandValue?] at h
    split at h
    · rename_i qa qb ha hb
      split_ifs at h
      obtain rfl := Option.some.inj h
      simp [NumericLiteral.eval_parse?_eq_some ρ a qa ha,
        NumericLiteral.eval_parse?_eq_some ρ b qb hb]
    · cases h
  all_goals exact NumericLiteral.eval_parse?_eq_some ρ _ q h

/-! ### Square factors of a radicand -/

/-- A guess at the numeric content of a radicand, which `divideContent?` checks:

* a literal: its numerator;
* a sum or difference: the gcd over its terms;
* a negation: the content of its argument;
* a product: the product over its factors;
* a quotient: the content of its numerator;
* anything else: `1`. -/
def radicandContent {ι : Type*} : Verified.Expr ι → Nat
  | .nat n => n
  | .int n => n.natAbs
  | .rat num _ => num.natAbs
  | .add a b | .sub a b => Nat.gcd (radicandContent a) (radicandContent b)
  | .neg a => radicandContent a
  | .mul a b => radicandContent a * radicandContent b
  | .div a _ => radicandContent a
  | _ => 1

/-- Trial division for the square part of `g`: divide `g` by `p * p` while it can, multiplying
the accumulator by `p`, and move on to `p + 1` when it cannot, until `p * p` exceeds `g` or the
fuel runs out. The result is checked by `divideContent?`, so no property is proved here. -/
def squarePartAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, p, g, acc =>
      if g < p * p then acc
      else if g % (p * p) = 0 then squarePartAux fuel p (g / (p * p)) (acc * p)
      else squarePartAux fuel (p + 1) g acc

/-- The largest `k` with `k * k` dividing `g` that 100 steps of trial division find: `2` for `8`,
`6` for `72`, and `1` for `0`, for `1` and for a squarefree `g`. -/
def squarePart (g : Nat) : Nat :=
  if g = 0 then 1 else squarePartAux 100 2 g 1

/-- The product `c * b` for a quotient coefficient `c`, without a factor `1`: `b` for `1`, `-b`
for `-1`. -/
def mulCoefficient {ι : Type*} : Verified.Expr ι → Verified.Expr ι → Verified.Expr ι
  | .nat 1, b => b
  | .int (.ofNat 1), b => b
  | .int (.negSucc 0), b => .neg b
  | c, b => .mul c b

/-- `mulCoefficient` is the product. -/
theorem eval_mulCoefficient {ι : Type*} (ρ : ι → ℝ) (c b : Verified.Expr ι) :
    (mulCoefficient c b).eval ρ = c.eval ρ * b.eval ρ := by
  unfold mulCoefficient
  split <;> simp_all [Verified.Expr.eval]

/-- Divide the coefficients of a radicand by `k`, exactly, or give `none` when a division is not
exact:

* a literal: its numeral;
* a sum or difference: each term;
* a negation: its argument;
* a product: one factor, the first that divides;
* a quotient: its numerator. -/
def divideContent? {ι : Type*} (k : Nat) : Verified.Expr ι → Option (Verified.Expr ι)
  | .nat n => if n % k = 0 then some (.nat (n / k)) else none
  | .int n => if n % (k : Int) = 0 then some (.int (n / k)) else none
  | .rat num den => if num % (k : Int) = 0 then some (.rat (num / k) den) else none
  | .add a b =>
      match divideContent? k a, divideContent? k b with
      | some a', some b' => some (.add a' b')
      | _, _ => none
  | .sub a b =>
      match divideContent? k a, divideContent? k b with
      | some a', some b' => some (.sub a' b')
      | _, _ => none
  | .neg a =>
      match divideContent? k a with
      | some a' => some (.neg a')
      | none => none
  | .mul a b =>
      match divideContent? k a with
      | some a' => some (mulCoefficient a' b)
      | none =>
          match divideContent? k b with
          | some b' => some (.mul a b')
          | none => none
  | .div a b =>
      match divideContent? k a with
      | some a' => some (.div a' b)
      | none => none
  | _ => none

/-- An exact division by `k`: the radicand is `k` times the quotient, at every valuation. -/
theorem eval_of_divideContent? {ι : Type*} (ρ : ι → ℝ) (k : Nat) :
    ∀ (expr expr' : Verified.Expr ι), divideContent? k expr = some expr' →
      expr.eval ρ = (k : ℝ) * expr'.eval ρ := by
  intro expr
  induction expr with
  | nat n =>
      intro expr' h
      simp only [divideContent?] at h
      split_ifs at h with hn
      obtain rfl := Option.some.inj h
      have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero hn
      simp only [Verified.Expr.eval]
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  | int n =>
      intro expr' h
      simp only [divideContent?] at h
      split_ifs at h with hn
      obtain rfl := Option.some.inj h
      have hdvd : (k : Int) ∣ n := Int.dvd_of_emod_eq_zero hn
      simp only [Verified.Expr.eval]
      exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
  | rat num den =>
      intro expr' h
      simp only [divideContent?] at h
      split_ifs at h with hn
      obtain rfl := Option.some.inj h
      have hdvd : (k : Int) ∣ num := Int.dvd_of_emod_eq_zero hn
      have hcast : (num : ℝ) = (k : ℝ) * ((num / k : Int) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
      simp only [Verified.Expr.eval]
      rw [hcast, mul_div_assoc]
  | add a b iha ihb =>
      intro expr' h
      simp only [divideContent?] at h
      split at h
      · rename_i a' b' ha hb
        obtain rfl := Option.some.inj h
        simp only [Verified.Expr.eval, iha a' ha, ihb b' hb]
        ring
      · cases h
  | sub a b iha ihb =>
      intro expr' h
      simp only [divideContent?] at h
      split at h
      · rename_i a' b' ha hb
        obtain rfl := Option.some.inj h
        simp only [Verified.Expr.eval, iha a' ha, ihb b' hb]
        ring
      · cases h
  | neg a iha =>
      intro expr' h
      simp only [divideContent?] at h
      split at h
      · rename_i a' ha
        obtain rfl := Option.some.inj h
        simp only [Verified.Expr.eval, iha a' ha]
        ring
      · cases h
  | mul a b iha ihb =>
      intro expr' h
      simp only [divideContent?] at h
      split at h
      · rename_i a' ha
        obtain rfl := Option.some.inj h
        simp only [Verified.Expr.eval, eval_mulCoefficient, iha a' ha]
        ring
      · split at h
        · rename_i b' hb
          obtain rfl := Option.some.inj h
          simp only [Verified.Expr.eval, ihb b' hb]
          ring
        · cases h
  | div a b iha _ =>
      intro expr' h
      simp only [divideContent?] at h
      split at h
      · rename_i a' ha
        obtain rfl := Option.some.inj h
        simp only [Verified.Expr.eval, iha a' ha]
        ring
      · cases h
  | _ => intro expr' h; simp [divideContent?] at h

/-- Take the largest square factor `k * k` of the numeric content out of a root,
`sqrt (k * k * X) = k * sqrt X`, when every coefficient of the radicand divides exactly, and
leave the root alone otherwise:

* `sqrt 8` becomes `2 * sqrt 2`;
* `sqrt (4 * x)` becomes `2 * sqrt x`;
* `sqrt (8 * x * a + 4 * v ^ 2)` becomes `2 * sqrt (2 * x * a + v ^ 2)`;
* `sqrt (4 * x + 2)` is left alone. -/
def sqrtSquareFactor {ι : Type*} (a : Verified.Expr ι) : Verified.Expr ι :=
  let k := squarePart (radicandContent a)
  if 2 ≤ k then
    match divideContent? (k * k) a with
    | some a' => .mul (.nat k) (.sqrt a')
    | none => .sqrt a
  else .sqrt a

/-- `sqrt (k * k * X) = k * sqrt X` for every real `X`, since `k ≥ 0` (`Real.sqrt_mul`,
`Real.sqrt_mul_self`): the rewrite needs no condition. -/
theorem eval_sqrtSquareFactor {ι : Type*} (ρ : ι → ℝ) (a : Verified.Expr ι) :
    (sqrtSquareFactor a).eval ρ = Real.sqrt (a.eval ρ) := by
  unfold sqrtSquareFactor
  dsimp only
  split_ifs
  · split
    · rename_i a' h
      rw [eval_of_divideContent? ρ _ a a' h]
      simp only [Verified.Expr.eval, Nat.cast_mul]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    · rfl
  · rfl

/-- Rewrite one node:

* a root of a perfect-square numeral: its value;
* any other root: the square factor of its numeric content taken out (`sqrtSquareFactor`);
* any other node: unchanged. -/
def sqrtNumeralCleanup {ι : Type*} : Verified.Expr ι → Verified.Expr ι
  | .sqrt a =>
      match radicandValue? a with
      | some q =>
          match perfectSquareRootRat? q with
          | some r => mkRatConst r
          | none => sqrtSquareFactor a
      | none => sqrtSquareFactor a
  | expr => expr

/-- The node rewrite preserves evaluation. -/
theorem eval_sqrtNumeralCleanup {ι : Type*} (ρ : ι → ℝ) (expr : Verified.Expr ι) :
    (sqrtNumeralCleanup expr).eval ρ = expr.eval ρ := by
  cases expr
  case sqrt a =>
    cases hq : radicandValue? a with
    | none => simp only [sqrtNumeralCleanup, hq, eval_sqrtSquareFactor, Verified.Expr.eval]
    | some q =>
        cases hr : perfectSquareRootRat? q with
        | none => simp only [sqrtNumeralCleanup, hq, hr, eval_sqrtSquareFactor, Verified.Expr.eval]
        | some r =>
            simp only [sqrtNumeralCleanup, hq, hr, eval_mkRatConst, Verified.Expr.eval]
            rw [eval_radicandValue? ρ a q hq, sqrt_cast_eq_of_perfectSquareRootRat? hr]
  all_goals rfl

/-- Apply `sqrtNumeralCleanup` to a rebuilt node. The inherited conditions are passed through and
no new one is recorded. -/
def sqrtNumeralTopAfter {ι : Type*} (rebuilt : Verified.Expr ι)
    (inherited : List (Verified.Expr ι)) : Alg.NormResult ι :=
  { expr := sqrtNumeralCleanup rebuilt, nonzero := inherited }

/-- `sqrtNumeralCleanup` at every node of an expression, bottom up. -/
def sqrtNumeralDeepCleanup {ι : Type*} [DecidableEq ι] : Verified.Expr ι → Alg.NormResult ι :=
  BottomUp.run sqrtNumeralTopAfter

/-- The bottom-up cleanup records no side condition. -/
theorem sqrtNumeralDeepCleanup_nonzero {ι : Type*} [DecidableEq ι] (expr : Verified.Expr ι) :
    (sqrtNumeralDeepCleanup expr).nonzero = [] := by
  induction expr <;> simp_all [sqrtNumeralDeepCleanup, BottomUp.run, sqrtNumeralTopAfter]

/-- Soundness of the bottom-up cleanup: the result has the value of the input at every
valuation, with no hypothesis. -/
theorem eval_sqrtNumeralDeepCleanup {ι : Type*} [DecidableEq ι] (ρ : ι → ℝ)
    (expr : Verified.Expr ι) :
    (sqrtNumeralDeepCleanup expr).expr.eval ρ = expr.eval ρ :=
  BottomUp.eval_run sqrtNumeralTopAfter (fun _ _ h ↦ h)
    (fun ρ rebuilt _ _ ↦ eval_sqrtNumeralCleanup ρ rebuilt) ρ expr
    (fun d hd ↦ by
      rw [show (BottomUp.run sqrtNumeralTopAfter expr).nonzero = [] from
        sqrtNumeralDeepCleanup_nonzero expr] at hd
      simp at hd)

/-- Side pass taking the square factor of the numeric content out of every root, and evaluating
the roots of perfect-square numerals; it records no obligation. -/
def sqrtNumeralSidePass {ι : Type*} [DecidableEq ι] : SidePass ι where
  name := "sqrt-numeral"
  run := sqrtNumeralDeepCleanup
  sound ρ expr _ := eval_sqrtNumeralDeepCleanup ρ expr

end CAS.Verified.Expr
