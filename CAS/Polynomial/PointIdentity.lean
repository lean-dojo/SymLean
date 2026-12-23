/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Expr.Substitution
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Polynomial identities in one variable from one value

A polynomial with integer coefficients that is `0` at a natural number above the sum of the absolute
values of its coefficients is the zero polynomial (`Majorizes.eq_zero`). `Verified.Expr.vanishes`
decides with it whether an expression in one variable is `0` everywhere: `majorantAt` bounds that
sum, and `fractionAt` evaluates the expression at one integer above the bound. The kernel computes
sums, products and powers of natural numbers of any size in one step each, so the check costs a few
such operations for each node of the expression, whatever its degree, and expands no product.

`telescopes F f` checks this way, with the numerators and denominators of `F` and `f` read off the
expressions, the identity `F (x) + f (x + 1) = F (x + 1)` with the denominators cleared, and
`eval_add_eval_eq_of_telescopes` gives the identity wherever the three denominators are nonzero.
It is the induction step of a closed form `F` of `∑ f`, as in `#cas [sum k a n]`, where `ring` would
build a proof term for each product of two monomials.
-/

@[expose] public section

namespace CAS.Verified.Expr

open Polynomial

/-- The power `z ^ k`, through the power of the natural number `|z|`, which the kernel computes in
one step. -/
def intPow (z : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ z then ((z.natAbs ^ k : ℕ) : ℤ)
  else if k % 2 = 0 then ((z.natAbs ^ k : ℕ) : ℤ) else -((z.natAbs ^ k : ℕ) : ℤ)

/-- `intPow` is the power of an integer. -/
theorem intPow_eq (z : ℤ) (k : ℕ) : intPow z k = z ^ k := by
  unfold intPow
  split_ifs with hz hk
  · push_cast; rw [abs_of_nonneg hz]
  · push_cast; exact (Nat.even_iff.mpr hk).pow_abs z
  · push_cast
    rw [abs_of_neg (not_le.mp hz), (Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp hk)).neg_pow, neg_neg]

/-- The value of an expression in one variable at the integer `x`, as a numerator and a denominator
that are not reduced. The denominator does not depend on `x`. It is `0` when the expression is not
built from numerals, the variable, `+`, `-`, `*`, natural powers and division by an expression
without the variable. -/
def fractionAt (x : ℤ) : Expr (Fin 1) → ℤ × ℕ
  | .nat n => (n, 1)
  | .int n => (n, 1)
  | .rat p q => (p, q)
  | .var _ => (x, 1)
  | .add a b =>
      let (p, q) := fractionAt x a
      let (r, s) := fractionAt x b
      (p * s + r * q, q * s)
  | .sub a b =>
      let (p, q) := fractionAt x a
      let (r, s) := fractionAt x b
      (p * s - r * q, q * s)
  | .mul a b =>
      let (p, q) := fractionAt x a
      let (r, s) := fractionAt x b
      (p * r, q * s)
  | .neg a =>
      let (p, q) := fractionAt x a
      (-p, q)
  | .pow a n =>
      let (p, q) := fractionAt x a
      (intPow p n, q ^ n)
  | .div a b =>
      let (p, q) := fractionAt x a
      let (r, s) := fractionAt 0 b
      if b.containsVar 0 = true ∨ s = 0 then (0, 0)
      else (if 0 ≤ r then p * s else -(p * s), q * r.natAbs)
  | _ => (0, 0)

/-- The numerator and the denominator of `fractionAt` at the natural number `y`, with every numeral
replaced by its absolute value and every difference by a sum: the value of a polynomial whose
coefficients bound the absolute values of those of the numerator (`Majorizes`). -/
def majorantAt (y : ℕ) : Expr (Fin 1) → ℕ × ℕ
  | .nat n => (n, 1)
  | .int n => (n.natAbs, 1)
  | .rat p q => (p.natAbs, q)
  | .var _ => (y, 1)
  | .add a b | .sub a b =>
      let (p, q) := majorantAt y a
      let (r, s) := majorantAt y b
      (p * s + r * q, q * s)
  | .mul a b =>
      let (p, q) := majorantAt y a
      let (r, s) := majorantAt y b
      (p * r, q * s)
  | .neg a => majorantAt y a
  | .pow a n =>
      let (p, q) := majorantAt y a
      (p ^ n, q ^ n)
  | .div a b =>
      let (p, q) := majorantAt y a
      let (r, s) := fractionAt 0 b
      (p * s, q * r.natAbs)
  | _ => (0, 0)

/-- Whether an expression in one variable is a polynomial that is `0` everywhere, by its value at
one integer that exceeds the sum of the absolute values of its coefficients. -/
def vanishes (expr : Expr (Fin 1)) : Bool :=
  let (value, den) := fractionAt ((majorantAt 1 expr).1 + 1 : ℕ) expr
  decide (den ≠ 0) && decide (value = 0)

/-- The coefficients of `Q` bound the absolute values of the coefficients of `P`. -/
def Majorizes (Q : ℕ[X]) (P : ℤ[X]) : Prop := ∀ i, (P.coeff i).natAbs ≤ Q.coeff i

/-- The sum of two bounds bounds the sum. -/
theorem Majorizes.add {Q R : ℕ[X]} {P S : ℤ[X]} (h : Majorizes Q P) (k : Majorizes R S) :
    Majorizes (Q + R) (P + S) := fun i ↦ by
  rw [coeff_add, coeff_add]
  exact (Int.natAbs_add_le _ _).trans (add_le_add (h i) (k i))

/-- A bound of `P` bounds `-P`. -/
theorem Majorizes.neg {Q : ℕ[X]} {P : ℤ[X]} (h : Majorizes Q P) : Majorizes Q (-P) := fun i ↦ by
  simpa using h i

/-- The product of two bounds bounds the product. -/
theorem Majorizes.mul {Q R : ℕ[X]} {P S : ℤ[X]} (h : Majorizes Q P) (k : Majorizes R S) :
    Majorizes (Q * R) (P * S) := fun i ↦ by
  rw [coeff_mul, coeff_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h _) (k _)

/-- The absolute value of a constant bounds it. -/
theorem majorizes_C {z : ℤ} : Majorizes (C z.natAbs) (C z) := fun i ↦ by
  rw [coeff_C, coeff_C]
  split_ifs <;> simp

/-- A natural number bounds itself. -/
theorem majorizes_natCast (n : ℕ) : Majorizes (n : ℕ[X]) (n : ℤ[X]) := by
  simpa using majorizes_C (z := n)

/-- The variable bounds itself. -/
theorem majorizes_X : Majorizes X X := fun i ↦ by
  rw [coeff_X, coeff_X]
  split_ifs <;> simp

/-- The power of a bound bounds the power. -/
theorem Majorizes.pow {Q : ℕ[X]} {P : ℤ[X]} (h : Majorizes Q P) :
    ∀ n : ℕ, Majorizes (Q ^ n) (P ^ n)
  | 0 => by simpa using majorizes_natCast 1
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

/-- An integer polynomial that is `0` at a natural number `x` above the sum of the absolute values
of its coefficients is the zero polynomial: `x` divides its lowest nonzero coefficient. -/
theorem Majorizes.eq_zero {Q : ℕ[X]} {P : ℤ[X]} (h : Majorizes Q P) {x : ℕ}
    (hx : Q.eval 1 < x) (hP : P.eval (x : ℤ) = 0) : P = 0 := by
  by_contra hne
  obtain ⟨R, hR⟩ := X_pow_dvd_iff.mpr (fun d hd ↦ coeff_eq_zero_of_lt_natTrailingDegree hd :
    ∀ d < P.natTrailingDegree, P.coeff d = 0)
  have hx0 : (x : ℤ) ≠ 0 := by exact_mod_cast (Nat.zero_le _).trans_lt hx |>.ne'
  have hR0 : R.eval (x : ℤ) = 0 := by
    rw [hR, eval_mul, eval_pow, eval_X] at hP
    exact (mul_eq_zero.mp hP).resolve_left (pow_ne_zero _ hx0)
  have hcoeff : R.coeff 0 = P.coeff P.natTrailingDegree := by
    have := coeff_X_pow_mul R P.natTrailingDegree 0
    rw [zero_add, ← hR] at this
    exact this.symm
  have hdvd : (x : ℤ) ∣ R.coeff 0 := by
    have := sub_dvd_eval_sub (x : ℤ) 0 R
    rw [hR0, sub_zero, zero_sub, dvd_neg, ← coeff_zero_eq_eval_zero] at this
    exact this
  have hle : (R.coeff 0).natAbs ≤ Q.eval 1 := by
    rw [hcoeff]
    refine (h _).trans ?_
    rw [eval_eq_sum, sum_def]
    by_cases hmem : P.natTrailingDegree ∈ Q.support
    · simpa using Finset.single_le_sum (f := fun i ↦ Q.coeff i * 1 ^ i)
        (fun _ _ ↦ Nat.zero_le _) hmem
    · simp [notMem_support_iff.mp hmem]
  have hzero : R.coeff 0 = 0 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_natCast] at this
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt this (hle.trans_lt hx))
  rw [hcoeff] at hzero
  exact hne (trailingCoeff_eq_zero.mp hzero)

/-- An expression of nonzero denominator `d` is `P / d` for an integer polynomial `P`: `fractionAt`
gives the values of `P`, and `majorantAt` those of a bound `Q` of `P`. -/
theorem exists_polynomial (expr : Expr (Fin 1)) (x₀ : ℤ) (hden : (fractionAt x₀ expr).2 ≠ 0) :
    ∃ (P : ℤ[X]) (Q : ℕ[X]) (d : ℕ), d ≠ 0 ∧ Majorizes Q P ∧ (∀ x, fractionAt x expr =
      (P.eval x, d)) ∧
      (∀ y, majorantAt y expr = (Q.eval y, d)) ∧
      ∀ r : ℝ, expr.eval ![r] * d = P.eval₂ (Int.castRingHom ℝ) r := by
  induction expr generalizing x₀ with
  | nat n => exact ⟨n, n, 1, one_ne_zero, majorizes_natCast n, by simp [fractionAt],
      by simp [majorantAt], by simp⟩
  | int z => exact ⟨C z, C z.natAbs, 1, one_ne_zero, majorizes_C, by simp [fractionAt],
      by simp [majorantAt], fun r ↦ by rw [eval₂_C]; simp⟩
  | rat p q =>
    have hq : q ≠ 0 := hden
    exact ⟨C p, C p.natAbs, q, hq, majorizes_C, by simp [fractionAt],
      by simp [majorantAt], fun r ↦ by
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      rw [eval₂_C]; simp [this]⟩
  | var i =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨X, X, 1, one_ne_zero, majorizes_X, by simp [fractionAt], by simp [majorantAt], by simp⟩
  | add a b iha ihb =>
    simp only [fractionAt, mul_ne_zero_iff] at hden
    obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := iha x₀ hden.1
    obtain ⟨S, R, e, he, hSR, hg, hn, hs⟩ := ihb x₀ hden.2
    refine ⟨P * e + S * d, Q * e + R * d, d * e, mul_ne_zero hd he,
      (hPQ.mul (majorizes_natCast e)).add (hSR.mul (majorizes_natCast d)),
      fun x ↦ by simp [fractionAt, hf, hg], fun y ↦ by simp [majorantAt, hm, hn], fun r ↦ ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_mul, ← hr, ← hs]
    simp only [eval, eval₂_natCast]; push_cast; ring
  | sub a b iha ihb =>
    simp only [fractionAt, mul_ne_zero_iff] at hden
    obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := iha x₀ hden.1
    obtain ⟨S, R, e, he, hSR, hg, hn, hs⟩ := ihb x₀ hden.2
    refine ⟨P * e + -(S * d), Q * e + R * d, d * e, mul_ne_zero hd he,
      (hPQ.mul (majorizes_natCast e)).add (hSR.mul (majorizes_natCast d)).neg,
      fun x ↦ by simp [fractionAt, hf, hg, sub_eq_add_neg], fun y ↦ by simp [majorantAt, hm, hn],
      fun r ↦ ?_⟩
    rw [eval₂_add, eval₂_neg, eval₂_mul, eval₂_mul, ← hr, ← hs]
    simp only [eval, eval₂_natCast]; push_cast; ring
  | mul a b iha ihb =>
    simp only [fractionAt, mul_ne_zero_iff] at hden
    obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := iha x₀ hden.1
    obtain ⟨S, R, e, he, hSR, hg, hn, hs⟩ := ihb x₀ hden.2
    refine ⟨P * S, Q * R, d * e, mul_ne_zero hd he, hPQ.mul hSR,
      fun x ↦ by simp [fractionAt, hf, hg], fun y ↦ by simp [majorantAt, hm, hn], fun r ↦ ?_⟩
    rw [eval₂_mul, ← hr, ← hs]
    simp only [eval]; push_cast; ring
  | neg a ih =>
    obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := ih x₀ hden
    refine ⟨-P, Q, d, hd, hPQ.neg, fun x ↦ by simp [fractionAt, hf],
      fun y ↦ by simp [majorantAt, hm], fun r ↦ ?_⟩
    rw [eval₂_neg, ← hr]
    simp only [eval]; ring
  | pow a n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, 1, 1, one_ne_zero, by simpa using majorizes_natCast 1,
        by simp [fractionAt, intPow_eq], by simp [majorantAt], by simp⟩
    · obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := ih x₀ (by simpa [fractionAt, hn.ne'] using hden)
      refine ⟨P ^ n, Q ^ n, d ^ n, pow_ne_zero n hd, hPQ.pow n,
        fun x ↦ by simp [fractionAt, hf, intPow_eq], fun y ↦ by simp [majorantAt, hm], fun r ↦ ?_⟩
      rw [eval₂_pow, ← hr]
      simp only [eval]; push_cast; ring
  | div a b iha ihb =>
    by_cases hb : b.containsVar 0 = true ∨ (fractionAt 0 b).2 = 0
    · simp [fractionAt, hb] at hden
    simp only [fractionAt, ite_eq_right hb, mul_ne_zero_iff] at hden
    simp only [not_or, Bool.not_eq_true] at hb
    obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := iha x₀ hden.1
    obtain ⟨S, R, e, he, -, hg, -, hs⟩ := ihb 0 hb.2
    have hz : S.eval 0 ≠ 0 := by simpa [hg] using hden.2
    have hbe (r : ℝ) : b.eval ![r] * e = (S.eval 0 : ℤ) := by
      have hconst := eval_eq_eval_update_of_not_containsVar ![r] 0 b hb.1 0
      rw [show Function.update ![r] 0 (0 : ℝ) = ![0] by ext i; fin_cases i; simp] at hconst
      rw [← hconst, hs, eval₂_at_zero, coeff_zero_eq_eval_zero]
      rfl
    have hz' : ((S.eval 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hz
    refine ⟨P * (if 0 ≤ S.eval 0 then (e : ℤ[X]) else -e), Q * e, d * (S.eval 0).natAbs,
      mul_ne_zero hd (Int.natAbs_ne_zero.mpr hz), hPQ.mul ?_, fun x ↦ ?_, fun y ↦ ?_, fun r ↦ ?_⟩
    · split_ifs
      · exact majorizes_natCast e
      · exact (majorizes_natCast e).neg
    · simp only [fractionAt, hf, hg, hb.1, he]
      split_ifs <;> simp_all
    · simp [majorantAt, hm, hg]
    · have hb0 : b.eval ![r] ≠ 0 := fun h ↦ hz' (by rw [← hbe r, h, zero_mul])
      rw [eval₂_mul, ← hr]
      have hsign : (if 0 ≤ S.eval 0 then (e : ℤ[X]) else -e).eval₂ (Int.castRingHom ℝ) r =
          (if 0 ≤ S.eval 0 then (e : ℝ) else -e) := by split_ifs <;> simp
      have habs : ((S.eval 0).natAbs : ℝ) =
          (if 0 ≤ S.eval 0 then (e : ℝ) else -e) * b.eval ![r] := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← hbe r]
        split_ifs with h
        · rw [abs_of_nonneg (by rw [hbe r]; exact_mod_cast h), mul_comm]
        · rw [abs_of_neg (by rw [hbe r]; exact_mod_cast not_le.mp h)]; ring
      rw [hsign]
      push_cast [habs]
      simp only [eval]
      field_simp
  | _ => simp [fractionAt] at hden

/-- An expression that `vanishes` accepts is `0` at every real number. -/
theorem eval_eq_zero_of_vanishes {expr : Expr (Fin 1)} (h : expr.vanishes = true) (r : ℝ) :
    expr.eval ![r] = 0 := by
  simp only [vanishes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hden, hzero⟩ := h
  obtain ⟨P, Q, d, hd, hPQ, hf, hm, hr⟩ := exists_polynomial expr
    ((majorantAt 1 expr).1 + 1 : ℕ) hden
  have hP : P = 0 := hPQ.eq_zero (x := (majorantAt 1 expr).1 + 1) (by simp [hm])
    (by simpa [hf] using hzero)
  have := hr r
  rw [hP, eval₂_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hd)
/-- The numerator of an expression read as a quotient: `a` for `a / b`, and the expression
itself otherwise. -/
def num : Expr (Fin 1) → Expr (Fin 1)
  | .div a _ => a
  | expr => expr

/-- The denominator of an expression read as a quotient: `b` for `a / b`, and `1` otherwise. -/
def den : Expr (Fin 1) → Expr (Fin 1)
  | .div _ b => b
  | _ => .nat 1

/-- Every expression in one variable evaluates, in every environment `ρ`, to the quotient of the
values of its numerator `num` and denominator `den`. -/
theorem eval_eq_num_div_den (expr : Expr (Fin 1)) (ρ : Fin 1 → ℝ) :
    expr.eval ρ = expr.num.eval ρ / expr.den.eval ρ := by
  cases expr with
  | div a b => rfl
  | _ => simp [num, den]

/-- Whether `F (x) + f (x + 1) = F (x + 1)` holds with the denominators cleared, for numerators
and denominators of `F` and `f` that are polynomial expressions: with `F = N / D`,
`f (x + 1) = T / U` and `N₁`, `D₁` the shifts of `N`, `D`, that `N U D₁ + T D D₁ = N₁ D U`. -/
def telescopes (F f : Expr (Fin 1)) : Bool :=
  let shift := mapVars fun _ : Fin 1 ↦ (.add (.nat 1) (.var 0) : Expr (Fin 1))
  let N := F.num
  let D := F.den
  let T := shift f.num
  let U := shift f.den
  let D₁ := shift D
  vanishes (.sub (.add (.mul (.mul N U) D₁) (.mul (.mul T D) D₁)) (.mul (.mul (shift N) D) U))

/-- The step `F (x) + f (y) = F (y)` at `y = 1 + x`, from the check `telescopes F f` and the
denominators of `F` at `x` and `y` and of `f` at `y` being nonzero. -/
theorem eval_add_eval_eq_of_telescopes {F f : Expr (Fin 1)} {x y : ℝ} (hy : y = 1 + x)
    (h : telescopes F f = true) (hx : F.den.eval ![x] ≠ 0) (hFy : F.den.eval ![y] ≠ 0)
    (hfy : f.den.eval ![y] ≠ 0) : F.eval ![x] + f.eval ![y] = F.eval ![y] := by
  simp only [telescopes] at h
  have identity := eval_eq_zero_of_vanishes h x
  have hshift : (fun i : Fin 1 ↦ (.add (.nat 1) (.var 0) : Expr (Fin 1)).eval ![x]) = ![y] := by
    ext i
    fin_cases i
    simp [hy]
  simp only [eval, eval_mapVars] at identity hshift
  rw [hshift] at identity
  rw [eval_eq_num_div_den F, eval_eq_num_div_den f, eval_eq_num_div_den F,
    div_add_div _ _ hx hfy, div_eq_div_iff (mul_ne_zero hx hfy) hFy]
  linear_combination identity

end CAS.Verified.Expr
