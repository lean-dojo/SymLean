/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Expr.RationalEvaluation
public import CAS.Expr.Substitution
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Polynomial identities from one evaluation at integers

A polynomial with rational coefficients that vanishes at one point with large integer coordinates
is zero, when the coordinates are large compared with the coefficients. So a polynomial identity in
several variables, given by an expression with products and powers that nobody has expanded, is
checked by evaluating the expression at one integer point, with the integer arithmetic that the
kernel has built in. The exponents of the point belong in the certificate as numerals: the kernel
would compute them again at each use.

The coordinates are chosen one after the other. Let `A` be the expression with every coefficient
replaced by its absolute value and every subtraction by an addition. The absolute value of each
coefficient of `P` is at most `A(1, …, 1)`, and that of each coefficient of `P(x₀, ·)` at most
`A(x₀, 1, …, 1)`. If each `xⱼ` is larger than `A(x₀, …, xⱼ₋₁, 1, …, 1)`, then `P(x₀, …, xₙ₋₁) = 0`
implies `P = 0`: a polynomial in one variable whose coefficients are smaller in absolute value than
`x` vanishes at `x` only if `x` divides its constant coefficient, which is then `0`, and so on.

## Main definitions

* `evalScaled`: the value of an expression at integers, with a common denominator that does not
  depend on the point; with `absolute := true`, the value of `A`.
* `vanishesAt`: the check, at the powers of two with given exponents.
* `pointExponents`: exponents for which the check decides the identity.
* `commonExponents`: the same for all identities of a larger check.
* `Verified.Expr.vanishes`: the check with these exponents.
* `Verified.Expr.telescopes`: the check of `F (x) + f (x + 1) = F (x + 1)` with the denominators
  cleared, the induction step of a closed form `F` of `∑ f`, as in `#cas [sum k a n]`, where `ring`
  would build a proof term for each product of two monomials.

## Main results

* `exists_polynomial`: the polynomial, the bound of its coefficients and the denominator behind
  `evalScaled`.
* `eval_eq_zero_of_vanishesAt`: an expression that passes the check is `0` at every real point.
* `Verified.Expr.eval_add_eval_eq_of_telescopes`: the telescoping identity, wherever the three
  denominators are nonzero.
-/

@[expose] public section

namespace CAS.Polynomial

open CAS.Verified

/-! ## The check -/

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

/-- The value of a polynomial expression at the integers `x`, as a numerator and a positive
denominator that does not depend on `x`. With `absolute` the coefficients are replaced by their
absolute values, and differences by sums. A divisor must be a nonzero constant expression. An
expression that is not a polynomial with rational coefficients has no value. -/
def evalScaled {n : ℕ} (absolute : Bool) (x : Fin n → ℤ) : Expr (Fin n) → Option (ℤ × ℤ)
  | .nat n => some (n, 1)
  | .int c => some (if absolute then |c| else c, 1)
  | .rat p q => if q = 0 then none else some (if absolute then |p| else p, q)
  | .var i => some (x i, 1)
  | .add a b => (evalScaled absolute x a).bind fun (p, c) ↦
      (evalScaled absolute x b).map fun (q, d) ↦
        if c = d then (p + q, c) else (p * d + q * c, c * d)
  | .sub a b => (evalScaled absolute x a).bind fun (p, c) ↦
      (evalScaled absolute x b).map fun (q, d) ↦
        let q := if absolute then q else -q
        if c = d then (p + q, c) else (p * d + q * c, c * d)
  | .neg a => (evalScaled absolute x a).map fun (p, d) ↦ (if absolute then p else -p, d)
  | .mul a b => (evalScaled absolute x a).bind fun (p, c) ↦
      (evalScaled absolute x b).map fun (q, d) ↦ (p * q, c * d)
  | .pow a k => (evalScaled absolute x a).map fun (p, d) ↦ (intPow p k, intPow d k)
  | .div a b => match b.constant? with
      | none => none
      | some r => if r = 0 then none else (evalScaled absolute x a).map fun (p, d) ↦
          (p * (if absolute then |r⁻¹.num| else r⁻¹.num), d * r⁻¹.den)
  | _ => none

/-- The point whose first coordinates are the powers of two with the exponents `es`, and whose
other coordinates are `1`. -/
def powerPoint {n : ℕ} (es : List ℕ) (i : Fin n) : ℤ := (2 ^ es.getD i 0 : ℕ)

/-- The check of `f = 0`: with `xⱼ = 2 ^ esⱼ`, each `xⱼ` is larger than the absolute expression at
`(x₀, …, xⱼ₋₁, 1, …, 1)`, and the expression is `0` at `x`. -/
def vanishesAt {n : ℕ} (f : Expr (Fin n)) (es : List ℕ) : Bool :=
  (match evalScaled false (powerPoint es) f with
    | some (p, _) => p == 0
    | none => false) &&
  (List.finRange n).all fun j ↦
    match evalScaled true (powerPoint (n := n) (es.take j)) f with
    | some (a, _) => decide (a < powerPoint es j)
    | none => false

/-- Exponents that pass the bounds of `vanishesAt`. -/
def pointExponents {n : ℕ} (f : Expr (Fin n)) : List ℕ :=
  (List.finRange n).foldl (fun es _ ↦
    es ++ [((evalScaled true (powerPoint (n := n) es) f).elim 0 fun (a, _) ↦ a.toNat.log2) + 1]) []

/-- The least `k > low` with `large k`, where `large (low + 2 ^ fuel)` holds and `large` stays true
once it is, by bisection. -/
def leastLarge (large : ℕ → Bool) (low : ℕ) : ℕ → ℕ
  | 0 => low + 1
  | fuel + 1 =>
      if large (low + 2 ^ fuel) then leastLarge large low fuel
      else leastLarge large (low + 2 ^ fuel) fuel

/-- The least positive exponents that pass the bounds of `vanishesAt` for all identities of a check,
which is given as a function of the test that it applies to an identity. There are none when the
check fails for another reason, or when an exponent over `2 ^ 20` is needed. -/
def commonExponents {n : ℕ} (check : (Expr (Fin n) → Bool) → Bool) : Option (List ℕ) := do
  guard (check fun _ ↦ true)
  (List.finRange n).foldlM (init := []) fun es _ ↦ do
    let large (k : ℕ) : Bool := check fun f ↦
      (evalScaled true (powerPoint (n := n) es) f).any fun (a, _) ↦ a < 2 ^ k
    -- Look for the first power of two that is large enough.
    let some fuel := (List.range 21).find? fun fuel ↦ large (2 ^ fuel) | none
    return es ++ [leastLarge large 0 fuel]

/-! ## Correctness -/

/-- The coefficients of `A` bound the absolute values of the coefficients of `P`. -/
def Majorizes {ι : Type*} (A P : MvPolynomial ι ℤ) : Prop :=
  ∀ m, |P.coeff m| ≤ A.coeff m

namespace Majorizes

variable {ι : Type*} {A B P Q : MvPolynomial ι ℤ}

/-- A bound of a sum. -/
theorem add (hP : Majorizes A P) (hQ : Majorizes B Q) : Majorizes (A + B) (P + Q) :=
  fun m ↦ by
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

/-- A bound of an opposite. -/
theorem neg (hP : Majorizes A P) : Majorizes A (-P) := fun m ↦ by
  have : (-P).coeff m = -P.coeff m := rfl
  rw [this, abs_neg]
  exact hP m

/-- A bound of a product. -/
theorem mul (hP : Majorizes A P) (hQ : Majorizes B Q) : Majorizes (A * B) (P * Q) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) ((abs_nonneg _).trans (hP _))

/-- A bound of a constant. -/
theorem C (c : ℤ) :
    Majorizes (MvPolynomial.C |c|) (MvPolynomial.C c : MvPolynomial ι ℤ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split <;> simp

/-- A bound of a variable. -/
theorem X (i : ι) : Majorizes (MvPolynomial.X i) (MvPolynomial.X i) := by
  classical
  intro m
  rw [MvPolynomial.coeff_X]
  split <;> simp

/-- A bound of a power. -/
theorem pow (hP : Majorizes A P) (n : ℕ) : Majorizes (A ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using C (ι := ι) 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hP

end Majorizes

/-- What `evalScaled` computes for `f`: the values of a polynomial `P` and of a bound `A` of its
coefficients, with the common denominator `d`. -/
private structure Model {n : ℕ} (f : Expr (Fin n)) (P A : MvPolynomial (Fin n) ℤ) (d : ℤ) :
    Prop where
  pos : 0 < d
  bound : Majorizes A P
  signed : ∀ y, evalScaled false y f = some (MvPolynomial.eval y P, d)
  absolute : ∀ y, evalScaled true y f = some (MvPolynomial.eval y A, d)
  value : ∀ ρ : Fin n → ℝ, f.eval ρ * d = MvPolynomial.aeval ρ P

private theorem Model.neg {n : ℕ} {a : Expr (Fin n)} {P A : MvPolynomial (Fin n) ℤ} {d : ℤ}
    (h : Model a P A d) : Model a.neg (-P) A d :=
  ⟨h.pos, h.bound.neg, by simp [evalScaled, h.signed], by simp [evalScaled, h.absolute],
    fun ρ ↦ by simp [← h.value]⟩

private theorem Model.add {n : ℕ} {a b : Expr (Fin n)} {P A Q B : MvPolynomial (Fin n) ℤ} {c d : ℤ}
    (h : Model a P A c) (h' : Model b Q B d) :
    ∃ R S r, Model (a.add b) R S r := by
  by_cases hcd : c = d
  · subst hcd
    refine ⟨P + Q, A + B, c, h.pos, h.bound.add h'.bound, by simp [evalScaled, h.signed, h'.signed],
      by simp [evalScaled, h.absolute, h'.absolute], fun ρ ↦ ?_⟩
    simp only [Expr.eval, map_add, ← h.value, ← h'.value]
    ring
  · have hc := h.pos
    have hd := h'.pos
    refine ⟨P * .C d + Q * .C c, A * .C |d| + B * .C |c|, c * d, by positivity,
      (h.bound.mul (.C _)).add (h'.bound.mul (.C _)),
      by simp [evalScaled, h.signed, h'.signed, hcd],
      by simp [evalScaled, h.absolute, h'.absolute, hcd, abs_of_pos hc, abs_of_pos hd],
      fun ρ ↦ ?_⟩
    simp only [Expr.eval, map_add, map_mul, ← h.value, ← h'.value, Int.cast_mul,
      MvPolynomial.aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
    ring

private theorem evalScaled_sub {n : ℕ} (absolute : Bool) (x : Fin n → ℤ) (a b : Expr (Fin n)) :
    evalScaled absolute x (a.sub b) = evalScaled absolute x (a.add b.neg) := by
  cases ha : evalScaled absolute x a <;> cases hb : evalScaled absolute x b <;>
    simp [evalScaled, ha, hb]

private theorem exists_model {n : ℕ} (f : Expr (Fin n)) (absolute : Bool) (x : Fin n → ℤ)
    (h : (evalScaled absolute x f).isSome) : ∃ P A d, Model f P A d := by
  induction f with
  | nat c =>
      exact ⟨.C c, .C c, 1, one_pos, by simpa using Majorizes.C (ι := Fin n) c,
        by simp [evalScaled], by simp [evalScaled], by simp⟩
  | int c =>
      exact ⟨.C c, .C |c|, 1, one_pos, Majorizes.C c, by simp [evalScaled],
        by simp [evalScaled], by simp⟩
  | rat p q =>
      have hq : q ≠ 0 := by
        rintro rfl
        simp [evalScaled] at h
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      exact ⟨.C p, .C |p|, q, by positivity, Majorizes.C p, by simp [evalScaled, hq],
        by simp [evalScaled, hq], fun ρ ↦ by simp [this]⟩
  | var i =>
      exact ⟨.X i, .X i, 1, one_pos, Majorizes.X i, by simp [evalScaled], by simp [evalScaled],
        by simp⟩
  | neg a iha =>
      obtain ⟨P, A, d, ha⟩ := iha (by simpa [evalScaled] using h)
      exact ⟨_, _, _, ha.neg⟩
  | pow a k iha =>
      obtain ⟨P, A, d, ha⟩ := iha (by simpa [evalScaled] using h)
      have := ha.pos
      exact ⟨P ^ k, A ^ k, d ^ k, by positivity, ha.bound.pow k,
        by simp [evalScaled, ha.signed, intPow_eq], by simp [evalScaled, ha.absolute, intPow_eq],
        fun ρ ↦ by simp [← ha.value, mul_pow]⟩
  | mul a b iha ihb =>
      obtain ⟨ha, hb⟩ : (evalScaled absolute x a).isSome ∧ (evalScaled absolute x b).isSome := by
        cases ha : evalScaled absolute x a <;> cases hb : evalScaled absolute x b <;>
          simp_all [evalScaled]
      obtain ⟨P, A, c, ha⟩ := iha ha
      obtain ⟨Q, B, d, hb⟩ := ihb hb
      refine ⟨P * Q, A * B, c * d, mul_pos ha.pos hb.pos, ha.bound.mul hb.bound,
        by simp [evalScaled, ha.signed, hb.signed], by simp [evalScaled, ha.absolute, hb.absolute],
        fun ρ ↦ ?_⟩
      simp only [Expr.eval, map_mul, ← ha.value, ← hb.value, Int.cast_mul]
      ring
  | add a b iha ihb =>
      obtain ⟨ha, hb⟩ : (evalScaled absolute x a).isSome ∧ (evalScaled absolute x b).isSome := by
        cases ha : evalScaled absolute x a <;> cases hb : evalScaled absolute x b <;>
          simp_all [evalScaled]
      obtain ⟨P, A, c, ha⟩ := iha ha
      obtain ⟨Q, B, d, hb⟩ := ihb hb
      exact ha.add hb
  | sub a b iha ihb =>
      obtain ⟨ha, hb⟩ : (evalScaled absolute x a).isSome ∧ (evalScaled absolute x b).isSome := by
        cases ha : evalScaled absolute x a <;> cases hb : evalScaled absolute x b <;>
          simp_all [evalScaled]
      obtain ⟨P, A, c, ha⟩ := iha ha
      obtain ⟨Q, B, d, hb⟩ := ihb hb
      obtain ⟨R, S, r, h⟩ := ha.add hb.neg
      exact ⟨R, S, r, h.pos, h.bound, fun y ↦ by rw [evalScaled_sub, h.signed],
        fun y ↦ by rw [evalScaled_sub, h.absolute],
        fun ρ ↦ by rw [← h.value]; simp [sub_eq_add_neg]⟩
  | div a b iha _ =>
      cases hr : b.constant? with
      | none => simp [evalScaled, hr] at h
      | some r =>
      by_cases h0 : r = 0
      · simp [evalScaled, hr, h0] at h
      obtain ⟨P, A, d, ha⟩ := iha (by simpa [evalScaled, hr, h0] using h)
      have hd := ha.pos
      refine ⟨P * .C r⁻¹.num, A * .C |r⁻¹.num|, d * r⁻¹.den, by positivity, ha.bound.mul (.C _),
        by simp [evalScaled, hr, h0, ha.signed], by simp [evalScaled, hr, h0, ha.absolute],
        fun ρ ↦ ?_⟩
      have hden : ((r⁻¹.den : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r⁻¹.den_nz
      have hr' : ((r⁻¹.num : ℤ) : ℝ) = (r : ℝ)⁻¹ * (r⁻¹.den : ℕ) := by
        rw [← Rat.cast_inv, eq_comm, ← eq_div_iff hden, ← Rat.cast_def]
      simp only [Expr.eval, map_mul, ← ha.value, Expr.eval_eq_of_constant? hr, Int.cast_mul,
        Int.cast_natCast, MvPolynomial.aeval_C, algebraMap_int_eq, Int.coe_castRingHom, hr']
      ring
  | _ => simp [evalScaled] at h

/-- An expression `f` that `evalScaled` accepts at one point is `P / d` for an integer polynomial
`P` and a positive integer `d`. At every integer point `evalScaled false` gives the value of `P`
with `d`, and `evalScaled true` that of a polynomial `A` whose coefficients bound those of `P`. At
every real point `f * d = P`. -/
theorem exists_polynomial {n : ℕ} (f : Expr (Fin n)) (absolute : Bool) (x : Fin n → ℤ)
    (h : (evalScaled absolute x f).isSome) :
    ∃ (P A : MvPolynomial (Fin n) ℤ) (d : ℤ), 0 < d ∧ Majorizes A P ∧
      (∀ y, evalScaled false y f = some (MvPolynomial.eval y P, d)) ∧
      (∀ y, evalScaled true y f = some (MvPolynomial.eval y A, d)) ∧
      ∀ ρ : Fin n → ℝ, f.eval ρ * d = MvPolynomial.aeval ρ P :=
  have ⟨P, A, d, h⟩ := exists_model f absolute x h
  ⟨P, A, d, h.pos, h.bound, h.signed, h.absolute, h.value⟩

/-- A polynomial in one variable over `ℤ[x₁, …]` whose integer coefficients are smaller than `c` in
absolute value is `0` when it vanishes at `c`. -/
private theorem eq_zero_of_eval_C {ι : Type*} {c : ℤ} (d : ℕ)
    (f : Polynomial (MvPolynomial ι ℤ)) (hd : f.natDegree < d)
    (hf : ∀ i m, |(f.coeff i).coeff m| < c) (h : f.eval (MvPolynomial.C c) = 0) : f = 0 := by
  induction d generalizing f with
  | zero => omega
  | succ d ih =>
    have hc : 0 < c := (abs_nonneg _).trans_lt (hf 0 0)
    have split := Polynomial.divX_mul_X_add f
    have value : f.divX.eval (MvPolynomial.C c) * MvPolynomial.C c + f.coeff 0 = 0 := by
      rw [← h]
      conv_rhs => rw [← split]
      simp
    have constant : f.coeff 0 = 0 := by
      ext m
      have hm := congrArg (AddMonoidAlgebra.coeff · m) value
      rw [AddMonoidAlgebra.coeff_add, add_apply, mul_comm, MvPolynomial.coeff_C_mul,
        AddMonoidAlgebra.coeff_zero, zero_apply] at hm
      rw [AddMonoidAlgebra.coeff_zero, zero_apply]
      exact Int.eq_zero_of_abs_lt_dvd (m := c)
        ⟨-(f.divX.eval (MvPolynomial.C c)).coeff m, by linarith⟩ (hf 0 m)
    have hX : f.divX = 0 := by
      by_cases h0 : f.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.divX_C]
      refine ih _ (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun i m ↦ by rw [Polynomial.coeff_divX]; exact hf _ _) ?_
      rw [constant, add_zero] at value
      exact (mul_eq_zero.mp value).resolve_right
        fun h ↦ hc.ne' ((MvPolynomial.C_eq_zero (R := ℤ)).mp h)
    rw [← split, hX, constant]
    simp

/-- A polynomial that is `0` at the integer point `x` is `0`, when the coordinates `x` are chosen
one after the other, each larger than the sum of the coefficients that are left. -/
theorem eq_zero_of_eval_eq_zero {n : ℕ} {A P : MvPolynomial (Fin n) ℤ}
    (hA : Majorizes A P) (x : Fin n → ℤ)
    (hx : ∀ j, MvPolynomial.eval (fun i ↦ if i < j then x i else 1) A < x j)
    (h : MvPolynomial.eval x P = 0) : P = 0 := by
  induction n with
  | zero =>
    rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C] at h
    rw [MvPolynomial.eq_C_of_isEmpty P, h, map_zero]
  | succ n ih =>
    set c := x 0
    have hc : MvPolynomial.eval (fun _ ↦ 1) A < c := by simpa using hx 0
    -- The coefficients of `P` are smaller than `c`.
    have small (m) : |P.coeff m| < c := by
      refine (hA m).trans_lt (lt_of_le_of_lt ?_ hc)
      rw [MvPolynomial.eval_eq]
      simp only [one_pow, Finset.prod_const_one, mul_one]
      by_cases hm : m ∈ A.support
      · exact Finset.single_le_sum (f := fun d ↦ A.coeff d)
          (fun i _ ↦ (abs_nonneg _).trans (hA i)) hm
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        exact Finset.sum_nonneg fun i _ ↦ (abs_nonneg _).trans (hA i)
    have hcpos : 0 < c := (abs_nonneg _).trans_lt (small 0)
    set s : MvPolynomial (Fin (n + 1)) ℤ → MvPolynomial (Fin n) ℤ := fun Q ↦
      (MvPolynomial.finSuccEquiv ℤ n Q).eval (.C c) with hs
    have value (Q : MvPolynomial (Fin (n + 1)) ℤ) (y : Fin n → ℤ) :
        MvPolynomial.eval y (s Q) = MvPolynomial.eval (Fin.cons c y) Q := by
      rw [MvPolynomial.eval_eq_eval_mv_eval', hs, Polynomial.eval_map, ← Polynomial.eval₂_hom]
      simp
    have coefficient (Q : MvPolynomial (Fin (n + 1)) ℤ) (d : ℕ)
        (hd : (MvPolynomial.finSuccEquiv ℤ n Q).natDegree < d) (m) :
        (s Q).coeff m = ∑ i ∈ Finset.range d, Q.coeff (m.cons i) * c ^ i := by
      rw [hs]
      simp only
      rw [Polynomial.eval_eq_sum_range' hd, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_pow, mul_comm, MvPolynomial.coeff_C_mul,
        MvPolynomial.finSuccEquiv_coeff_coeff, mul_comm]
    have hsA : Majorizes (s A) (s P) := by
      intro m
      set d := max (MvPolynomial.finSuccEquiv ℤ n P).natDegree
        (MvPolynomial.finSuccEquiv ℤ n A).natDegree + 1
      rw [coefficient P d (by omega), coefficient A d (by omega)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hcpos.le i)]
      exact mul_le_mul_of_nonneg_right (hA _) (pow_nonneg hcpos.le i)
    have zero : s P = 0 := by
      refine ih hsA (fun i ↦ x i.succ) (fun j ↦ ?_) ?_
      · rw [value]
        convert hx j.succ using 3
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · simp [c]
        · simp
      · rw [value, ← h]
        congr 2
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [c]
    have := eq_zero_of_eval_C _ (MvPolynomial.finSuccEquiv ℤ n P) (Nat.lt_succ_self _)
      (fun i m ↦ by rw [MvPolynomial.finSuccEquiv_coeff_coeff]; exact small _) zero
    simpa using this

/-- An expression that passes the check of `vanishesAt` is `0` at every real point. -/
theorem eval_eq_zero_of_vanishesAt {n : ℕ} {f : Expr (Fin n)} {es : List ℕ}
    (h : vanishesAt f es = true) (ρ : Fin n → ℝ) : f.eval ρ = 0 := by
  rw [vanishesAt, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h₀, bounds⟩ := h
  split at h₀
  · next p d' hp =>
    obtain ⟨P, A, d, hd, hA, hP, hA', value⟩ :=
      exists_polynomial f _ _ (Option.isSome_of_eq_some hp)
    have zero : P = 0 := by
      refine eq_zero_of_eval_eq_zero hA (powerPoint es) (fun j ↦ ?_) ?_
      · have := bounds j (List.mem_finRange j)
        rw [hA'] at this
        refine lt_of_eq_of_lt ?_ (of_decide_eq_true this)
        congr 2
        funext i
        have hj : ((List.take j es)[(i : ℕ)]?.getD 0) =
            if i < j then es[(i : ℕ)]?.getD 0 else 0 := by
          rw [List.getElem?_take]
          split <;> simp_all
        simp only [powerPoint, List.getD_eq_getElem?_getD, hj]
        split <;> simp
      · rw [hP] at hp
        rw [(Prod.mk.inj (Option.some.inj hp)).1]
        exact eq_of_beq h₀
    have := value ρ
    rw [zero, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hd.ne')
  · cases h₀

end CAS.Polynomial

namespace CAS.Verified.Expr

open CAS.Polynomial

/-- Whether an expression is a polynomial that is `0` everywhere, by its value at one integer
point. -/
def vanishes {n : ℕ} (expr : Expr (Fin n)) : Bool := vanishesAt expr (pointExponents expr)

/-- An expression that `vanishes` accepts is `0` at every real point. -/
theorem eval_eq_zero_of_vanishes {n : ℕ} {expr : Expr (Fin n)} (h : expr.vanishes = true)
    (ρ : Fin n → ℝ) : expr.eval ρ = 0 :=
  eval_eq_zero_of_vanishesAt h ρ

variable {ι : Type*}

/-- The numerator of an expression read as a quotient: `a` for `a / b`, and the expression
itself otherwise. -/
def num : Expr ι → Expr ι
  | .div a _ => a
  | expr => expr

/-- The denominator of an expression read as a quotient: `b` for `a / b`, and `1` otherwise. -/
def den : Expr ι → Expr ι
  | .div _ b => b
  | _ => .nat 1

/-- Every expression evaluates, in every environment `ρ`, to the quotient of the
values of its numerator `num` and denominator `den`. -/
theorem eval_eq_num_div_den (expr : Expr ι) (ρ : ι → ℝ) :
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
  have identity := eval_eq_zero_of_vanishes h ![x]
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

