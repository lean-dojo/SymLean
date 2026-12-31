/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Telescoping
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Central

/-!
# Sums of factorials, binomial coefficients and powers as hypergeometric terms

The rules by which a command or a tactic writes a real expression in natural numbers `n` and `k`
as a sum of hypergeometric terms (`CAS.ClosedForm.Term`) at a point `x`, one rule for each
operation. The arguments of factorials and binomial coefficients and the exponents are natural
numbers whose casts are affine forms at `x`. A reciprocal is taken factor by factor: `1 / Γ(L)` and
`Γ(L)` are both factors, and `1 / L = Γ(L) / Γ(L + 1)` for a positive affine form.

`sum_range_eq_of_checksClosedForm` is `Telescoper.rangeSum_eq` for such expressions.

## Main definitions

* `Term.mulSum`, `Term.powSum`: products and powers of sums of terms.
* `Term.mergePowers`: the term with one power for each base. The rules for powers write a base as a
  product of numbers and polynomials, so that `4 ^ k` and `2 ^ k` have the same base.

## Main results

* `sum_range_eq_of_checksClosedForm`: the closed form of a sum over `k < u n + v`.
* `recurrence_of_checksRecurrence`: the recurrence of such a sum.
-/

@[expose] public section

namespace CAS.ClosedForm

open CAS.Verified CAS.Polynomial

variable {N : ℕ} {x : Fin N → ℝ}

/-! ## Natural numbers as affine forms -/

namespace Affine

variable {a b : ℕ} {L M : Affine N}

/-- A numeral is a constant form. -/
theorem natCast_const (c : ℕ) : ((c : ℕ) : ℝ) = (ofRat (c : ℚ) : Affine N).eval x := by simp

/-- A coordinate of the point is a variable. -/
theorem natCast_coord (i : Fin N) (h : x i = a) : (a : ℝ) = (coord i).eval x := by simp [h]

/-- The sum of two natural numbers with affine forms. -/
theorem natCast_add (ha : (a : ℝ) = L.eval x) (hb : (b : ℝ) = M.eval x) :
    ((a + b : ℕ) : ℝ) = (L.add M).eval x := by simp [ha, hb]

/-- The multiple by a number `c` on the left. -/
theorem natCast_const_mul (c : ℕ) (ha : (a : ℝ) = L.eval x) :
    ((c * a : ℕ) : ℝ) = (L.smul (c : ℚ)).eval x := by simp [ha]

/-- The multiple by a number `c` on the right. -/
theorem natCast_mul_const (c : ℕ) (ha : (a : ℝ) = L.eval x) :
    ((a * c : ℕ) : ℝ) = (L.smul (c : ℚ)).eval x := by simp [ha, mul_comm]

/-- The difference of two natural numbers with affine forms, for `b ≤ a`. -/
theorem natCast_sub (ha : (a : ℝ) = L.eval x) (hb : (b : ℝ) = M.eval x) (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (L.add (M.smul (-1))).eval x := by
  rw [Nat.cast_sub h, ha, hb]
  simp [sub_eq_add_neg]

end Affine

/-! ## Polynomials -/

section Polynomials

variable {e f : ℝ} {p q : Expr (Fin N)}

/-- A numeral that is at least `2`. -/
theorem polynomial_ofNat (c : ℕ) [c.AtLeastTwo] :
    (OfNat.ofNat c : ℝ) = (Expr.nat c : Expr (Fin N)).eval x := (Nat.cast_ofNat (R := ℝ)).symm

/-- The numeral `0`. -/
theorem polynomial_zero : (0 : ℝ) = (Expr.nat 0 : Expr (Fin N)).eval x := by simp

/-- The numeral `1`. -/
theorem polynomial_one : (1 : ℝ) = (Expr.nat 1 : Expr (Fin N)).eval x := by simp

/-- The reciprocal of a numeral that is at least `2`. -/
theorem polynomial_inv_ofNat (c : ℕ) [c.AtLeastTwo] :
    (OfNat.ofNat c : ℝ)⁻¹ = (Expr.rat 1 c : Expr (Fin N)).eval x := by
  rw [Expr.eval, Int.cast_one, one_div]
  exact congrArg _ (Nat.cast_ofNat (R := ℝ)).symm

/-- The reciprocal of the numeral `1`. -/
theorem polynomial_inv_one : (1 : ℝ)⁻¹ = (Expr.nat 1 : Expr (Fin N)).eval x := by simp

/-- A coordinate of the point is a variable. -/
theorem polynomial_var (i : Fin N) (h : x i = e) : e = (Expr.var i).eval x := h.symm

/-- The cast of a natural number with an affine form. -/
theorem polynomial_natCast {a : ℕ} {L : Affine N} (h : (a : ℝ) = L.eval x) :
    (a : ℝ) = L.toExpr.eval x := by rw [Affine.eval_toExpr, h]

/-- The sum of two polynomials. -/
theorem polynomial_add (he : e = p.eval x) (hf : f = q.eval x) : e + f = (p.add q).eval x := by
  rw [he, hf, Expr.eval]

/-- The difference of two polynomials. -/
theorem polynomial_sub (he : e = p.eval x) (hf : f = q.eval x) : e - f = (p.sub q).eval x := by
  rw [he, hf, Expr.eval]

/-- The product of two polynomials. -/
theorem polynomial_mul (he : e = p.eval x) (hf : f = q.eval x) : e * f = (p.mul q).eval x := by
  rw [he, hf, Expr.eval]

/-- A quotient, where the reciprocal of the denominator is a polynomial. -/
theorem polynomial_div (he : e = p.eval x) (hf : f⁻¹ = q.eval x) : e / f = (p.mul q).eval x :=
  polynomial_mul he hf

/-- The opposite of a polynomial. -/
theorem polynomial_neg (he : e = p.eval x) : -e = p.neg.eval x := by rw [he, Expr.eval]

/-- The power of a polynomial with a fixed exponent. -/
theorem polynomial_pow (he : e = p.eval x) (c : ℕ) : e ^ c = (p.pow c).eval x := by
  rw [he, Expr.eval]

/-- The reciprocal of a product, from those of the two factors. -/
theorem polynomial_inv_mul (he : e⁻¹ = p.eval x) (hf : f⁻¹ = q.eval x) :
    (e * f)⁻¹ = (p.mul q).eval x := by rw [mul_inv, polynomial_mul he hf]

/-- The reciprocal of a power with a fixed exponent, from that of the base. -/
theorem polynomial_inv_pow (he : e⁻¹ = p.eval x) (c : ℕ) : (e ^ c)⁻¹ = (p.pow c).eval x := by
  rw [← inv_pow, polynomial_pow he c]

/-- A polynomial that is an affine form. -/
theorem affine_of_vanishesAt {L : Affine N} {es : List ℕ} (he : e = p.eval x)
    (h : CAS.Polynomial.vanishesAt (p.sub L.toExpr) es = true) : e = L.eval x := by
  have := CAS.Polynomial.eval_eq_zero_of_vanishesAt h x
  rwa [Expr.eval, Affine.eval_toExpr, sub_eq_zero, ← he] at this

end Polynomials

/-! ## Values -/

namespace Term

variable {e f : ℝ} {ts us : List (Term N)}

/-- The product of two terms. -/
def mul (t u : Term N) : Term N := ⟨.mul t.coeff u.coeff, t.factors ++ u.factors⟩

/-- The value of `Term.mul t u` is the product of the values. -/
theorem eval_mul (x : Fin N → ℝ) (t u : Term N) : (t.mul u).eval x = t.eval x * u.eval x := by
  simp only [mul, eval, evalFactors, List.map_append, List.prod_append, Expr.eval]
  ring

/-- The product of two sums of terms. -/
def mulSum (ts us : List (Term N)) : List (Term N) := ts.flatMap fun t ↦ us.map t.mul

/-- The value of `mulSum ts us` is the product of the two sums. -/
theorem evalSum_mulSum (x : Fin N → ℝ) (ts us : List (Term N)) :
    evalSum x (mulSum ts us) = evalSum x ts * evalSum x us := by
  have (t : Term N) : evalSum x (us.map t.mul) = t.eval x * evalSum x us := by
    induction us with
    | nil => simp
    | cons u us ih => simp [ih, eval_mul, mul_add]
  induction ts with
  | nil => simp [mulSum]
  | cons t ts ih =>
    rw [mulSum, List.flatMap_cons, evalSum_append, this, ← mulSum, ih, evalSum_cons, add_mul]

/-- The power of a sum of terms. -/
def powSum (ts : List (Term N)) : ℕ → List (Term N)
  | 0 => [⟨.nat 1, []⟩]
  | 1 => ts
  | c + 2 => mulSum (powSum ts (c + 1)) ts

/-- The value of `powSum ts c` is the power of the sum. -/
theorem evalSum_powSum (x : Fin N → ℝ) (ts : List (Term N)) (c : ℕ) :
    evalSum x (powSum ts c) = evalSum x ts ^ c := by
  induction c using Nat.twoStepInduction with
  | zero => simp [powSum, eval]
  | one => simp [powSum]
  | more c _ ih => rw [powSum, evalSum_mulSum, ih, ← pow_succ]

/-- A polynomial is a term without factors. -/
theorem value_polynomial {p : Expr (Fin N)} (h : e = p.eval x) : e = evalSum x [⟨p, []⟩] := by
  simp [eval, h]

/-- The sum of two sums of terms. -/
theorem value_add (he : e = evalSum x ts) (hf : f = evalSum x us) :
    e + f = evalSum x (ts ++ us) := by simp [he, hf]

/-- The opposite of a sum of terms. -/
theorem value_neg (he : e = evalSum x ts) : -e = evalSum x (ts.map (scale (.int (-1)))) := by
  simp [he, evalSum_map_scale]

/-- The difference of two sums of terms. -/
theorem value_sub (he : e = evalSum x ts) (hf : f = evalSum x us) :
    e - f = evalSum x (ts ++ us.map (scale (.int (-1)))) := by
  rw [sub_eq_add_neg]
  exact value_add he (value_neg hf)

/-- The product of two sums of terms. -/
theorem value_mul (he : e = evalSum x ts) (hf : f = evalSum x us) :
    e * f = evalSum x (mulSum ts us) := by rw [evalSum_mulSum, he, hf]

/-- A quotient, where the reciprocal of the denominator is a sum of terms. -/
theorem value_div (he : e = evalSum x ts) (hf : f⁻¹ = evalSum x us) :
    e / f = evalSum x (mulSum ts us) := value_mul he hf

/-- The power of a sum of terms with a fixed exponent. -/
theorem value_pow (he : e = evalSum x ts) (c : ℕ) : e ^ c = evalSum x (powSum ts c) := by
  rw [evalSum_powSum, he]

/-- The reciprocal of a product, from those of the two factors. -/
theorem value_inv_mul (he : e⁻¹ = evalSum x ts) (hf : f⁻¹ = evalSum x us) :
    (e * f)⁻¹ = evalSum x (mulSum ts us) := by rw [mul_inv, evalSum_mulSum, he, hf]

/-- The reciprocal of `e / f`, from sums of terms for `e⁻¹` and `f`. -/
theorem value_inv_div (he : e⁻¹ = evalSum x ts) (hf : f = evalSum x us) :
    (e / f)⁻¹ = evalSum x (mulSum us ts) := by rw [inv_div]; exact value_mul hf he

/-- The reciprocal of `e⁻¹` has the terms of `e`. -/
theorem value_inv_inv (he : e = evalSum x ts) : e⁻¹⁻¹ = evalSum x ts := by rw [inv_inv, he]

/-- The reciprocal of `-e`, from that of `e`. -/
theorem value_inv_neg (he : e⁻¹ = evalSum x ts) :
    (-e)⁻¹ = evalSum x (ts.map (scale (.int (-1)))) := by rw [inv_neg]; exact value_neg he

/-- The reciprocal of a power with a fixed exponent, from that of the base. -/
theorem value_inv_pow (he : e⁻¹ = evalSum x ts) (c : ℕ) :
    (e ^ c)⁻¹ = evalSum x (powSum ts c) := by rw [← inv_pow]; exact value_pow he c

/-- The product `∏ b ^ c`, where the bases with negative exponents are numerals. -/
def baseProduct? : List (Expr (Fin N) × ℤ) → Option (Expr (Fin N))
  | [] => some (.nat 1)
  | (b, .ofNat c) :: bs => (baseProduct? bs).map (.mul (.pow b c))
  | (b, .negSucc c) :: bs => (Factor.numeral? b).bind fun q ↦
      (baseProduct? bs).map (.mul (Factor.ratExpr (q⁻¹ ^ (c + 1))))

private theorem pow_eq_of_baseProduct? {bs : List (Expr (Fin N) × ℤ)} {q : Expr (Fin N)}
    (h : baseProduct? bs = some q) {a : ℕ} {L : Affine N} (ha : (a : ℝ) = L.eval x) :
    q.eval x ^ a = evalFactors x (bs.map fun (b, c) ↦ .power b (L.smul c)) := by
  have power (b : Expr (Fin N)) (c : ℤ) :
      (Factor.power b (L.smul c)).eval x = (b.eval x ^ c) ^ a := by
    rw [Factor.eval, Affine.eval_smul, ← ha, Rat.cast_intCast]
    rw [show (c : ℝ) * a = ((c * a : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast, zpow_mul,
      zpow_natCast]
  induction bs generalizing q with
  | nil =>
    rw [← Option.some.inj h]
    simp
  | cons b bs ih =>
    obtain ⟨b, c | c⟩ := b
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, evalFactors_cons, power, Expr.eval, mul_pow, ih hr, Expr.eval]
      simp
    · obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, evalFactors_cons, power, Expr.eval, mul_pow, ih hr,
        Factor.eval_ratExpr, Factor.eval_of_numeral? hv]
      simp

/-- The power of a base that is the product `∏ b ^ c`, as one factor for each `b`. -/
theorem value_power {p q : Expr (Fin N)} {a : ℕ} {L : Affine N} {bs : List (Expr (Fin N) × ℤ)}
    {es : List ℕ} (hp : e = p.eval x) (ha : (a : ℝ) = L.eval x) (hq : baseProduct? bs = some q)
    (h : vanishesAt (.sub p q) es = true) :
    e ^ a = evalSum x [⟨.nat 1, bs.map fun (b, c) ↦ .power b (L.smul c)⟩] := by
  have same := eval_eq_zero_of_vanishesAt h x
  rw [Expr.eval, sub_eq_zero] at same
  rw [hp, same, pow_eq_of_baseProduct? hq ha]
  simp [eval]

/-- The reciprocal of the power `e ^ a` with an affine exponent, where the reciprocal of the base is
the product of the powers `bs`. The check compares the two as polynomials. -/
theorem value_inv_power {p q : Expr (Fin N)} {a : ℕ} {L : Affine N} {bs : List (Expr (Fin N) × ℤ)}
    {es : List ℕ} (hp : e⁻¹ = p.eval x) (ha : (a : ℝ) = L.eval x) (hq : baseProduct? bs = some q)
    (h : vanishesAt (.sub p q) es = true) :
    (e ^ a)⁻¹ = evalSum x [⟨.nat 1, bs.map fun (b, c) ↦ .power b (L.smul c)⟩] := by
  rw [← inv_pow]
  exact value_power hp ha hq h

/-- The reciprocal of a positive affine form. -/
theorem value_inv_affine {L : Affine N} (he : e = L.eval x) {facts : List (Bound N)}
    (hL : L.isPositive facts = true) (hx : ∀ f ∈ facts, f.Holds x) :
    e⁻¹ = evalSum x [⟨.nat 1, [.gamma L, .gammaInv (L.addConst 1)]⟩] := by
  have h := Affine.eval_pos_of_isPositive hL hx
  have := (Real.Gamma_pos_of_pos h).ne'
  simp only [evalSum_cons, evalSum_nil, eval, evalFactors_cons, evalFactors_nil, Factor.eval,
    Affine.eval_addConst, Rat.cast_one, Real.Gamma_add_one h.ne', Expr.eval, he]
  field_simp
  simp

/-- The factorial `a! = Γ(a + 1)`. -/
theorem value_factorial {a : ℕ} {L : Affine N} (ha : (a : ℝ) = L.eval x) :
    (a.factorial : ℝ) = evalSum x [⟨.nat 1, [.gamma (L.addConst 1)]⟩] := by
  simp [eval, Factor.eval, ← ha, Real.Gamma_nat_eq_factorial]

/-- The reciprocal of a factorial, `1 / Γ(a + 1)`. -/
theorem value_inv_factorial {a : ℕ} {L : Affine N} (ha : (a : ℝ) = L.eval x) :
    (a.factorial : ℝ)⁻¹ = evalSum x [⟨.nat 1, [.gammaInv (L.addConst 1)]⟩] := by
  simp [eval, Factor.eval, ← ha, Real.Gamma_nat_eq_factorial]

private theorem choose_eq_Gamma (a b : ℕ) : (a.choose b : ℝ) =
    Real.Gamma (a + 1) * (Real.Gamma (b + 1))⁻¹ * (Real.Gamma (a - b + 1))⁻¹ := by
  rcases le_or_gt b a with h | h
  · rw [← Nat.cast_sub h, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial, Nat.cast_choose ℝ h]
    field_simp
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.choose_eq_zero_of_lt h,
      show (a : ℝ) - (a + c + 1 : ℕ) + 1 = -(c : ℕ) by push_cast; ring,
      Real.Gamma_neg_nat_eq_zero]
    simp

/-- The binomial coefficient as `Γ(a + 1) / (Γ(b + 1) Γ(a - b + 1))`. For `b > a` both sides are
`0`. -/
theorem value_choose {a b : ℕ} {L M : Affine N} (ha : (a : ℝ) = L.eval x)
    (hb : (b : ℝ) = M.eval x) : (a.choose b : ℝ) = evalSum x [⟨.nat 1,
      [.gamma (L.addConst 1), .gammaInv (M.addConst 1),
        .gammaInv ((L.add (M.smul (-1))).addConst 1)]⟩] := by
  simp only [evalSum_cons, evalSum_nil, eval, evalFactors_cons, evalFactors_nil, Factor.eval,
    Affine.eval_addConst, Affine.eval_add, Affine.eval_smul, ← ha, ← hb, choose_eq_Gamma,
    Expr.eval]
  push_cast
  ring_nf

/-- The reciprocal of a binomial coefficient, `Γ(b + 1) Γ(a - b + 1) / Γ(a + 1)`. For `b > a` both
sides are `0`. -/
theorem value_inv_choose {a b : ℕ} {L M : Affine N} (ha : (a : ℝ) = L.eval x)
    (hb : (b : ℝ) = M.eval x) : (a.choose b : ℝ)⁻¹ = evalSum x [⟨.nat 1,
      [.gammaInv (L.addConst 1), .gamma (M.addConst 1),
        .gamma ((L.add (M.smul (-1))).addConst 1)]⟩] := by
  rw [value_choose ha hb]
  simp only [evalSum_cons, evalSum_nil, eval, evalFactors_cons, evalFactors_nil, Factor.eval,
    Expr.eval, add_zero, mul_one, Nat.cast_one, one_mul, mul_inv, inv_inv]

/-- The central binomial coefficient is read as `(2 * a).choose a`. -/
theorem value_centralBinom {a : ℕ} (h : ((2 * a).choose a : ℝ) = e) :
    (a.centralBinom : ℝ) = e := by rw [Nat.centralBinom_eq_two_mul_choose, h]

/-- The reciprocal of the central binomial coefficient is read as that of `(2 * a).choose a`. -/
theorem value_inv_centralBinom {a : ℕ} (h : ((2 * a).choose a : ℝ)⁻¹ = e) :
    (a.centralBinom : ℝ)⁻¹ = e := by rw [Nat.centralBinom_eq_two_mul_choose, h]

/-! ### Powers with the same base -/

/-- The product of two powers of one base as one power. -/
def mergePower? (facts : List (Bound N)) :
    Factor N → Factor N → Option (Factor N)
  | .power b L, .power b' M =>
      if b = b' ∧ L.isIntegral facts ∧ M.isIntegral facts ∧
          ((Factor.numeral? b).any (fun q ↦ decide (q ≠ 0)) ∨
            L.isNonneg facts ∧ M.isNonneg facts) then
        some (.power b (L.add M))
      else none
  | _, _ => none

/-- The power that `mergePower?` finds is the product of the two powers, at every point where the
facts hold. -/
theorem eval_of_mergePower? {facts : List (Bound N)} {f g h : Factor N}
    (hm : mergePower? facts f g = some h) (hx : ∀ f ∈ facts, f.Holds x) :
    h.eval x = f.eval x * g.eval x := by
  unfold mergePower? at hm
  split at hm
  · next b L b' M =>
    split at hm
    · next hc =>
      obtain ⟨rfl, hL, hM, hb⟩ := hc
      obtain ⟨l, hl⟩ := Affine.exists_int_of_isIntegral hL hx
      obtain ⟨m, hm'⟩ := Affine.exists_int_of_isIntegral hM hx
      rw [← Option.some.inj hm, Factor.eval, Factor.eval, Factor.eval, Affine.eval_add, hl, hm',
        ← Int.cast_add, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
      rcases hb with hb | ⟨hL, hM⟩
      · obtain ⟨q, hq, h0⟩ := (Option.any_eq_true _ _).mp hb
        refine zpow_add₀ ?_ l m
        rw [Factor.eval_of_numeral? hq]
        exact_mod_cast of_decide_eq_true h0
      · have hl0 := Affine.eval_nonneg_of_isNonneg hL hx
        have hm0 := Affine.eval_nonneg_of_isNonneg hM hx
        rw [hl] at hl0
        rw [hm'] at hm0
        lift l to ℕ using by exact_mod_cast hl0
        lift m to ℕ using by exact_mod_cast hm0
        rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    · cases hm
  · cases hm

/-- The factor `(-1) ^ L` with the coefficients of `L` reduced modulo `2`. -/
def parity (facts : List (Bound N)) : Factor N → Factor N
  | .power b L =>
      let half : Affine N := .ofFn ⌊L.const / 2⌋ fun i ↦ ⌊L.coeff i / 2⌋
      if b = .int (-1) ∧ L.isIntegral facts ∧ half.isIntegral facts then
        .power b (L.add (half.smul (-2)))
      else .power b L
  | f => f

/-- Reducing the exponent of `-1` does not change the value of a factor, at every point where the
facts hold. -/
theorem eval_parity {facts : List (Bound N)} (hx : ∀ f ∈ facts, f.Holds x)
   
    (f : Factor N) : (parity facts f).eval x = f.eval x := by
  unfold parity
  split
  · next b L =>
    dsimp only
    split
    · next h =>
      obtain ⟨rfl, hL, hh⟩ := h
      obtain ⟨l, hl⟩ := Affine.exists_int_of_isIntegral hL hx
      obtain ⟨m, hm⟩ := Affine.exists_int_of_isIntegral hh hx
      rw [Factor.eval, Factor.eval, Affine.eval_add, Affine.eval_smul, hl, hm]
      rw [show (l : ℝ) + ((-2 : ℚ) : ℝ) * m = ((l + 2 * -m : ℤ) : ℝ) by push_cast; ring,
        Int.floor_intCast, Int.floor_intCast, Expr.eval, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    · rfl
  · rfl

/-- Multiply a product of factors by a factor, into a power with the same base. -/
def insertFactor (facts : List (Bound N)) (f : Factor N) :
    List (Factor N) → List (Factor N)
  | [] => [f]
  | g :: gs =>
      match mergePower? facts f g with
      | some h => h :: gs
      | none => g :: insertFactor facts f gs

/-- The term with one power for each base. -/
def mergePowers (facts : List (Bound N)) (t : Term N) : Term N :=
  ⟨t.coeff, (t.factors.foldr (insertFactor facts) []).map (parity facts)⟩

/-- Merging the powers does not change the value of the term, at every point where the facts hold.
-/
theorem eval_mergePowers {facts : List (Bound N)}
    (hx : ∀ f ∈ facts, f.Holds x) (t : Term N) :
    (t.mergePowers facts).eval x = t.eval x := by
  have insert (f : Factor N) (gs : List (Factor N)) :
      evalFactors x (insertFactor facts f gs) = f.eval x * evalFactors x gs := by
    induction gs with
    | nil => rw [insertFactor, evalFactors_cons]
    | cons g gs ih =>
      rw [insertFactor]
      split
      · next h hm =>
        rw [evalFactors_cons, evalFactors_cons, eval_of_mergePower? hm hx, mul_assoc]
      · rw [evalFactors_cons, evalFactors_cons, ih]
        ring
  have fold (fs : List (Factor N)) :
      evalFactors x (fs.foldr (insertFactor facts) []) = evalFactors x fs := by
    induction fs with
    | nil => rfl
    | cons f fs ih => rw [List.foldr_cons, insert, ih, evalFactors_cons]
  rw [mergePowers, eval, eval, ← fold t.factors]
  congr 1
  rw [evalFactors, evalFactors, List.map_map]
  congr 2
  exact funext (eval_parity hx)

/-- A value with the powers of each base merged and its terms written out. -/
theorem value_merged {facts : List (Bound N)}
    (he : e = evalSum x ts) (hx : ∀ f ∈ facts, f.Holds x) (h : ts.map (mergePowers facts) = us) :
    e = evalSum x us := by
  rw [he, ← h, evalSum, evalSum, List.map_map]
  congr 2
  exact funext fun t ↦ (eval_mergePowers hx t).symm

end Term

/-! ## Sums over a range -/

variable {m : ℕ} {y : Fin m → ℝ}

/-- The fact `k ≤ u n + v - 1`, which holds for `k < u n + v`. -/
def rangeBound (u : ℕ) (v : ℤ) : Bound (m + 2) :=
  (((Affine.coord 0).smul u).addConst (v - 1) |>.add ((Affine.coord 1).smul (-1))).nonneg

/-- The empty list of facts holds at every `n` and `k`. -/
theorem facts_nil : ∀ n k : ℝ, ∀ f ∈ ([] : List (Bound (m + 2))), f.Holds (point n k y) := by
  simp

/-- A nonnegative parameter as a fact. -/
theorem facts_cons_nonneg {facts : List (Bound (m + 2))} (i : Fin m) (hi : 0 ≤ y i)
    (h : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) :
    ∀ n k : ℝ, ∀ f ∈ (Affine.coord i.succ.succ).nonneg :: facts, f.Holds (point n k y) := by
  refine fun n k ↦ List.forall_mem_cons.mpr ⟨?_, h n k⟩
  rw [Affine.holds_nonneg, Affine.eval_coord]
  exact hi

/-- A natural parameter as a fact. -/
theorem facts_cons_natural {facts : List (Bound (m + 2))} (i : Fin m) (a : ℕ) (hi : y i = a)
    (h : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) :
    ∀ n k : ℝ, ∀ f ∈ (Affine.coord i.succ.succ).natural :: facts, f.Holds (point n k y) :=
  fun n k ↦ List.forall_mem_cons.mpr
    ⟨Affine.holds_natural a ((Affine.eval_coord _ _).trans hi), h n k⟩

/-- A positive parameter as a fact. -/
theorem facts_cons_pos {facts : List (Bound (m + 2))} (i : Fin m) (hi : 0 < y i)
    (h : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) :
    ∀ n k : ℝ, ∀ f ∈ (Affine.coord i.succ.succ).pos :: facts, f.Holds (point n k y) := by
  refine fun n k ↦ List.forall_mem_cons.mpr ⟨?_, h n k⟩
  rw [Affine.holds_pos, Affine.eval_coord]
  exact hi

/-- The facts at a point of the range of a sum. -/
theorem facts_range {facts : List (Bound (m + 2))} {u n k : ℕ} {v : ℤ}
    (hk : k < (u * n + v).toNat)
    (h : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) :
    ∀ f ∈ rangeBound u v :: (facts ++ [(Affine.coord 1).natural, (Affine.coord 0).natural]),
      f.Holds (point n k y) := by
  intro f hf
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
  have h₀ : (point n k y : Fin (m + 2) → ℝ) 0 = n := rfl
  have h₁ : (point n k y : Fin (m + 2) → ℝ) 1 = k := rfl
  rcases hf with rfl | hf | rfl | rfl
  · have : ((k + 1 : ℤ) : ℝ) ≤ ((u * n + v : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (k + 1 : ℤ) ≤ u * n + v)
    push_cast at this
    simp only [rangeBound, Affine.holds_nonneg, Affine.eval_add, Affine.eval_addConst,
      Affine.eval_smul, Affine.eval_coord, h₀, h₁]
    push_cast
    linarith
  · exact h _ _ f hf
  · exact Affine.holds_natural k ((Affine.eval_coord _ _).trans h₁)
  · exact Affine.holds_natural n ((Affine.eval_coord _ _).trans h₀)

/-- The facts at a point with `n ≥ s` whose second coordinate is not used. -/
theorem facts_first {facts : List (Bound (m + 2))} {n s : ℕ} (hn : s ≤ n)
    (h : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) :
    ∀ f ∈ facts ++ [Telescoper.start s], f.Holds (point n 0 y) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h _ _ f hf
  · have h₀ : (point n 0 y : Fin (m + 2) → ℝ) 0 = n := rfl
    rw [List.mem_singleton.mp hf]
    refine Affine.holds_natural (n - s) ?_
    rw [Affine.eval_addConst, Affine.eval_coord, h₀]
    push_cast [hn]
    ring

/-- The recurrence of a sum over `k < u n + v` for `n ≥ s`, from the check of
`Telescoper.recurrence`. -/
theorem recurrence_of_checksRecurrence {T : Telescoper m} {facts : List (Bound (m + 2))}
    {u s : ℕ} {v : ℤ} {F R : List (Term (m + 2))} (h : T.checksRecurrence facts u v s F R = true)
    (hfacts : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) {f : ℕ → ℕ → ℝ}
    (hf : ∀ n k : ℕ, k < (u * n + v).toNat → f n k = Term.evalSum (point n k y) F)
    (n : ℕ) (hn : s ≤ n) :
    T.apply y (fun n : ℕ ↦ ∑ k ∈ Finset.range (u * n + v).toNat, f n k) n =
      Term.evalSum (point n 0 y) R := by
  rw [← T.recurrence h hfacts hn]
  congr 1
  funext n
  exact Finset.sum_congr rfl fun k hk ↦ hf n k (Finset.mem_range.mp hk)

/-- The closed form of a sum over `k < u n + v` for `n ≥ s`, from the check of
`Telescoper.rangeSum_eq`. -/
theorem sum_range_eq_of_checksClosedForm {T : Telescoper m} {facts : List (Bound (m + 2))}
    {u s : ℕ} {v : ℤ} {F C : List (Term (m + 2))}
    {initial : List (List (List (Factor (m + 2)) × List ℕ))}
    (h : T.checksClosedForm facts u v s F C initial = true)
    (hfacts : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y))
    (leading : ∀ n : ℕ, s ≤ n → T.leading.eval (point n 0 y) ≠ 0) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n k : ℕ, k < (u * n + v).toNat → f n k = Term.evalSum (point n k y) F)
    (hg : ∀ n : ℕ, s ≤ n → g n = Term.evalSum (point n 0 y) C) (n : ℕ) (hn : s ≤ n) :
    ∑ k ∈ Finset.range (u * n + v).toNat, f n k = g n := by
  rw [hg n hn, ← T.rangeSum_eq h hfacts leading hn]
  exact Finset.sum_congr rfl fun k hk ↦ hf n k (Finset.mem_range.mp hk)

/-- A sum over an interval of natural numbers as one that starts at `0`. The hypothesis on the set
holds by `rfl` for `Finset.range b`, `Finset.Ico a b` and `Finset.Icc a (b - 1)`. -/
theorem sum_eq_sum_range (f : ℕ → ℝ) {S : Finset ℕ} {a b c : ℕ} (hS : S = Finset.Ico a b)
    (h : b - a = c) : ∑ k ∈ S, f k = ∑ k ∈ Finset.range c, f (a + k) := by
  rw [hS, Finset.sum_Ico_eq_sum_range, h]

/-- The rule `sum_eq_sum_range` for a sum from `0` on, without the shift `0 + k`. -/
theorem sum_eq_sum_range_zero (f : ℕ → ℝ) {S : Finset ℕ} {b c : ℕ} (hS : S = Finset.Ico 0 b)
    (h : b - 0 = c) : ∑ k ∈ S, f k = ∑ k ∈ Finset.range c, f k := by
  simpa only [Nat.zero_add] using sum_eq_sum_range f hS h

/-- A sum from the sum of the multiples by a constant `d ≠ 0`. -/
theorem sum_eq_div_of_sum_mul_eq {S : Finset ℕ} {f : ℕ → ℝ} {d g : ℝ} (hd : d ≠ 0)
    (h : ∑ k ∈ S, f k * d = g) : ∑ k ∈ S, f k = g / d := by
  rw [eq_div_iff hd, Finset.sum_mul, h]

/-- Extend a statement about `n ≥ s + 1` to `n = s`. -/
theorem forall_le_of_succ {P : ℕ → Prop} {s : ℕ} (first : P s) (h : ∀ n, s + 1 ≤ n → P n) (n : ℕ)
    (hn : s ≤ n) : P n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · exact first
  · exact h n hn

end CAS.ClosedForm
