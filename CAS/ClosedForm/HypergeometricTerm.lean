/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Expr.Substitution
public import CAS.Polynomial.PointIdentity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hypergeometric terms and their linear relations

A hypergeometric term in real variables `x` is a polynomial times factors `Γ(L(x))`, `1 / Γ(L(x))`
and `b(x) ^ ⌊L(x)⌋` with affine forms `L`. Products of factorials, binomial coefficients and
powers have this form at natural numbers. Two terms whose affine forms differ by integers have a
ratio that is a rational function, and a sum of such terms is `0` exactly when one polynomial is.
We check that by writing every term as a polynomial multiple of one product of factors.

The function `1 / Γ` satisfies `1 / Γ(s) = s / Γ(s + 1)` at every real `s`, also at its zeros
`0, -1, -2, …`, which are the arguments of binomial coefficients `n.choose k` with `k > n`. So the
factors `1 / Γ` need no side conditions. The relation `Γ(s + 1) = s Γ(s)` needs `s ≠ 0`; we use it
for `s > 0`, which follows from linear facts `0 ≤ f(x)` about the point.

## Main definitions

* `Affine`: an affine form with rational coefficients, with `Affine.subst`.
* `Affine.lowerBound?`: a lower bound from the facts `0 ≤ f(x)`.
* `Factor`, `Term`: the factors and the terms, with their values.
* `Factor.over?`: a factor as a polynomial multiple of another one.
* `Term.over?`: a product of factors as a polynomial multiple of another one.
* `Term.reduce`: the term without constant factors and without pairs `Γ(L + c) / Γ(L)`.
* `Term.sumVanishes`: the check that a list of terms has the sum `0`.

## Main results

* `Term.sum_eval_eq_zero_of_sumVanishes`: the check is correct at every point where the facts hold.
-/

@[expose] public section

namespace CAS.ClosedForm

open CAS.Verified CAS.Polynomial

variable {N : ℕ}

/-! ## Affine forms -/

/-- The affine form `const + ∑ i, coeffs[i] * xᵢ` in `N` variables. -/
structure Affine (N : ℕ) where
  /-- The constant. -/
  const : ℚ
  /-- The coefficients of the variables, `0` past the end of the list. -/
  coeffs : List ℚ
deriving DecidableEq, Repr, Inhabited

namespace Affine

/-- The coefficient of the variable `i`. -/
def coeff (L : Affine N) (i : Fin N) : ℚ := L.coeffs.getD i 0

/-- The affine form with the given constant and coefficients. -/
def ofFn (c : ℚ) (f : Fin N → ℚ) : Affine N := ⟨c, (List.finRange N).map f⟩

/-- The value at the point `x`. -/
noncomputable def eval (x : Fin N → ℝ) (L : Affine N) : ℝ := L.const + ∑ i, L.coeff i * x i

/-- The coefficients of `ofFn c f` are the values of `f`. -/
@[simp] theorem coeff_ofFn (c : ℚ) (f : Fin N → ℚ) (i : Fin N) : (ofFn c f).coeff i = f i := by
  simp [coeff, ofFn]

/-- The value of `ofFn c f` is `c + ∑ i, f i * xᵢ`. -/
theorem eval_ofFn (x : Fin N → ℝ) (c : ℚ) (f : Fin N → ℚ) :
    (ofFn c f).eval x = c + ∑ i, f i * x i := by
  simp only [eval, coeff_ofFn]
  rfl

/-- The constant form `c`. -/
def ofRat (c : ℚ) : Affine N := ofFn c fun _ ↦ 0

/-- The variable `i`. -/
def coord (i : Fin N) : Affine N := ofFn 0 fun j ↦ if j = i then 1 else 0

/-- The sum of two forms. -/
def add (L M : Affine N) : Affine N := ofFn (L.const + M.const) fun i ↦ L.coeff i + M.coeff i

/-- The multiple `q L`. -/
def smul (q : ℚ) (L : Affine N) : Affine N := ofFn (q * L.const) fun i ↦ q * L.coeff i

/-- The form `L + q`. -/
def addConst (L : Affine N) (q : ℚ) : Affine N := ⟨L.const + q, L.coeffs⟩

/-- The value of a constant form. -/
@[simp] theorem eval_ofRat (x : Fin N → ℝ) (c : ℚ) : (ofRat c : Affine N).eval x = c := by
  simp [ofRat, eval_ofFn]

/-- The value of a variable is the coordinate of the point. -/
@[simp] theorem eval_coord (x : Fin N → ℝ) (i : Fin N) : (coord i).eval x = x i := by
  simp [coord, eval_ofFn, apply_ite (Rat.cast (K := ℝ))]

/-- The value of a sum of forms is the sum of the values. -/
@[simp] theorem eval_add (x : Fin N → ℝ) (L M : Affine N) :
    (L.add M).eval x = L.eval x + M.eval x := by
  rw [add, eval_ofFn]
  simp only [eval, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

/-- The value of `q L` is `q` times that of `L`. -/
@[simp] theorem eval_smul (x : Fin N → ℝ) (q : ℚ) (L : Affine N) :
    (L.smul q).eval x = q * L.eval x := by
  rw [smul, eval_ofFn]
  simp only [eval, Rat.cast_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- The value of `L + q` is that of `L` plus `q`. -/
@[simp] theorem eval_addConst (x : Fin N → ℝ) (L : Affine N) (q : ℚ) :
    (L.addConst q).eval x = L.eval x + q := by
  simp only [addConst, eval, coeff, Rat.cast_add]
  ring

/-- The form `L` with the forms `σ i` in place of the variables. -/
def subst {M : ℕ} (σ : Fin N → Affine M) (L : Affine N) : Affine M :=
  ofFn (L.const + ((List.finRange N).map fun i ↦ L.coeff i * (σ i).const).sum)
    fun j ↦ ((List.finRange N).map fun i ↦ L.coeff i * (σ i).coeff j).sum

/-- The value of `L.subst σ` at `x` is that of `L` at the values of the forms `σ i` at `x`. -/
theorem eval_subst {M : ℕ} (x : Fin M → ℝ) (σ : Fin N → Affine M) (L : Affine N) :
    (L.subst σ).eval x = L.eval fun i ↦ (σ i).eval x := by
  rw [subst, eval_ofFn]
  simp only [← Fin.sum_univ_def, eval, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc, mul_assoc]
  rw [Finset.sum_comm]

/-- The form as a polynomial expression; a variable gives that variable. -/
def toExpr (L : Affine N) : Expr (Fin N) :=
  match (List.finRange N).find? fun i ↦ decide (L = coord i) with
  | some i => .var i
  | none => (List.finRange N).foldr
      (fun i sum ↦ if L.coeff i = 0 then sum else
        .add (.mul (.rat (L.coeff i).num (L.coeff i).den) (.var i)) sum)
      (.rat L.const.num L.const.den)

/-- The form and its polynomial expression have the same value. -/
theorem eval_toExpr (x : Fin N → ℝ) (L : Affine N) : L.toExpr.eval x = L.eval x := by
  unfold toExpr
  split
  · next i h =>
    have := List.find?_some h
    rw [of_decide_eq_true this]
    simp
  · have key (l : List (Fin N)) : Expr.eval x (l.foldr (fun i sum ↦ if L.coeff i = 0 then sum else
        .add (.mul (.rat (L.coeff i).num (L.coeff i).den) (.var i)) sum)
        (.rat L.const.num L.const.den)) =
        L.const + (l.map fun i ↦ L.coeff i * x i).sum := by
      induction l with
      | nil => simp [Rat.cast_def]
      | cons i l ih =>
        rw [List.foldr_cons, List.map_cons, List.sum_cons]
        split
        · next h => simp [ih, h]
        · rw [Expr.eval, ih, Expr.eval, Expr.eval, ← Rat.cast_def, Expr.eval]
          ring
    rw [key, eval, Fin.sum_univ_def]

/-- The integer `L - M`, when the difference is one. -/
def diff? (L M : Affine N) : Option ℤ :=
  if L.coeffs = M.coeffs ∧ (L.const - M.const).den = 1 then some (L.const - M.const).num else none

/-- The integer `c` that `diff?` finds is the difference of the two forms at every point. -/
theorem eval_of_diff? {L M : Affine N} {c : ℤ} (h : L.diff? M = some c) (x : Fin N → ℝ) :
    L.eval x = M.eval x + c := by
  unfold diff? at h
  split at h
  · next hc =>
    have hq : ((L.const - M.const : ℚ) : ℝ) = c := by
      rw [← Option.some.inj h, ← Rat.intCast_num_of_den_eq_one hc.2]
      norm_num
    rw [Rat.cast_sub] at hq
    rw [eval, eval, eq_add_of_sub_eq hq]
    simp only [coeff, hc.1]
    ring
  · cases h

/-- The value of the form, when it is a constant integer. -/
def integer? (L : Affine N) : Option ℤ := L.diff? (ofRat 0)

/-- The integer that `integer?` finds is the value of the form at every point. -/
theorem eval_of_integer? {L : Affine N} {c : ℤ} (h : L.integer? = some c) (x : Fin N → ℝ) :
    L.eval x = c := by
  simpa using eval_of_diff? h x

/-! ### Lower bounds -/

end Affine

/-- A fact about an affine form: `0 ≤ form`, or `0 < form` when it is strict, and that the form is
an integer when it is integral. -/
structure Bound (N : ℕ) where
  /-- The affine form. -/
  form : Affine N
  /-- Whether the form is positive, not only nonnegative. -/
  strict : Bool
  /-- Whether the form is an integer. -/
  integral : Bool
deriving DecidableEq

/-- The fact holds at the point `x`. -/
def Bound.Holds (x : Fin N → ℝ) (f : Bound N) : Prop :=
  0 ≤ f.form.eval x ∧ (f.strict = true → 0 < f.form.eval x) ∧
    (f.integral = true → ∃ z : ℤ, f.form.eval x = z)

namespace Affine

/-- The fact `0 ≤ L`. -/
def nonneg (L : Affine N) : Bound N := ⟨L, false, false⟩

/-- The fact `0 < L`. -/
def pos (L : Affine N) : Bound N := ⟨L, true, false⟩

/-- The fact that `L` is a natural number. -/
def natural (L : Affine N) : Bound N := ⟨L, false, true⟩

/-- The fact `L.nonneg` says `0 ≤ L`. -/
theorem holds_nonneg {L : Affine N} {x : Fin N → ℝ} : L.nonneg.Holds x ↔ 0 ≤ L.eval x := by
  simp [Bound.Holds, nonneg]

/-- The fact `L.pos` says `0 < L`. -/
theorem holds_pos {L : Affine N} {x : Fin N → ℝ} : L.pos.Holds x ↔ 0 < L.eval x := by
  simpa [Bound.Holds, pos] using le_of_lt

/-- The fact `L.natural` holds where the value of `L` is a natural number. -/
theorem holds_natural {L : Affine N} {x : Fin N → ℝ} (a : ℕ) (h : L.eval x = a) :
    L.natural.Holds x := by
  simp only [Bound.Holds, natural, h, Bool.false_eq_true, false_implies, true_and, true_implies]
  exact ⟨a.cast_nonneg, a, rfl⟩

/-- The multiple of the fact about `f` to subtract from `L`: the one that removes the first variable
with a negative coefficient in `f`, or else the first variable of `f`, when it is nonnegative. -/
def multiplier (f L : Affine N) : ℚ :=
  match ((List.finRange N).find? fun i ↦ decide (f.coeff i < 0)).or
      ((List.finRange N).find? fun i ↦ decide (f.coeff i ≠ 0)) with
  | some i => max 0 (L.coeff i / f.coeff i)
  | none => 0

/-- A lower bound of `L` from the facts: the constant that is left when multiples of the forms are
subtracted in their order, and whether it is strict, since the form of a strict fact was used. -/
def lowerBound? : List (Bound N) → Affine N → Option (ℚ × Bool)
  | [], L => if (List.finRange N).all fun i ↦ decide (L.coeff i = 0) then some (L.const, false)
      else none
  | f :: fs, L => (lowerBound? fs (L.add (f.form.smul (-multiplier f.form L)))).map
      fun (c, strict) ↦ (c, strict || (f.strict && decide (0 < multiplier f.form L)))

/-- The constant that `lowerBound?` finds is a lower bound of `L` where the facts hold, and a strict
one when it is marked as strict. -/
theorem le_eval_of_lowerBound? {facts : List (Bound N)} {L : Affine N} {c : ℚ} {strict : Bool}
    (h : lowerBound? facts L = some (c, strict)) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    c ≤ L.eval x ∧ (strict = true → c < L.eval x) := by
  induction facts generalizing L strict with
  | nil =>
    rw [lowerBound?] at h
    split at h
    · next h0 =>
      rw [List.all_eq_true] at h0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [eval, fun i ↦ of_decide_eq_true (h0 i (List.mem_finRange i))]
    · cases h
  | cons f fs ih =>
    obtain ⟨⟨d, inner⟩, hd, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨weak, strong⟩ := ih hd fun g hg ↦ hx g (List.mem_cons_of_mem _ hg)
    obtain ⟨hf, hf', -⟩ := hx f List.mem_cons_self
    rw [eval_add, eval_smul, Rat.cast_neg] at weak strong
    have h0 : (0 : ℝ) ≤ multiplier f.form L := by
      unfold multiplier
      split
      · exact_mod_cast le_max_left _ _
      · simp
    have := mul_nonneg h0 hf
    refine ⟨by linarith, fun hs ↦ ?_⟩
    rcases Bool.or_eq_true _ _ ▸ hs with hs | hs
    · linarith [strong hs]
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hs
      have := mul_pos (Rat.cast_pos (K := ℝ).mpr hs.2) (hf' hs.1)
      linarith

/-- Whether the facts give `0 < L`. -/
def isPositive (facts : List (Bound N)) (L : Affine N) : Bool :=
  (lowerBound? facts L).any fun (c, strict) ↦ decide (0 < c) || (decide (0 ≤ c) && strict)

/-- Whether the facts give `0 ≤ L`. -/
def isNonneg (facts : List (Bound N)) (L : Affine N) : Bool :=
  (lowerBound? facts L).any fun (c, _) ↦ decide (0 ≤ c)

/-- A form that passes `isPositive` is positive where the facts hold. -/
theorem eval_pos_of_isPositive {facts : List (Bound N)} {L : Affine N}
    (h : L.isPositive facts = true) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    0 < L.eval x := by
  obtain ⟨⟨c, strict⟩, hc, h⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨weak, strong⟩ := le_eval_of_lowerBound? hc hx
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact (Rat.cast_pos.mpr (of_decide_eq_true h)).trans_le weak
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Rat.cast_nonneg.mpr h.1).trans_lt (strong h.2)

/-- A form that passes `isNonneg` is nonnegative where the facts hold. -/
theorem eval_nonneg_of_isNonneg {facts : List (Bound N)} {L : Affine N}
    (h : L.isNonneg facts = true) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    0 ≤ L.eval x := by
  obtain ⟨⟨c, strict⟩, hc, h0⟩ := (Option.any_eq_true _ _).mp h
  exact (Rat.cast_nonneg.mpr (of_decide_eq_true h0)).trans (le_eval_of_lowerBound? hc hx).1

/-- Whether the facts give that the affine form is an integer: its constant, its coefficients and
its variables are. -/
def isIntegral (facts : List (Bound N)) (L : Affine N) : Bool :=
  decide (L.const.den = 1) && (List.finRange N).all fun i ↦ decide (L.coeff i = 0) ||
    (decide ((L.coeff i).den = 1) &&
      facts.any fun f ↦ f.integral && ((coord i).diff? f.form).isSome)

/-- A form that passes `isIntegral` is an integer where the facts hold. -/
theorem exists_int_of_isIntegral {facts : List (Bound N)} {L : Affine N}
    (h : L.isIntegral facts = true) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    ∃ z : ℤ, L.eval x = z := by
  rw [Affine.isIntegral, Bool.and_eq_true, List.all_eq_true] at h
  have cast {q : ℚ} (hq : q.den = 1) : (q : ℝ) = (q.num : ℝ) := by
    conv_lhs => rw [← Rat.intCast_num_of_den_eq_one hq]
    norm_num
  have value (i : Fin N) : ∃ z : ℤ, L.coeff i * x i = z := by
    rcases Bool.or_eq_true _ _ ▸ h.2 i (List.mem_finRange i) with h0 | hi
    · exact ⟨0, by simp [of_decide_eq_true h0]⟩
    · rw [Bool.and_eq_true, List.any_eq_true] at hi
      obtain ⟨hd, f, hf, hi⟩ := hi
      rw [Bool.and_eq_true] at hi
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi.2
      obtain ⟨z, hz⟩ := (hx f hf).2.2 hi.1
      have hc := eval_of_diff? hc x
      rw [eval_coord, hz] at hc
      exact ⟨(L.coeff i).num * (z + c), by
        rw [cast (of_decide_eq_true hd), hc]
        push_cast
        rfl⟩
  choose z hz using value
  exact ⟨L.const.num + ∑ i, z i, by
    rw [Affine.eval, cast (of_decide_eq_true h.1)]
    simp [hz]⟩

/-- The expression `L (L + 1) ⋯ (L + c - 1)`. -/
def rising (L : Affine N) : ℕ → Expr (Fin N)
  | 0 => .nat 1
  | c + 1 => .mul (rising L c) (L.addConst c).toExpr

/-- The relation `Γ(L + c) = L (L + 1) ⋯ (L + c - 1) Γ(L)` for `0 < L`. -/
theorem Gamma_add_nat {x : Fin N → ℝ} {L : Affine N} (hL : 0 < L.eval x) (c : ℕ) :
    Real.Gamma (L.eval x + c) = (L.rising c).eval x * Real.Gamma (L.eval x) := by
  induction c with
  | zero => simp [rising]
  | succ c ih =>
    have : L.eval x + c ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one this, ih, rising, Expr.eval, eval_toExpr,
      eval_addConst, Rat.cast_natCast]
    ring

/-- The relation `1 / Γ(L) = L (L + 1) ⋯ (L + c - 1) / Γ(L + c)`, which holds at every point. -/
theorem inv_Gamma_eq (x : Fin N → ℝ) (L : Affine N) (c : ℕ) :
    (Real.Gamma (L.eval x))⁻¹ = (L.rising c).eval x * (Real.Gamma (L.eval x + c))⁻¹ := by
  induction c with
  | zero => simp [rising]
  | succ c ih =>
    rw [ih, rising, Expr.eval, eval_toExpr, eval_addConst, Rat.cast_natCast, Nat.cast_succ,
      ← add_assoc, mul_assoc]
    congr 1
    by_cases h : L.eval x + c = 0
    · rw [h, Real.Gamma_zero, inv_zero, zero_mul]
    · rw [Real.Gamma_add_one h, mul_inv, mul_inv_cancel_left₀ h]

end Affine

/-! ## Factors -/

/-- A factor of a hypergeometric term. -/
inductive Factor (N : ℕ) where
  /-- The factor `Γ(L)`. -/
  | gamma (L : Affine N)
  /-- The factor `1 / Γ(L)`. -/
  | gammaInv (L : Affine N)
  /-- The factor `b ^ ⌊L⌋`. -/
  | power (b : Expr (Fin N)) (L : Affine N)
deriving DecidableEq

namespace Factor

/-- The value of a factor. -/
noncomputable def eval (x : Fin N → ℝ) : Factor N → ℝ
  | gamma L => Real.Gamma (L.eval x)
  | gammaInv L => (Real.Gamma (L.eval x))⁻¹
  | power b L => b.eval x ^ ⌊L.eval x⌋

/-- The value of a numeral. -/
def numeral? : Expr (Fin N) → Option ℚ
  | .nat n => some n
  | .int c => some c
  | .rat p q => some (p / q)
  | _ => none

/-- The number that `numeral?` finds is the value of the expression at every point. -/
theorem eval_of_numeral? {b : Expr (Fin N)} {q : ℚ} (h : numeral? b = some q) (x : Fin N → ℝ) :
    b.eval x = q := by
  cases b <;> simp only [numeral?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-- A rational number as an expression. -/
def ratExpr (q : ℚ) : Expr (Fin N) := .rat q.num q.den

/-- The value of `ratExpr q` is `q`. -/
@[simp] theorem eval_ratExpr (q : ℚ) (x : Fin N → ℝ) : (ratExpr q).eval x = q := by
  rw [ratExpr, Expr.eval, Rat.cast_def]

/-- The polynomial `u` with `f = u g`, when the affine forms of the factors differ by an integer of
the right sign and the facts give what the relation needs. -/
def over? (facts : List (Bound N)) : Factor N → Factor N → Option (Expr (Fin N))
  | gamma L, gamma M =>
      match L.diff? M with
      | some (.ofNat c) => if M.isPositive facts then some (M.rising c) else none
      | _ => none
  | gammaInv L, gammaInv M =>
      match M.diff? L with
      | some (.ofNat c) => some (L.rising c)
      | _ => none
  | power b L, power b' M =>
      match L.diff? M with
      | some (.ofNat c) =>
          if b = b' ∧ ((numeral? b).any (fun q ↦ decide (q ≠ 0)) || M.isNonneg facts) then
            some (.pow b c) else none
      | _ => none
  | _, _ => none

/-- The polynomial `u` that `over?` finds satisfies `f = u g` where the facts hold. -/
theorem eval_of_over? {facts : List (Bound N)} {f g : Factor N} {u : Expr (Fin N)}
    (h : over? facts f g = some u) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    f.eval x = u.eval x * g.eval x := by
  unfold over? at h
  split at h
  · split at h
    · next c hc =>
      split at h
      · next hM =>
        rw [← Option.some.inj h, eval, eval, Affine.eval_of_diff? hc]
        exact Affine.Gamma_add_nat (Affine.eval_pos_of_isPositive hM hx) c
      · cases h
    · cases h
  · split at h
    · next c hc =>
      rw [← Option.some.inj h, eval, eval, Affine.eval_of_diff? hc]
      exact Affine.inv_Gamma_eq x _ c
    · cases h
  · next b L b' M =>
    split at h
    · next c hc =>
      split at h
      · next hb =>
        obtain ⟨rfl, hb⟩ := hb
        rw [← Option.some.inj h, eval, eval, Affine.eval_of_diff? hc, Int.floor_add_intCast,
          Expr.eval]
        rw [Bool.or_eq_true] at hb
        have : b.eval x ≠ 0 ∨ 0 ≤ ⌊M.eval x⌋ := by
          refine hb.imp (fun hb ↦ ?_) fun hM ↦
            Int.floor_nonneg.mpr (Affine.eval_nonneg_of_isNonneg hM hx)
          obtain ⟨q, hq, h0⟩ := (Option.any_eq_true _ _).mp hb
          rw [eval_of_numeral? hq]
          exact_mod_cast of_decide_eq_true h0
        rcases this with h0 | hM
        · rw [zpow_add₀ h0, mul_comm]
          simp
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hM
          rw [hm, Int.ofNat_eq_natCast, ← Nat.cast_add, zpow_natCast, zpow_natCast, pow_add,
            mul_comm]
      · cases h
    · cases h
  · cases h

/-- The value of a factor whose affine form is a constant integer. -/
def constant? : Factor N → Option (Expr (Fin N))
  | gamma L => L.integer?.map fun
      | .ofNat (c + 1) => .nat c.factorial
      | _ => .nat 0
  | gammaInv L => L.integer?.map fun
      | .ofNat (c + 1) => .rat 1 c.factorial
      | _ => .nat 0
  | power b L =>
      match L.integer? with
      | some (.ofNat c) => some (.pow b c)
      | some (.negSucc c) => (numeral? b).map fun q ↦ ratExpr (q⁻¹ ^ (c + 1))
      | none => none

/-- The expression that `constant?` finds has the value of the factor at every point. -/
theorem eval_of_constant? {f : Factor N} {u : Expr (Fin N)} (h : f.constant? = some u)
    (x : Fin N → ℝ) : f.eval x = u.eval x := by
  have value (c : ℤ) : Real.Gamma c = Expr.eval x (match c with
      | .ofNat (c + 1) => .nat c.factorial
      | _ => .nat 0) := by
    split
    · next c => simp [Real.Gamma_nat_eq_factorial]
    · next h =>
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, c = -m := by
        rcases c with (_ | c) | c
        · exact ⟨0, rfl⟩
        · exact (h c rfl).elim
        · exact ⟨c + 1, rfl⟩
      simp [Real.Gamma_neg_nat_eq_zero]
  unfold constant? at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [eval, Affine.eval_of_integer? hc]
    exact value c
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [eval, Affine.eval_of_integer? hc, value]
    split <;> simp
  · split at h
    · next c hc =>
      rw [← Option.some.inj h, eval, Affine.eval_of_integer? hc]
      simp
    · next c hc =>
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eval, Affine.eval_of_integer? hc, eval_of_numeral? hq, Int.floor_intCast,
        zpow_negSucc]
      simp
    · cases h

/-- The polynomial `Γ(L + c) / Γ(L)` for two factors with these values in any order, when the facts
give `0 < L + c`. At the zeros `L = 0, …, 1 - c` of `1 / Γ` the polynomial vanishes as well. -/
def cancel? (facts : List (Bound N)) : Factor N → Factor N → Option (Expr (Fin N))
  | gamma L, gammaInv M | gammaInv M, gamma L =>
      match L.diff? M with
      | some (.ofNat c) => if L.isPositive facts then some (M.rising c) else none
      | _ => none
  | _, _ => none

/-- The polynomial that `cancel?` finds is the product of the two factors where the facts hold. -/
theorem eval_mul_of_cancel? {facts : List (Bound N)} {f g : Factor N} {u : Expr (Fin N)}
    (h : cancel? facts f g = some u) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    f.eval x * g.eval x = u.eval x := by
  have key (L M : Affine N) (h : (match L.diff? M with
      | some (.ofNat c) => if L.isPositive facts then some (M.rising c) else none
      | _ => none) = some u) : Real.Gamma (L.eval x) * (Real.Gamma (M.eval x))⁻¹ = u.eval x := by
    split at h
    · next c hc =>
      split at h
      · next hL =>
        have := (Real.Gamma_pos_of_pos (Affine.eval_pos_of_isPositive hL hx)).ne'
        have value := Affine.eval_of_diff? hc x
        rw [Int.ofNat_eq_natCast, Int.cast_natCast] at value
        rw [← Option.some.inj h, Affine.inv_Gamma_eq x M c, ← value]
        field_simp
      · cases h
    · cases h
  unfold cancel? at h
  split at h
  · exact key _ _ h
  · rw [mul_comm]
    exact key _ _ h
  · cases h

/-- The polynomial `u` with `u f g = 1` for two factors with the values `Γ(L)` and `1 / Γ(L + c)` in
any order, when the facts give `0 < L`. -/
def complement? (facts : List (Bound N)) : Factor N → Factor N → Option (Expr (Fin N))
  | gamma L, gammaInv M | gammaInv M, gamma L =>
      match M.diff? L with
      | some (.ofNat c) => if L.isPositive facts then some (L.rising c) else none
      | _ => none
  | _, _ => none

/-- The polynomial `u` that `complement?` finds satisfies `u f g = 1` where the facts hold. -/
theorem eval_mul_of_complement? {facts : List (Bound N)} {f g : Factor N} {u : Expr (Fin N)}
    (h : complement? facts f g = some u) {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) :
    u.eval x * (f.eval x * g.eval x) = 1 := by
  have key (L M : Affine N) (h : (match M.diff? L with
      | some (.ofNat c) => if L.isPositive facts then some (L.rising c) else none
      | _ => none) = some u) :
      u.eval x * (Real.Gamma (L.eval x) * (Real.Gamma (M.eval x))⁻¹) = 1 := by
    split at h
    · next c hc =>
      split at h
      · next hL =>
        have positive := Affine.eval_pos_of_isPositive hL hx
        have value := Affine.eval_of_diff? hc x
        have shifted := Affine.Gamma_add_nat positive c
        rw [Int.ofNat_eq_natCast, Int.cast_natCast] at value
        rw [← value] at shifted
        rw [← Option.some.inj h, ← mul_assoc, ← shifted]
        refine mul_inv_cancel₀ (Real.Gamma_pos_of_pos ?_).ne'
        rw [value]
        positivity
      · cases h
    · cases h
  unfold complement? at h
  split at h
  · exact key _ _ h
  · rw [mul_comm (Factor.eval x _)]
    exact key _ _ h
  · cases h

/-- Replace the variables of a factor. -/
def subst (σ : Fin N → Affine N) : Factor N → Factor N
  | gamma L => gamma (L.subst σ)
  | gammaInv L => gammaInv (L.subst σ)
  | power b L => power (b.mapVars fun i ↦ (σ i).toExpr) (L.subst σ)

/-- The value of `f.subst σ` at `x` is that of `f` at the values of the forms `σ i` at `x`. -/
theorem eval_subst (x : Fin N → ℝ) (σ : Fin N → Affine N) (f : Factor N) :
    (f.subst σ).eval x = f.eval fun i ↦ (σ i).eval x := by
  cases f <;> simp [subst, eval, Affine.eval_subst, Expr.eval_mapVars, Affine.eval_toExpr]

end Factor

/-! ## Terms -/

/-- A hypergeometric term: a polynomial times a product of factors. -/
structure Term (N : ℕ) where
  /-- The polynomial. -/
  coeff : Expr (Fin N)
  /-- The factors. -/
  factors : List (Factor N)
deriving DecidableEq

namespace Term

/-- The value of a product of factors. -/
noncomputable def evalFactors (x : Fin N → ℝ) (fs : List (Factor N)) : ℝ :=
  (fs.map (Factor.eval x)).prod

/-- The value of a term. -/
noncomputable def eval (x : Fin N → ℝ) (t : Term N) : ℝ :=
  t.coeff.eval x * evalFactors x t.factors

/-- The value of a sum of terms. -/
noncomputable def evalSum (x : Fin N → ℝ) (ts : List (Term N)) : ℝ := (ts.map (eval x)).sum

/-- The empty product of factors is `1`. -/
@[simp] theorem evalFactors_nil (x : Fin N → ℝ) : evalFactors x [] = 1 := rfl

/-- The product of factors with one more factor. -/
@[simp] theorem evalFactors_cons (x : Fin N → ℝ) (f : Factor N) (fs : List (Factor N)) :
    evalFactors x (f :: fs) = f.eval x * evalFactors x fs := by
  simp [evalFactors]

/-- The empty sum of terms is `0`. -/
@[simp] theorem evalSum_nil (x : Fin N → ℝ) : evalSum x [] = 0 := rfl

/-- The sum of terms with one more term. -/
@[simp] theorem evalSum_cons (x : Fin N → ℝ) (t : Term N) (ts : List (Term N)) :
    evalSum x (t :: ts) = t.eval x + evalSum x ts := by
  simp [evalSum]

/-- The sum of two lists of terms, one after the other, is the sum of their sums. -/
@[simp] theorem evalSum_append (x : Fin N → ℝ) (ts us : List (Term N)) :
    evalSum x (ts ++ us) = evalSum x ts + evalSum x us := by
  simp [evalSum]

/-- The sum of the terms of all lists `f i` is the sum of the sums of these lists. -/
theorem evalSum_flatMap {ι : Type*} (x : Fin N → ℝ) (l : List ι) (f : ι → List (Term N)) :
    evalSum x (l.flatMap f) = (l.map fun i ↦ evalSum x (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

/-- Replace the variables of a term. -/
def subst (σ : Fin N → Affine N) (t : Term N) : Term N :=
  ⟨t.coeff.mapVars fun i ↦ (σ i).toExpr, t.factors.map (Factor.subst σ)⟩

/-- The value of `t.subst σ` at `x` is that of `t` at the values of the forms `σ i` at `x`. -/
theorem eval_subst (x : Fin N → ℝ) (σ : Fin N → Affine N) (t : Term N) :
    (t.subst σ).eval x = t.eval fun i ↦ (σ i).eval x := by
  simp only [subst, eval, evalFactors, Expr.eval_mapVars, Affine.eval_toExpr, List.map_map]
  congr 3
  exact funext fun f ↦ Factor.eval_subst x σ f

/-- The sum of the substituted terms at `x` is that of the terms at the values of the forms `σ i` at
`x`. -/
theorem evalSum_map_subst (x : Fin N → ℝ) (σ : Fin N → Affine N) (ts : List (Term N)) :
    evalSum x (ts.map (subst σ)) = evalSum (fun i ↦ (σ i).eval x) ts := by
  rw [evalSum, evalSum, List.map_map]
  congr 2
  exact funext fun t ↦ eval_subst x σ t

/-- The term times a polynomial. -/
def scale (u : Expr (Fin N)) (t : Term N) : Term N := ⟨.mul u t.coeff, t.factors⟩

/-- The value of `t.scale u` is the value of `u` times that of `t`. -/
theorem eval_scale (x : Fin N → ℝ) (u : Expr (Fin N)) (t : Term N) :
    (t.scale u).eval x = u.eval x * t.eval x := by
  simp only [scale, eval, Expr.eval]
  ring

/-- The sum of the terms multiplied by `u` is the value of `u` times the sum. -/
theorem evalSum_map_scale (x : Fin N → ℝ) (u : Expr (Fin N)) (ts : List (Term N)) :
    evalSum x (ts.map (scale u)) = u.eval x * evalSum x ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih, eval_scale, mul_add]

/-! ### Removing factors -/

/-- The first factor at which `p` has a value, with that value and the other factors. -/
def extract (p : Factor N → Option (Expr (Fin N))) :
    List (Factor N) → Option (Expr (Fin N) × List (Factor N))
  | [] => none
  | f :: fs =>
      match p f with
      | some u => some (u, fs)
      | none => (extract p fs).map fun (u, rest) ↦ (u, f :: rest)

/-- The value `u` that `extract` finds belongs to a factor `f` with `p f = some u`, and the product
is `f` times the product of the other factors. -/
theorem exists_of_extract {p : Factor N → Option (Expr (Fin N))} {fs rest : List (Factor N)}
    {u : Expr (Fin N)} (h : extract p fs = some (u, rest)) (x : Fin N → ℝ) :
    ∃ f, p f = some u ∧ evalFactors x fs = f.eval x * evalFactors x rest := by
  induction fs generalizing rest with
  | nil => cases h
  | cons f fs ih =>
    rw [extract] at h
    split at h
    · next v hv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨f, hv, evalFactors_cons x f fs⟩
    · obtain ⟨⟨v, r⟩, hv, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨g, hg, value⟩ := ih hv
      exact ⟨g, hg, by rw [evalFactors_cons, evalFactors_cons, value]; ring⟩

/-- The product of the factors as a polynomial times other factors, without constant factors and
without pairs `Γ(L + c) / Γ(L)` where the facts give `0 < L + c`. -/
def reduceFactors (facts : List (Bound N)) :
    List (Factor N) → Expr (Fin N) × List (Factor N)
  | [] => (.nat 1, [])
  | f :: fs =>
      match reduceFactors facts fs with
      | (u, rest) =>
          match f.constant? with
          | some c => (.mul c u, rest)
          | none =>
              match extract (Factor.cancel? facts f) rest with
              | some (v, rest) => (.mul v u, rest)
              | none => (u, f :: rest)

/-- The polynomial and the factors of `reduceFactors` have the given product where the facts hold.
-/
theorem evalFactors_reduceFactors {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) (fs : List (Factor N)) :
    evalFactors x fs =
      (reduceFactors facts fs).1.eval x * evalFactors x (reduceFactors facts fs).2 := by
  induction fs with
  | nil => simp [reduceFactors]
  | cons f fs ih =>
    rw [evalFactors_cons, ih, reduceFactors]
    split
    next u rest h =>
    rw [h]
    split
    · next c hc =>
      rw [Factor.eval_of_constant? hc, Expr.eval]
      ring
    · split
      · next v rest' hv =>
        obtain ⟨g, hg, value⟩ := exists_of_extract hv x
        rw [Expr.eval, ← Factor.eval_mul_of_cancel? hg hx]
        simp only [value]
        ring
      · rw [evalFactors_cons]
        ring

/-- Whether the facts give that a factor is `1 / Γ(L) = 0` for an integer `L ≤ 0`. -/
def isPole (facts : List (Bound N)) : Factor N → Bool
  | .gammaInv L => L.isIntegral facts && (L.smul (-1)).isNonneg facts
  | _ => false

/-- A factor that passes `isPole` is `0` where the facts hold. -/
theorem eval_of_isPole {facts : List (Bound N)} {f : Factor N} (h : isPole facts f = true)
    {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) : f.eval x = 0 := by
  unfold isPole at h
  split at h
  · next L =>
    rw [Bool.and_eq_true] at h
    obtain ⟨z, hz⟩ := Affine.exists_int_of_isIntegral h.1 hx
    have h0 := Affine.eval_nonneg_of_isNonneg h.2 hx
    rw [Affine.eval_smul, hz] at h0
    push_cast at h0
    have hz0 : 0 ≤ -z := by
      have : (0 : ℝ) ≤ ((-z : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz0
    have : (z : ℝ) = -(m : ℝ) := by
      rw [show z = -(m : ℤ) by omega]
      push_cast
      rfl
    rw [Factor.eval, hz, this, Real.Gamma_neg_nat_eq_zero, inv_zero]
  · cases h

/-- The term without constant factors and without pairs `Γ(L + c) / Γ(L)`. With `poles` it is `0`
when it has a factor `1 / Γ(L)` for an integer `L ≤ 0`. This test takes most of the time of a check,
and few sums need it. -/
def reduce (poles : Bool) (facts : List (Bound N)) (t : Term N) : Term N :=
  if poles && t.factors.any (isPole facts) then ⟨.nat 0, []⟩
  else match reduceFactors facts t.factors with
    | (u, rest) => ⟨.mul u t.coeff, rest⟩

/-- Reducing a term does not change its value where the facts hold. -/
theorem eval_reduce (poles : Bool) {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) (t : Term N) : (t.reduce poles facts).eval x = t.eval x := by
  rw [reduce]
  split
  · next h =>
    obtain ⟨f, hf, h⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2
    have : evalFactors x t.factors = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨f, hf, eval_of_isPole h hx⟩)
    simp [eval, this]
  · rw [eval, Expr.eval]
    conv_rhs => rw [eval, evalFactors_reduceFactors hx]
    ring

/-! ### Linear relations -/

/-- Match every factor of the first product with one of the second of which it is a multiple. The
result is the product of the multiples and the factors of the second product that are left. -/
def matching (facts : List (Bound N)) :
    List (Factor N) → List (Factor N) → Option (Expr (Fin N) × List (Factor N))
  | fs, [] => if fs.isEmpty then some (.nat 1, []) else none
  | fs, g :: gs =>
      match extract (Factor.over? facts · g) fs with
      | some (u, rest) => (matching facts rest gs).map fun (v, left) ↦ (.mul u v, left)
      | none => (matching facts fs gs).map fun (v, left) ↦ (v, g :: left)

/-- The result `(u, left)` of `matching` satisfies `∏ fs * ∏ left = u * ∏ gs` where the facts hold.
-/
theorem evalFactors_of_matching {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) {fs gs left : List (Factor N)} {u : Expr (Fin N)}
    (h : matching facts fs gs = some (u, left)) :
    evalFactors x fs * evalFactors x left = u.eval x * evalFactors x gs := by
  induction gs generalizing fs u left with
  | nil =>
    rw [matching] at h
    split at h
    · next hfs =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [List.isEmpty_iff.mp hfs]
      simp
    · cases h
  | cons g gs ih =>
    rw [matching] at h
    split at h
    · next v rest hv =>
      obtain ⟨⟨w, l⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨f, hf, value⟩ := exists_of_extract hv x
      rw [value, Factor.eval_of_over? hf hx, Expr.eval, evalFactors_cons]
      linear_combination v.eval x * g.eval x * ih hw
    · obtain ⟨⟨w, l⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [evalFactors_cons, evalFactors_cons]
      linear_combination g.eval x * ih hw

/-- Remove pairs `Γ(L) / Γ(L + c)` from a product: the polynomial `u` and the other factors, whose
product is `u` times the given one. -/
def complete (facts : List (Bound N)) :
    List (Factor N) → Expr (Fin N) × List (Factor N)
  | [] => (.nat 1, [])
  | f :: fs =>
      match complete facts fs with
      | (u, rest) =>
          match extract (Factor.complement? facts f) rest with
          | some (v, rest) => (.mul v u, rest)
          | none => (u, f :: rest)

/-- The result `(u, rest)` of `complete` satisfies `∏ rest = u * ∏ fs` where the facts hold. -/
theorem evalFactors_complete {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) (fs : List (Factor N)) :
    evalFactors x (complete facts fs).2 =
      (complete facts fs).1.eval x * evalFactors x fs := by
  induction fs with
  | nil => simp [complete]
  | cons f fs ih =>
    rw [evalFactors_cons, complete]
    split
    next u rest h =>
    rw [h] at ih
    split
    · next v rest' hv =>
      obtain ⟨g, hg, value⟩ := exists_of_extract hv x
      have one := Factor.eval_mul_of_complement? hg hx
      rw [Expr.eval]
      simp only [value] at ih
      linear_combination v.eval x * f.eval x * ih - evalFactors x rest' * one
    · rw [evalFactors_cons]
      linear_combination f.eval x * ih

/-- The polynomial `u` such that the first product of factors is `u` times the second. The second
may have further pairs `Γ(L) / Γ(L + c)`. -/
def over? (facts : List (Bound N)) (fs gs : List (Factor N)) : Option (Expr (Fin N)) :=
  (matching facts fs gs).bind fun (u, left) ↦
    match complete facts left with
    | (v, []) => some (.mul v u)
    | _ => none

/-- The polynomial `u` that `over?` finds satisfies `∏ fs = u * ∏ gs` where the facts hold. -/
theorem evalFactors_of_over? {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) {fs gs : List (Factor N)} {u : Expr (Fin N)}
    (h : over? facts fs gs = some u) : evalFactors x fs = u.eval x * evalFactors x gs := by
  obtain ⟨⟨v, left⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  have value := evalFactors_of_matching hx hv
  have one := evalFactors_complete hx left
  simp only at h
  split at h
  · next w hw =>
    rw [hw] at one
    rw [← Option.some.inj h, Expr.eval]
    simp only [evalFactors_nil] at one
    linear_combination w.eval x * value + evalFactors x fs * one
  · cases h

/-- The terms that are multiples of the product of the factors `basis`, as polynomials, and the
other terms. -/
def split (facts : List (Bound N)) (basis : List (Factor N)) :
    List (Term N) → List (Expr (Fin N)) × List (Term N)
  | [] => ([], [])
  | t :: ts =>
      match split facts basis ts with
      | (us, rest) =>
          match over? facts t.factors basis with
          | some u => (.mul u t.coeff :: us, rest)
          | none => (us, t :: rest)

/-- The sum of the terms is the sum of the polynomials of `split` times the product of `basis`, plus
the sum of the other terms, where the facts hold. -/
theorem evalSum_eq_split {facts : List (Bound N)} {x : Fin N → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) (basis : List (Factor N)) (ts : List (Term N)) :
    evalSum x ts = (Expr.addList (split facts basis ts).1).eval x * evalFactors x basis +
      evalSum x (split facts basis ts).2 := by
  rw [Expr.eval_addList]
  induction ts with
  | nil => simp [split]
  | cons t ts ih =>
    rw [evalSum_cons, ih, split]
    split
    next us rest h =>
    rw [h]
    split
    · next u hu =>
      simp only [eval, evalFactors_of_over? hx hu, List.map_cons, List.sum_cons, Expr.eval]
      ring
    · rw [evalSum_cons]
      ring

/-- Check that terms have the sum `0`. A group consists of factors and of exponents: the terms that
are polynomial multiples of the factors must have the sum `0`, by `vanishesAt` with these
exponents, and the other terms go to the next groups. -/
def sumVanishes (facts : List (Bound N)) :
    List (Term N) → List (List (Factor N) × List ℕ) → Bool
  | ts, [] => ts.isEmpty
  | ts, (basis, es) :: groups =>
      match split facts basis ts with
      | (us, rest) => vanishesAt (Expr.addList us) es && sumVanishes facts rest groups

/-- Terms that pass the check `sumVanishes` have the sum `0` at every point where the facts hold. -/
theorem sum_eval_eq_zero_of_sumVanishes {facts : List (Bound N)} {ts : List (Term N)}
    {groups : List (List (Factor N) × List ℕ)} (h : sumVanishes facts ts groups = true)
    {x : Fin N → ℝ} (hx : ∀ f ∈ facts, f.Holds x) : evalSum x ts = 0 := by
  induction groups generalizing ts with
  | nil =>
    rw [List.isEmpty_iff.mp h]
    rfl
  | cons g groups ih =>
    rw [sumVanishes, Bool.and_eq_true] at h
    rw [evalSum_eq_split hx g.1 ts, eval_eq_zero_of_vanishesAt h.1, ih h.2]
    ring

end Term
end CAS.ClosedForm
