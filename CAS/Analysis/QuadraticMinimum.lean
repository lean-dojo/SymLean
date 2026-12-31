/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Minima by completing squares

A quadratic function `J` of several real unknowns that is bounded below is a constant plus squares
of affine forms with positive coefficients. The constant is the minimum, and it is attained exactly
where the forms vanish. We eliminate one unknown with each square, so the zero set is given by
equations `x = l` for some of the unknowns, where `l` depends on the others only.

## Main definitions

* `AttainedWhen J m p`: `m ≤ J`, with equality exactly when `p` holds. For a family of values `J`,
  one for each point, `m` is the minimum and `p` describes the minimizers.

## Main results

* `AttainedWhen.square`: one step of the elimination, for a square with a positive coefficient.
* `AttainedWhen.substitute`: one step for an unknown that a constraint determines.
* `forall_exists_lt_of_neg`, `forall_exists_lt_of_ne`: a quadratic function is unbounded below along
  a line where its second coefficient is negative, or where it is zero and the first one is not.
-/

@[expose] public section

namespace CAS.Analysis

/-- The number `m` is a lower bound of `J`, and it is equal to `J` exactly when `p` holds. When
`J` and `p` depend on a point and `p` holds at some point, `m` is the minimum of `J` and `p` is
the condition for a minimizer. -/
def AttainedWhen (J m : ℝ) (p : Prop) : Prop := m ≤ J ∧ (J = m ↔ p)

namespace AttainedWhen

variable {J J' m m' : ℝ} {p q : Prop}

/-- A constant is its own minimum, attained everywhere. -/
theorem const (h : J = m) : AttainedWhen J m True := ⟨h.ge, by simp [h]⟩

/-- Complete a square: when `J = d * (x - l) ^ 2 + J'` with `0 < d`, the minimum is that of `J'`,
and it is attained where that of `J'` is and `x = l`. There `l` is equal to `s`. -/
theorem square {d x l s : ℝ} (hd : 0 < d) (hJ : J = d * (x - l) ^ 2 + J') (h : AttainedWhen J' m p)
    (hs : p → l = s) : AttainedWhen J m (x = s ∧ p) := by
  have hsq : 0 ≤ d * (x - l) ^ 2 := by positivity
  refine ⟨by linarith [h.1], fun e ↦ ?_, fun ⟨hx, hp⟩ ↦ ?_⟩
  · have hz : d * (x - l) ^ 2 = 0 := by linarith [h.1]
    have hp : p := h.2.mp (by linarith)
    have hx : x - l = 0 := by simpa [hd.ne'] using hz
    exact ⟨by linarith [hs hp], hp⟩
  · rw [hJ, hx, hs hp, h.2.mpr hp]
    ring

/-- Eliminate an unknown that is equal to `l`: the minimum of `J` is that of the function `J'` of
the other unknowns. -/
theorem substitute {x l s : ℝ} (hx : x = l) (hJ : J = J') (h : AttainedWhen J' m p)
    (hs : p → l = s) : AttainedWhen J m (x = s ∧ p) :=
  ⟨hJ ▸ h.1, by rw [hJ, h.2]; exact ⟨fun hp ↦ ⟨hx.trans (hs hp), hp⟩, And.right⟩⟩

/-- The maximum `m` of `J` from the minimum `m' = -m` of `-J`. -/
theorem of_neg_eq (h : AttainedWhen (-J) m' p) (hm : m' = -m) : J ≤ m ∧ (J = m ↔ p) := by
  subst hm
  exact ⟨neg_le_neg_iff.mp h.1, neg_inj.symm.trans h.2⟩

/-- Replace the value, the minimum and the condition by equal ones. -/
theorem congr (h : AttainedWhen J' m' q) (hJ : J = J') (hm : m' = m) (hp : q ↔ p) :
    AttainedWhen J m p := by
  subst hJ hm
  exact ⟨h.1, h.2.trans hp⟩

end AttainedWhen

/-- A quadratic function of one variable with a negative second coefficient goes to `-∞` along the
half-line `0 ≤ t`. -/
theorem exists_nonneg_lt_of_neg {a b c : ℝ} (ha : a < 0) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ a * t ^ 2 + b * t + c < B := by
  -- At `t = 1 + (|b| + |c - B|) / (-a)` the first term outweighs the others.
  obtain ⟨t, ht, hat⟩ : ∃ t : ℝ, 1 ≤ t ∧ |b| + |c - B| < -a * t := by
    refine ⟨1 + (|b| + |c - B|) / -a, ?_, ?_⟩
    · have : 0 ≤ (|b| + |c - B|) / -a := div_nonneg (by positivity) (by linarith)
      linarith
    · rw [mul_add, mul_div_cancel₀ _ (by linarith)]
      linarith
  have h₁ : (|b| + |c - B|) * t < -a * t * t := mul_lt_mul_of_pos_right hat (by linarith)
  have h₂ : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  have h₃ : |c - B| ≤ |c - B| * t := le_mul_of_one_le_right (abs_nonneg _) ht
  have h₄ : c - B ≤ |c - B| := le_abs_self _
  exact ⟨t, by linarith, by nlinarith⟩

/-- A linear function of one variable with a negative slope goes to `-∞` along the half-line
`0 ≤ t`. -/
theorem exists_nonneg_lt_of_slope_neg {b c : ℝ} (hb : b < 0) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 * t ^ 2 + b * t + c < B := by
  refine ⟨(|c - B| + 1) / -b, div_nonneg (by positivity) (by linarith), ?_⟩
  have h : b * ((|c - B| + 1) / -b) = -(|c - B| + 1) := by
    rw [div_neg, mul_neg, mul_div_cancel₀ _ hb.ne]
  linarith [le_abs_self (c - B)]

/-- A quadratic function of one variable with a negative second coefficient is unbounded below. -/
theorem forall_exists_lt_of_neg {a b c : ℝ} (ha : a < 0) (B : ℝ) :
    ∃ t : ℝ, a * t ^ 2 + b * t + c < B :=
  (exists_nonneg_lt_of_neg ha B).imp fun _ h ↦ h.2

/-- A linear function of one variable with a nonzero slope is unbounded below. -/
theorem forall_exists_lt_of_ne {b c : ℝ} (hb : b ≠ 0) (B : ℝ) :
    ∃ t : ℝ, 0 * t ^ 2 + b * t + c < B :=
  ⟨(B - c - 1) / b, by rw [mul_div_cancel₀ _ hb]; linarith⟩

/-- The square of a nonzero number with a minus sign is negative. -/
theorem neg_mul_self_neg {c : ℝ} (hc : c ≠ 0) : -(c * c) < 0 :=
  neg_lt_zero.mpr (mul_self_pos.mpr hc)

/-- Solve an equation `a = b` for an unknown `x`, given `x - l` as a multiple of `a - b`. -/
theorem eq_of_sub_eq_mul {x l a b k : ℝ} (h : x - l = (a - b) * k) (hab : a = b) : x = l := by
  rw [hab, sub_self, zero_mul] at h
  exact sub_eq_zero.mp h

/-- A quotient of positive numbers is positive. -/
theorem pos_of_eq_div {c n d : ℝ} (h : c = n / d) (hn : 0 < n) (hd : 0 < d) : 0 < c :=
  h ▸ div_pos hn hd

/-- A quotient of a negative and a positive number is negative. -/
theorem neg_of_eq_div {c n d : ℝ} (h : c = n / d) (hn : n < 0) (hd : 0 < d) : c < 0 :=
  h ▸ div_neg_of_neg_of_pos hn hd

/-- A quadratic polynomial with a positive leading coefficient and a negative discriminant is
positive. -/
theorem pos_of_discriminant {A B C x c : ℝ} (hc : c = A * x ^ 2 + B * x + C) (hA : 0 < A)
    (hD : 0 < 4 * A * C - B ^ 2) : 0 < c := by
  have h : 4 * A * c = (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by rw [hc]; ring
  have h' : 0 < 4 * A * c := by rw [h]; positivity
  exact pos_of_mul_pos_right h' (by positivity)

end CAS.Analysis
