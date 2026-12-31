/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.QuadraticMinimum
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.NormNum

/-!
# Quadratic functions on polyhedra

The minimum of a quadratic function `J` under affine constraints `0 ≤ g` has a proof of one of two
kinds. Where `J` is convex, multipliers `0 < λ` make `J - ∑ λ g` a constant plus squares, so `J` is
at least this constant, and where it is equal to it the constraints with a multiplier are active,
`g = 0`. Where `J` has a negative second coefficient along a line, its values on the part of the
line inside the polyhedron are larger than the one at an end, and at the ends a constraint is
active. The minimum is then the smallest one on the facets of the polyhedron. Each facet has one
dimension less, so for every quadratic function finitely many steps suffice.

## Main definitions

* `AttainedOnlyWhen J m p`: `m ≤ J`, and equality implies `p`. It is one half of `AttainedWhen`,
  the half that a certificate proves.

## Main results

* `AttainedOnlyWhen.multiplier`: one constraint with a positive multiplier.
* `AttainedOnlyWhen.of_facets`: the step from a polyhedron to its facets along a line on which `J`
  is strictly concave.
-/

@[expose] public section

namespace CAS.Analysis

/-- The number `m` is a lower bound of `J`, and `J` is equal to it only when `p` holds. -/
def AttainedOnlyWhen (J m : ℝ) (p : Prop) : Prop := m ≤ J ∧ (J = m → p)

namespace AttainedOnlyWhen

variable {J m : ℝ} {p q : Prop}

/-- One half of `AttainedWhen`. -/
theorem of_attainedWhen (h : AttainedWhen J m p) : AttainedOnlyWhen J m p := ⟨h.1, h.2.mp⟩

/-- Both halves of `AttainedWhen`. -/
theorem attainedWhen (h : AttainedOnlyWhen J m p) (hp : p → J = m) : AttainedWhen J m p :=
  ⟨h.1, h.2, hp⟩

/-- Weaken the condition. -/
theorem imp (h : AttainedOnlyWhen J m p) (hpq : (J = m) → p → q) : AttainedOnlyWhen J m q :=
  ⟨h.1, fun e ↦ hpq e (h.2 e)⟩

/-- Below its minimum `m'` a function is not equal to any number `m`. -/
theorem of_lt {m' : ℝ} (h : m' ≤ J) (hm : m < m') : AttainedOnlyWhen J m p :=
  ⟨hm.le.trans h, fun e ↦ absurd (e ▸ h) hm.not_ge⟩

/-- A constraint `0 ≤ g` with a multiplier `0 < l`: the bound of `J - l * g` is a bound of `J`, and
where `J` is equal to it, `g` is zero. -/
theorem multiplier {l g : ℝ} (hl : 0 < l) (hg : 0 ≤ g) (h : AttainedOnlyWhen (J - l * g) m p) :
    AttainedOnlyWhen J m (g = 0 ∧ p) := by
  have hlg : 0 ≤ l * g := mul_nonneg hl.le hg
  refine ⟨by linarith [h.1], fun e ↦ ?_⟩
  have hz : l * g = 0 := by linarith [h.1]
  exact ⟨(mul_eq_zero.mp hz).resolve_left hl.ne', h.2 (by rw [hz, sub_zero, e])⟩

/-- Along a line, `J + b t + a t²` with `a < 0` is a strictly concave function. The constraints
are `0 ≤ g + c t` for the pairs `(g, c)` of the list `l`, they hold at `t = 0`, and some `c` is
negative and some `c` is positive. Then `m` is a lower bound of `J`, attained only when `p` holds,
as soon as this is true at the points of the line where all constraints hold and one of them, with
`c ≠ 0`, is an equation. -/
theorem of_facets {a b : ℝ} {p : ℝ → Prop} {l : List (ℝ × ℝ)} (ha : a < 0)
    (hl : l.Forall fun q ↦ 0 ≤ q.1) (hneg : ∃ q ∈ l, q.2 < 0) (hpos : ∃ q ∈ l, 0 < q.2)
    (facet : ∀ t : ℝ, (l.Forall fun q ↦ 0 ≤ q.1 + q.2 * t) →
      l.Forall fun q ↦ q.2 ≠ 0 → q.1 + q.2 * t = 0 →
        AttainedOnlyWhen (a * t ^ 2 + b * t + J) m (p t)) :
    AttainedOnlyWhen J m (p 0) := by
  simp only [List.forall_iff_forall_mem] at hl facet
  -- Go in the direction `s` in which the function does not increase, up to the first constraint.
  obtain ⟨t, hbt, hfeasible, q, hq, hq0, hactive⟩ : ∃ t : ℝ, b * t ≤ 0 ∧
      (∀ q ∈ l, 0 ≤ q.1 + q.2 * t) ∧ ∃ q ∈ l, q.2 ≠ 0 ∧ q.1 + q.2 * t = 0 := by
    have key : ∀ s : ℝ, b * s ≤ 0 → (∃ q ∈ l, q.2 * s < 0) → ∃ t : ℝ, b * t ≤ 0 ∧
        (∀ q ∈ l, 0 ≤ q.1 + q.2 * t) ∧ ∃ q ∈ l, q.2 ≠ 0 ∧ q.1 + q.2 * t = 0 := by
      intro s hbs ⟨q₀, hq₀, hs₀⟩
      obtain ⟨q, hq, hmin⟩ := (l.filter fun q ↦ q.2 * s < 0).toFinset.exists_min_image
        (fun q ↦ q.1 / -(q.2 * s)) ⟨q₀, by simp [hq₀, hs₀]⟩
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_imp] at hq hmin
      have hqs : 0 < -(q.2 * s) := by linarith [hq.2]
      have hr : 0 ≤ q.1 / -(q.2 * s) := div_nonneg (hl q hq.1) hqs.le
      refine ⟨q.1 / -(q.2 * s) * s, ?_, fun r hrl ↦ ?_, q, hq.1, ?_, ?_⟩
      · nlinarith
      · rcases lt_or_ge (r.2 * s) 0 with h | h
        · have h₁ := hmin r hrl h
          rw [le_div_iff₀ (by linarith)] at h₁
          linarith
        · nlinarith [hl r hrl]
      · rintro h
        simp [h] at hqs
      · have := div_mul_cancel₀ q.1 hqs.ne'
        linarith
    rcases le_total b 0 with hb | hb
    · obtain ⟨q, hq, h⟩ := hneg
      exact key 1 (by linarith) ⟨q, hq, by linarith⟩
    · obtain ⟨q, hq, h⟩ := hpos
      exact key (-1) (by linarith) ⟨q, hq, by linarith⟩
  have h := facet t hfeasible q hq hq0 hactive
  have hat : a * t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg t)
  refine ⟨by linarith [h.1], fun e ↦ ?_⟩
  have hz : a * t ^ 2 = 0 := by linarith [h.1]
  have ht : t = 0 := by simpa [ha.ne] using hz
  subst ht
  exact h.2 (by simp [e])

end AttainedOnlyWhen

/-- A constraint `a ≤ b` at a point of a half-line, from the constraint at its first point and its
slope. -/
theorem le_of_sub_eq_add_mul {a b g c t : ℝ} (h : b - a = g + c * t) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : a ≤ b :=
  sub_nonneg.mp (h ▸ add_nonneg hg (mul_nonneg hc ht))

/-- A constraint `a < b` at a point of a half-line, from the constraint at its first point and its
slope. -/
theorem lt_of_sub_eq_add_mul {a b g c t : ℝ} (h : b - a = g + c * t) (hg : 0 < g) (hc : 0 ≤ c)
    (ht : 0 ≤ t) : a < b :=
  sub_pos.mp (h ▸ add_pos_of_pos_of_nonneg hg (mul_nonneg hc ht))

/-- Near the first point of a segment a quadratic function is close to its value there. -/
theorem exists_mem_segment_lt {a b m e : ℝ} (he : 0 < e) :
    ∃ t : ℝ, (0 < t ∧ t ≤ 1) ∧ a * t ^ 2 + b * t + m < m + e := by
  have hc : 0 < |a| + |b| + 1 := by positivity
  refine ⟨min 1 (e / (|a| + |b| + 1)), ⟨lt_min one_pos (div_pos he hc), min_le_left _ _⟩, ?_⟩
  set t := min 1 (e / (|a| + |b| + 1)) with ht
  have h₀ : 0 < t := lt_min one_pos (div_pos he hc)
  have h₁ : t ≤ 1 := min_le_left _ _
  have h₂ : (|a| + |b| + 1) * t ≤ e := by
    have := (le_div_iff₀ hc).mp (min_le_right 1 (e / (|a| + |b| + 1)))
    linarith
  have h₃ : a * t ^ 2 ≤ |a| * t := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg t),
      mul_nonneg (abs_nonneg a) (mul_nonneg h₀.le (sub_nonneg.mpr h₁))]
  have h₄ : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) h₀.le
  linarith

/-- A constraint `a ≤ b` on a segment, from the constraint at its two ends. -/
theorem le_of_mem_segment {a b g g' t : ℝ} (h : b - a = (1 - t) * g + t * g') (hg : 0 ≤ g)
    (hg' : 0 ≤ g') (ht : 0 < t ∧ t ≤ 1) : a ≤ b :=
  sub_nonneg.mp (h ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hg) (mul_nonneg ht.1.le hg'))

/-- A constraint `a < b` on a segment without its first end, from `a ≤ b` there and `a < b` at the
other end. -/
theorem lt_of_mem_segment {a b g g' t : ℝ} (h : b - a = (1 - t) * g + t * g') (hg : 0 ≤ g)
    (hg' : 0 < g') (ht : 0 < t ∧ t ≤ 1) : a < b :=
  sub_pos.mp (h ▸ add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hg)
    (mul_pos ht.1 hg'))

/-- The form of `-J < -m + e` for a maximum. -/
theorem sub_lt_of_neg_lt_neg_add {J m e : ℝ} (h : -J < -m + e) : m - e < J := by linarith

/-- A bound that is not attained is strict. -/
theorem AttainedOnlyWhen.lt {J m : ℝ} (h : AttainedOnlyWhen J m False) : m < J :=
  lt_of_le_of_ne h.1 fun e ↦ h.2 e.symm

end CAS.Analysis
