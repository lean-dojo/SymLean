/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Hurwitz
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of stable polynomials

A polynomial with a root of positive real part violates one of Routh's conditions `0 < c` strictly:
if every condition `0 ≤ c` holds in the weak form that a limit keeps, then nothing follows, but a
condition with `c < 0` forces a root in the open right half-plane. The reason is a limit. When every
root of `p` has `Re s ≤ 0`, the polynomials `p (s + ε)` with `ε > 0` are Hurwitz stable, so their
conditions are positive, and they tend to those of `p`.

## Main definitions

* `LimitOfHurwitz l`: the coefficients `l`, leading coefficient first, are the limits of the
  coefficients of Hurwitz stable polynomials of the same degree with positive leading coefficients.

## Main results

* `LimitOfHurwitz.routh_step`: one step of the table keeps the property, and its condition is
  nonnegative.
* `limitOfHurwitz_of_re_nonpos`: a polynomial whose roots all have `Re s ≤ 0` is such a limit.
* `limitOfHurwitz_schurTransform`: so is the transform of a polynomial whose roots all have absolute
  value at most `1`.

## Implementation notes

A list of convergent sequences stands for a convergent sequence of lists, so that a step of the
table is an induction over one list.
-/

@[expose] public section

namespace CAS.Polynomial

open Filter Topology Complex

/-- The coefficients of the polynomials `k` of a list of sequences. -/
def atIndex (l : List (ℕ → ℝ)) (k : ℕ) : List ℝ := l.map (· k)

/-- The sequences `l` tend to the numbers `L`. -/
def TendstoList (l : List (ℕ → ℝ)) (L : List ℝ) : Prop :=
  List.Forall₂ (fun s x ↦ Tendsto s atTop (𝓝 x)) l L

/-- The coefficients `L`, leading coefficient first, are limits of the coefficients of Hurwitz
stable polynomials of the same degree with positive leading coefficients. -/
def LimitOfHurwitz (L : List ℝ) : Prop :=
  ∃ l, TendstoList l L ∧ ∀ k, 0 < (atIndex l k).headD 0 ∧ HurwitzStable (atIndex l k)

/-- A row of the table of the limit is the limit of rows of the tables, with the same factor `c`. -/
theorem exists_tendstoList_routhRow {α β : ℕ → ℝ} {a b c : ℝ} (hα : Tendsto α atTop (𝓝 a))
    (hβ : Tendsto β atTop (𝓝 b)) (hc : c ≠ 0) : ∀ {χ : List (ℕ → ℝ)} {xs ys : List ℝ},
    TendstoList χ xs → RouthRow a b c xs ys →
    ∃ η, TendstoList η ys ∧ ∀ k, RouthRow (α k) (β k) c (atIndex χ k) (atIndex η k)
  | _, [], [], h, _ => by
      obtain rfl := List.forall₂_nil_right_iff.mp h
      exact ⟨[], .nil, fun k ↦ trivial⟩
  | _, [x], [y], h, hrow => by
      obtain ⟨s, χ, hs, h', rfl⟩ := List.forall₂_cons_right_iff.mp h
      obtain rfl := List.forall₂_nil_right_iff.mp h'
      have hy : y = b * x / c := by
        rw [eq_div_iff hc, mul_comm]; exact hrow
      refine ⟨[fun k ↦ β k * s k / c], .cons (hy ▸ (hβ.mul hs).div_const c) .nil, fun k ↦ ?_⟩
      exact mul_div_cancel₀ _ hc
  | _, x :: x' :: xs, y :: y' :: ys, h, ⟨hy, hy', hrow⟩ => by
      obtain ⟨s, _, hs, h₁, rfl⟩ := List.forall₂_cons_right_iff.mp h
      obtain ⟨s', χ, hs', h₂, rfl⟩ := List.forall₂_cons_right_iff.mp h₁
      obtain ⟨η, hη, hrows⟩ := exists_tendstoList_routhRow hα hβ hc h₂ hrow
      have hy : y = (b * x - a * x') / c := by rw [eq_div_iff hc, mul_comm]; exact hy
      refine ⟨(fun k ↦ (β k * s k - α k * s' k) / c) :: s' :: η,
        .cons (hy ▸ ((hβ.mul hs).sub (hα.mul hs')).div_const c) (.cons (hy' ▸ hs') hη), fun k ↦ ?_⟩
      exact ⟨mul_div_cancel₀ _ hc, rfl, hrows k⟩
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [RouthRow] at h
  | _, [_], _ :: _ :: _, _, h | _, _ :: _ :: _, [_], _, h => by simp [RouthRow] at h

/-- **Routh's step in the limit.** The second coefficient of a limit of Hurwitz stable polynomials
is nonnegative, and the reduced polynomial is again such a limit. -/
theorem LimitOfHurwitz.routh_step {a b : ℝ} {xs : List ℝ} (h : LimitOfHurwitz (a :: b :: xs)) :
    0 ≤ b ∧ ∀ {c : ℝ} {ys : List ℝ}, 0 < c → RouthRow a b c xs ys → LimitOfHurwitz (b :: ys) := by
  obtain ⟨_, h, hst⟩ := h
  obtain ⟨α, _, hα, h₁, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨β, χ, hβ, h₂, rfl⟩ := List.forall₂_cons_right_iff.mp h₁
  have hβ0 : ∀ k, 0 < β k := fun k ↦ by
    simpa using ((hst k).2.routh_inequality (by simpa [atIndex] using (hst k).1)).1 (by simp)
  refine ⟨ge_of_tendsto' hβ fun k ↦ (hβ0 k).le, fun {c ys} hc hrow ↦ ?_⟩
  obtain ⟨η, hη, hrows⟩ := exists_tendstoList_routhRow hα hβ hc.ne' h₂ hrow
  exact ⟨β :: η, .cons hβ hη, fun k ↦ ⟨by simpa [atIndex] using hβ0 k,
    ((HurwitzStable.routh_step (by simpa [atIndex] using (hst k).1) (fun _ ↦ hc) (hrows k)).mp
      (hst k).2).2⟩⟩

/-- The coefficients of a Hurwitz stable polynomial are positive when the leading one is. -/
theorem HurwitzStable.coeff_pos : ∀ {a : ℝ} {l : List ℝ}, 0 < a → HurwitzStable (a :: l) →
    ∀ x ∈ a :: l, 0 < x
  | a, [], ha, _ => by simpa using ha
  | a, b :: xs, ha, h => by
      -- The row of the table with the factor `1`, and the coefficients back from it.
      have hrow : ∀ xs : List ℝ, ∃ ys, RouthRow a b 1 xs ys ∧
          (0 < b → (∀ y ∈ ys, 0 < y) → ∀ x ∈ xs, 0 < x) := by
        intro xs
        induction xs using List.twoStepInduction with
        | nil => exact ⟨[], trivial, by simp⟩
        | singleton x =>
            refine ⟨[b * x], one_mul _, fun hb hy ↦ ?_⟩
            simpa using (mul_pos_iff_of_pos_left hb).mp (hy _ (by simp))
        | cons_cons x x' xs ih _ =>
            obtain ⟨ys, hys, hpos⟩ := ih
            refine ⟨(b * x - a * x') :: x' :: ys, ⟨one_mul _, rfl, hys⟩, fun hb hy ↦ ?_⟩
            simp only [List.forall_mem_cons] at hy ⊢
            refine ⟨(mul_pos_iff_of_pos_left hb).mp ?_, hy.2.1, hpos hb hy.2.2⟩
            nlinarith [hy.1, hy.2.1]
      obtain ⟨ys, hys, hpos⟩ := hrow xs
      obtain ⟨hb, hst⟩ := (HurwitzStable.routh_step ha (fun _ ↦ one_pos) hys).mp h
      have hlen : ys.length ≤ xs.length := hys.length_eq.le
      have ih := HurwitzStable.coeff_pos hb hst
      simp only [List.forall_mem_cons] at ih ⊢
      exact ⟨ha, hb, hpos hb ih.2⟩
termination_by _ l => l.length

/-- The coefficients of a limit of Hurwitz stable polynomials are nonnegative. -/
theorem LimitOfHurwitz.coeff_nonneg {L : List ℝ} (h : LimitOfHurwitz L) : ∀ x ∈ L, 0 ≤ x := by
  obtain ⟨l, hl, hst⟩ := h
  have hpos : ∀ s ∈ l, ∀ k, 0 < s k := fun s hs k ↦ by
    obtain ⟨h1, h2⟩ := hst k
    cases l with
    | nil => simp at hs
    | cons t l =>
        exact HurwitzStable.coeff_pos (by simpa [atIndex] using h1) h2 _
          (List.mem_map_of_mem (f := (· k)) hs)
  clear hst
  induction hl with
  | nil => simp
  | cons hs _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨ge_of_tendsto' hs fun k ↦ (hpos _ (by simp) k).le,
        ih fun s hs ↦ hpos s (List.mem_cons_of_mem _ hs)⟩

/-! ## Polynomials with roots in the closed regions -/

/-- The value of a polynomial of degree at most `n` from the list of its coefficients. -/
theorem descEval_coeff (c : ℕ → ℝ) (n : ℕ) (s : ℂ) :
    descEval ((List.range (n + 1)).map fun j ↦ c (n - j)) s =
      ∑ i ∈ Finset.range (n + 1), (c i : ℂ) * s ^ i := by
  induction n with
  | zero => simp [descEval]
  | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, descEval, Finset.sum_range_succ,
        ← ih, add_comm]
      congr 2
      · refine List.map_congr_left fun j _ ↦ ?_
        simp [Nat.succ_sub_succ]
      · simp

/-- The coefficients of the polynomial with the coefficient list `a :: l`, from degree `l.length`
down to `0`, are that list. -/
theorem map_coeff_ofDescList : ∀ (a : ℝ) (l : List ℝ),
    (List.range (l.length + 1)).map (fun j ↦ (ofDescList (a :: l)).coeff (l.length - j)) = a :: l
  | a, [] => by simp [ofDescList]
  | a, b :: l => by
      rw [List.range_succ_eq_map, List.map_cons, Nat.sub_zero, coeff_ofDescList_cons, List.map_map]
      congr 1
      refine .trans (List.map_congr_left fun j hj ↦ ?_) (map_coeff_ofDescList b l)
      rw [ofDescList]
      have : l.length - j ≠ l.length + 1 := by omega
      simp [Polynomial.coeff_X_pow, Nat.succ_sub_succ, this]

/-- A polynomial with a positive leading coefficient whose roots all have `Re s ≤ 0` is a limit of
Hurwitz stable polynomials: of `p (s + ε)` for `ε → 0`. -/
theorem limitOfHurwitz_of_re_nonpos {a : ℝ} (ha : 0 < a) {l : List ℝ}
    (h : ∀ s : ℂ, descEval (a :: l) s = 0 → s.re ≤ 0) : LimitOfHurwitz (a :: l) := by
  set P := ofDescList (a :: l)
  have hdeg : P.natDegree = l.length := natDegree_ofDescList_cons ha.ne' l
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(List.range (l.length + 1)).map fun j k ↦
    (Polynomial.taylor (ε k) P).coeff (l.length - j), ?_, fun k ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
  · conv => arg 2; rw [← map_coeff_ofDescList a l]
    rw [TendstoList, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro j _
    have h1 := ((Polynomial.hasseDeriv (l.length - j) P).continuous.tendsto 0).comp hε
    simpa [Polynomial.taylor_coeff, Function.comp_def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.hasseDeriv_coeff] using h1
  · have h1 : (Polynomial.taylor (ε k) P).coeff l.length = a := by
      have := Polynomial.leadingCoeff_taylor (r := ε k) (f := P)
      rwa [Polynomial.leadingCoeff, Polynomial.natDegree_taylor, hdeg,
        leadingCoeff_ofDescList_cons ha.ne'] at this
    simpa [atIndex, List.range_succ_eq_map, h1] using ha
  · have h1 : descEval (a :: l) (s + ε k) = 0 := by
      rw [← hs, atIndex, List.map_map]
      refine .trans ?_ (descEval_coeff (fun i ↦ (Polynomial.taylor (ε k) P).coeff i) _ s).symm
      have h2 := Polynomial.eval₂_eq_sum_range (p := Polynomial.taylor (ε k) P) ofRealHom s
      rw [Polynomial.natDegree_taylor, hdeg] at h2
      rw [← eval_map_ofDescList]
      refine .trans ?_ h2
      rw [← Polynomial.eval_map, Polynomial.map_taylor, Polynomial.taylor_eval]
      rfl
    have h2 := h _ h1
    have h3 : 0 < ε k := by positivity
    simp only [add_re, ofReal_re] at h2
    linarith

/-- A continuous operation on two real numbers, applied entry by entry, takes convergent lists to
the list of the values at the limits. -/
theorem TendstoList.zipWith {op : ℝ → ℝ → ℝ} (hop : Continuous fun p : ℝ × ℝ ↦ op p.1 p.2) :
    ∀ {l m : List (ℕ → ℝ)} {L M : List ℝ}, TendstoList l L → TendstoList m M →
      TendstoList (List.zipWith (fun s t k ↦ op (s k) (t k)) l m) (List.zipWith op L M)
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons _ _, .nil => .nil
  | _, _, _, _, .cons h hl, .cons h' hm =>
      .cons ((hop.tendsto _).comp (h.prodMk_nhds h')) (TendstoList.zipWith hop hl hm)

/-- Two convergent lists of sequences, one after the other, tend to their limits, one after the
other. -/
theorem TendstoList.append : ∀ {l m : List (ℕ → ℝ)} {L M : List ℝ},
    TendstoList l L → TendstoList m M → TendstoList (l ++ m) (L ++ M)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hl, hm => .cons h (TendstoList.append hl hm)

private theorem tendstoList_binomialRow {s : ℕ → ℝ} {a : ℝ} (h : Tendsto s atTop (𝓝 a)) (n : ℕ) :
    TendstoList (binomialRow (fun s t k ↦ s k + t k) (fun _ ↦ 0) s n)
      (binomialRow (· + ·) 0 a n) := by
  induction n with
  | zero => exact .cons h .nil
  | succ n ih =>
      exact (ih.append (.cons tendsto_const_nhds .nil)).zipWith (by fun_prop)
        (.cons tendsto_const_nhds ih)

private theorem tendstoList_schurTransform : ∀ {l : List (ℕ → ℝ)} {L : List ℝ}, TendstoList l L →
    TendstoList (schurTransformWith (fun s t k ↦ s k + t k) (fun s t k ↦ s k - t k) (fun _ ↦ 0) l)
      (schurTransform L)
  | _, _, .nil => .nil
  | _, _, .cons (l₁ := l) (l₂ := L) h hl => by
      have hlen : l.length = L.length := hl.length_eq
      have ih := tendstoList_schurTransform hl
      rw [schurTransformWith, schurTransform, schurTransformWith, hlen]
      exact (tendstoList_binomialRow h _).zipWith (by fun_prop)
        (TendstoList.zipWith (op := (· - ·)) (by fun_prop) (.cons tendsto_const_nhds ih)
          (ih.append (.cons tendsto_const_nhds .nil)))

/-- For a polynomial with a positive leading coefficient whose roots all have absolute value at
most `1`, the transform is a limit of Hurwitz stable polynomials: of the transforms of `p (r z)`
for `r → 1`, `r > 1`. -/
theorem limitOfHurwitz_schurTransform {a : ℝ} (ha : 0 < a) {l : List ℝ}
    (h : ∀ z : ℂ, descEval (a :: l) z = 0 → ‖z‖ ≤ 1) :
    LimitOfHurwitz (schurTransform (a :: l)) := by
  set r : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hr1 : ∀ k, 1 < r k := fun k ↦ by
    simp only [r]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := k)]
  -- The coefficients of `p (r z)`.
  let scaled : List ℝ → List (ℕ → ℝ) := List.rec [] fun b m ih ↦ (fun k ↦ b * r k ^ m.length) :: ih
  have hlen : ∀ m, (scaled m).length = m.length := fun m ↦ by
    induction m with
    | nil => rfl
    | cons b m ih => exact congrArg Nat.succ ih
  have hscaled : ∀ m, TendstoList (scaled m) m := fun m ↦ by
    induction m with
    | nil => exact .nil
    | cons b m ih => exact .cons (by simpa using (hr.pow m.length).const_mul b) ih
  have heval : ∀ (m : List ℝ) (k : ℕ) (z : ℂ),
      descEval (atIndex (scaled m) k) z = descEval m (r k * z) := fun m k z ↦ by
    induction m with
    | nil => rfl
    | cons b m ih =>
        change descEval ((b * r k ^ m.length) :: atIndex (scaled m) k) z = _
        rw [descEval, descEval, ih, atIndex, List.length_map, hlen]
        push_cast; ring
  refine ⟨_, tendstoList_schurTransform (hscaled (a :: l)), fun k ↦ ?_⟩
  have hmap := map_schurTransformWith (add := fun s t k ↦ s k + t k) (sub := fun s t k ↦ s k - t k)
    (zero := fun _ ↦ 0) (f := (· k)) (add' := (· + ·)) (sub' := (· - ·)) (zero' := (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (scaled (a :: l))
  rw [atIndex, hmap]
  have hstable : SchurStable (atIndex (scaled (a :: l)) k) := fun z hz ↦ by
    have h1 := h _ ((heval (a :: l) k z).symm.trans hz)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hr1 k])] at h1
    nlinarith [hr1 k, norm_nonneg z]
  have hlead : 0 < a * r k ^ l.length := by have := hr1 k; positivity
  cases hm : schurTransform (atIndex (scaled (a :: l)) k) with
  | nil => exact absurd (congrArg List.length hm) (by simp [schurTransform, atIndex, hlen])
  | cons d m =>
      change SchurStable ((a * r k ^ l.length) :: atIndex (scaled l) k) at hstable
      have := (schurStable_iff hlead hm).mp hstable
      change 0 < (schurTransform (atIndex (scaled (a :: l)) k)).headD 0 ∧
        HurwitzStable (schurTransform (atIndex (scaled (a :: l)) k))
      rw [hm]
      exact this

end CAS.Polynomial
