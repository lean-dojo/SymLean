/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.NDSolve
public import CAS.Dynamics.FixedPoint
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Transform
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Stable and unstable equilibria of a differential equation

Lyapunov's indirect method: the linear part of a vector field `f` at an equilibrium `a` decides what
the solutions of `x' = f x` do near `a`, in every finite dimension and for every field that is
smooth at `a`:

* when every complex eigenvalue of the derivative has negative real part, every solution that starts
  near `a` exists for all times `t ≥ 0` and tends to `a` with an exponential rate
  (`StableEquilibrium.of_spectrum`);
* when some eigenvalue has positive real part, there is a ball around `a` which the solutions from
  suitable points, as near to `a` as one likes, leave (`UnstableEquilibrium.of_spectrum`).

When the largest real part is `0`, the linear part does not decide.

## Main definitions

* `StableEquilibrium f a`, `UnstableEquilibrium f a`: the two conclusions. An equilibrium is not
  both (`UnstableEquilibrium.not_stable`). Solutions are Mathlib's `IsIntegralCurveOn`.

## Main results

* `norm_sub_le_mul_exp`: a solution that starts near an equilibrium moves away at most with the
  rate of a Lipschitz constant, so that it stays near for a given time.
* `norm_sub_exp_le`: the distance between a solution and the solution of the linear equation.
* `exists_solution_Ici`: when all solutions from a point stay in a small ball around `a`, there is
  one on `[0, ∞)`.

## Implementation notes

For the stable half, `exp (T A)` has norm at most `1 / 4` for some time `T`, and near `a` the
solution follows the linear one over `[0, T]` up to a quarter of the initial distance. For the
unstable half the values of a solution at the times `0, 1, 2, …` are a sequence as in
`exists_escape`, for the linear map `exp A`.

## References

* Morris W. Hirsch, Stephen Smale, Robert L. Devaney, *Differential Equations, Dynamical Systems,
  and an Introduction to Chaos*, 3rd ed., Academic Press (2013), Sections 8.3 and 8.5.
-/

@[expose] public section

namespace CAS.Dynamics

open Filter Topology Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `a` is a zero of the vector field `f`, and from every start near `a` there is a solution of
`x' = f x` for all times `t ≥ 0`, and every solution tends to `a` with an exponential rate that
depends on `f` and `a` only. The rate also holds for a solution on a bounded interval of time. -/
structure StableEquilibrium (f : E → E) (a : E) : Prop where
  /-- `a` is an equilibrium. -/
  eq_zero : f a = 0
  /-- Solutions from a start near `a` exist, and their distance to `a` decays exponentially. -/
  decay : ∃ r > 0, ∃ C > 0, ∃ c > 0, ∀ x₀, ‖x₀ - a‖ < r →
    (∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ f) (Ici 0)) ∧
    ∀ (T : ℝ) (x : ℝ → E), x 0 = x₀ → IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T) →
      ∀ t ∈ Icc 0 T, ‖x t - a‖ ≤ C * Real.exp (-c * t) * ‖x₀ - a‖

/-- `a` is a zero of the vector field `f`, and there is a ball around `a` which every solution of
`x' = f x` from suitable starts, as near to `a` as one likes, leaves within a time that depends on
the start only, if it exists for that long. -/
structure UnstableEquilibrium (f : E → E) (a : E) : Prop where
  /-- `a` is an equilibrium. -/
  eq_zero : f a = 0
  /-- Some solutions leave a fixed ball. -/
  escape : ∃ ε > 0, ∀ δ > 0, ∃ x₀, ‖x₀ - a‖ < δ ∧ ∃ T : ℝ, ∀ x : ℝ → E, x 0 = x₀ →
    IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T) → ∃ t ∈ Icc 0 T, ε ≤ ‖x t - a‖

/-- Every solution on `[0, ∞)` that starts near a stable equilibrium tends to it. -/
theorem StableEquilibrium.tendsto {f : E → E} {a : E} (h : StableEquilibrium f a) :
    ∃ r > 0, ∀ x : ℝ → E, ‖x 0 - a‖ < r → IsIntegralCurveOn x (fun _ ↦ f) (Ici 0) →
      Tendsto x atTop (𝓝 a) := by
  obtain ⟨r, hr, C, -, c, hc, h⟩ := h.decay
  refine ⟨r, hr, fun x hx hsol ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun n ↦ norm_nonneg _) (g := fun t ↦
    C * Real.exp (-c * t) * ‖x 0 - a‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h _ hx).2 t x rfl (hsol.mono fun s hs ↦ hs.1) t ⟨ht, le_rfl⟩
  · have h1 : Tendsto (fun t ↦ -c * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul C).mul_const ‖x 0 - a‖

/-- An equilibrium is not both stable and unstable. -/
theorem UnstableEquilibrium.not_stable {f : E → E} {a : E} (h : UnstableEquilibrium f a) :
    ¬ StableEquilibrium f a := by
  intro hs
  obtain ⟨r, hr, C, hC, c, hc, hs⟩ := hs.decay
  obtain ⟨ε, hε, h⟩ := h.escape
  obtain ⟨x₀, hx₀, T, h⟩ := h (min r (ε / C)) (by positivity)
  obtain ⟨⟨x, hx, hsol⟩, hs⟩ := hs x₀ (hx₀.trans_le (min_le_left _ _))
  have hsol := hsol.mono (s' := Icc 0 T) fun s hs ↦ hs.1
  obtain ⟨t, ht, hle⟩ := h x hx hsol
  have h1 := hs T x hx hsol t ht
  have h2 : ‖x₀ - a‖ * C < ε := (lt_div_iff₀ hC).mp (hx₀.trans_le (min_le_right _ _))
  have h3 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have h4 : C * Real.exp (-c * t) * ‖x₀ - a‖ ≤ C * 1 * ‖x₀ - a‖ := by gcongr
  linarith

/-! ## Solutions near an equilibrium -/

/-- An integral curve on `[S, T]` has the derivative `v t (x t)` from the right at every `t` in
`[S, T)`. -/
theorem _root_.IsIntegralCurveOn.hasDerivWithinAt_Ici {x : ℝ → E} {v : ℝ → E → E} {S T : ℝ}
    (h : IsIntegralCurveOn x v (Icc S T)) {t : ℝ} (ht : t ∈ Ico S T) :
    HasDerivWithinAt x (v t (x t)) (Ici t) t :=
  (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A solution of `x' = f x` that starts so near to an equilibrium `a` that the bound
`‖x₀ - a‖ e^{L T}` is less than `R`, where `f` has the Lipschitz constant `L` on the ball of radius
`R` around `a`, satisfies `‖x t - a‖ ≤ ‖x₀ - a‖ e^{L t}` on `[0, T]`. -/
theorem norm_sub_le_mul_exp {f : E → E} {a : E} {L : ℝ≥0} {R T : ℝ} (ha : f a = 0)
    (hf : LipschitzOnWith L f (Metric.closedBall a R)) (hR : 0 ≤ R) {x : ℝ → E}
    (hx : IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T)) (h0 : ‖x 0 - a‖ * Real.exp (L * T) < R)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖x t - a‖ ≤ ‖x 0 - a‖ * Real.exp (L * t) := by
  have h := CAS.Calculus.NDSolve.le_gronwallBound_of_le_of_lt (f := fun t ↦ ‖x t - a‖)
    (f' := fun t ↦ ‖f (x t)‖) (δ := ‖x 0 - a‖) (K := L) (ε := 0) (R := R) (a := 0) (b := T)
    (hx.continuousOn.sub continuousOn_const).norm
    (fun t ht r hr ↦ ((hx.hasDerivWithinAt_Ici ht).sub_const a).liminf_right_slope_norm_le hr)
    le_rfl (fun t _ hle ↦ ?_) (norm_nonneg _) le_rfl L.coe_nonneg
    (by rwa [gronwallBound_ε0, sub_zero]) t ht
  · rwa [gronwallBound_ε0, sub_zero] at h
  · have h1 := hf.norm_sub_le (Metric.mem_closedBall.mpr ((dist_eq_norm (x t) a).trans_le hle))
      (Metric.mem_closedBall_self hR)
    simpa [ha] using h1

/-- **The linear equation follows the solution.** If a solution of `x' = f x` satisfies
`‖f x - A (x - a)‖ ≤ κ` on `[0, T]`, then `x t - a` differs from `exp (t A) (x₀ - a)` by at most `κ`
times a constant that depends on `A` and `T` only. -/
theorem norm_sub_exp_le [CompleteSpace E] {f : E → E} {A : E →L[ℝ] E} {a : E} {T κ : ℝ}
    (hκ : 0 ≤ κ) {x : ℝ → E} (hx : IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, ‖f (x t) - A (x t - a)‖ ≤ κ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - a - NormedSpace.exp (t • A) (x 0 - a)‖ ≤ κ * gronwallBound 0 ‖A‖ 1 T := by
  have hexp : ∀ t, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) (x 0 - a))
      (A (NormedSpace.exp (t • A) (x 0 - a))) t := fun t ↦ by
    simpa using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t (x 0 - a))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t ↦ x t - a - NormedSpace.exp (t • A) (x 0 - a))
    (f' := fun t ↦ f (x t) - A (NormedSpace.exp (t • A) (x 0 - a)))
    (δ := 0) (K := ‖A‖) (ε := κ) (a := 0) (b := T)
    ((hx.continuousOn.sub continuousOn_const).sub
      fun t _ ↦ (hexp t).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hx.hasDerivWithinAt_Ici ht).sub_const a).sub (hexp t).hasDerivWithinAt)
    (by simp) (fun t ht ↦ ?_) t ht
  · refine h.trans ?_
    rw [sub_zero]
    refine (gronwallBound_mono le_rfl hκ (norm_nonneg A) ht.2).trans (le_of_eq ?_)
    unfold gronwallBound
    split_ifs <;> ring
  · have h1 := hf t (Ico_subset_Icc_self ht)
    have h2 := A.le_opNorm (x t - a - NormedSpace.exp (t • A) (x 0 - a))
    have h3 := norm_add_le (A (x t - a - NormedSpace.exp (t • A) (x 0 - a)))
      (f (x t) - A (x t - a))
    rw [show A (x t - a - NormedSpace.exp (t • A) (x 0 - a)) + (f (x t) - A (x t - a)) =
      f (x t) - A (NormedSpace.exp (t • A) (x 0 - a)) by rw [map_sub A (x t - a)]; abel] at h3
    linarith

/-- A solution on `[0, S]` continued by a solution on `[0, T]` that starts at its end. -/
theorem exists_solution_add {f : E → E} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {x y : ℝ → E}
    (hx : IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 S))
    (hy : IsIntegralCurveOn y (fun _ ↦ f) (Icc 0 T)) (hxy : y 0 = x S) :
    ∃ z : ℝ → E, z 0 = x 0 ∧ IsIntegralCurveOn z (fun _ ↦ f) (Icc 0 (S + T)) := by
  set z : ℝ → E := fun t ↦ if t ≤ S then x t else y (t - S)
  have hzx : ∀ t ∈ Icc 0 S, z t = x t := fun t ht ↦ ite_eq_left ht.2
  have hzy : ∀ t ∈ Icc S (S + T), z t = y (t - S) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [z, hxy]
    · exact ite_eq_right (not_le.mpr h)
  have hy' : IsIntegralCurveOn (fun t ↦ y (t - S)) (fun _ ↦ f) (Icc S (S + T)) := by
    simpa [Function.comp_def] using hy.comp_sub S
  refine ⟨z, hzx 0 ⟨le_rfl, hS⟩, fun t ht ↦ ?_⟩
  rw [← Icc_union_Icc_eq_Icc hS (by linarith : S ≤ S + T)] at ht ⊢
  have outside : ∀ s : Set ℝ, IsClosed s → t ∉ s → HasDerivWithinAt z (f (z t)) s t :=
    fun s hs h ↦ HasFDerivWithinAt.of_notMem_closure (hs.closure_eq.symm ▸ h)
  refine .union ?_ ?_
  · by_cases h : t ∈ Icc 0 S
    · rw [hzx t h]
      exact (hx t h).congr hzx (hzx t h)
    · exact outside _ isClosed_Icc h
  · by_cases h : t ∈ Icc S (S + T)
    · rw [hzy t h]
      exact (hy' t h).congr hzy (hzy t h)
    · exact outside _ isClosed_Icc h

/-- **Solutions that stay near an equilibrium exist for all times.** Let `f` have a Lipschitz
constant `L > 0` on the ball of radius `R` around the zero `a`, and let every solution from `x₀`, on
any interval `[0, T]`, stay in the ball of radius `R / 2`. Then some solution from `x₀` exists on
`[0, ∞)`. -/
theorem exists_solution_Ici [CompleteSpace E] {f : E → E} {a x₀ : E} {L : ℝ≥0} {R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (ha : f a = 0) (hf : LipschitzOnWith L f (Metric.closedBall a R))
    (h₀ : ‖x₀ - a‖ ≤ R / 2)
    (hstay : ∀ (T : ℝ) (x : ℝ → E), x 0 = x₀ → IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T) →
      ∀ t ∈ Icc 0 T, ‖x t - a‖ ≤ R / 2) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ f) (Ici 0) := by
  -- Every start in the smaller ball has a solution on `[0, τ]`.
  set τ : ℝ := 1 / (2 * L)
  have hL' : (0 : ℝ) < L := hL
  have hτ : 0 < τ := by positivity
  have hlocal : ∀ y₀, ‖y₀ - a‖ ≤ R / 2 → ∃ y : ℝ → E, y 0 = y₀ ∧
      IsIntegralCurveOn y (fun _ ↦ f) (Icc 0 τ) := by
    intro y₀ hy₀
    have hpl : IsPicardLindelof (fun _ : ℝ ↦ f) (tmin := 0) (tmax := τ) ⟨0, le_rfl, hτ.le⟩ a
        ⟨R, hR.le⟩ ⟨R / 2, by positivity⟩ (L * ⟨R, hR.le⟩) L := by
      refine .of_time_independent (fun x hx ↦ ?_) hf ?_
      · have h1 := hf.norm_sub_le hx (Metric.mem_closedBall_self hR.le)
        rw [ha, sub_zero] at h1
        refine h1.trans ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact mul_le_mul_of_nonneg_left hx L.coe_nonneg
      · rw [sub_zero, sub_self, max_eq_left hτ.le]
        change (L : ℝ) * R * (1 / (2 * L)) ≤ R - R / 2
        exact le_of_eq (by field_simp; ring)
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
      (Metric.mem_closedBall.mpr ((dist_eq_norm y₀ a).trans_le hy₀))
  have hsteps : ∀ n : ℕ, ∃ x : ℝ → E, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 ((n + 1) * τ)) := by
    intro n
    induction n with
    | zero => simpa using hlocal x₀ h₀
    | succ n ih =>
        obtain ⟨x, hx0, hx⟩ := ih
        have hS : 0 ≤ (n + 1) * τ := by positivity
        obtain ⟨y, hy0, hy⟩ := hlocal _ (hstay _ x hx0 hx _ ⟨hS, le_rfl⟩)
        obtain ⟨z, hz0, hz⟩ := exists_solution_add hS hτ.le hx hy hy0
        refine ⟨z, hz0.trans hx0, ?_⟩
        rwa [show ((n + 1 : ℕ) + 1) * τ = (n + 1) * τ + τ by push_cast; ring]
  choose X hX0 hX using hsteps
  -- Two solutions from `x₀` agree.
  have huniq : ∀ (m n : ℕ) (t : ℝ), 0 ≤ t → t ≤ (m + 1) * τ → t ≤ (n + 1) * τ →
      X m t = X n t := by
    intro m n t ht hm hn
    have hm' := (hX m).mono (Icc_subset_Icc_right hm)
    have hn' := (hX n).mono (Icc_subset_Icc_right hn)
    have hball : ∀ (k : ℕ), IsIntegralCurveOn (X k) (fun _ ↦ f) (Icc 0 t) → ∀ s ∈ Ico 0 t,
        X k s ∈ Metric.closedBall a R := fun k hk s hs ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hstay t _ (hX0 k) hk s (Ico_subset_Icc_self hs)]
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hf) hm'.continuousOn
      (fun s hs ↦ hm'.hasDerivWithinAt_Ici hs) (hball m hm') hn'.continuousOn
      (fun s hs ↦ hn'.hasDerivWithinAt_Ici hs) (hball n hn') ((hX0 m).trans (hX0 n).symm)
      ⟨ht, le_rfl⟩
  have hfloor : ∀ t : ℝ, t ≤ (⌊t / τ⌋₊ + 1) * τ := fun t ↦
    ((div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))).le
  refine ⟨fun t ↦ X ⌊t / τ⌋₊ t, by simpa using hX0 _, fun t ht ↦ ?_⟩
  have ht : 0 ≤ t := ht
  set N := ⌊t / τ⌋₊
  have hlt : t < (N + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin (t := Icc 0 ((N + 1) * τ))
    ((hX N t ⟨ht, hlt.le⟩).congr (fun s hs ↦ ?_) rfl) ?_
  · exact huniq _ _ s hs.1 (hfloor s) hs.2
  · rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)

/-- A solution from a later time on. -/
theorem _root_.IsIntegralCurveOn.shift {f : E → E} {x : ℝ → E} {T s : ℝ} (hs : 0 ≤ s)
    (hx : IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 T)) :
    IsIntegralCurveOn (fun t ↦ x (t + s)) (fun _ ↦ f) (Icc 0 (T - s)) := by
  have h := hx.comp_add s
  refine IsIntegralCurveOn.mono (by simpa [Function.comp_def] using h) fun t ht ↦ ?_
  constructor <;> linarith [ht.1, ht.2]

/-! ## The stable case -/

/-- A field whose linear part `A` at the zero `a` has `exp (t A) → 0` is stable at `a`. -/
theorem StableEquilibrium.of_tendsto_exp [CompleteSpace E] {f : E → E} {A : E →L[ℝ] E} {a : E}
    (ha : f a = 0) (hf : ContDiffAt ℝ 1 f a) (hA : HasFDerivAt f A a)
    (h : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (𝓝 0)) : StableEquilibrium f a := by
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℝ, ‖NormedSpace.exp (T • A)‖ < 1 / 4 ∧ 0 < T :=
    (((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
      (gt_mem_nhds (by norm_num))).and (eventually_gt_atTop 0)).exists
  obtain ⟨L₀, s, hs, hlip⟩ := hf.exists_lipschitzOnWith
  set L := L₀ + 1
  set e := Real.exp (L * T)
  have he : 1 ≤ e := Real.one_le_exp (by positivity)
  set G := gronwallBound 0 ‖A‖ 1 T
  have hG : 0 ≤ G := by
    have := gronwallBound_mono le_rfl zero_le_one (norm_nonneg A) hT0.le
    rwa [gronwallBound_x0] at this
  set η := 1 / (4 * (e * (G + 1)))
  have hη : 0 < η := by positivity
  obtain ⟨R', hR', hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hs (hA.isLittleO.def hη))
  set R := R' / 2
  have hR : 0 < R := by positivity
  have hsub : Metric.closedBall a R ⊆ Metric.ball a R' :=
    Metric.closedBall_subset_ball (half_lt_self hR')
  have hlip' : LipschitzOnWith L f (Metric.closedBall a R) :=
    (hlip.mono fun x hx ↦ (hball (hsub hx)).1).weaken (by simp [L])
  -- One period: the distance to `a` stays bounded and is halved at the end.
  have hgrow : ∀ (S : ℝ) (x : ℝ → E), IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 S) →
      ‖x 0 - a‖ * e < R → ∀ t ∈ Icc 0 S, t ≤ T → ‖x t - a‖ ≤ ‖x 0 - a‖ * e := by
    intro S x hx h0 t ht htT
    have hle : Real.exp (L * t) ≤ e := Real.exp_le_exp.mpr (by gcongr)
    have h1 := norm_sub_le_mul_exp ha hlip' hR.le (hx.mono (Icc_subset_Icc_right ht.2))
      (T := t) (lt_of_le_of_lt (by gcongr) h0) ⟨ht.1, le_rfl⟩
    exact h1.trans (by gcongr)
  have hhalf : ∀ (S : ℝ) (x : ℝ → E), IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 S) →
      ‖x 0 - a‖ * e < R → T ≤ S → ‖x T - a‖ ≤ 1 / 2 * ‖x 0 - a‖ := by
    intro S x hx h0 hS
    have hx' := hx.mono (Icc_subset_Icc_right hS)
    have h1 := norm_sub_exp_le (A := A) (a := a) (κ := η * (‖x 0 - a‖ * e)) (by positivity) hx'
      (fun t ht ↦ by
        have h2 := hgrow T x hx' h0 t ht ht.2
        have h3 : ‖f (x t) - f a - A (x t - a)‖ ≤ η * ‖x t - a‖ :=
          (hball (hsub (Metric.mem_closedBall.mpr
            ((dist_eq_norm (x t) a).trans_le (h2.trans h0.le))))).2
        rw [ha, sub_zero] at h3
        exact h3.trans (by gcongr)) (t := T) ⟨hT0.le, le_rfl⟩
    have h2 := (NormedSpace.exp (T • A)).le_opNorm (x 0 - a)
    have h3 := norm_add_le (x T - a - NormedSpace.exp (T • A) (x 0 - a))
      (NormedSpace.exp (T • A) (x 0 - a))
    rw [sub_add_cancel] at h3
    have h4 : η * (‖x 0 - a‖ * e) * G ≤ 1 / 4 * ‖x 0 - a‖ := by
      have h5 : η * e * G ≤ 1 / 4 := by
        simp only [η]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [norm_nonneg (x 0 - a)]
    have h5 : ‖NormedSpace.exp (T • A)‖ * ‖x 0 - a‖ ≤ 1 / 4 * ‖x 0 - a‖ := by gcongr
    linarith
  have hperiods : ∀ (n : ℕ) (S : ℝ) (x : ℝ → E), IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 S) →
      ‖x 0 - a‖ * e < R → n * T ≤ S → ‖x (n * T) - a‖ ≤ (1 / 2) ^ n * ‖x 0 - a‖ := by
    intro n S x hx h0
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        push_cast at hn
        have hnT : 0 ≤ n * T := by positivity
        have h1 := ih (by linarith)
        have h2 : ‖x (n * T) - a‖ ≤ ‖x 0 - a‖ := h1.trans
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
        have h3 := hhalf _ _ (hx.shift hnT)
          (by rw [zero_add]; exact lt_of_le_of_lt (by gcongr) h0) (by linarith)
        rw [zero_add] at h3
        rw [show ((n + 1 : ℕ) : ℝ) * T = T + n * T by push_cast; ring, pow_succ]
        linarith
  set c := Real.log 2 / T
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) hT0
  have hbound : ∀ (S : ℝ) (x : ℝ → E), IsIntegralCurveOn x (fun _ ↦ f) (Icc 0 S) →
      ‖x 0 - a‖ * e < R → ∀ t ∈ Icc 0 S,
        ‖x t - a‖ ≤ 2 * e * Real.exp (-c * t) * ‖x 0 - a‖ := by
    intro S x hx h0 t ht
    set n := ⌊t / T⌋₊
    have hn : n * T ≤ t := (le_div_iff₀ hT0).mp (Nat.floor_le (div_nonneg ht.1 hT0.le))
    have hn' : t < (n + 1) * T := (div_lt_iff₀ hT0).mp (Nat.lt_floor_add_one _)
    have hnT : 0 ≤ n * T := by positivity
    have h1 := hperiods n S x hx h0 (hn.trans ht.2)
    have h2 : ‖x (n * T) - a‖ ≤ ‖x 0 - a‖ := h1.trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
    have h3 := hgrow _ _ (hx.shift hnT) (by rw [zero_add]; exact lt_of_le_of_lt (by gcongr) h0)
      (t - n * T) ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
    rw [zero_add, sub_add_cancel] at h3
    have h4 : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-c * t) := by
      have h5 : (1 / 2 : ℝ) ^ n = 2 * Real.exp (-(n + 1) * Real.log 2) := by
        rw [show -((n : ℝ) + 1) * Real.log 2 = ((n + 1 : ℕ) : ℝ) * -Real.log 2 by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos, pow_succ]
        ring
      rw [h5]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
      have h6 : c * T = Real.log 2 := div_mul_cancel₀ _ hT0.ne'
      have h7 := mul_lt_mul_of_pos_left hn' hc
      rw [mul_left_comm, h6] at h7
      linarith
    calc ‖x t - a‖ ≤ ‖x (n * T) - a‖ * e := h3
      _ ≤ (2 * Real.exp (-c * t) * ‖x 0 - a‖) * e := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  have hstart : ∀ x₀, ‖x₀ - a‖ < R / (4 * e) → ‖x₀ - a‖ * (4 * e) < R := fun x₀ h ↦
    (lt_div_iff₀ (by positivity)).mp h
  refine ⟨ha, R / (4 * e), by positivity, 2 * e, by positivity, c, hc, fun x₀ hx₀ ↦ ⟨?_, ?_⟩⟩
  · have h1 := hstart x₀ hx₀
    refine exists_solution_Ici (by positivity : 0 < L) hR ha hlip' ?_ fun S x hx0 hx t ht ↦ ?_
    · nlinarith [norm_nonneg (x₀ - a)]
    · have h2 := hbound S x hx (by rw [hx0]; nlinarith [norm_nonneg (x₀ - a)]) t ht
      have h3 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have h4 : 2 * e * Real.exp (-c * t) * ‖x 0 - a‖ ≤ 2 * e * 1 * ‖x 0 - a‖ := by gcongr
      rw [hx0] at h2 h4
      linarith
  · intro S x hx0 hx t ht
    have h1 := hbound S x hx
      (by rw [hx0]; nlinarith [norm_nonneg (x₀ - a), hstart x₀ hx₀]) t ht
    rwa [hx0] at h1

/-! ## Matrices -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponentials `exp (t A)` tend to `0` when every eigenvalue of `A` has negative real part. -/
theorem tendsto_exp_zero {A : Matrix ι ι ℝ}
    (h : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ.re < 0) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap)) atTop (𝓝 0) :=
  tendsto_zero_of_apply fun v ↦
    (CAS.Polynomial.forall_spectrum_re_neg_iff_forall_tendsto A).mp h _ fun t ↦ by
      simpa using (hasDerivAt_exp_smul_const' A.mulVecLin.toContinuousLinearMap t).clm_apply
        (hasDerivAt_const t v)

/-- **Lyapunov's indirect method.** An equilibrium is stable when every eigenvalue of the derivative
has negative real part. -/
theorem StableEquilibrium.of_spectrum {f : (ι → ℝ) → ι → ℝ} {a : ι → ℝ} {A : Matrix ι ι ℝ}
    (ha : f a = 0) (hf : ContDiffAt ℝ 1 f a)
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap a)
    (h : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ.re < 0) : StableEquilibrium f a :=
  .of_tendsto_exp ha hf hA (tendsto_exp_zero h)

/-- The eigenvalues of `A - c` are those of `A` minus `c`. -/
theorem mem_spectrum_sub_scalar {A : Matrix ι ι ℝ} {c : ℝ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ ((A - Matrix.scalar ι c).map Complex.ofRealHom)) :
    μ + c ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  have h1 : (A - Matrix.scalar ι c).map Complex.ofRealHom =
      A.map Complex.ofRealHom - algebraMap ℂ (Matrix ι ι ℂ) c := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.algebraMap_matrix_apply]
  rw [h1, ← spectrum.sub_singleton_eq] at h
  obtain ⟨ν, hν, _, rfl, rfl⟩ := h
  simpa using hν

/-- **Lyapunov's indirect method, the unstable half.** An equilibrium is unstable when some
eigenvalue of the derivative has positive real part, for a field that is twice continuously
differentiable at the point. -/
theorem UnstableEquilibrium.of_spectrum {f : (ι → ℝ) → ι → ℝ} {a : ι → ℝ} {A : Matrix ι ι ℝ}
    (ha : f a = 0) (hf : ContDiffAt ℝ 2 f a)
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap a)
    (h : ∃ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < μ.re) : UnstableEquilibrium f a := by
  obtain ⟨μ₀, hμ₀, hlt⟩ := h
  obtain ⟨μ, hμ, hle, hmax⟩ := exists_max_spectrum Complex.re hμ₀
  have hρ : 0 < μ.re := hlt.trans_le hle
  set J := A.mulVecLin.toContinuousLinearMap
  set B := NormedSpace.exp J
  let _ : NormedAlgebra ℚ ((ι → ℝ) →L[ℝ] ι → ℝ) := .restrictScalars ℚ ℝ _
  have hBpow : ∀ n : ℕ, B ^ n = NormedSpace.exp ((n : ℝ) • J) := fun n ↦ by
    rw [Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  obtain ⟨v, hv, hvA⟩ := CAS.Polynomial.exists_eigenvector hμ
  have hnorm : ‖Complex.exp μ‖ = Real.exp μ.re := Complex.norm_exp μ
  -- The exponential of the eigenvalue is an eigenvalue of `B` with the same eigenvector.
  have hvB : ∀ c : ℂ, (B fun i ↦ (c * v i).re) = fun i ↦ (Complex.exp μ * (c * v i)).re := by
    intro c
    set x : ℝ → ι → ℝ := fun t i ↦ (Complex.exp (t * μ) * (c * v i)).re
    have hx : ∀ t, HasDerivAt x (J (x t)) t := fun t ↦ by
      have h1 : J (x t) = fun i ↦ (μ * (Complex.exp (t * μ) * (c * v i))).re := by
        simpa [J, x, mul_assoc] using hvA (Complex.exp (t * μ) * c)
      rw [h1, hasDerivAt_pi]
      intro i
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * μ) * (c * v i))
          (μ * (Complex.exp (t * μ) * (c * v i))) t := by
        have h3 := (((hasDerivAt_id (t : ℂ)).mul_const μ).cexp.mul_const (c * v i)).comp_ofReal
        simpa [mul_assoc, mul_left_comm] using h3
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    have h1 := norm_sub_exp_le (f := J) (A := J) (a := 0) (T := 1) le_rfl (x := x)
      (fun t _ ↦ (hx t).hasDerivWithinAt) (fun t _ ↦ by simp) (t := 1) (by simp)
    rw [zero_mul, norm_le_zero_iff, sub_zero, sub_zero, one_smul, sub_eq_zero] at h1
    simpa [x] using h1.symm
  obtain ⟨M, hu⟩ := exists_growth (B := B) (ν := Complex.exp μ) (Complex.exp_ne_zero μ) hv hvB
  -- The powers of `B` are `O(σⁿ)`, since `exp (t (A - 3 / 2 Re μ))` tends to `0`.
  set α := 3 / 2 * μ.re
  have htend := tendsto_exp_zero (A := A - Matrix.scalar ι α) fun ν hν ↦ by
    have h1 := hmax _ (mem_spectrum_sub_scalar hν)
    rw [Complex.add_re, Complex.ofReal_re] at h1
    simp only [α] at h1
    linarith
  obtain ⟨K, hK⟩ := (htend.comp tendsto_natCast_atTop_atTop).norm.bddAbove_range
  have hB : ∀ n, ‖B ^ n‖ ≤ K * Real.exp α ^ n := fun n ↦ by
    have h1 : (A - Matrix.scalar ι α).mulVecLin.toContinuousLinearMap = J - α • 1 := by
      ext x i
      simp [J]
    have h2 : NormedSpace.exp ((n : ℝ) • (J - α • 1)) =
        Real.exp (-(n * α)) • NormedSpace.exp ((n : ℝ) • J) := by
      have h4 : (n : ℝ) • (J - α • 1) = algebraMap ℝ _ (-(n * α)) + (n : ℝ) • J := by
        rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, neg_smul]
        abel
      rw [h4, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
        ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    have h3 := hK ⟨n, rfl⟩
    simp only [Function.comp_apply, h1, h2, norm_smul, Real.norm_eq_abs, Real.abs_exp] at h3
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← hBpow] at h3
    rw [← Real.exp_natCast_mul]
    linarith
  -- The error of the linear part over one unit of time.
  obtain ⟨C, hC, R₁, hR₁, hrem⟩ := exists_quadratic_remainder hf hA
  obtain ⟨L, s, hs, hlip⟩ := (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨R₂, hR₂, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  set R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hlip' := hlip.mono ((Metric.closedBall_subset_closedBall (min_le_right R₁ R₂)).trans hball)
  set e := Real.exp L
  have he : 1 ≤ e := Real.one_le_exp L.coe_nonneg
  set G := gronwallBound 0 ‖J‖ 1 1
  have hG : 0 ≤ G := by
    have := gronwallBound_mono le_rfl zero_le_one (norm_nonneg J) zero_le_one
    rwa [gronwallBound_x0] at this
  obtain ⟨ε, hε, hesc⟩ := exists_escape (B := B) (ρ := ‖Complex.exp μ‖) (σ := Real.exp α)
    (C := C * e ^ 2 * G) (R := R / (2 * e)) (by rw [hnorm]; exact Real.one_lt_exp_iff.mpr hρ)
    (Real.exp_pos _) (by
      rw [hnorm, ← Real.exp_natCast_mul]
      exact Real.exp_lt_exp.mpr (by push_cast; simp only [α]; linarith)) hB hu (by positivity)
    (by positivity)
  refine ⟨ha, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨u, huδ, n, hn⟩ := hesc δ hδ
  refine ⟨a + u, by simpa using huδ, n, fun x hx0 hx ↦ ?_⟩
  obtain ⟨k, hkn, hk⟩ := hn (fun k ↦ x k - a) (by simp [hx0]) fun k hkn hkR ↦ by
    have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    have hxk := (hx.shift k.cast_nonneg).mono (Icc_subset_Icc_right (by linarith : (1 : ℝ) ≤ _))
    have h0 : ‖x (0 + k) - a‖ * Real.exp (L * 1) < R := by
      rw [zero_add, mul_one]
      calc ‖x k - a‖ * e ≤ R / (2 * e) * e := by gcongr
        _ < R := by field_simp; linarith
    have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖x (t + k) - a‖ ≤ ‖x k - a‖ * e := fun t ht ↦ by
      have h1 := norm_sub_le_mul_exp ha hlip' hR.le hxk h0 ht
      rw [zero_add] at h1
      exact h1.trans (by simp only [e]; gcongr; exact mul_le_of_le_one_right L.coe_nonneg ht.2)
    have h1 := norm_sub_exp_le (A := J) (a := a) (κ := C * (‖x k - a‖ * e) ^ 2) (by positivity) hxk
      (fun t ht ↦ by
        have h2 := hsmall t ht
        rw [zero_add, mul_one] at h0
        have h3 := hrem (x (t + k)) (h2.trans (h0.le.trans (min_le_left _ _)))
        rw [ha, sub_zero] at h3
        exact h3.trans (by gcongr)) (t := 1) (by simp)
    rw [one_smul, zero_add, add_comm (1 : ℝ)] at h1
    push_cast
    exact h1.trans (le_of_eq (by simp only [G]; ring))
  exact ⟨k, ⟨k.cast_nonneg, by exact_mod_cast hkn⟩, hk⟩

end Matrix

end CAS.Dynamics
