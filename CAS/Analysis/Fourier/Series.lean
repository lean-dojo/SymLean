/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Pointwise convergence of Fourier series

For a function `f : ℝ → ℝ` that is integrable on `[p, q]`, `partialSum f p q N x` is the partial sum
`a₀ / 2 + ∑ n ≤ N, (aₙ cos (2 π n x / (q - p)) + bₙ sin (2 π n x / (q - p)))` of its Fourier series.
We prove **Dini's test**: when `(f y - c₁) / (y - x)` is integrable to the right of `x` and
`(f y - c₂) / (y - x)` to the left, the partial sums at `x` converge to `(c₁ + c₂) / 2`
(`tendsto_partialSum`), and the same at the ends of the interval for the limits at `p` and `q`
(`tendsto_partialSum_ends`). A function with a differentiable formula on an interval satisfies the
conditions there (`Piece.dini_right`, `Piece.dini_left`). The function need not be continuous, and
only the behaviour of `f` near `x` matters.

The cosine series and the sine series of a function on `[0, L]` are the Fourier series on `[-L, L]`
of its even and its odd continuation, so their theorems follow (`tendsto_halfSum`,
`tendsto_halfCosSum_ends`). `hasSum_sq_coeff` and the theorems for the two half-range series are
**Parseval's identity**, for functions with an integrable square. It comes from Mathlib's theorem
for the complex coefficients `fourierCoeffOn`, to which `fourierCoeffOn_eq` relates ours.

## Main definitions

* `cosCoeff`, `sinCoeff`, `partialSum`: the coefficients and partial sums on `[p, q]`.
* `halfCosCoeff`, `halfSinCoeff`, `halfCosSum`, `halfSinSum`: those of the cosine and sine series on
  `[0, L]`.
* `Dini`: the condition of Dini's test on one side of a point.
* `Piece`: a function that has a differentiable formula on an interval.

## Implementation notes

The proof is the classical one. The partial sum is an integral of `f` against the Dirichlet kernel
(`partialSum_eq_integral`), and the difference to the limit is an integral of an integrable function
times a fast sine, which tends to zero by the Riemann-Lebesgue lemma
(`tendsto_integral_mul_sin`).
-/

@[expose] public section

namespace CAS.Fourier

open MeasureTheory Set Filter Topology Real
open scoped Interval

/-! ## Coefficients and partial sums -/

/-- The cosine coefficient `aₙ = 2 / (q - p) * ∫ x in p..q, f x * cos (2 * π * n * x / (q - p))` of
a function on `[p, q]`. -/
noncomputable def cosCoeff (f : ℝ → ℝ) (p q : ℝ) (n : ℕ) : ℝ :=
  2 / (q - p) * ∫ x in p..q, f x * cos (2 * π * n * x / (q - p))

/-- The sine coefficient `bₙ = 2 / (q - p) * ∫ x in p..q, f x * sin (2 * π * n * x / (q - p))` of a
function on `[p, q]`. -/
noncomputable def sinCoeff (f : ℝ → ℝ) (p q : ℝ) (n : ℕ) : ℝ :=
  2 / (q - p) * ∫ x in p..q, f x * sin (2 * π * n * x / (q - p))

/-- The partial sum `a₀ / 2 + ∑ n ≤ N, (aₙ * cos (2 * π * n * x / (q - p)) + bₙ * sin (…))` of the
Fourier series of a function on `[p, q]`. -/
noncomputable def partialSum (f : ℝ → ℝ) (p q : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  cosCoeff f p q 0 / 2 + ∑ n ∈ Finset.Icc 1 N,
    (cosCoeff f p q n * cos (2 * π * n * x / (q - p)) +
      sinCoeff f p q n * sin (2 * π * n * x / (q - p)))

/-- The Dirichlet kernel `1 / 2 + ∑ n ≤ N, cos (n * θ)`. -/
noncomputable def dirichlet (N : ℕ) (θ : ℝ) : ℝ := 1 / 2 + ∑ n ∈ Finset.Icc 1 N, cos (n * θ)

/-- The Dirichlet kernel is continuous. -/
theorem continuous_dirichlet (N : ℕ) : Continuous (dirichlet N) := by
  unfold dirichlet; fun_prop

/-- The Dirichlet kernel is even. -/
theorem dirichlet_neg (N : ℕ) (θ : ℝ) : dirichlet N (-θ) = dirichlet N θ := by
  simp [dirichlet]

/-- `2 * sin (θ / 2)` times the Dirichlet kernel is `sin ((N + 1 / 2) * θ)`. -/
theorem two_mul_sin_mul_dirichlet (N : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * dirichlet N θ = sin ((N + 1 / 2) * θ) := by
  induction N with
  | zero => simp [dirichlet]; ring_nf
  | succ N ih =>
    have split : dirichlet (N + 1) θ = dirichlet N θ + cos ((N + 1 : ℕ) * θ) := by
      rw [dirichlet, Finset.sum_Icc_succ_top (by lia), dirichlet, add_assoc]
    rw [split, mul_add, ih, two_mul_sin_mul_cos, ← sub_eq_zero]
    have h : θ / 2 - ((N + 1 : ℕ) : ℝ) * θ = -((N + 1 / 2) * θ) := by push_cast; ring
    rw [h, sin_neg]
    push_cast
    ring_nf

/-- The partial sum as an integral against the Dirichlet kernel. -/
theorem partialSum_eq_integral {f : ℝ → ℝ} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (N : ℕ) (x : ℝ) :
    partialSum f p q N x =
      2 / (q - p) * ∫ t in p..q, f t * dirichlet N (2 * π / (q - p) * (t - x)) := by
  have hc (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable (fun t ↦ f t * g t) volume p q :=
    hf.mul_continuousOn hg.continuousOn
  have expand (t : ℝ) : f t * dirichlet N (2 * π / (q - p) * (t - x)) =
      f t * (1 / 2) + ∑ n ∈ Finset.Icc 1 N,
        (f t * cos (2 * π * n * t / (q - p)) * cos (2 * π * n * x / (q - p)) +
          f t * sin (2 * π * n * t / (q - p)) * sin (2 * π * n * x / (q - p))) := by
    rw [dirichlet, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (n : ℝ) * (2 * π / (q - p) * (t - x)) =
      2 * π * n * t / (q - p) - 2 * π * n * x / (q - p) by ring, cos_sub]
    ring
  simp_rw [expand]
  have hterm (n : ℕ) : IntervalIntegrable (fun t ↦
      f t * cos (2 * π * n * t / (q - p)) * cos (2 * π * n * x / (q - p)) +
        f t * sin (2 * π * n * t / (q - p)) * sin (2 * π * n * x / (q - p))) volume p q :=
    ((hc _ (by fun_prop)).mul_const _).add ((hc _ (by fun_prop)).mul_const _)
  have hsum : IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Icc 1 N,
      (f t * cos (2 * π * n * t / (q - p)) * cos (2 * π * n * x / (q - p)) +
        f t * sin (2 * π * n * t / (q - p)) * sin (2 * π * n * x / (q - p)))) volume p q := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum (Finset.Icc 1 N) (fun n _ ↦ hterm n)
  rw [intervalIntegral.integral_add (hc _ continuous_const) hsum,
    intervalIntegral.integral_finsetSum fun n _ ↦ hterm n, mul_add, Finset.mul_sum, partialSum]
  congr 1
  · simp [cosCoeff]; ring
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_add ((hc _ (by fun_prop)).mul_const _)
      ((hc _ (by fun_prop)).mul_const _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, cosCoeff, sinCoeff]
    ring

/-! ## Dini's test -/

/-- **Riemann–Lebesgue lemma** for the frequencies `(N + 1 / 2) * ω` of the Dirichlet kernel. -/
theorem tendsto_integral_mul_sin {g : ℝ → ℝ} {d ω : ℝ} (hd : 0 ≤ d) (hω : 0 < ω)
    (hg : IntervalIntegrable g volume 0 d) :
    Tendsto (fun N : ℕ ↦ ∫ s in 0..d, g s * sin ((N + 1 / 2) * (ω * s))) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact
    ((Ioc 0 d).indicator fun s ↦ (g s : ℂ))
  have hw : Tendsto (fun N : ℕ ↦ -((N + 1 / 2) * ω / (2 * π))) atTop (cocompact ℝ) := by
    refine (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by positivity)
      (Tendsto.atTop_mul_const hω ?_))).mono_right atBot_le_cocompact
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (Complex.continuous_im.tendsto _).comp (h.comp hw)
  rw [Complex.zero_im] at h
  refine h.congr fun N ↦ ?_
  have value (s : ℝ) : (Real.fourierChar (-(s * -((N + 1 / 2) * ω / (2 * π)))) : ℂ) =
      Complex.exp (((N + 1 / 2) * (ω * s) : ℝ) * Complex.I) := by
    rw [Real.fourierChar_apply]
    congr 3
    field_simp
  have hv : IntervalIntegrable (fun s ↦
      Complex.exp (((N + 1 / 2) * (ω * s) : ℝ) * Complex.I) * (g s : ℂ)) volume 0 d :=
    IntervalIntegrable.continuousOn_mul ⟨hg.1.ofReal, hg.2.ofReal⟩ (by fun_prop)
  simp only [Function.comp_apply, Circle.smul_def, value, smul_eq_mul]
  simp_rw [← indicator_mul_right (Ioc 0 d)
    (fun s : ℝ ↦ Complex.exp (((N + 1 / 2) * (ω * s) : ℝ) * Complex.I)) fun s ↦ (g s : ℂ)]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hd]
  have im := Complex.imCLM.intervalIntegral_comp_comm hv
  simp only [Complex.imCLM_apply] at im
  rw [← im]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
  ring

/-- Dini's condition for the value `c` of a function at `x` along a filter, such as `𝓝[>] x`: the
quotient `(f y - c) / (y - x)` is integrable. It holds with the one-sided limit `c` when `f` is
differentiable from that side. -/
def Dini (f : ℝ → ℝ) (x : ℝ) (l : Filter ℝ) (c : ℝ) : Prop :=
  IntegrableAtFilter (fun y ↦ (f y - c) / (y - x)) l volume

/-- `s / (2 * sin (π * s / T))` is bounded by `T / 4` for `0 < s ≤ T / 2`. -/
theorem abs_div_two_mul_sin_le {T s : ℝ} (hT : 0 < T) (hs : 0 < s) (h : s ≤ T / 2) :
    |s / (2 * sin (π * s / T))| ≤ T / 4 := by
  have hπ := Real.pi_pos
  have jordan := Real.mul_le_sin (x := π * s / T) (by positivity) (by
    rw [div_le_iff₀ hT]; nlinarith)
  have e : 2 / π * (π * s / T) = 2 * s / T := by field_simp
  rw [e] at jordan
  have pos : 0 < 2 * s / T := by positivity
  rw [abs_of_pos (div_pos hs (by linarith)), div_le_iff₀ (by linarith)]
  calc s = T / 4 * (2 * (2 * s / T)) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- **Dini's test** for a periodic function: the partial sums of the Fourier series at `x` tend to
`c` when `(f (x + s) + f (x - s) - 2 * c) / s` is integrable near `0`. -/
theorem tendsto_partialSum_of_periodic {f : ℝ → ℝ} {p q x c : ℝ} (hpq : p < q)
    (hper : Function.Periodic f (q - p)) (hf : IntervalIntegrable f volume p q)
    (h : IntegrableAtFilter (fun s ↦ (f (x + s) + f (x - s) - 2 * c) / s) (𝓝[>] 0) volume) :
    Tendsto (fun N ↦ partialSum f p q N x) atTop (𝓝 c) := by
  set T := q - p with hTdef
  have hT : 0 < T := sub_pos.mpr hpq
  have hall (a b : ℝ) : IntervalIntegrable f volume a b :=
    hper.intervalIntegrable (t := p) hT.ne' (by simpa [hTdef] using hf) a b
  set ω := 2 * π / T with hω
  have hω₀ : 0 < ω := by positivity
  -- The even part of the function around `x`, minus the limit.
  let e : ℝ → ℝ := fun s ↦ f (x + s) + f (x - s) - 2 * c
  have hright (a b : ℝ) : IntervalIntegrable (fun s ↦ f (x + s)) volume a b := by
    simpa using (hall (x + a) (x + b)).comp_add_left x
  have hleft (a b : ℝ) : IntervalIntegrable (fun s ↦ f (x - s)) volume a b := by
    simpa using (hall (x - a) (x - b)).comp_sub_left x
  have he : IntervalIntegrable e volume 0 (T / 2) :=
    ((hright _ _).add (hleft _ _)).sub intervalIntegrable_const
  -- The quotient by `s` is integrable up to `T / 2`, and so is the one by the sine.
  have hquot : IntegrableOn (fun s ↦ e s / s) (Ioc 0 (T / 2)) := by
    obtain ⟨u, hu, hi⟩ := h
    obtain ⟨d, hd, hdu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
    have hd : 0 < d := hd
    have near : IntegrableOn (fun s ↦ e s / s) (Ioo 0 d) := hi.mono_set hdu
    have far : IntegrableOn (fun s ↦ e s / s) (Ioc (d / 2) (T / 2)) := by
      have hs : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc (d / 2) (T / 2)) :=
        continuousOn_id.inv₀ fun s hs ↦ (lt_of_lt_of_le (by positivity) hs.1).ne'
      have hi : IntegrableOn e (Icc (d / 2) (T / 2)) := by
        rcases le_total (d / 2) (T / 2) with hle | hle
        · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
            (((hright _ _).add (hleft _ _)).sub intervalIntegrable_const)
        · exact (integrableOn_singleton (x := d / 2) eNorm_ne_top (by simp)).mono_set
            ((Icc_subset_Icc_right hle).trans (Icc_self _).subset)
      exact (hi.mul_continuousOn hs isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine (near.union far).mono_set fun s hs ↦ ?_
    rcases lt_or_ge s d with hsd | hsd
    · exact Or.inl ⟨hs.1, hsd⟩
    · exact Or.inr ⟨by linarith, hs.2⟩
  let g : ℝ → ℝ := fun s ↦ e s / (2 * sin (π * s / T))
  have hg : IntervalIntegrable g volume 0 (T / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 (T / 2)), ‖s / (2 * sin (π * s / T))‖ ≤ T / 4 :=
      (ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun s hs ↦ abs_div_two_mul_sin_le hT hs.1 hs.2)
    have hm : Measurable fun s ↦ s / (2 * sin (π * s / T)) := by fun_prop
    refine (Integrable.mul_bdd hquot hm.aestronglyMeasurable hb).congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
    have : s ≠ 0 := hs.1.ne'
    simp only [g]
    field_simp
  -- The integral of the kernel.
  have hkernel (N : ℕ) : ∫ s in 0..T / 2, dirichlet N (ω * s) = T / 4 := by
    have hn (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : ∫ s in 0..T / 2, cos (n * (ω * s)) = 0 := by
      have hn0 : (n : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; positivity
      have hc : (n : ℝ) * ω ≠ 0 := by positivity
      simp_rw [← mul_assoc]
      rw [intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) hc, integral_cos,
        show (n : ℝ) * ω * (T / 2) = n * π by rw [hω]; field_simp, sin_nat_mul_pi]
      simp
    simp only [dirichlet]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum fun n _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.sum_eq_zero hn]
    simp
    ring
  -- The partial sum minus the limit.
  have key (N : ℕ) : partialSum f p q N x =
      c + 2 / T * ∫ s in 0..T / 2, g s * sin ((N + 1 / 2) * (ω * s)) := by
    have hD : Continuous fun s ↦ dirichlet N (ω * s) := (continuous_dirichlet N).comp (by fun_prop)
    have hprod (F : ℝ → ℝ) (a b : ℝ) (hF : IntervalIntegrable F volume a b) :
        IntervalIntegrable (fun s ↦ F s * dirichlet N (ω * s)) volume a b :=
      hF.mul_continuousOn hD.continuousOn
    have periodic : Function.Periodic (fun t ↦ f t * dirichlet N (ω * (t - x))) T := by
      intro t
      have : dirichlet N (ω * (t + T - x)) = dirichlet N (ω * (t - x)) := by
        simp only [dirichlet]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (n : ℝ) * (ω * (t + T - x)) = n * (ω * (t - x)) + n * (2 * π) by
          rw [hω]; field_simp; ring, cos_add_nat_mul_two_pi]
      simp only [hper t, this]
    have shift : ∫ t in p..q, f t * dirichlet N (ω * (t - x)) =
        ∫ s in -(T / 2)..T / 2, f (x + s) * dirichlet N (ω * s) := by
      have := periodic.intervalIntegral_add_eq p (x + -(T / 2))
      rw [show p + T = q by rw [hTdef]; ring, show x + -(T / 2) + T = x + T / 2 by ring] at this
      rw [this, ← intervalIntegral.integral_comp_add_left]
      simp
    have fold : ∫ s in -(T / 2)..T / 2, f (x + s) * dirichlet N (ω * s) =
        ∫ s in 0..T / 2, (f (x + s) + f (x - s)) * dirichlet N (ω * s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hprod _ _ 0 (hright _ _))
        (hprod _ 0 _ (hright _ _))]
      have reflect := intervalIntegral.integral_comp_neg (a := 0) (b := T / 2)
        fun s ↦ f (x + s) * dirichlet N (ω * s)
      rw [neg_zero] at reflect
      rw [← reflect, ← intervalIntegral.integral_add ?_ (hprod _ 0 _ (hright _ _))]
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [mul_neg, dirichlet_neg, ← sub_eq_add_neg]
        ring
      · simpa only [mul_neg, dirichlet_neg, ← sub_eq_add_neg] using
          hprod _ 0 (T / 2) (hleft _ _)
    have split : ∫ s in 0..T / 2, (f (x + s) + f (x - s)) * dirichlet N (ω * s) =
        (∫ s in 0..T / 2, e s * dirichlet N (ω * s)) + 2 * c * (T / 4) := by
      rw [← hkernel N, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hprod _ _ _ he)
          ((hD.intervalIntegrable _ _).const_mul _)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [e]
      ring
    have sine : ∫ s in 0..T / 2, e s * dirichlet N (ω * s) =
        ∫ s in 0..T / 2, g s * sin ((N + 1 / 2) * (ω * s)) := by
      refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
      rw [uIoo_of_le (by positivity)] at hs
      have hsin : 0 < sin (π * s / T) := by
        refine sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hs.1) hT) ?_
        rw [div_lt_iff₀ hT]
        nlinarith [Real.pi_pos, hs.2]
      simp only [g]
      rw [← two_mul_sin_mul_dirichlet, show ω * s / 2 = π * s / T by rw [hω]; ring,
        ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    rw [partialSum_eq_integral hf, ← hTdef, ← hω, shift, fold, split, sine]
    field_simp
    ring
  simp_rw [key]
  simpa using ((tendsto_integral_mul_sin (by positivity) hω₀ hg).const_mul (2 / T)).const_add c

/-- Dini's condition from the right, on an interval. -/
theorem Dini.exists_right {f : ℝ → ℝ} {x c : ℝ} (h : Dini f x (𝓝[>] x) c) :
    ∃ d > 0, IntegrableOn (fun s ↦ (f (x + s) - c) / s) (Ioc 0 d) := by
  obtain ⟨u, hu, hi⟩ := h
  obtain ⟨d, hd, hdu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hu
  have hd : x < d := hd
  refine ⟨d - x, sub_pos.mpr hd, ?_⟩
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_pos.mpr hd).le]
  have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mpr
    (hi.mono_set hdu)).comp_add_left x
  simpa using this

/-- Dini's condition from the left, on an interval. -/
theorem Dini.exists_left {f : ℝ → ℝ} {x c : ℝ} (h : Dini f x (𝓝[<] x) c) :
    ∃ d > 0, IntegrableOn (fun s ↦ (f (x - s) - c) / s) (Ioc 0 d) := by
  obtain ⟨u, hu, hi⟩ := h
  obtain ⟨d, hd, hdu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hu
  have hd : d < x := hd
  refine ⟨x - d, sub_pos.mpr hd, ?_⟩
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_pos.mpr hd).le]
  have := (((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mpr
    (hi.mono_set hdu)).comp_sub_left x).symm.neg
  refine IntervalIntegrable.congr (fun s _ ↦ ?_) (by simpa using this)
  simp [div_neg]

/-- **Dini's test** for a function on `[p, q]` that is continued with period `q - p`. The right
limit `c₁` is taken at `x`, and the left limit `c₂` at `y`, which is `x` inside of the interval, or
`q` when `x` is `p`. -/
theorem tendsto_partialSum_aux {f : ℝ → ℝ} {p q x y c₁ c₂ : ℝ} (hx : x ∈ Ico p q)
    (hy : y ∈ Ioc p q) (hxy : y = x ∨ x = p ∧ y = q)
    (hf : IntervalIntegrable f volume p q)
    (h₁ : Dini f x (𝓝[>] x) c₁) (h₂ : Dini f y (𝓝[<] y) c₂) :
    Tendsto (fun N ↦ partialSum f p q N x) atTop (𝓝 ((c₁ + c₂) / 2)) := by
  have hT : 0 < q - p := by linarith [hx.1, hx.2]
  let F : ℝ → ℝ := fun t ↦ f (toIcoMod hT p t)
  have hF (t : ℝ) (ht : t ∈ Ico p q) : F t = f t := by
    simp only [F]
    rw [(toIcoMod_eq_self hT).mpr (by simpa using ht)]
  have hper : Function.Periodic F (q - p) := fun t ↦ by
    simp only [F]
    rw [toIcoMod_periodic hT p t]
  have same (g : ℝ → ℝ) : ∫ t in p..q, F t * g t = ∫ t in p..q, f t * g t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le (by linarith)] at ht
    simp only [hF t ⟨ht.1.le, ht.2⟩]
  have hFi : IntervalIntegrable F volume p q := by
    refine hf.congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le (by linarith)] at ht
    exact (hF t ⟨ht.1.le, ht.2⟩).symm
  have sums (N : ℕ) : partialSum F p q N x = partialSum f p q N x := by
    simp only [partialSum, cosCoeff, sinCoeff, same]
  simp_rw [← sums]
  refine tendsto_partialSum_of_periodic (sub_pos.mp hT) hper hFi ?_
  obtain ⟨d₁, hd₁, hi₁⟩ := h₁.exists_right
  obtain ⟨d₂, hd₂, hi₂⟩ := h₂.exists_left
  have hq := hx.2
  have hp := hy.1
  set d := min (min d₁ d₂) (min (q - x) (y - p) / 2) with hd
  have hm : 0 < min (q - x) (y - p) := lt_min (by linarith) (by linarith)
  have hd₀ : 0 < d := by positivity
  refine ⟨Ioc 0 d, Ioc_mem_nhdsGT hd₀, ?_⟩
  refine IntegrableOn.congr_fun
    ((hi₁.mono_set (Ioc_subset_Ioc_right ?_)).add (hi₂.mono_set (Ioc_subset_Ioc_right ?_)))
    (fun s hs ↦ ?_) measurableSet_Ioc
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · have hs' : s ≤ min (q - x) (y - p) / 2 := hs.2.trans (min_le_right _ _)
    have hsq : s < q - x := by linarith [min_le_left (q - x) (y - p)]
    have hsp : s < y - p := by linarith [min_le_right (q - x) (y - p)]
    have right : F (x + s) = f (x + s) := hF _ ⟨by linarith [hx.1, hs.1], by linarith⟩
    have left : F (x - s) = f (y - s) := by
      have hmem : y - s ∈ Ico p q := ⟨by linarith, by linarith [hy.2, hs.1]⟩
      rcases hxy with rfl | ⟨rfl, rfl⟩
      · exact hF _ hmem
      · rw [← hF _ hmem, ← hper (x - s)]
        congr 1
        ring
    simp only [Pi.add_apply, right, left]
    ring

/-- **Dini's test** at a point inside of the interval. If `f` satisfies Dini's condition from the
right with `c₁` and from the left with `c₂`, then its Fourier series on `[p, q]` converges at `x` to
`(c₁ + c₂) / 2`. -/
theorem tendsto_partialSum {f : ℝ → ℝ} {p q x c₁ c₂ : ℝ} (hx : x ∈ Ioo p q)
    (hf : IntervalIntegrable f volume p q)
    (h₁ : Dini f x (𝓝[>] x) c₁) (h₂ : Dini f x (𝓝[<] x) c₂) :
    Tendsto (fun N ↦ partialSum f p q N x) atTop (𝓝 ((c₁ + c₂) / 2)) :=
  tendsto_partialSum_aux ⟨hx.1.le, hx.2⟩ ⟨hx.1, hx.2.le⟩ (.inl rfl) hf h₁ h₂

/-- **Dini's test** at the ends of the interval: with the right limit `c₁` at `p` and the left limit
`c₂` at `q`, the Fourier series converges at both ends to `(c₁ + c₂) / 2`. -/
theorem tendsto_partialSum_ends {f : ℝ → ℝ} {p q x c₁ c₂ : ℝ} (hpq : p < q) (hx : x = p ∨ x = q)
    (hf : IntervalIntegrable f volume p q)
    (h₁ : Dini f p (𝓝[>] p) c₁) (h₂ : Dini f q (𝓝[<] q) c₂) :
    Tendsto (fun N ↦ partialSum f p q N x) atTop (𝓝 ((c₁ + c₂) / 2)) := by
  have main := tendsto_partialSum_aux ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ (.inr ⟨rfl, rfl⟩) hf h₁ h₂
  rcases hx with rfl | rfl
  · exact main
  refine main.congr fun N ↦ ?_
  have hT : x - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have e (n : ℕ) : 2 * π * n * x / (x - p) = 2 * π * n * p / (x - p) + n * (2 * π) := by
    field_simp
    ring
  simp only [partialSum, e, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-! ## Functions with a differentiable formula on each piece -/

/-- On the open interval `(p, q)` the function `f` is given by a function `g` that is differentiable
on `[p, q]`. -/
structure Piece (f : ℝ → ℝ) (p q : ℝ) (g : ℝ → ℝ) : Prop where
  /-- The ends are in order. -/
  lt : p < q
  /-- The two functions agree between the ends. -/
  eqOn : EqOn f g (Ioo p q)
  /-- The formula is differentiable up to the ends. -/
  differentiable : DifferentiableOn ℝ g (Icc p q)

namespace Piece

variable {f g : ℝ → ℝ} {p q x : ℝ}

/-- A function with a differentiable formula is integrable. -/
theorem intervalIntegrable (h : Piece f p q g) : IntervalIntegrable f volume p q := by
  refine (ContinuousOn.intervalIntegrable_of_Icc h.lt.le
    h.differentiable.continuousOn).congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le h.lt.le] at ht
  exact (h.eqOn ht).symm

private theorem dini_of_le (h : Piece f p q g) (hx : x ∈ Icc p q) {l : Filter ℝ}
    [l.IsMeasurablyGenerated] (hl : l ≤ 𝓝[≠] x) (hmem : Ioo p q ∈ l) : Dini f x l (g x) := by
  have hslope : Tendsto (slope g x) l (𝓝 (derivWithin g (Icc p q) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (h.differentiable x hx).hasDerivWithinAt).mono_left
      (le_inf (hl.trans inf_le_left) (le_principal_iff.mpr (inter_mem
        (mem_of_superset hmem Ioo_subset_Icc_self) (hl self_mem_nhdsWithin))))
  have hb : (fun y ↦ (f y - g x) / (y - x)) =O[l] fun _ ↦ (1 : ℝ) := by
    refine (hslope.congr' ?_).isBigO_one ℝ
    filter_upwards [hmem] with y hy
    rw [slope_def_field, h.eqOn hy]
  refine hb.integrableAtFilter ⟨Ioo p q, hmem, ?_⟩
    ((locallyIntegrable_const (1 : ℝ) x).filter_mono (hl.trans inf_le_left))
  have hf : AEStronglyMeasurable f (volume.restrict (Ioo p q)) :=
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le).mp h.intervalIntegrable)).1
  have hm : Measurable fun y : ℝ ↦ (y - x)⁻¹ := by fun_prop
  exact ((hf.sub (aestronglyMeasurable_const (b := g x))).mul hm.aestronglyMeasurable).congr
    (ae_of_all _ fun y ↦ by simp [div_eq_mul_inv])

/-- Dini's condition from the right, at a point of `[p, q)`. -/
theorem dini_right (h : Piece f p q g) (hx : x ∈ Ico p q) : Dini f x (𝓝[>] x) (g x) :=
  h.dini_of_le ⟨hx.1, hx.2.le⟩ (nhdsWithin_mono _ fun _ hy ↦ (ne_of_gt hy : _))
    (mem_of_superset (Ioo_mem_nhdsGT hx.2) (Ioo_subset_Ioo_left hx.1))

/-- Dini's condition from the left, at a point of `(p, q]`. -/
theorem dini_left (h : Piece f p q g) (hx : x ∈ Ioc p q) : Dini f x (𝓝[<] x) (g x) :=
  h.dini_of_le ⟨hx.1.le, hx.2⟩ (nhdsWithin_mono _ fun _ hy ↦ (ne_of_lt hy : _))
    (mem_of_superset (Ioo_mem_nhdsLT hx.1) (Ioo_subset_Ioo_right hx.2))

end Piece

/-! ## Parseval's identity -/

/-- Mathlib's complex Fourier coefficients of a real function, by its real and imaginary part. -/
theorem fourierCoeffOn_eq {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : IntervalIntegrable f volume p q) (n : ℤ) :
    AddCircle.fourierCoeffOn hpq (fun x ↦ (f x : ℂ)) n =
      ((1 / (q - p) * ∫ x in p..q, f x * cos (2 * π * n * x / (q - p)) : ℝ) : ℂ) -
        ((1 / (q - p) * ∫ x in p..q, f x * sin (2 * π * n * x / (q - p)) : ℝ) : ℂ) *
          Complex.I := by
  have hc : IntervalIntegrable (fun x ↦ f x * cos (2 * π * n * x / (q - p))) volume p q :=
    hf.mul_continuousOn (by fun_prop)
  have hs : IntervalIntegrable (fun x ↦ f x * sin (2 * π * n * x / (q - p))) volume p q :=
    hf.mul_continuousOn (by fun_prop)
  have value (x : ℝ) : (AddCircle.fourier (-n) (x : AddCircle (q - p)) : ℂ) • (f x : ℂ) =
      ((f x * cos (2 * π * n * x / (q - p)) : ℝ) : ℂ) -
        ((f x * sin (2 * π * n * x / (q - p)) : ℝ) : ℂ) * Complex.I := by
    have e : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((q - p : ℝ) : ℂ) =
        ((-(2 * π * n * x / (q - p)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [AddCircle.fourier_coe_apply, e, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cos_neg, sin_neg, smul_eq_mul]
    push_cast
    ring
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp_rw [value]
  rw [intervalIntegral.integral_sub ⟨hc.1.ofReal, hc.2.ofReal⟩
    (IntervalIntegrable.mul_const ⟨hs.1.ofReal, hs.2.ofReal⟩ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, Complex.real_smul]
  push_cast
  ring

/-- **Parseval's identity** for the real coefficients of a function whose square is integrable:
`∑ n ≥ 1, (aₙ ^ 2 + bₙ ^ 2) = 2 / (q - p) * ∫ x in p..q, f x ^ 2 - a₀ ^ 2 / 2`. -/
theorem hasSum_sq_coeff {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : IntervalIntegrable f volume p q) (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume p q) :
    HasSum (fun n : ℕ ↦ cosCoeff f p q (n + 1) ^ 2 + sinCoeff f p q (n + 1) ^ 2)
      (2 / (q - p) * (∫ x in p..q, f x ^ 2) - cosCoeff f p q 0 ^ 2 / 2) := by
  have hL2 : MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (Ioc p q)) :=
    ((memLp_two_iff_integrable_sq hf.1.1).mpr hf2.1).ofReal
  have h := (AddCircle.hasSum_sq_fourierCoeffOn hpq hL2).nat_add_neg
  have h := ((hasSum_nat_add_iff' 1).mpr h).mul_left 2
  have norms (a b : ℝ) : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hT : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  simp only [fourierCoeffOn_eq hpq hf, norms] at h
  convert h using 1
  · ext n
    simp only [cosCoeff, sinCoeff]
    push_cast
    simp only [mul_neg, neg_mul, neg_div, cos_neg, sin_neg, intervalIntegral.integral_neg]
    ring
  · simp [cosCoeff]
    ring

/-! ## Sine and cosine series on `[0, L]` -/

/-- The cosine coefficient `2 / L * ∫ x in 0..L, f x * cos (n * π * x / L)` of a function on
`[0, L]`. -/
noncomputable def halfCosCoeff (f : ℝ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  2 / L * ∫ x in 0..L, f x * cos (n * π * x / L)

/-- The sine coefficient `2 / L * ∫ x in 0..L, f x * sin (n * π * x / L)` of a function on
`[0, L]`. -/
noncomputable def halfSinCoeff (f : ℝ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  2 / L * ∫ x in 0..L, f x * sin (n * π * x / L)

/-- The function with `f x` for `x ≥ 0` and `σ * f (-x)` for `x < 0`: the even continuation of `f`
for `σ = 1`, and the odd one for `σ = -1`. -/
noncomputable def continuation (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then σ * f (-x) else f x

section Half

variable {f g : ℝ → ℝ} {σ L p q x c : ℝ}

/-- The continuation is the function itself on `[0, ∞)`. -/
theorem continuation_of_nonneg (hx : 0 ≤ x) : continuation σ f x = f x := ite_eq_right hx.not_gt

/-- The continuation on the negative numbers. -/
theorem continuation_neg (hx : 0 < x) : continuation σ f (-x) = σ * f x := by
  simp [continuation, hx]

private theorem intervalIntegrable_sides (hL : 0 ≤ L) (hf : IntervalIntegrable f volume 0 L) :
    IntervalIntegrable (continuation σ f) volume (-L) 0 ∧
      IntervalIntegrable (continuation σ f) volume 0 L := by
  have right : IntervalIntegrable (continuation σ f) volume 0 L := by
    refine hf.congr_uIoo fun x hx ↦ (continuation_of_nonneg ?_).symm
    rw [uIoo_of_le hL] at hx
    exact hx.1.le
  have left : IntervalIntegrable (continuation σ f) volume (-L) 0 := by
    have h : IntervalIntegrable (fun x ↦ σ * f (-x)) volume (-L) 0 := by
      simpa using (hf.const_mul σ).comp_sub_left 0 |>.symm
    refine h.congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (by linarith)] at hx
    exact (ite_eq_left hx.2).symm
  exact ⟨left, right⟩

/-- The continued function is integrable on `[-L, L]`. -/
theorem intervalIntegrable_continuation (hL : 0 ≤ L) (hf : IntervalIntegrable f volume 0 L) :
    IntervalIntegrable (continuation σ f) volume (-L) L :=
  (intervalIntegrable_sides hL hf).1.trans (intervalIntegrable_sides hL hf).2

/-- The integrals of a function that is continued to `[-L, L]`. -/
theorem integral_continuation (hL : 0 ≤ L) (hf : IntervalIntegrable f volume 0 L) {h : ℝ → ℝ}
    (hh : Continuous h) :
    ∫ x in -L..L, continuation σ f x * h x = ∫ x in 0..L, f x * (h x + σ * h (-x)) := by
  obtain ⟨left, right⟩ := intervalIntegrable_sides (σ := σ) hL hf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (left.mul_continuousOn hh.continuousOn) (right.mul_continuousOn hh.continuousOn)]
  have reflect := intervalIntegral.integral_comp_neg (a := 0) (b := L)
    fun x ↦ continuation σ f x * h x
  rw [neg_zero] at reflect
  have hr : ∫ x in 0..L, continuation σ f x * h x = ∫ x in 0..L, f x * h x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le hL] at hx
    simp only [continuation_of_nonneg hx.1.le]
  have hl : ∫ x in 0..L, continuation σ f (-x) * h (-x) = ∫ x in 0..L, f x * (σ * h (-x)) := by
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le hL] at hx
    simp only [continuation_neg hx.1]
    ring
  rw [← reflect, hr, hl, ← intervalIntegral.integral_add
    (hf.mul_continuousOn (by fun_prop)) (hf.mul_continuousOn (by fun_prop))]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- The coefficients of the even continuation are those of the cosine series, and the ones of the
odd continuation those of the sine series. -/
theorem coeff_continuation (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L) (n : ℕ) :
    cosCoeff (continuation 1 f) (-L) L n = halfCosCoeff f L n ∧
      sinCoeff (continuation 1 f) (-L) L n = 0 ∧
      cosCoeff (continuation (-1) f) (-L) L n = 0 ∧
      sinCoeff (continuation (-1) f) (-L) L n = halfSinCoeff f L n := by
  have e (x : ℝ) : 2 * π * n * x / (L - -L) = n * π * x / L := by field_simp; ring
  have e' (x : ℝ) : (n : ℝ) * π * -x / L = -(n * π * x / L) := by ring
  simp only [cosCoeff, sinCoeff, halfCosCoeff, halfSinCoeff, e]
  rw [integral_continuation hL.le hf (by fun_prop),
    integral_continuation hL.le hf (by fun_prop),
    integral_continuation hL.le hf (by fun_prop),
    integral_continuation hL.le hf (by fun_prop)]
  simp only [e', cos_neg, sin_neg]
  refine ⟨?_, by simp, by simp, ?_⟩
  all_goals
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by field_simp; ring

/-- Dini's condition for a function that is equal to `f` near the point. -/
theorem Dini.congr {l : Filter ℝ} [l.IsMeasurablyGenerated] (h : Dini f x l c) (e : f =ᶠ[l] g) :
    Dini g x l c := by
  obtain ⟨u, hu, hi⟩ := h
  obtain ⟨v, hv, hvm, he⟩ := IsMeasurablyGenerated.exists_measurable_subset e
  refine ⟨u ∩ v, inter_mem hu hv, (hi.mono_set inter_subset_left).congr_fun_ae ?_⟩
  refine ae_restrict_of_ae_restrict_of_subset inter_subset_right
    ((ae_restrict_iff' hvm).mpr (ae_of_all _ fun y hy ↦ ?_))
  simp only [show f y = g y from he hy]

/-- Dini's condition for `y ↦ σ * f (-y)` at `-x`, along a filter on the other side. -/
theorem Dini.reflect (σ : ℝ) {l l' : Filter ℝ} (h : Dini f x l c) (hl : Tendsto (-·) l' l) :
    Dini (fun y ↦ σ * f (-y)) (-x) l' (σ * c) := by
  obtain ⟨u, hu, hi⟩ := h
  refine ⟨Neg.neg ⁻¹' u, hl hu, ?_⟩
  have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hi
  refine (this.const_mul (-σ)).congr (ae_of_all _ fun y ↦ ?_)
  have e : y - -x = -(-y - x) := by ring
  simp only [Function.comp_apply]
  rw [e, div_neg]
  ring

/-- The cosine series of `f` on `[0, L]` at a point inside, under Dini's condition from both
sides. -/
theorem tendsto_continuation {c₁ c₂ : ℝ} (hx : x ∈ Ioo 0 L) (hf : IntervalIntegrable f volume 0 L)
    (h₁ : Dini f x (𝓝[>] x) c₁) (h₂ : Dini f x (𝓝[<] x) c₂) :
    Tendsto (fun N ↦ partialSum (continuation σ f) (-L) L N x) atTop (𝓝 ((c₁ + c₂) / 2)) := by
  have hL : 0 < L := hx.1.trans hx.2
  have e : f =ᶠ[𝓝 x] continuation σ f := by
    filter_upwards [Ioi_mem_nhds hx.1] with y hy
    exact (continuation_of_nonneg (le_of_lt hy)).symm
  exact tendsto_partialSum ⟨by linarith [hx.1], hx.2⟩
    (intervalIntegrable_continuation hL.le hf)
    (h₁.congr (e.filter_mono nhdsWithin_le_nhds)) (h₂.congr (e.filter_mono nhdsWithin_le_nhds))

/-- The series of the continued function at `0`. -/
theorem tendsto_continuation_zero (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (h : Dini f 0 (𝓝[>] 0) c) :
    Tendsto (fun N ↦ partialSum (continuation σ f) (-L) L N 0) atTop
      (𝓝 ((c + σ * c) / 2)) := by
  refine tendsto_partialSum ⟨by linarith, hL⟩ (intervalIntegrable_continuation hL.le hf)
    (h.congr ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (continuation_of_nonneg (le_of_lt hy)).symm
  · have := h.reflect σ (l' := 𝓝[<] 0) (by simpa using tendsto_neg_nhdsLT (a := (0 : ℝ)))
    rw [neg_zero] at this
    refine this.congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (ite_eq_left hy).symm

/-- The series of the continued function at `L`. -/
theorem tendsto_continuation_right (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (h : Dini f L (𝓝[<] L) c) :
    Tendsto (fun N ↦ partialSum (continuation σ f) (-L) L N L) atTop
      (𝓝 ((σ * c + c) / 2)) := by
  refine tendsto_partialSum_ends (by linarith) (.inr rfl)
    (intervalIntegrable_continuation hL.le hf)
    ((h.reflect σ (l' := 𝓝[>] (-L)) (by simpa using tendsto_neg_nhdsGT (a := -L))).congr ?_)
    (h.congr ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show -L < 0 by linarith)] with y hy
    exact (ite_eq_left hy.2).symm
  · filter_upwards [Ioo_mem_nhdsLT hL] with y hy
    exact (continuation_of_nonneg hy.1.le).symm

private theorem integral_sq_continuation (hσ : σ ^ 2 = 1) (hL : 0 ≤ L)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L) :
    IntervalIntegrable (fun x ↦ continuation σ f x ^ 2) volume (-L) L ∧
      ∫ x in -L..L, continuation σ f x ^ 2 = 2 * ∫ x in 0..L, f x ^ 2 := by
  have e : (fun x ↦ continuation σ f x ^ 2) = continuation 1 fun x ↦ f x ^ 2 := by
    funext x
    unfold continuation
    split_ifs
    · rw [mul_pow, hσ]
    · rfl
  rw [e]
  refine ⟨intervalIntegrable_continuation hL hf2, ?_⟩
  have := integral_continuation (σ := 1) (h := fun _ ↦ 1) hL hf2 continuous_const
  simp only [mul_one] at this
  rw [this, intervalIntegral.integral_mul_const]
  ring

/-- **Parseval's identity** for the cosine series. -/
theorem hasSum_sq_halfCosCoeff (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L) :
    HasSum (fun n : ℕ ↦ halfCosCoeff f L (n + 1) ^ 2)
      (2 / L * (∫ x in 0..L, f x ^ 2) - halfCosCoeff f L 0 ^ 2 / 2) := by
  have sq := integral_sq_continuation (σ := 1) (by norm_num) hL.le hf2
  have h := hasSum_sq_coeff (by linarith) (intervalIntegrable_continuation hL.le hf) sq.1
  simp only [(coeff_continuation hL hf _).1, (coeff_continuation hL hf _).2.1, sq.2] at h
  convert h using 1
  · simp
  · field_simp
    ring

/-- **Parseval's identity** for the sine series. -/
theorem hasSum_sq_halfSinCoeff (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L) :
    HasSum (fun n : ℕ ↦ halfSinCoeff f L (n + 1) ^ 2) (2 / L * ∫ x in 0..L, f x ^ 2) := by
  have sq := integral_sq_continuation (σ := -1) (by norm_num) hL.le hf2
  have h := hasSum_sq_coeff (by linarith) (intervalIntegrable_continuation hL.le hf) sq.1
  simp only [(coeff_continuation hL hf _).2.2, sq.2] at h
  convert h using 1
  · simp
  · field_simp
    ring

/-- The partial sum `a₀ / 2 + ∑ n ≤ N, aₙ * cos (n * π * x / L)` of the cosine series of a function
on `[0, L]`. -/
noncomputable def halfCosSum (f : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  halfCosCoeff f L 0 / 2 + ∑ n ∈ Finset.Icc 1 N, halfCosCoeff f L n * cos (n * π * x / L)

/-- The partial sum `∑ n ≤ N, bₙ * sin (n * π * x / L)` of the sine series of a function on
`[0, L]`. -/
noncomputable def halfSinSum (f : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, halfSinCoeff f L n * sin (n * π * x / L)

/-- The cosine series is the Fourier series of the even continuation, and the sine series the one of
the odd continuation. -/
theorem partialSum_continuation (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L) (N : ℕ)
    (x : ℝ) :
    partialSum (continuation 1 f) (-L) L N x = halfCosSum f L N x ∧
      partialSum (continuation (-1) f) (-L) L N x = halfSinSum f L N x := by
  have e (n : ℕ) : 2 * π * n * x / (L - -L) = n * π * x / L := by field_simp; ring
  simp only [partialSum, halfCosSum, halfSinSum, coeff_continuation hL hf, e]
  constructor <;> simp

/-- **Dini's test** for the cosine series and the sine series at a point inside. -/
theorem tendsto_halfSum {c₁ c₂ : ℝ} (hx : x ∈ Ioo 0 L) (hf : IntervalIntegrable f volume 0 L)
    (h₁ : Dini f x (𝓝[>] x) c₁) (h₂ : Dini f x (𝓝[<] x) c₂) :
    Tendsto (fun N ↦ halfCosSum f L N x) atTop (𝓝 ((c₁ + c₂) / 2)) ∧
      Tendsto (fun N ↦ halfSinSum f L N x) atTop (𝓝 ((c₁ + c₂) / 2)) := by
  have hL : 0 < L := hx.1.trans hx.2
  exact ⟨(tendsto_continuation hx hf h₁ h₂).congr fun N ↦ (partialSum_continuation hL hf N x).1,
    (tendsto_continuation hx hf h₁ h₂).congr fun N ↦ (partialSum_continuation hL hf N x).2⟩

/-- The cosine series at the ends of the interval. -/
theorem tendsto_halfCosSum_ends {c₁ c₂ : ℝ} (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (h₁ : Dini f 0 (𝓝[>] 0) c₁) (h₂ : Dini f L (𝓝[<] L) c₂) :
    Tendsto (fun N ↦ halfCosSum f L N 0) atTop (𝓝 c₁) ∧
      Tendsto (fun N ↦ halfCosSum f L N L) atTop (𝓝 c₂) := by
  constructor
  · have := tendsto_continuation_zero (σ := 1) hL hf h₁
    rw [one_mul, add_self_div_two] at this
    exact this.congr fun N ↦ (partialSum_continuation hL hf N 0).1
  · have := tendsto_continuation_right (σ := 1) hL hf h₂
    rw [one_mul, add_self_div_two] at this
    exact this.congr fun N ↦ (partialSum_continuation hL hf N L).1

/-- The sine series is `0` at the ends of the interval. -/
theorem halfSinSum_ends (hL : L ≠ 0) (N : ℕ) : halfSinSum f L N 0 = 0 ∧ halfSinSum f L N L = 0 := by
  simp [halfSinSum, hL]

end Half

end CAS.Fourier
