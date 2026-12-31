/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.AsymptoticStability
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stable and unstable fixed points of a map

The linear part of a map `f` at a fixed point `a` decides what the iterates `f^[n] x` do near `a`,
in every finite dimension and for every map that is smooth at `a`:

* when every complex eigenvalue of the derivative has absolute value less than `1`, the iterates
  of every point near `a` tend to `a` with a geometric rate (`StableFixedPoint.of_spectrum`);
* when some eigenvalue has absolute value greater than `1`, there is a ball around `a` which the
  iterates of suitable points, as near to `a` as one likes, leave
  (`UnstableFixedPoint.of_spectrum`).

When the largest absolute value is `1`, the linear part does not decide.

## Main definitions

* `StableFixedPoint f a`, `UnstableFixedPoint f a`: the two conclusions. A fixed point is not both
  (`UnstableFixedPoint.not_stable`).

## Implementation notes

The stable half needs the derivative at `a` only: some power of it has norm less than `1`, so that
some iterate of `f` contracts towards `a`. For the unstable half let `ρ > 1` be the largest absolute
value of an eigenvalue. The powers of the derivative are `O(σⁿ)` for some `σ < ρ²`, so that an
error which is quadratic in the distance adds up to less than half of the linear part `δ ρⁿ`, as
long as `δ ρⁿ` stays below a fixed number (`exists_escape`). No invariant splitting of the space
is needed. The start depends on `n`, since the real part of `μⁿ v` can be small for some `n`.
`exists_escape` is about sequences, and `CAS.Dynamics.Equilibrium` applies it to the values of a
solution at the times `0, 1, 2, …`.

## References

* Daniel Henry, *Geometric Theory of Semilinear Parabolic Equations*, Lecture Notes in
  Mathematics 840, Springer (1981), <https://doi.org/10.1007/BFb0089647>. Theorem 5.1.5 for the
  growth argument.
-/

@[expose] public section

namespace CAS.Dynamics

open Filter Topology Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `a` is a fixed point of `f`, and the iterates of every point near `a` tend to `a` with a
geometric rate that depends on `f` and `a` only. -/
structure StableFixedPoint (f : E → E) (a : E) : Prop where
  /-- `a` is a fixed point. -/
  isFixedPt : f a = a
  /-- The distance to `a` decays geometrically. -/
  decay : ∃ r > 0, ∃ C > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ x, ‖x - a‖ < r →
    ∀ n : ℕ, ‖f^[n] x - a‖ ≤ C * q ^ n * ‖x - a‖

/-- `a` is a fixed point of `f`, and there is a ball around `a` which the iterates of suitable
points, as near to `a` as one likes, leave. -/
structure UnstableFixedPoint (f : E → E) (a : E) : Prop where
  /-- `a` is a fixed point. -/
  isFixedPt : f a = a
  /-- Some iterates leave a fixed ball. -/
  escape : ∃ ε > 0, ∀ δ > 0, ∃ x, ‖x - a‖ < δ ∧ ∃ n : ℕ, ε ≤ ‖f^[n] x - a‖

omit [NormedSpace ℝ E] in
/-- The iterates of every point near a stable fixed point tend to it. -/
theorem StableFixedPoint.tendsto {f : E → E} {a : E} (h : StableFixedPoint f a) :
    ∀ᶠ x in 𝓝 a, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 a) := by
  obtain ⟨r, hr, C, -, q, hq, h⟩ := h.decay
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (h x hx) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul C).mul_const ‖x - a‖

omit [NormedSpace ℝ E] in
/-- A fixed point is not both stable and unstable. -/
theorem UnstableFixedPoint.not_stable {f : E → E} {a : E} (h : UnstableFixedPoint f a) :
    ¬ StableFixedPoint f a := by
  intro hs
  obtain ⟨r, hr, C, hC, q, hq, hs⟩ := hs.decay
  obtain ⟨ε, hε, h⟩ := h.escape
  obtain ⟨x, hx, n, hn⟩ := h (min r (ε / C)) (by positivity)
  have h1 := hs x (hx.trans_le (min_le_left _ _)) n
  have h2 : ‖x - a‖ * C < ε := (lt_div_iff₀ hC).mp (hx.trans_le (min_le_right _ _))
  have h3 : q ^ n ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
  have h4 : C * q ^ n * ‖x - a‖ ≤ C * 1 * ‖x - a‖ := by gcongr
  linarith

/-! ## The stable case -/

/-- A map whose derivative at the fixed point `a` has powers that tend to `0` is stable at `a`. -/
theorem StableFixedPoint.of_hasFDerivAt {f : E → E} {A : E →L[ℝ] E} {a : E}
    (hf : HasFDerivAt f A a) (ha : f a = a) (hA : Tendsto (fun n ↦ A ^ n) atTop (𝓝 0)) :
    StableFixedPoint f a := by
  -- One iterate contracts towards `a`, and the ones before it are Lipschitz at `a`.
  obtain ⟨N, hN, hN0⟩ : ∃ N, ‖A ^ N‖ < 1 / 2 ∧ 0 < N := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp hA).eventually (gt_mem_nhds one_half_pos)
    exact (h.and (eventually_gt_atTop 0)).exists
  have hbound : ∀ n, ∀ᶠ x in 𝓝 a, ‖f^[n] x - a‖ ≤ (‖A ^ n‖ + 1 / 4) * ‖x - a‖ := by
    intro n
    have h := (hf.iterate ha n).isLittleO.def (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h] with x hx
    rw [Function.iterate_fixed ha] at hx
    have h1 := (A ^ n).le_opNorm (x - a)
    have h2 := norm_add_le (f^[n] x - a - (A ^ n) (x - a)) ((A ^ n) (x - a))
    rw [sub_add_cancel] at h2
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((Finset.eventually_all (range (N + 1))).mpr fun n _ ↦ hbound n)
  set K := 1 + ∑ n ∈ range (N + 1), (‖A ^ n‖ + 1 / 4)
  have hK : ∀ n ≤ N, ‖A ^ n‖ + 1 / 4 ≤ K := fun n hn ↦ by
    have := single_le_sum (f := fun n ↦ ‖A ^ n‖ + 1 / 4) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    simp only [K]; linarith
  have hK0 : 0 < K := by positivity
  have hstep : ∀ x, ‖x - a‖ < r → ∀ m, ‖f^[N * m] x - a‖ ≤ (3 / 4) ^ m * ‖x - a‖ := by
    intro x hx m
    induction m with
    | zero => simp
    | succ m ih =>
        have hle : ‖f^[N * m] x - a‖ ≤ ‖x - a‖ := ih.trans
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
        have h := hball (y := f^[N * m] x) (by rw [dist_eq_norm]; linarith) N (by simp)
        rw [← Function.iterate_add_apply] at h
        rw [Nat.mul_succ, add_comm, pow_succ]
        nlinarith [norm_nonneg (f^[N * m] x - a)]
  -- The rate is the `N`-th root of `3 / 4`.
  set q : ℝ := (3 / 4) ^ (1 / N : ℝ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hqN : q ^ N = 3 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hN'.ne',
      Real.rpow_one]
  refine ⟨ha, r, hr, K * (4 / 3), by positivity, q, ⟨hq0, hq1⟩, fun x hx n ↦ ?_⟩
  set m := n / N
  set k := n % N
  have hk : k < N := Nat.mod_lt _ hN0
  have hle : ‖f^[N * m] x - a‖ ≤ ‖x - a‖ := (hstep x hx m).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
  have h := hball (y := f^[N * m] x) (by rw [dist_eq_norm]; linarith) k (by simp; omega)
  rw [← Function.iterate_add_apply, Nat.mod_add_div] at h
  have hpow : (3 / 4 : ℝ) ^ m ≤ 4 / 3 * q ^ n := by
    have h1 : q ^ n = (3 / 4) ^ m * q ^ k := by
      rw [← hqN, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have h2 : 3 / 4 ≤ q ^ k := hqN ▸ pow_le_pow_of_le_one hq0.le hq1.le hk.le
    rw [h1]
    have h3 : (0 : ℝ) < (3 / 4) ^ m := by positivity
    nlinarith
  calc ‖f^[n] x - a‖ ≤ (‖A ^ k‖ + 1 / 4) * ‖f^[N * m] x - a‖ := h
    _ ≤ K * (4 / 3 * q ^ n * ‖x - a‖) := by
        gcongr
        · exact hK k hk.le
        · exact (hstep x hx m).trans (by gcongr)
    _ = _ := by ring

/-! ## The unstable case -/

/-- **Growth beats a quadratic error.** Let `ρ > 1`, let the powers of `B` be `O(σⁿ)` with
`σ < ρ²`, and for each `n` let some `u` have `‖Bⁿ u‖ ≥ ρⁿ` and `‖Bᵏ u‖ ≤ M ρᵏ` for all `k`. Then
there is a ball which every sequence with `yₖ₊₁ = B yₖ + O(‖yₖ‖²)` leaves within `n` steps, for some
starts `y₀` as small as one likes and an `n` that depends on the start only. -/
theorem exists_escape {B : E →L[ℝ] E} {ρ σ K M C R : ℝ} (hρ : 1 < ρ) (hσ0 : 0 < σ)
    (hσ : σ < ρ ^ 2) (hB : ∀ n, ‖B ^ n‖ ≤ K * σ ^ n)
    (hu : ∀ n, ∃ u, ρ ^ n ≤ ‖(B ^ n) u‖ ∧ ∀ k, ‖(B ^ k) u‖ ≤ M * ρ ^ k) (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ ε > 0, ∀ δ > 0, ∃ u, ‖u‖ < δ ∧ ∃ n : ℕ, ∀ y : ℕ → E, y 0 = u →
      (∀ k < n, ‖y k‖ ≤ R → ‖y (k + 1) - B (y k)‖ ≤ C * ‖y k‖ ^ 2) → ∃ k ≤ n, ε ≤ ‖y k‖ := by
  have hK : 0 < K := by
    obtain ⟨u, hu, -⟩ := hu 0
    have h0 := hB 0
    have : 0 < ‖B ^ 0‖ := by
      rw [norm_pos_iff]
      intro h
      rw [h] at hu
      norm_num at hu
    simp only [pow_zero, mul_one] at h0 this
    linarith
  have hM : 1 ≤ M := by
    obtain ⟨u, hu, hu'⟩ := hu 0
    simpa using hu.trans (hu' 0)
  have hgap : 0 < ρ ^ 2 - σ := sub_pos.mpr hσ
  set D := 4 * K * C * M ^ 2 / (ρ ^ 2 - σ)
  have hD : 0 ≤ D := by positivity
  -- The size `η` that the linear part reaches.
  set η := min (R / (2 * M)) (1 / (2 * (D + 1)))
  have hη : 0 < η := by positivity
  have hηR : 2 * M * η ≤ R := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_left (R / (2 * M)) (1 / (2 * (D + 1))))
    linarith
  have hηD : D * η ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (R / (2 * M)) (1 / (2 * (D + 1))))
    nlinarith
  refine ⟨η / 2, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M * η / δ < ρ ^ n := pow_unbounded_of_one_lt _ hρ
  have hρn : 0 < ρ ^ n := by positivity
  obtain ⟨u, hun, huk⟩ := hu n
  set d := η / ρ ^ n
  have hd : 0 < d := by positivity
  have hdn : d * ρ ^ n = η := div_mul_cancel₀ _ hρn.ne'
  refine ⟨d • u, ?_, n, fun y hy0 hy ↦ ⟨n, le_rfl, ?_⟩⟩
  · have h0 := huk 0
    simp only [pow_zero, mul_one] at h0
    change ‖u‖ ≤ M at h0
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    calc d * ‖u‖ ≤ d * M := by gcongr
      _ < δ := by
        rw [div_lt_iff₀ hδ] at hn
        rw [show d * M = M * η / ρ ^ n by simp only [d]; ring, div_lt_iff₀ hρn]
        linarith
  -- The error against the linear part.
  have hdk : ∀ k ≤ n, d * ρ ^ k ≤ η := fun k hk ↦ by
    rw [← hdn]
    gcongr
    exact hρ.le
  have hsum : ∀ k, y k = d • (B ^ k) u +
      ∑ j ∈ range k, (B ^ (k - 1 - j)) (y (j + 1) - B (y j)) := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
        rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
        have h1 : B (y k) = d • (B ^ (k + 1)) u +
            ∑ j ∈ range k, (B ^ (k - j)) (y (j + 1) - B (y j)) := by
          conv_lhs => rw [ih]
          rw [map_add, map_smul, map_sum, pow_succ']
          congr 1
          refine sum_congr rfl fun j hj ↦ ?_
          have hj := Finset.mem_range.mp hj
          rw [show k - j = k - 1 - j + 1 by omega, pow_succ']
          rfl
        rw [← add_assoc, ← h1]
        simp
  have herr : ∀ k ≤ n, (∀ j < k, ‖y j‖ ≤ 2 * M * (d * ρ ^ j)) →
      ‖y k - d • (B ^ k) u‖ ≤ d * ρ ^ k / 2 := by
    intro k hk hsmall
    have hterm : ∀ j ∈ range k, ‖(B ^ (k - 1 - j)) (y (j + 1) - B (y j))‖ ≤
        4 * K * C * M ^ 2 * d ^ 2 * ((ρ ^ 2) ^ j * σ ^ (k - 1 - j)) := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      have h1 := hsmall j hj
      have h2 : ‖y j‖ ≤ R := by
        refine h1.trans (le_trans ?_ hηR)
        gcongr
        exact hdk j (hj.le.trans hk)
      calc ‖(B ^ (k - 1 - j)) (y (j + 1) - B (y j))‖
          ≤ ‖B ^ (k - 1 - j)‖ * ‖y (j + 1) - B (y j)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * σ ^ (k - 1 - j)) * (C * (2 * M * (d * ρ ^ j)) ^ 2) := by
            gcongr
            · exact hB _
            · exact (hy j (hj.trans_le hk) h2).trans (by gcongr)
        _ = _ := by ring
    have hgeom := geom_sum₂_mul (ρ ^ 2) σ k
    calc ‖y k - d • (B ^ k) u‖
        = ‖∑ j ∈ range k, (B ^ (k - 1 - j)) (y (j + 1) - B (y j))‖ := by
          conv_lhs => rw [hsum k, add_sub_cancel_left]
      _ ≤ ∑ j ∈ range k, 4 * K * C * M ^ 2 * d ^ 2 * ((ρ ^ 2) ^ j * σ ^ (k - 1 - j)) :=
          norm_sum_le_of_le _ hterm
      _ = D * d ^ 2 * ((ρ ^ 2) ^ k - σ ^ k) := by
          rw [← mul_sum, ← hgeom]
          simp only [D]
          field_simp
      _ ≤ D * d ^ 2 * (ρ ^ 2) ^ k := by
          gcongr
          linarith [pow_pos hσ0 k]
      _ = D * (d * ρ ^ k) * (d * ρ ^ k) := by ring
      _ ≤ D * η * (d * ρ ^ k) := by gcongr; exact hdk k hk
      _ ≤ 1 / 2 * (d * ρ ^ k) := by gcongr
      _ = _ := by ring
  have hlinear : ∀ k, ‖d • (B ^ k) u‖ ≤ M * (d * ρ ^ k) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg hd.le]
    calc d * ‖(B ^ k) u‖ ≤ d * (M * ρ ^ k) := by gcongr; exact huk k
      _ = _ := by ring
  have hall : ∀ k ≤ n, ‖y k‖ ≤ 2 * M * (d * ρ ^ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro hk
        have h1 := herr k hk fun j hj ↦ ih j hj (hj.le.trans hk)
        have h2 := norm_add_le (y k - d • (B ^ k) u) (d • (B ^ k) u)
        rw [sub_add_cancel] at h2
        have h3 : 0 < d * ρ ^ k := by positivity
        nlinarith [hlinear k]
  have h1 := herr n le_rfl fun j hj ↦ hall j hj.le
  have h2 := norm_sub_norm_le (d • (B ^ n) u) (y n)
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hd.le] at h2
  have h3 : d * ρ ^ n ≤ d * ‖(B ^ n) u‖ := by gcongr
  linarith

/-! ## Matrices -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear maps of `κ → ℝ` tend to `0` when their values at every vector do. -/
theorem tendsto_zero_of_apply {κ α : Type*} [Finite κ] {l : Filter α}
    {B : α → (κ → ℝ) →L[ℝ] κ → ℝ} (h : ∀ v, Tendsto (fun t ↦ B t v) l (𝓝 0)) :
    Tendsto B l (𝓝 0) := by
  have := Fintype.ofFinite κ
  obtain ⟨C, hC, hbound⟩ := (Pi.basisFun ℝ κ).exists_opNorm_le (F := κ → ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall := (Filter.eventually_all (l := l) (p := fun i t ↦
    ‖B t (Pi.basisFun ℝ κ i)‖ < ε / (2 * C))).mpr fun i ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp (h _)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hall] with t ht
  rw [dist_zero_right]
  calc _ ≤ C * (ε / (2 * C)) := hbound (by positivity) fun i ↦ (ht i).le
    _ < ε := by field_simp; norm_num

/-- The powers of a matrix whose eigenvalues have absolute value less than `1` tend to `0`. -/
theorem tendsto_pow_zero {A : Matrix ι ι ℝ}
    (h : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) :
    Tendsto (fun n ↦ A.mulVecLin.toContinuousLinearMap ^ n) atTop (𝓝 0) :=
  tendsto_zero_of_apply fun _ ↦
    (CAS.Polynomial.forall_spectrum_norm_lt_one_iff_forall_tendsto A).mp h _ fun m ↦ by
      rw [pow_succ']; rfl

/-- The eigenvalues of `c A` are the products with `c` of those of `A`. -/
theorem mem_spectrum_smul {A : Matrix ι ι ℝ} {c : ℝ} (hc : c ≠ 0) {μ : ℂ}
    (h : μ ∈ spectrum ℂ ((c • A).map Complex.ofRealHom)) :
    ∃ ν ∈ spectrum ℂ (A.map Complex.ofRealHom), μ = c * ν := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have h1 : (c • A).map Complex.ofRealHom = Units.mk0 (c : ℂ) hc' • A.map Complex.ofRealHom := by
    ext i j
    simp [Units.smul_def]
  rw [h1, spectrum.unit_smul_eq_smul] at h
  obtain ⟨ν, hν, rfl⟩ := h
  exact ⟨ν, hν, rfl⟩

omit [DecidableEq ι] in
/-- Vectors on which the powers of a linear map `B` grow like those of the complex number `ν`,
from an eigenvector `v`: for each `n` a multiple of `v` whose real part has a norm that is exactly
`‖ν‖ⁿ` times a constant after `n` steps. -/
theorem exists_growth {B : (ι → ℝ) →L[ℝ] ι → ℝ} {ν : ℂ} (hν : ν ≠ 0) {v : ι → ℂ} (hv : v ≠ 0)
    (h : ∀ c : ℂ, (B fun i ↦ (c * v i).re) = fun i ↦ (ν * (c * v i)).re) :
    ∃ M, ∀ n : ℕ, ∃ u, ‖ν‖ ^ n ≤ ‖(B ^ n) u‖ ∧ ∀ k, ‖(B ^ k) u‖ ≤ M * ‖ν‖ ^ k := by
  have hpow : ∀ (c : ℂ) (k : ℕ), ((B ^ k) fun i ↦ (c * v i).re) =
      fun i ↦ (ν ^ k * (c * v i)).re := by
    intro c k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ']
        change B ((B ^ k) _) = _
        rw [ih]
        simpa [mul_assoc, pow_succ', mul_left_comm] using h (ν ^ k * c)
  -- A multiple of `v` whose real part is not zero.
  obtain ⟨c₀, hc₀, hre⟩ : ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ (fun i ↦ (c₀ * v i).re) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    by_cases h0 : (v i).re = 0
    · refine ⟨Complex.I, by simp, fun h1 ↦ hi ?_⟩
      have h1 := congrFun h1 i
      apply Complex.ext
      · simpa using h0
      · simpa using h1
    · exact ⟨1, by simp, fun h1 ↦ h0 (by simpa using congrFun h1 i)⟩
  set m := ‖fun i ↦ (c₀ * v i).re‖
  have hm : 0 < m := norm_pos_iff.mpr hre
  have hν' : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  refine ⟨‖v‖ / m, fun n ↦ ⟨m⁻¹ • fun i ↦ (c₀ * (‖ν‖ / ν) ^ n * v i).re, ?_, fun k ↦ ?_⟩⟩
  · rw [map_smul, hpow, norm_smul, norm_inv, Real.norm_of_nonneg hm.le]
    have : (fun i ↦ (ν ^ n * (c₀ * (‖ν‖ / ν) ^ n * v i)).re) =
        ‖ν‖ ^ n • fun i ↦ (c₀ * v i).re := by
      funext i
      rw [show ν ^ n * (c₀ * (‖ν‖ / ν) ^ n * v i) = ((‖ν‖ ^ n : ℝ) : ℂ) * (c₀ * v i) by
        push_cast; rw [div_pow]; field_simp, Complex.re_ofReal_mul]
      rfl
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by rw [mul_left_comm, inv_mul_cancel₀ hm.ne', mul_one])
  · rw [map_smul, hpow, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, div_mul_eq_mul_div,
      inv_mul_le_iff₀ hm, mul_div_cancel₀ _ hm.ne']
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hc₀, norm_pow, norm_pow, norm_div, Complex.norm_real,
      norm_norm, div_self hν'.ne', one_pow, one_mul, one_mul, mul_comm]
    gcongr
    exact norm_le_pi_norm v i

/-- A map that is twice continuously differentiable at `a` differs from its linear part there by
`O(‖x - a‖²)`. -/
theorem exists_quadratic_remainder {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {A : F →L[ℝ] G} {a : F}
    (hf : ContDiffAt ℝ 2 f a) (hA : HasFDerivAt f A a) :
    ∃ C ≥ 0, ∃ R > 0, ∀ x, ‖x - a‖ ≤ R → ‖f x - f a - A (x - a)‖ ≤ C * ‖x - a‖ ^ 2 := by
  obtain ⟨C, s, hs, hlip⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hdiff)
  refine ⟨C, C.coe_nonneg, R / 2, by positivity, fun x hx ↦ ?_⟩
  have hsub : Metric.closedBall a ‖x - a‖ ⊆ Metric.ball a R :=
    Metric.closedBall_subset_ball (by linarith)
  have hbound : ∀ z ∈ Metric.closedBall a ‖x - a‖, ‖fderiv ℝ f z - A‖ ≤ C * ‖x - a‖ := by
    intro z hz
    rw [← hA.fderiv]
    have h1 := hlip.norm_sub_le (hball (hsub hz)).1 (mem_of_mem_nhds hs)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h1.trans (by gcongr)
  have h := (convex_closedBall a ‖x - a‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (𝕜 := ℝ) (f := f) (f' := fderiv ℝ f) (φ := A)
    (fun z hz ↦ (hball (hsub hz)).2.hasFDerivAt.hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg _)) (Metric.mem_closedBall.mpr (dist_eq_norm x a).le)
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **A fixed point is stable when every eigenvalue of the derivative lies in the open unit
disc.** The map only has to be differentiable at the point. -/
theorem StableFixedPoint.of_spectrum {f : (ι → ℝ) → ι → ℝ} {a : ι → ℝ} {A : Matrix ι ι ℝ}
    (ha : f a = a) (hf : HasFDerivAt f A.mulVecLin.toContinuousLinearMap a)
    (h : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) : StableFixedPoint f a :=
  .of_hasFDerivAt hf ha (tendsto_pow_zero h)

/-- An eigenvalue `μ` of `A` for which no eigenvalue has a larger value of `g`. -/
theorem exists_max_spectrum {A : Matrix ι ι ℝ} (g : ℂ → ℝ) {μ₀ : ℂ}
    (h : μ₀ ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), g μ₀ ≤ g μ ∧
      ∀ ν ∈ spectrum ℂ (A.map Complex.ofRealHom), g ν ≤ g μ := by
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ g (Matrix.finite_spectrum _) ⟨μ₀, h⟩
  exact ⟨μ, hμ, hmax _ h, hmax⟩

/-- **A fixed point is unstable when some eigenvalue of the derivative lies outside the closed unit
disc**, for a map that is twice continuously differentiable at the point. -/
theorem UnstableFixedPoint.of_spectrum {f : (ι → ℝ) → ι → ℝ} {a : ι → ℝ} {A : Matrix ι ι ℝ}
    (ha : f a = a) (hf : ContDiffAt ℝ 2 f a)
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap a)
    (h : ∃ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 1 < ‖μ‖) : UnstableFixedPoint f a := by
  obtain ⟨μ₀, hμ₀, hlt⟩ := h
  obtain ⟨μ, hμ, hle, hmax⟩ := exists_max_spectrum (‖·‖) hμ₀
  have hρ : 1 < ‖μ‖ := hlt.trans_le hle
  obtain ⟨v, hv, hvA⟩ := CAS.Polynomial.exists_eigenvector hμ
  obtain ⟨M, hu⟩ := exists_growth (B := A.mulVecLin.toContinuousLinearMap) (ν := μ)
    (norm_pos_iff.mp (by linarith)) hv hvA
  obtain ⟨C, hC, R, hR, hrem⟩ := exists_quadratic_remainder hf hA
  -- The powers of `A` are `O(σⁿ)`, since those of `σ⁻¹ A` tend to `0`.
  set σ := (‖μ‖ + ‖μ‖ ^ 2) / 2
  have hσ0 : 0 < σ := by positivity
  have hσ1 : ‖μ‖ < σ := by simp only [σ]; nlinarith
  have hσ2 : σ < ‖μ‖ ^ 2 := by simp only [σ]; nlinarith
  have htend := tendsto_pow_zero (A := σ⁻¹ • A) fun ν hν ↦ by
    obtain ⟨ν', hν', rfl⟩ := mem_spectrum_smul (inv_ne_zero hσ0.ne') hν
    rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hσ0.le, inv_mul_lt_iff₀ hσ0,
      mul_one]
    exact (hmax ν' hν').trans_lt hσ1
  obtain ⟨K, hK⟩ := htend.norm.bddAbove_range
  have hB : ∀ n, ‖A.mulVecLin.toContinuousLinearMap ^ n‖ ≤ K * σ ^ n := fun n ↦ by
    have h1 := hK ⟨n, rfl⟩
    have h2 : (σ⁻¹ • A).mulVecLin.toContinuousLinearMap =
        σ⁻¹ • A.mulVecLin.toContinuousLinearMap := by
      ext x i
      simp
    simp only [h2, smul_pow, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hσ0.le] at h1
    rwa [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm] at h1
  obtain ⟨ε, hε, hesc⟩ := exists_escape hρ hσ0 hσ2 hB hu hC hR
  refine ⟨ha, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨u, huδ, n, hn⟩ := hesc δ hδ
  obtain ⟨k, -, hk⟩ := hn (fun k ↦ f^[k] (a + u) - a) (by simp) fun k _ hk ↦ by
    have h1 := hrem _ hk
    rwa [ha, ← Function.iterate_succ_apply' f] at h1
  exact ⟨a + u, by simpa using huδ, k, hk⟩

end Matrix

end CAS.Dynamics
