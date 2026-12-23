/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Error bounds from residuals

Let `f : E → F` be a map between normed spaces and `R : F → E` an additive map, usually an
approximate inverse of `f` or of its derivative. If the preconditioned map `x ↦ x - R (f x)` is
Lipschitz with a constant `q < 1` on a set `s`, then the residual controls the error on `s`:

`‖x - y‖ ≤ ‖R (f x - f y)‖ / (1 - q)` for all `x, y ∈ s`.

With `f y = b` this bounds the distance from an approximate solution `x` to an exact solution `y`
of `f y = b` by its residual `f x - b`. Nothing else is needed: `f` need not be linear or
differentiable, `R` need not be invertible, and the spaces need not be complete.

## Main results

* `norm_sub_le`: the bound above, for every `f`, `R` and `s`.
* `existsUnique_zero`: in a complete space, if the set is a closed ball around `c`, `R` is injective
  and `‖R (f c)‖ + q r ≤ r`, then `f` has exactly one zero in the ball.
* `lipschitzOnWith_of_hasFDerivWithinAt`: the Lipschitz hypothesis for a differentiable `f` on a
  convex set, from `‖1 - R f'(x)‖ ≤ q`.
* `norm_sub_le_of_linear`: for a linear `f = A` with `‖x - R (A x)‖ ≤ q ‖x‖`, the bound on the whole
  space. With `y` and `x` both solutions of `A x = b` it gives `x = y`.
* `injective_of_comp`: in finite and equal dimensions, `‖1 - R A‖ < 1` makes `R` injective.
* `norm_rightInverse_sub_le`, `norm_rightInverse_le`: in a normed ring, `‖1 - r a‖ ≤ q < 1` and
  `a b = 1` give `‖b - r‖ ≤ q ‖r‖ / (1 - q)` and `‖b‖ ≤ ‖r‖ / (1 - q)`.

## Implementation notes

The bound is the triangle inequality for `x - y = (g x - g y) + R (f x - f y)` with
`g x = x - R (f x)`. Existence is Banach's fixed-point theorem on the closed ball
(`ContractingWith.exists_fixedPoint'`), which `g` maps to itself. The derivative form is Mathlib's
mean value inequality `Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le`. The matrix forms are in
`CAS/Continuum/MatrixVerification.lean` and `CAS/Continuum/MatrixVerification/RowSum.lean`, and the
certificates for zeros of systems in `CAS/Continuum/Krawczyk/`.

## References

* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>. Section 10
  for the linear bound with an approximate inverse, Section 13 for nonlinear systems.
* R. Krawczyk, "Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken",
  *Computing* 4 (1969), pp. 187-201, <https://doi.org/10.1007/BF02234767>. The preconditioned map
  `x ↦ x - R (f x)`.
-/

@[expose] public section

namespace CAS.Analysis.Stability

open Metric Set
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section Nonlinear

variable {G : Type*} [FunLike G F E] [AddMonoidHomClass G F E]
variable {R : G} {f : E → F} {s : Set E} {q : ℝ≥0}

/-- **A residual bounds the error.** If `x ↦ x - R (f x)` is `q`-Lipschitz on `s` with `q < 1`,
then `‖x - y‖ ≤ ‖R (f x - f y)‖ / (1 - q)` for all `x, y ∈ s`. -/
theorem norm_sub_le (hq : q < 1) (h : LipschitzOnWith q (fun x ↦ x - R (f x)) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) : ‖x - y‖ ≤ ‖R (f x - f y)‖ / (1 - q) := by
  have hq' : (0 : ℝ) < 1 - q := sub_pos.mpr (by exact_mod_cast hq)
  have hlip := h.dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm,
    show x - R (f x) - (y - R (f y)) = x - y - R (f x - f y) by rw [map_sub]; abel] at hlip
  rw [le_div_iff₀ hq']
  linarith [norm_sub_norm_le (x - y) (R (f x - f y))]

/-- **Existence and uniqueness from a residual.** Let `x ↦ x - R (f x)` be `q`-Lipschitz with
`q < 1` on the closed ball of radius `r` around `c`, in a complete space, and let `R` be injective.
If `‖R (f c)‖ + q r ≤ r`, then `f` has exactly one zero in this ball. By `norm_sub_le` the zero lies
within `‖R (f c)‖ / (1 - q)` of `c`. -/
theorem existsUnique_zero [CompleteSpace E] (hR : Function.Injective R) (hq : q < 1) {c : E} {r : ℝ}
    (h : LipschitzOnWith q (fun x ↦ x - R (f x)) (closedBall c r))
    (hc : ‖R (f c)‖ + q * r ≤ r) : ∃! x, x ∈ closedBall c r ∧ f x = 0 := by
  have hq' : (0 : ℝ) < 1 - q := sub_pos.mpr (by exact_mod_cast hq)
  have hr : 0 ≤ r := by nlinarith [norm_nonneg (R (f c))]
  have hmem : c ∈ closedBall c r := mem_closedBall_self hr
  have hmaps : MapsTo (fun x ↦ x - R (f x)) (closedBall c r) (closedBall c r) := fun x hx ↦ by
    have hlip := h.dist_le_mul x hx c hmem
    have hstep : dist (c - R (f c)) c = ‖R (f c)‖ := by simp
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle (x - R (f x)) (c - R (f c)) c,
      mul_le_mul_of_nonneg_left hx q.coe_nonneg]
  obtain ⟨x, hx, hfixed, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps ⟨hq, h.mapsToRestrict hmaps⟩ hmem (edist_ne_top _ _)
  have hzero : f x = 0 := hR ((sub_eq_self.mp hfixed).trans (map_zero R).symm)
  refine ⟨x, ⟨hx, hzero⟩, fun y hy ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
  simpa [hy.2, hzero] using norm_sub_le hq h hy.1 hx

end Nonlinear

section Derivative

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- On a convex set, `‖1 - R f'(x)‖ ≤ q` for the derivative `f'` of `f` makes the preconditioned map
`x ↦ x - R (f x)` Lipschitz with constant `q`: the mean value inequality. -/
theorem lipschitzOnWith_of_hasFDerivWithinAt [NormedSpace ℝ E] {f : E → F} {f' : E → E →L[𝕜] F}
    {R : F →L[𝕜] E} {s : Set E} {q : ℝ≥0} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hbound : ∀ x ∈ s, ‖ContinuousLinearMap.id 𝕜 E - R.comp (f' x)‖₊ ≤ q) :
    LipschitzOnWith q (fun x ↦ x - R (f x)) s :=
  hs.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := 𝕜)
    (fun x hx ↦ (hasFDerivWithinAt_id x s).sub (R.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx)))
    hbound

/-- In finite and equal dimensions, `‖1 - R A‖ < 1` makes `R` injective: `R A` is invertible by the
Neumann series, so `R` is surjective. -/
theorem injective_of_comp [CompleteSpace E] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (hdim : Module.finrank 𝕜 F = Module.finrank 𝕜 E) {R : F →L[𝕜] E} {A : E →L[𝕜] F}
    (h : ‖ContinuousLinearMap.id 𝕜 E - R.comp A‖ < 1) : Function.Injective R := by
  have hunit : IsUnit (R.comp A : E →L[𝕜] E) := by
    simpa using isUnit_one_sub_of_norm_lt_one (x := (1 : E →L[𝕜] E) - R.comp A) h
  have hsurj : Function.Surjective (R : F →ₗ[𝕜] E) := fun y ↦
    have ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2 y
    ⟨A x, hx⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj

end Derivative

section Linear

variable {G H : Type*} [FunLike G F E] [AddMonoidHomClass G F E] [FunLike H E F]
  [AddMonoidHomClass H E F] {R : G} {A : H} {q : ℝ≥0}

/-- **The error of an approximate solution of a linear equation.** If `‖x - R (A x)‖ ≤ q ‖x‖` for
every `x`, with `q < 1`, then `‖x - y‖ ≤ ‖R (A x - b)‖ / (1 - q)` for every `x` and every solution
`y` of `A y = b`. -/
theorem norm_sub_le_of_linear (hq : q < 1) (h : ∀ x, ‖x - R (A x)‖ ≤ q * ‖x‖) (x : E) {y : E}
    {b : F} (hy : A y = b) : ‖x - y‖ ≤ ‖R (A x - b)‖ / (1 - q) := by
  subst hy
  refine norm_sub_le (f := A) (s := univ) hq (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_)
    (mem_univ x) (mem_univ y)
  simpa [dist_eq_norm, sub_sub_sub_comm] using h (x - y)

end Linear

section Ring

variable {𝔸 : Type*} [NormedRing 𝔸] {r a b : 𝔸} {q : ℝ≥0}

/-- **The error of an approximate inverse.** If `‖1 - r a‖ ≤ q < 1` and `a b = 1`, then
`‖b - r‖ ≤ q ‖r‖ / (1 - q)`. The right side needs only the approximate inverse `r`. -/
theorem norm_rightInverse_sub_le (hq : q < 1) (h : ‖1 - r * a‖ ≤ q) (hb : a * b = 1) :
    ‖b - r‖ ≤ q * ‖r‖ / (1 - q) := by
  have hq' : (0 : ℝ) < 1 - q := sub_pos.mpr (by exact_mod_cast hq)
  have hres (x : 𝔸) : x - r * (a * x) = (1 - r * a) * x := by rw [sub_mul, one_mul, mul_assoc]
  have hbound (x : 𝔸) : ‖(1 - r * a) * x‖ ≤ q * ‖x‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [norm_sub_rev]
  refine (norm_sub_le_of_linear (R := AddMonoidHom.mulLeft r) (A := AddMonoidHom.mulLeft a) hq
    (fun x ↦ by simpa [hres] using hbound x) r hb).trans ?_
  gcongr
  rw [show AddMonoidHom.mulLeft r (AddMonoidHom.mulLeft a r - 1) = -((1 - r * a) * r) by
    simp [mul_sub, sub_mul, mul_assoc], norm_neg]
  exact hbound r

/-- If `‖1 - r a‖ ≤ q < 1` and `a b = 1`, then `‖b‖ ≤ ‖r‖ / (1 - q)`. -/
theorem norm_rightInverse_le (hq : q < 1) (h : ‖1 - r * a‖ ≤ q) (hb : a * b = 1) :
    ‖b‖ ≤ ‖r‖ / (1 - q) := by
  have hq' : (0 : ℝ) < 1 - q := sub_pos.mpr (by exact_mod_cast hq)
  calc ‖b‖ ≤ ‖r‖ + ‖b - r‖ := norm_le_norm_add_norm_sub' b r
    _ ≤ ‖r‖ + q * ‖r‖ / (1 - q) := by gcongr; exact norm_rightInverse_sub_le hq h hb
    _ = ‖r‖ / (1 - q) := by field_simp; ring

end Ring

end CAS.Analysis.Stability
