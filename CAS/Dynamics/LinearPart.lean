/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Dynamics.Equilibrium
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The linear part of a vector field given by formulas

`HasLinearPart g a p` says that the real function `g` of `n` variables is twice continuously
differentiable at `a` with the partial derivatives `p`. The rules below follow the syntax of a
formula, so that a program that walks over the formula has the proof and the partial derivatives
together. The four theorems `of_linearPart` are those of `CAS.Dynamics.FixedPoint` and
`CAS.Dynamics.Equilibrium` for a field whose components have linear parts.

## Main results

* `StableEquilibrium.of_linearPart`, `UnstableEquilibrium.of_linearPart`,
  `StableFixedPoint.of_linearPart`, `UnstableFixedPoint.of_linearPart`.
* `mem_spectrum_iff_of_mul`: the eigenvalues of a matrix as the roots of a multiple of its
  characteristic polynomial, which has no denominators.
-/

@[expose] public section

namespace CAS.Dynamics

open CAS.Polynomial

variable {ι : Type*} [Fintype ι]

/-- The function `g` is twice continuously differentiable at `a` and has the partial derivatives
`p` there. -/
structure HasLinearPart (g : (ι → ℝ) → ℝ) (a p : ι → ℝ) : Prop where
  /-- The function is smooth enough at the point. -/
  contDiffAt : ContDiffAt ℝ 2 g a
  /-- The derivative at the point. -/
  hasFDerivAt : HasFDerivAt g (∑ j, p j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) a

namespace HasLinearPart

variable {g h : (ι → ℝ) → ℝ} {a p q : ι → ℝ}

/-- A constant function has the partial derivatives `0`. -/
theorem const (c : ℝ) (a : ι → ℝ) : HasLinearPart (fun _ ↦ c) a fun _ ↦ 0 :=
  ⟨contDiffAt_const, by simpa using hasFDerivAt_const c a⟩

/-- The coordinate `v i` has the partial derivative `1` in the direction `i` and `0` in the others.
-/
theorem coordinate [DecidableEq ι] (i : ι) (a : ι → ℝ) :
    HasLinearPart (fun v ↦ v i) a fun j ↦ if j = i then 1 else 0 :=
  ⟨by fun_prop, by
    simpa using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) i a⟩

/-- The partial derivatives of a sum are the sums of those of the summands. -/
theorem add (hg : HasLinearPart g a p) (hh : HasLinearPart h a q) :
    HasLinearPart (fun v ↦ g v + h v) a fun j ↦ p j + q j :=
  ⟨hg.contDiffAt.add hh.contDiffAt,
    (hg.hasFDerivAt.add hh.hasFDerivAt).congr_fderiv (by simp [add_smul, Finset.sum_add_distrib])⟩

/-- The rule for a function of one variable after `g`. -/
theorem comp {φ : ℝ → ℝ} {d : ℝ} (hφ : ContDiffAt ℝ 2 φ (g a)) (hd : HasDerivAt φ d (g a))
    (hg : HasLinearPart g a p) : HasLinearPart (fun v ↦ φ (g v)) a fun j ↦ d * p j :=
  ⟨hφ.comp a hg.contDiffAt, (hd.comp_hasFDerivAt a hg.hasFDerivAt).congr_fderiv
    (by simp [mul_smul, Finset.smul_sum])⟩

/-- The partial derivatives of `-g` are the opposites of those of `g`. -/
theorem neg (hg : HasLinearPart g a p) : HasLinearPart (fun v ↦ -g v) a fun j ↦ -p j := by
  simpa using hg.comp contDiff_neg.contDiffAt (hasDerivAt_neg (g a))

/-- The partial derivatives of a difference are the differences of those of the two functions. -/
theorem sub (hg : HasLinearPart g a p) (hh : HasLinearPart h a q) :
    HasLinearPart (fun v ↦ g v - h v) a fun j ↦ p j - q j := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

/-- The product rule. -/
theorem mul (hg : HasLinearPart g a p) (hh : HasLinearPart h a q) :
    HasLinearPart (fun v ↦ g v * h v) a fun j ↦ g a * q j + h a * p j :=
  ⟨hg.contDiffAt.mul hh.contDiffAt, (hg.hasFDerivAt.mul hh.hasFDerivAt).congr_fderiv
    (by simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum])⟩

/-- The rule for a power with a fixed natural exponent. -/
theorem pow (hg : HasLinearPart g a p) (k : ℕ) :
    HasLinearPart (fun v ↦ g v ^ k) a fun j ↦ k * g a ^ (k - 1) * p j :=
  hg.comp (contDiff_id.pow k).contDiffAt (hasDerivAt_pow k (g a))

/-- The rule for the reciprocal of a function that is not `0` at `a`. -/
theorem inv (hg : HasLinearPart g a p) (h0 : g a ≠ 0) :
    HasLinearPart (fun v ↦ (g v)⁻¹) a fun j ↦ -(g a ^ 2)⁻¹ * p j :=
  hg.comp (contDiffAt_inv ℝ h0) (hasDerivAt_inv h0)

/-- The quotient rule, for a denominator that is not `0` at `a`. -/
theorem div (hg : HasLinearPart g a p) (hh : HasLinearPart h a q) (h0 : h a ≠ 0) :
    HasLinearPart (fun v ↦ g v / h v) a fun j ↦ (p j * h a - g a * q j) / h a ^ 2 := by
  have key : (fun j ↦ (p j * h a - g a * q j) / h a ^ 2) =
      fun j ↦ g a * (-(h a ^ 2)⁻¹ * q j) + (h a)⁻¹ * p j := by
    funext j; field_simp; ring
  rw [key]
  simpa [div_eq_mul_inv] using hg.mul (hh.inv h0)

/-- The chain rule for the sine. -/
theorem sin (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.sin (g v)) a fun j ↦ Real.cos (g a) * p j :=
  hg.comp Real.contDiff_sin.contDiffAt (Real.hasDerivAt_sin _)

/-- The chain rule for the cosine. -/
theorem cos (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.cos (g v)) a fun j ↦ -Real.sin (g a) * p j :=
  hg.comp Real.contDiff_cos.contDiffAt (Real.hasDerivAt_cos _)

/-- The chain rule for the tangent, at a value where the cosine is not `0`. -/
theorem tan (hg : HasLinearPart g a p) (h0 : Real.cos (g a) ≠ 0) :
    HasLinearPart (fun v ↦ Real.tan (g v)) a fun j ↦ 1 / Real.cos (g a) ^ 2 * p j :=
  hg.comp (Real.contDiffAt_tan.mpr h0) (Real.hasDerivAt_tan h0)

/-- The chain rule for the exponential function. -/
theorem exp (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.exp (g v)) a fun j ↦ Real.exp (g a) * p j :=
  hg.comp Real.contDiff_exp.contDiffAt (Real.hasDerivAt_exp _)

/-- The chain rule for the logarithm, at a value that is not `0`. -/
theorem log (hg : HasLinearPart g a p) (h0 : g a ≠ 0) :
    HasLinearPart (fun v ↦ Real.log (g v)) a fun j ↦ (g a)⁻¹ * p j :=
  hg.comp (Real.contDiffAt_log.mpr h0) (Real.hasDerivAt_log h0)

/-- The chain rule for the square root, at a value that is not `0`. At a negative value the root is
`0` near the point, and so is the rule. -/
theorem sqrt (hg : HasLinearPart g a p) (h0 : g a ≠ 0) :
    HasLinearPart (fun v ↦ √(g v)) a fun j ↦ 1 / (2 * √(g a)) * p j :=
  hg.comp (Real.contDiffAt_sqrt h0) (Real.hasDerivAt_sqrt h0)

/-- The chain rule for the arctangent. -/
theorem arctan (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.arctan (g v)) a fun j ↦ 1 / (1 + g a ^ 2) * p j :=
  hg.comp Real.contDiff_arctan.contDiffAt (Real.hasDerivAt_arctan _)

/-- The chain rule for the hyperbolic sine. -/
theorem sinh (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.sinh (g v)) a fun j ↦ Real.cosh (g a) * p j :=
  hg.comp Real.contDiff_sinh.contDiffAt (Real.hasDerivAt_sinh _)

/-- The chain rule for the hyperbolic cosine. -/
theorem cosh (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.cosh (g v)) a fun j ↦ Real.sinh (g a) * p j :=
  hg.comp Real.contDiff_cosh.contDiffAt (Real.hasDerivAt_cosh _)

/-- The chain rule for the hyperbolic tangent. -/
theorem tanh (hg : HasLinearPart g a p) :
    HasLinearPart (fun v ↦ Real.tanh (g v)) a fun j ↦ 1 / Real.cosh (g a) ^ 2 * p j := by
  have h := hg.sinh.div hg.cosh (Real.cosh_pos _).ne'
  have key : (fun j ↦ 1 / Real.cosh (g a) ^ 2 * p j) = fun j ↦
      (Real.cosh (g a) * p j * Real.cosh (g a) - Real.sinh (g a) * (Real.sinh (g a) * p j)) /
        Real.cosh (g a) ^ 2 := by
    funext j
    rw [← Real.cosh_sq_sub_sinh_sq (g a)]
    ring
  rw [key]
  simpa only [Real.tanh_eq_sinh_div_cosh] using h

/-- A real power with a constant exponent, at a point with a positive base. -/
theorem rpow (hg : HasLinearPart g a p) (c : ℝ) (h0 : 0 < g a) :
    HasLinearPart (fun v ↦ g v ^ c) a fun j ↦ c * g a ^ (c - 1) * p j :=
  hg.comp (φ := (· ^ c)) (Real.contDiffAt_rpow_const_of_ne h0.ne')
    (Real.hasDerivAt_rpow_const (.inl h0.ne'))

/-- The partial derivatives `p` may be replaced by equal numbers `q`. -/
theorem congr (hg : HasLinearPart g a p) (h : ∀ j, p j = q j) : HasLinearPart g a q :=
  funext h ▸ hg

end HasLinearPart

variable {F : (ι → ℝ) → ι → ℝ} {a : ι → ℝ} {J : Matrix ι ι ℝ}

/-- A map whose components are twice continuously differentiable at `a` is so itself. -/
theorem contDiffAt_of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i)) :
    ContDiffAt ℝ 2 F a :=
  contDiffAt_pi.mpr fun i ↦ (h i).contDiffAt

/-- The derivative of `F` at `a` is the multiplication by the matrix `J`, whose rows are the partial
derivatives of the components. -/
theorem hasFDerivAt_of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i)) :
    HasFDerivAt F J.mulVecLin.toContinuousLinearMap a := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have key : (ContinuousLinearMap.proj i).comp J.mulVecLin.toContinuousLinearMap =
      ∑ j, J i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j := by
    ext v
    simp [Matrix.mulVec, dotProduct]
  rw [key]
  exact (h i).hasFDerivAt

variable [DecidableEq ι]

/-- An equilibrium is stable when every eigenvalue of the matrix of the partial derivatives has
negative real part. -/
theorem StableEquilibrium.of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i))
    (h0 : ∀ i, F a i = 0) (hJ : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), μ.re < 0) :
    StableEquilibrium F a :=
  .of_spectrum (funext h0) ((contDiffAt_of_linearPart h).of_le (by norm_num))
    (hasFDerivAt_of_linearPart h) hJ

/-- An equilibrium is unstable when some eigenvalue of the matrix of the partial derivatives has
positive real part. -/
theorem UnstableEquilibrium.of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i))
    (h0 : ∀ i, F a i = 0) (hJ : ∃ μ, μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ∧ 0 < μ.re) :
    UnstableEquilibrium F a :=
  .of_spectrum (funext h0) (contDiffAt_of_linearPart h) (hasFDerivAt_of_linearPart h) hJ

/-- A fixed point is stable when every eigenvalue of the matrix of the partial derivatives has
absolute value less than `1`. -/
theorem StableFixedPoint.of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i))
    (h0 : ∀ i, F a i = a i) (hJ : ∀ μ ∈ spectrum ℂ (J.map Complex.ofRealHom), ‖μ‖ < 1) :
    StableFixedPoint F a :=
  .of_spectrum (funext h0) (hasFDerivAt_of_linearPart h) hJ

/-- A fixed point is unstable when some eigenvalue of the matrix of the partial derivatives has
absolute value greater than `1`. -/
theorem UnstableFixedPoint.of_linearPart (h : ∀ i, HasLinearPart (fun v ↦ F v i) a (J i))
    (h0 : ∀ i, F a i = a i) (hJ : ∃ μ, μ ∈ spectrum ℂ (J.map Complex.ofRealHom) ∧ 1 < ‖μ‖) :
    UnstableFixedPoint F a :=
  .of_spectrum (funext h0) (contDiffAt_of_linearPart h) (hasFDerivAt_of_linearPart h) hJ

/-! ## The eigenvalues as roots of a multiple of the characteristic polynomial -/

/-- Multiplying all coefficients by `c` multiplies the value of the polynomial by `c`. -/
theorem descEval_map_mul (c : ℝ) (l : List ℝ) (s : ℂ) :
    descEval (l.map (c * ·)) s = c * descEval l s := by
  induction l with
  | nil => simp [descEval]
  | cons a l ih =>
      rw [List.map_cons, descEval, descEval, ih, List.length_map]
      push_cast; ring

/-- The eigenvalues `μ` of `J` are the roots of the polynomial with the coefficients `L`, which is
`c` times the characteristic polynomial. -/
theorem mem_spectrum_iff_of_mul {M J : Matrix ι ι ℝ} {c : ℝ} {l L : List ℝ} (hc : c ≠ 0)
    (hJ : ∀ i j, M i j = J i j) (hM : M.charpoly = ofDescList l) (hL : l.map (c * ·) = L) (μ : ℂ) :
    descEval L μ = 0 ↔ μ ∈ spectrum ℂ (J.map Complex.ofRealHom) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [← hL, descEval_map_mul, mul_eq_zero, or_iff_right hc', ← mem_spectrum_iff_descEval hM,
    show M = J from Matrix.ext hJ]

/-- A property of all roots, for the eigenvalues that are these roots. -/
theorem forall_of_forall_root {p q P : ℂ → Prop} (h : ∀ μ, p μ ↔ q μ) (hp : ∀ s, p s → P s) :
    ∀ μ, q μ → P μ := fun μ hμ ↦ hp μ ((h μ).mpr hμ)

/-- A property of some root, for the eigenvalues that are these roots. -/
theorem exists_of_exists_root {p q P : ℂ → Prop} (h : ∀ μ, p μ ↔ q μ) (hp : ∃ s, p s ∧ P s) :
    ∃ μ, q μ ∧ P μ := hp.imp fun μ hμ ↦ ⟨(h μ).mp hμ.1, hμ.2⟩

/-- The product of a polynomial and `s - z`, on coefficient lists with the leading coefficient
first. The number `d` is the coefficient before the first one of `l`. -/
theorem descEval_sub_mul (z : ℝ) (s : ℂ) : ∀ (d : ℝ) (l : List ℝ),
    descEval (List.zipWith (fun a b ↦ a - z * b) (l ++ [0]) (d :: l)) s =
      (s - z) * descEval l s - z * d * s ^ l.length
  | d, [] => by simp [descEval]
  | d, b :: l => by
      rw [List.cons_append, List.zipWith_cons_cons, descEval, descEval_sub_mul z s b l]
      simp [descEval]
      ring

/-- If a polynomial `m` is the product of `l` and `s - z`, then a root of `l` with a property is a
root of `m` with this property. -/
theorem exists_root_of_quotient {z : ℝ} {l m : List ℝ} {P : ℂ → Prop}
    (h : m = List.zipWith (fun a b ↦ a - z * b) (l ++ [0]) (0 :: l))
    (hl : ∃ s, descEval l s = 0 ∧ P s) : ∃ s, descEval m s = 0 ∧ P s :=
  hl.imp fun s hs ↦ ⟨by simp [h, descEval_sub_mul, hs.1], hs.2⟩

/-! ## One unknown -/

section OneUnknown

variable {f : ℝ → ℝ} {a : ℝ}

/-- The distance of two vectors of length one is that of their entries. -/
theorem norm_vec_one_sub (x y : ℝ) : ‖(![x] : Fin 1 → ℝ) - ![y]‖ = ‖x - y‖ := by
  simp [Pi.norm_def]

/-- A curve in the vectors of length one solves the system of the single equation `x' = f x` on `s`
exactly when its entry solves the equation there. -/
theorem isIntegralCurveOn_vec_one {x : ℝ → Fin 1 → ℝ} {s : Set ℝ} :
    IsIntegralCurveOn x (fun _ v ↦ ![f (v 0)]) s ↔
      IsIntegralCurveOn (fun t ↦ x t 0) (fun _ ↦ f) s := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi]
  simp

/-- The iterates of `f` on the vectors of length one are those of `f` on the entry. -/
theorem iterate_vec_one (n : ℕ) (x : ℝ) :
    (fun v : Fin 1 → ℝ ↦ ![f (v 0)])^[n] ![x] = ![f^[n] x] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]; rfl

/-- If `![a]` is a stable equilibrium of the system of the single equation `x' = f x`, then `a` is
one of the equation. -/
theorem StableEquilibrium.of_vec_one
    (h : StableEquilibrium (fun v : Fin 1 → ℝ ↦ ![f (v 0)]) ![a]) : StableEquilibrium f a := by
  obtain ⟨h0, r, hr, C, hC, c, hc, h⟩ := h
  refine ⟨congrFun h0 0, r, hr, C, hC, c, hc, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨x, hx, hsol⟩, h⟩ := h ![x₀] (by rwa [norm_vec_one_sub])
  refine ⟨⟨fun t ↦ x t 0, by simp [hx], isIntegralCurveOn_vec_one.mp hsol⟩,
    fun T y hy hsol t ht ↦ ?_⟩
  have := h T (fun t ↦ ![y t]) (by simp [hy]) (isIntegralCurveOn_vec_one.mpr hsol) t ht
  rwa [norm_vec_one_sub, norm_vec_one_sub] at this

/-- If `![a]` is an unstable equilibrium of the system of the single equation `x' = f x`, then `a`
is one of the equation. -/
theorem UnstableEquilibrium.of_vec_one
    (h : UnstableEquilibrium (fun v : Fin 1 → ℝ ↦ ![f (v 0)]) ![a]) : UnstableEquilibrium f a := by
  obtain ⟨h0, ε, hε, h⟩ := h
  refine ⟨congrFun h0 0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨x₀, hx₀, T, h⟩ := h δ hδ
  have hx₀' : x₀ = ![x₀ 0] := by ext i; simp [Subsingleton.elim i 0]
  rw [hx₀', norm_vec_one_sub] at hx₀
  refine ⟨x₀ 0, hx₀, T, fun y hy hsol ↦ ?_⟩
  obtain ⟨t, ht, h⟩ := h (fun t ↦ ![y t]) (by rw [hx₀', ← hy]) (isIntegralCurveOn_vec_one.mpr hsol)
  exact ⟨t, ht, by rwa [norm_vec_one_sub] at h⟩

/-- If `![a]` is a stable fixed point of `f` on the vectors of length one, then `a` is one of `f`.
-/
theorem StableFixedPoint.of_vec_one
    (h : StableFixedPoint (fun v : Fin 1 → ℝ ↦ ![f (v 0)]) ![a]) : StableFixedPoint f a := by
  obtain ⟨h0, r, hr, C, hC, q, hq, h⟩ := h
  refine ⟨congrFun h0 0, r, hr, C, hC, q, hq, fun x hx n ↦ ?_⟩
  have := h ![x] (by rwa [norm_vec_one_sub]) n
  rwa [iterate_vec_one, norm_vec_one_sub, norm_vec_one_sub] at this

/-- If `![a]` is an unstable fixed point of `f` on the vectors of length one, then `a` is one of
`f`. -/
theorem UnstableFixedPoint.of_vec_one
    (h : UnstableFixedPoint (fun v : Fin 1 → ℝ ↦ ![f (v 0)]) ![a]) : UnstableFixedPoint f a := by
  obtain ⟨h0, ε, hε, h⟩ := h
  refine ⟨congrFun h0 0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨x, hx, n, h⟩ := h δ hδ
  have hx' : x = ![x 0] := by ext i; simp [Subsingleton.elim i 0]
  rw [hx', norm_vec_one_sub] at hx
  rw [hx', iterate_vec_one, norm_vec_one_sub] at h
  exact ⟨x 0, hx, n, h⟩

end OneUnknown

end CAS.Dynamics
