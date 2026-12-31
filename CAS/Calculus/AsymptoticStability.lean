/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.AlgebraicRoots
public import CAS.Calculus.LinearODEOrder
public import CAS.Calculus.LinearRecurrence
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import CAS.Polynomial.Hurwitz
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stable polynomials and the decay of solutions

A linear equation with constant real coefficients is asymptotically stable when each of its
solutions tends to `0`. For a differential equation this says that its characteristic polynomial is
Hurwitz stable, and for a recurrence that it is Schur stable. The coefficients are arbitrary real
numbers with a nonzero leading one, and no roots appear in the statements, so that the conditions
of `#cas [stable s]` and `#cas [schurStable z]` decide the behaviour of the solutions.

## Main definitions

* `descApply l φ`: the sum `∑ aᵢ φ (n - i)` for the coefficients `l = [a₀, …, aₙ]`, the leading one
  first. With `φ k = y⁽ᵏ⁾ t` it is the left side of a differential equation at `t`, and with
  `φ k = y (m + k)` that of a recurrence at `m`.

## Main results

* `hurwitzStable_iff_forall_tendsto`: the polynomial is Hurwitz stable exactly when every `Cⁿ`
  solution `y : ℝ → ℝ` of the differential equation tends to `0` at `+∞`.
* `schurStable_iff_forall_tendsto`: the polynomial is Schur stable exactly when every solution
  `y : ℕ → ℝ` of the recurrence tends to `0`.
* `forall_spectrum_re_neg_iff_forall_tendsto`, `forall_spectrum_norm_lt_one_iff_forall_tendsto`:
  the same for the systems `x' = A x` and `x (m + 1) = A x m` and the eigenvalues of `A`.

## Implementation notes

A solution of the differential equation lies in the complex span of the functions
`t ^ j * exp (μ t)` with `μ` a root (`LinearODE.pOp_eq_zero_iff`), and each of these tends to `0`
when `Re μ < 0`. For a recurrence we remove one factor `S - μ` of the operator at a time: when
`y (n + 1) - μ y n` tends to `0` and `‖μ‖ < 1`, so does `y` (`tendsto_zero_of_shift_sub`), which
also covers the root `0`. In the other direction a root outside the region gives the solutions
`Re exp (μ t)` and `Im exp (μ t)`, or `Re μⁿ` and `Im μⁿ`, which do not both tend to `0`.
A component of a solution of a system solves the equation of the characteristic polynomial, by the
Cayley-Hamilton theorem.

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, Providence, 2012,
  <https://doi.org/10.1090/gsm/140>. Section 3.2 for the stability of linear equations.
-/

@[expose] public section

namespace CAS.Polynomial

open Filter Topology Complex Finset

/-! ## The equation of a coefficient list -/

/-- The sum `∑ aᵢ φ (n - i)` for the real coefficients `l = [a₀, …, aₙ]`, the leading one first. -/
def descApply {R : Type*} [Semiring R] : List R → (ℕ → R) → R
  | [], _ => 0
  | a :: l, φ => a * φ l.length + descApply l φ

/-- The sum `descApply l φ` is `∑ cₖ φ k` over `k < N`, for the coefficients `cₖ` of the polynomial
with the coefficient list `l` and any `N` that is at least the length of `l`. -/
theorem descApply_eq_sum_coeff (l : List ℝ) (φ : ℕ → ℝ) {N : ℕ} (hN : l.length ≤ N) :
    descApply l φ = ∑ k ∈ range N, (ofDescList l).coeff k * φ k := by
  induction l with
  | nil => simp [descApply, ofDescList]
  | cons a l ih =>
      have hN' : l.length < N := by simpa using hN
      simp only [descApply, ih hN'.le, ofDescList, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, add_mul, sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul]
      rw [sum_ite_eq' (range N) l.length, ite_eq_left (mem_range.mpr hN')]

/-- At the powers of a complex number, the real part of a multiple of `descEval`. -/
theorem descApply_re (l : List ℝ) (μ w : ℂ) :
    descApply l (fun k ↦ (μ ^ k * w).re) = (descEval l μ * w).re := by
  induction l with
  | nil => simp [descApply, descEval]
  | cons a l ih => simp only [descApply, descEval, ih, add_mul, add_re, mul_assoc, re_ofReal_mul]

/-! ## The factored operators -/

/-- The polynomial `a :: l` over its complex roots: a list `ls` of `l.length` complex numbers, all
of them roots, with `coeff k = a * charC ls k`. -/
theorem exists_roots {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    ∃ ls : List ℂ, ls.length = l.length ∧ (∀ μ ∈ ls, descEval (a :: l) μ = 0) ∧
      ∀ k, ((ofDescList (a :: l)).coeff k : ℂ) = a * LinearODE.charC ls k := by
  set P := (ofDescList (a :: l)).map ofRealHom
  have hlead : P.leadingCoeff = a := by simp [P, leadingCoeff_ofDescList_cons ha]
  have hP0 : P ≠ 0 := fun h0 ↦ ha (by
    rw [h0, Polynomial.leadingCoeff_zero] at hlead; exact_mod_cast hlead.symm)
  refine ⟨P.roots.toList, ?_, fun μ hμ ↦ ?_, fun k ↦ ?_⟩
  · rw [Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    simp [P, natDegree_ofDescList_cons ha]
  · rw [← eval_map_ofDescList]
    exact (Polynomial.mem_roots hP0).mp (Multiset.mem_toList.mp hμ)
  · have h1 : ((ofDescList (a :: l)).coeff k : ℂ) = P.coeff k := by simp [P]
    rw [h1, AlgRoot.charC_eq_coeff, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
      ← hlead, ← Polynomial.coeff_C_mul, ← (IsAlgClosed.splits P).eq_prod_roots]

/-! ## Limits -/

/-- A complex function tends to `0` when the real part of each of its multiples does. -/
theorem tendsto_zero_of_re_mul {ι : Type*} {F : Filter ι} {f : ι → ℂ}
    (h : ∀ c : ℂ, Tendsto (fun i ↦ (f i * c).re) F (𝓝 0)) : Tendsto f F (𝓝 0) := by
  have h1 := (continuous_ofReal.tendsto 0).comp (h 1)
  have h2 := ((continuous_ofReal.tendsto 0).comp (h (-I))).mul_const I
  have h3 := h1.add h2
  rw [ofReal_zero, zero_mul, add_zero] at h3
  refine h3.congr fun i ↦ ?_
  apply Complex.ext <;> simp

/-- A complex sequence whose terms all have norm at least `1` does not tend to `0`. -/
theorem not_tendsto_zero_of_one_le_norm {f : ℕ → ℂ} (h : ∀ n, 1 ≤ ‖f n‖) :
    ¬ Tendsto f atTop (𝓝 0) := fun hf ↦
  absurd (ge_of_tendsto' hf.norm h) (by simp)

/-! ## Differential equations -/

/-- The function `x ^ j e ^ (μ x)` tends to `0` as `x → ∞` when `μ` has negative real part. -/
theorem tendsto_cMono_zero {μ : ℂ} (hμ : μ.re < 0) (j : ℕ) :
    Tendsto (LinearODE.cMono μ j) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop (neg_pos.mpr hμ))
  have h := h.const_mul ((-μ.re)⁻¹ ^ j)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h0 : -μ.re ≠ 0 := (neg_pos.mpr hμ).ne'
  simp only [Function.comp_apply, id, LinearODE.cMono, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg ht, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    neg_mul, neg_neg]
  rw [← neg_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]

/-- The derivatives of the real part of `t ↦ exp (μ t) * c`. -/
theorem iteratedDeriv_re_exp (μ c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (Complex.exp (μ * t) * c).re) =
      fun t : ℝ ↦ (μ ^ k * (Complex.exp (μ * t) * c)).re := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h1 : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul μ
      have h2 := reCLM.hasFDerivAt.comp_hasDerivAt t (((h1.cexp).mul_const c).const_mul (μ ^ k))
      refine h2.deriv.trans ?_
      rw [reCLM_apply]
      congr 1
      ring

/-- The polynomial with coefficients `a :: l`, `a ≠ 0`, is Hurwitz stable exactly when every
solution `y : ℝ → ℝ` of the differential equation `∑ aᵢ y⁽ⁿ⁻ⁱ⁾ = 0` of class `Cⁿ` tends to `0` at
`+∞`. Here `n = l.length`, and the coefficients are arbitrary real numbers. -/
theorem hurwitzStable_iff_forall_tendsto {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    HurwitzStable (a :: l) ↔ ∀ y : ℝ → ℝ, ContDiff ℝ l.length y →
      (∀ t, descApply (a :: l) (fun k ↦ iteratedDeriv k y t) = 0) → Tendsto y atTop (𝓝 0) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  refine ⟨fun h y hy hode ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨ls, hlen, hroot, hcoeff⟩ := exists_roots ha l
    have hz : ContDiff ℝ ls.length fun t ↦ (y t : ℂ) := by
      rw [hlen]
      exact ofRealCLM.contDiff.comp hy
    have hop : LinearODE.pOp ls (fun t ↦ (y t : ℂ)) = 0 := by
      funext t
      refine (mul_eq_zero.mp ?_).resolve_left ha'
      rw [LinearODE.pOp_eq_cLop ls hz t, LinearODE.cLop, hlen, mul_sum, ← ofReal_zero, ← hode t,
        descApply_eq_sum_coeff (a :: l) _ le_rfl, ofReal_sum, List.length_cons]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [LinearODE.iteratedDeriv_ofReal_comp, ofReal_mul, hcoeff, mul_assoc]
    have hlim : Tendsto (fun t ↦ (y t : ℂ)) atTop (𝓝 0) := by
      refine Submodule.span_induction (p := fun f _ ↦ Tendsto f atTop (𝓝 0)) ?_
        tendsto_const_nhds (fun f g _ _ hf hg ↦ ?_) (fun c f _ hf ↦ ?_)
        ((LinearODE.pOp_eq_zero_iff ls hz).mp hop)
      · rintro _ ⟨μ, j, hj, rfl⟩
        exact tendsto_cMono_zero (h μ (hroot μ (List.count_pos_iff.mp (by lia)))) j
      · exact add_zero (0 : ℂ) ▸ hf.add hg
      · exact smul_zero (A := ℂ) c ▸ hf.const_smul c
    simpa [Function.comp_def] using (continuous_re.tendsto 0).comp hlim
  · by_contra hre
    have key : ∀ c : ℂ, Tendsto (fun t : ℝ ↦ (Complex.exp (μ * t) * c).re) atTop (𝓝 0) := by
      refine fun c ↦ h _ ?_ fun t ↦ ?_
      · exact reCLM.contDiff.comp
          (((contDiff_const.mul ofRealCLM.contDiff).cexp).mul contDiff_const)
      · simp only [iteratedDeriv_re_exp, descApply_re, hμ, zero_mul, zero_re]
    have hexp := tendsto_zero_of_re_mul key
    refine not_tendsto_zero_of_one_le_norm (fun n ↦ ?_)
      (hexp.comp tendsto_natCast_atTop_atTop)
    rw [Function.comp_apply, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.one_le_exp (mul_nonneg (not_lt.mp hre) n.cast_nonneg)

/-! ## Recurrences -/

/-- For `‖μ‖ < 1`, a sequence with `y (n + 1) - μ y n → 0` tends to `0`. -/
theorem tendsto_zero_of_shift_sub {μ : ℂ} (hμ : ‖μ‖ < 1) {f : ℕ → ℂ}
    (h : Tendsto (LinearRecurrence.sOp μ f) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  have h1 : 0 < 1 - ‖μ‖ := sub_pos.mpr hμ
  obtain ⟨N, hN⟩ := h (ε / 2 * (1 - ‖μ‖)) (by positivity)
  have hbound : ∀ k, ‖f (N + k)‖ ≤ ‖μ‖ ^ k * ‖f N‖ + ε / 2 := by
    intro k
    induction k with
    | zero => simpa using (half_pos hε).le
    | succ k ih =>
        have h2 := (hN (N + k) (Nat.le_add_right N k)).le
        rw [dist_zero_right, LinearRecurrence.sOp_apply] at h2
        have h3 := norm_add_le (f (N + k + 1) - μ * f (N + k)) (μ * f (N + k))
        rw [sub_add_cancel, norm_mul] at h3
        have h4 := mul_le_mul_of_nonneg_left ih (norm_nonneg μ)
        rw [← add_assoc, pow_succ']
        linarith
  have hpow : Tendsto (fun k ↦ ‖μ‖ ^ k * ‖f N‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg μ) hμ).mul_const ‖f N‖
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually_lt_const (half_pos hε))
  refine ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right N K).trans hn)
  rw [dist_zero_right]
  linarith [hbound k, hK k (by lia)]

/-- A sequence that solves the recurrence with the characteristic roots `ls` tends to `0` when every
root has norm less than `1`. -/
theorem tendsto_zero_of_pOpS : ∀ {ls : List ℂ}, (∀ μ ∈ ls, ‖μ‖ < 1) → ∀ {f : ℕ → ℂ},
    LinearRecurrence.pOpS ls f = 0 → Tendsto f atTop (𝓝 0)
  | [], _, _, h => by
      rw [LinearRecurrence.pOpS] at h
      exact h ▸ tendsto_const_nhds
  | _ :: _, hls, _, h =>
      tendsto_zero_of_shift_sub (hls _ (by simp))
        (tendsto_zero_of_pOpS (fun ν hν ↦ hls ν (List.mem_cons_of_mem _ hν)) h)

/-- The polynomial with coefficients `a :: l`, `a ≠ 0`, is Schur stable exactly when every solution
`y : ℕ → ℝ` of the recurrence `∑ aᵢ y (m + n - i) = 0` tends to `0`. Here `n = l.length`, and the
coefficients are arbitrary real numbers; the last ones may be `0`. -/
theorem schurStable_iff_forall_tendsto {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    SchurStable (a :: l) ↔ ∀ y : ℕ → ℝ,
      (∀ m, descApply (a :: l) (fun k ↦ y (m + k)) = 0) → Tendsto y atTop (𝓝 0) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  refine ⟨fun h y hrec ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨ls, hlen, hroot, hcoeff⟩ := exists_roots ha l
    have hop : LinearRecurrence.pOpS ls (fun n ↦ (y n : ℂ)) = 0 := by
      funext m
      refine (mul_eq_zero.mp ?_).resolve_left ha'
      rw [LinearRecurrence.pOpS_eq_sum, hlen, mul_sum, ← ofReal_zero, ← hrec m,
        descApply_eq_sum_coeff (a :: l) _ le_rfl, ofReal_sum, List.length_cons]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [ofReal_mul, hcoeff, mul_assoc]
    simpa [Function.comp_def] using
      (continuous_re.tendsto 0).comp (tendsto_zero_of_pOpS (fun μ hμ ↦ h μ (hroot μ hμ)) hop)
  · by_contra hnorm
    have key : ∀ c : ℂ, Tendsto (fun n : ℕ ↦ (μ ^ n * c).re) atTop (𝓝 0) := by
      refine fun c ↦ h _ fun m ↦ ?_
      have h1 := descApply_re (a :: l) μ (μ ^ m * c)
      rw [hμ, zero_mul, zero_re] at h1
      rw [← h1]
      congr 1
      funext k
      ring_nf
    refine not_tendsto_zero_of_one_le_norm (fun n ↦ ?_) (tendsto_zero_of_re_mul key)
    rw [norm_pow]
    exact one_le_pow₀ (not_lt.mp hnorm)

/-! ## Systems -/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the characteristic polynomial after the leading one. -/
theorem exists_charpoly_eq_ofDescList (A : Matrix ι ι ℝ) :
    ∃ l : List ℝ, l.length = Fintype.card ι ∧ A.charpoly = ofDescList (1 :: l) := by
  have key : ∀ (p : Polynomial ℝ) (N : ℕ), p.degree < N →
      ∃ l : List ℝ, l.length = N ∧ p = ofDescList l := by
    intro p N
    induction N generalizing p with
    | zero => exact fun h ↦ ⟨[], rfl, by simpa [ofDescList] using h⟩
    | succ N ih =>
        intro h
        obtain ⟨l, hl, hp⟩ := ih (p - .C (p.coeff N) * .X ^ N) <| by
          rw [Polynomial.degree_lt_iff_coeff_zero] at h ⊢
          intro m hm
          rcases hm.eq_or_lt with rfl | hm
          · simp
          · simp [Polynomial.coeff_X_pow, hm.ne', h m hm]
        exact ⟨p.coeff N :: l, by simp [hl], by rw [ofDescList, hl, ← hp]; ring⟩
  obtain ⟨l, hl, hp⟩ := key (A.charpoly - .X ^ Fintype.card ι) (Fintype.card ι) <| by
    have h := A.charpoly_monic
    have hd := A.charpoly_degree_eq_dim
    rw [← hd]
    exact Polynomial.degree_sub_lt_left (by rw [hd, Polynomial.degree_X_pow]) h.ne_zero
      (by rw [h.leadingCoeff, Polynomial.leadingCoeff_X_pow])
  exact ⟨l, hl, by rw [ofDescList, hl, ← hp]; simp⟩

/-- For sequences `φ k = (Aᵏ v)ᵢ`, the sum of the characteristic polynomial is `0`. -/
theorem descApply_charpoly {A : Matrix ι ι ℝ} {l : List ℝ} (h : A.charpoly = ofDescList l)
    (v : ι → ℝ) (i : ι) : descApply l (fun k ↦ (A ^ k *ᵥ v) i) = 0 := by
  have key : ∀ l : List ℝ, descApply l (fun k ↦ (A ^ k *ᵥ v) i) =
      (Polynomial.aeval A (ofDescList l) *ᵥ v) i := by
    intro l
    induction l with
    | nil => simp [descApply, ofDescList]
    | cons a l ih =>
        simp [descApply, ofDescList, ih, add_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec]
  rw [key, ← h, aeval_self_charpoly]
  simp

/-- The complex eigenvalues of a real matrix are the roots of `l`, when `l` lists the coefficients
of its characteristic polynomial, leading coefficient first. -/
theorem mem_spectrum_iff_descEval {A : Matrix ι ι ℝ} {l : List ℝ}
    (h : A.charpoly = ofDescList l) (μ : ℂ) :
    μ ∈ spectrum ℂ (A.map ofRealHom) ↔ descEval l μ = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, h, Polynomial.IsRoot, eval_map_ofDescList]

/-- An eigenvalue has a complex eigenvector, whose multiples have the real parts `w` with
`A w = Re (μ c v)`. -/
theorem exists_eigenvector {A : Matrix ι ι ℝ} {μ : ℂ} (h : μ ∈ spectrum ℂ (A.map ofRealHom)) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ c : ℂ, (A *ᵥ fun i ↦ (c * v i).re) = fun i ↦ (μ * (c * v i)).re := by
  rw [← spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine ⟨v, hv.2, fun c ↦ funext fun i ↦ ?_⟩
  have h1 := congrFun hv.apply_eq_smul i
  simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [mul_left_comm, ← h1, mul_sum, re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ofRealHom_eq_coe, re_ofReal_mul]

/-- A linear system `x' = A x` with a constant real matrix is asymptotically stable, that is, each
of its solutions tends to `0` at `+∞`, exactly when every complex eigenvalue of `A` has negative
real part. -/
theorem forall_spectrum_re_neg_iff_forall_tendsto (A : Matrix ι ι ℝ) :
    (∀ μ ∈ spectrum ℂ (A.map ofRealHom), μ.re < 0) ↔ ∀ x : ℝ → ι → ℝ,
      (∀ t, HasDerivAt x (A *ᵥ x t) t) → Tendsto x atTop (𝓝 0) := by
  obtain ⟨l, hl, hA⟩ := exists_charpoly_eq_ofDescList A
  refine ⟨fun h x hx ↦ tendsto_pi_nhds.mpr fun i ↦ ?_, fun h μ hμ ↦ ?_⟩
  · have hderiv : ∀ k t, HasDerivAt (fun t ↦ (A ^ k *ᵥ x t) i) ((A ^ (k + 1) *ᵥ x t) i) t := by
      intro k t
      rw [pow_succ, ← mulVec_mulVec]
      simp only [mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp (hx t) j).const_mul _
    have hiter : ∀ k, iteratedDeriv k (fun t ↦ x t i) = fun t ↦ (A ^ k *ᵥ x t) i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun t ↦ (hderiv k t).deriv
    refine (hurwitzStable_iff_forall_tendsto one_ne_zero l).mp
      (fun s hs ↦ h s ((mem_spectrum_iff_descEval hA s).mpr hs)) _ ?_ fun t ↦ ?_
    · refine contDiff_of_differentiable_iteratedDeriv fun k _ ↦ ?_
      rw [hiter]
      exact fun t ↦ (hderiv k t).differentiableAt
    · simp only [hiter]
      exact descApply_charpoly hA (x t) i
  · obtain ⟨v, hv, hAv⟩ := exists_eigenvector hμ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    by_contra hre
    have key : ∀ c : ℂ, Tendsto (fun t : ℝ ↦ (Complex.exp (μ * t) * v i * c).re) atTop (𝓝 0) := by
      intro c
      refine (tendsto_pi_nhds.mp (h (fun t j ↦ (Complex.exp (μ * t) * c * v j).re) fun t ↦ ?_)
        i).congr fun t ↦ by ring_nf
      rw [hAv]
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul μ
      have h2 := reCLM.hasFDerivAt.comp_hasDerivAt t (((h1.cexp).mul_const c).mul_const (v j))
      refine h2.congr_deriv ?_
      rw [reCLM_apply]
      ring_nf
    have hlim := (tendsto_zero_of_re_mul key).mul_const (v i)⁻¹
    rw [zero_mul] at hlim
    refine not_tendsto_zero_of_one_le_norm (fun n ↦ ?_) (hlim.comp tendsto_natCast_atTop_atTop)
    rw [Function.comp_apply, mul_inv_cancel_right₀ hi, Complex.norm_exp, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero]
    exact Real.one_le_exp (mul_nonneg (not_lt.mp hre) n.cast_nonneg)

/-- The iteration `x (m + 1) = A x m` with a constant real matrix tends to `0` from every start
exactly when every complex eigenvalue of `A` has absolute value less than `1`. -/
theorem forall_spectrum_norm_lt_one_iff_forall_tendsto (A : Matrix ι ι ℝ) :
    (∀ μ ∈ spectrum ℂ (A.map ofRealHom), ‖μ‖ < 1) ↔ ∀ x : ℕ → ι → ℝ,
      (∀ m, x (m + 1) = A *ᵥ x m) → Tendsto x atTop (𝓝 0) := by
  obtain ⟨l, hl, hA⟩ := exists_charpoly_eq_ofDescList A
  refine ⟨fun h x hx ↦ tendsto_pi_nhds.mpr fun i ↦ ?_, fun h μ hμ ↦ ?_⟩
  · have hiter : ∀ m k, x (m + k) = A ^ k *ᵥ x m := by
      intro m k
      induction k with
      | zero => simp
      | succ k ih => rw [← add_assoc, hx, ih, pow_succ', mulVec_mulVec]
    refine (schurStable_iff_forall_tendsto one_ne_zero l).mp
      (fun s hs ↦ h s ((mem_spectrum_iff_descEval hA s).mpr hs)) (fun m ↦ x m i) fun m ↦ ?_
    simp only [hiter]
    exact descApply_charpoly hA (x m) i
  · obtain ⟨v, hv, hAv⟩ := exists_eigenvector hμ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    by_contra hnorm
    have key : ∀ c : ℂ, Tendsto (fun m : ℕ ↦ (μ ^ m * v i * c).re) atTop (𝓝 0) := by
      intro c
      refine (tendsto_pi_nhds.mp (h (fun m j ↦ (μ ^ m * c * v j).re) fun m ↦ ?_) i).congr
        fun m ↦ by ring_nf
      rw [hAv]
      funext j
      ring_nf
    have hlim := (tendsto_zero_of_re_mul key).mul_const (v i)⁻¹
    rw [zero_mul] at hlim
    refine not_tendsto_zero_of_one_le_norm (fun m ↦ ?_) hlim
    rw [mul_inv_cancel_right₀ hi, norm_pow]
    exact one_le_pow₀ (not_lt.mp hnorm)

end CAS.Polynomial
