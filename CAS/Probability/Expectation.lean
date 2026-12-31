/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance

/-!
# Expectations as a relation, and moments in a Newton basis

## Main definitions

* `HasExpectation P f a`: `f` is integrable and its integral is `a`. A Bochner integral that does
  not exist is `0` in Mathlib, so an equation `∫ f = a` alone does not say that the expectation
  exists. This relation does, and it is closed under linear combinations and independent products.
* `newton c k x`: the product `(x - c 0) ⋯ (x - c (k - 1))`. For `c = 0` it is the power `x ^ k`,
  for a constant `c` it is the power of `x - c`, and for `c i = i` it is the falling factorial.
* `HasMoments μ w c M d`: the expectations of `newton c k x * w x` for `k ≤ d` are `M k`.

## Main results

* `HasExpectation.prod`: the expectation of a product of functions of independent variables.
* `HasExpectation.variance_eq`, `HasExpectation.covariance_eq`: the variance and the covariance of
  functions with finite second moments.

Every law of `CAS.Probability.Laws` gives `HasMoments` in the basis where its moments are products.
A function that is a polynomial times weights is a linear combination of these products, so its
expectation follows from linearity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace CAS.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The function `f` is integrable and its integral is `a`. -/
structure HasExpectation (P : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  /-- The expectation exists. -/
  integrable : Integrable f P
  /-- The value of the expectation. -/
  integral_eq : ∫ ω, f ω ∂P = a

namespace HasExpectation

variable {f g : Ω → ℝ} {a b : ℝ}

/-- Replace the function by an equal one and the value by an equal one. -/
theorem congr (h : HasExpectation P f a) (hf : ∀ ω, g ω = f ω) (ha : b = a) :
    HasExpectation P g b := by
  obtain rfl : g = f := funext hf
  exact ha ▸ h

/-- Replace the function by one that is equal to it almost everywhere. -/
theorem congr_ae (h : HasExpectation P f a) (hf : ∀ᵐ ω ∂P, g ω = f ω) : HasExpectation P g a :=
  ⟨h.integrable.congr (hf.mono fun _ hx ↦ hx.symm), (integral_congr_ae hf).trans h.integral_eq⟩

/-- The expectation of a sum. -/
theorem add (hf : HasExpectation P f a) (hg : HasExpectation P g b) :
    HasExpectation P (fun ω ↦ f ω + g ω) (a + b) :=
  ⟨hf.integrable.add hg.integrable, by
    rw [integral_add hf.integrable hg.integrable, hf.integral_eq, hg.integral_eq]⟩

/-- The expectation of a multiple. -/
theorem const_mul (c : ℝ) (hf : HasExpectation P f a) :
    HasExpectation P (fun ω ↦ c * f ω) (c * a) :=
  ⟨hf.integrable.const_mul c, by rw [integral_const_mul, hf.integral_eq]⟩

/-- The expectation of the zero function. -/
theorem zero : HasExpectation P (fun _ ↦ 0) 0 := ⟨integrable_zero _ _ _, by simp⟩

/-- The expectation of a function of a random variable, from its law. -/
theorem comp {μ : Measure ℝ} {X : Ω → ℝ} {f : ℝ → ℝ} (h : HasExpectation μ f a)
    (hX : HasLaw X μ P) : HasExpectation P (fun ω ↦ f (X ω)) a :=
  ⟨hX.integrable_comp h.integrable, by
    rw [← h.integral_eq]; exact hX.integral_comp h.integrable.aestronglyMeasurable⟩

/-- The expectation of a product of functions of independent variables is the product of the
expectations. -/
theorem prod {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ} {f : Fin n → ℝ → ℝ}
    {a : Fin n → ℝ} (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P)
    (h : ∀ i, HasExpectation (μ i) (f i) (a i)) :
    HasExpectation P (fun ω ↦ ∏ i, f i (X i ω)) (∏ i, a i) := by
  have := hX.isProbabilityMeasure
  have (i : Fin n) : IsProbabilityMeasure (μ i) := (hlaw i).isProbabilityMeasure_iff.mp this
  constructor
  · exact (iIndepFun.hasLaw_pi hlaw hX).integrable_comp
      (Integrable.fintype_prod fun i ↦ (h i).integrable)
  · rw [hX.integral_fun_prod_comp (fun i ↦ (hlaw i).aemeasurable) fun i ↦ by
      rw [(hlaw i).map_eq]; exact (h i).integrable.aestronglyMeasurable]
    exact Finset.prod_congr rfl fun i _ ↦ ((h i).comp (hlaw i)).integral_eq

/-- A measure for which the constant `1` has the expectation `1` is a probability measure. -/
theorem isProbabilityMeasure (h : HasExpectation P (fun _ ↦ 1) 1) : IsProbabilityMeasure P := by
  have h := h.integral_eq
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

/-- Extend a family of expectations by one. -/
theorem cons {n : ℕ} {μ₀ : Measure ℝ} {μ : Fin n → Measure ℝ} {f₀ : ℝ → ℝ} {f : Fin n → ℝ → ℝ}
    {a₀ : ℝ} {a : Fin n → ℝ} (h₀ : HasExpectation μ₀ f₀ a₀)
    (h : ∀ i, HasExpectation (μ i) (f i) (a i)) (i : Fin (n + 1)) :
    HasExpectation (Matrix.vecCons μ₀ μ i) (Matrix.vecCons f₀ f i) (Matrix.vecCons a₀ a i) :=
  Fin.cases h₀ h i

/-- A function whose square has an expectation is in `L²`. -/
theorem memLp_two (hf : HasExpectation P f a) (h : HasExpectation P (fun ω ↦ f ω ^ 2) b) :
    MemLp f 2 P :=
  (memLp_two_iff_integrable_sq hf.integrable.aestronglyMeasurable).mpr h.integrable

/-- The variance of a function from the expectations of the function and of its square, under a law
with the total mass `1`. -/
theorem variance_eq (h₁ : HasExpectation P (fun _ ↦ 1) 1) (hf : HasExpectation P f a)
    (h : HasExpectation P (fun ω ↦ f ω ^ 2) b) : Var[f; P] = b - a ^ 2 := by
  have := h₁.isProbabilityMeasure
  rw [variance_eq_sub (hf.memLp_two h), hf.integral_eq, ← h.integral_eq]
  rfl

/-- The covariance of two functions with finite second moments. -/
theorem covariance_eq {c d e : ℝ} (h₁ : HasExpectation P (fun _ ↦ 1) 1)
    (hf : HasExpectation P f a) (hg : HasExpectation P g b)
    (hf' : HasExpectation P (fun ω ↦ f ω ^ 2) c) (hg' : HasExpectation P (fun ω ↦ g ω ^ 2) d)
    (h : HasExpectation P (fun ω ↦ f ω * g ω) e) : cov[f, g; P] = e - a * b := by
  have := h₁.isProbabilityMeasure
  rw [covariance_eq_sub (hf.memLp_two hf') (hg.memLp_two hg'), hf.integral_eq, hg.integral_eq,
    ← h.integral_eq]
  rfl

end HasExpectation

/-- Extend a family of random variables with known laws by one. -/
theorem hasLaw_cons {n : ℕ} {X₀ : Ω → ℝ} {X : Fin n → Ω → ℝ} {μ₀ : Measure ℝ}
    {μ : Fin n → Measure ℝ} (h₀ : HasLaw X₀ μ₀ P) (h : ∀ i, HasLaw (X i) (μ i) P)
    (i : Fin (n + 1)) : HasLaw (Matrix.vecCons X₀ X i) (Matrix.vecCons μ₀ μ i) P :=
  Fin.cases h₀ h i

/-- A random variable has almost surely a property that its law has almost everywhere. -/
theorem ae_of_hasLaw {X : Ω → ℝ} {μ : Measure ℝ} {p : ℝ → Prop} (hX : HasLaw X μ P)
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, p (X ω) :=
  ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ h)

/-- Two independent random variables as a family, under a law with the total mass `1`. -/
theorem iIndepFun_pair {X Y : Ω → ℝ} (h₁ : HasExpectation P (fun _ ↦ 1) 1) (h : IndepFun X Y P) :
    iIndepFun ![X, Y] P := by
  have := h₁.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hS : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
  rcases hS S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simpa using h.measure_inter_preimage_eq_mul _ _ (hsets 0 (by simp)) (hsets 1 (by simp))

/-! ## Moments -/

/-- The product `(x - c 0) ⋯ (x - c (k - 1))`. -/
def newton (c : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∏ i ∈ Finset.range k, (x - c i)

/-- The product without factors is `1`. -/
@[simp] theorem newton_zero (c : ℕ → ℝ) (x : ℝ) : newton c 0 x = 1 := by simp [newton]

/-- The product with one more factor. -/
theorem newton_succ (c : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    newton c (k + 1) x = newton c k x * (x - c k) := Finset.prod_range_succ ..

/-- For a constant node the products are powers. -/
theorem newton_const (a : ℝ) (k : ℕ) (x : ℝ) : newton (fun _ ↦ a) k x = (x - a) ^ k := by
  simp [newton]

/-- For the nodes `0, 1, 2, …` the products are falling factorials. -/
theorem newton_natCast (k n : ℕ) : newton (fun i ↦ (i : ℝ)) k n = n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newton_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rcases le_or_gt k n with h | h
    · rw [Nat.cast_sub h]
    · simp [Nat.descFactorial_of_lt h]

/-- The expectations of `(x - c 0) ⋯ (x - c (k - 1)) * w x` for `k ≤ d` are the values `M k`. -/
def HasMoments (μ : Measure ℝ) (w : ℝ → ℝ) (c M : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ k ≤ d, HasExpectation μ (fun x ↦ newton c k x * w x) (M k)

/-- Replace the weight and the values by equal ones. -/
theorem HasMoments.congr {μ : Measure ℝ} {w w' : ℝ → ℝ} {c M M' : ℕ → ℝ} {d : ℕ}
    (h : HasMoments μ w c M d) (hw : ∀ x, w' x = w x) (hM : ∀ k ≤ d, M' k = M k) :
    HasMoments μ w' c M' d :=
  fun k hk ↦ (h k hk).congr (fun x ↦ by rw [hw]) (hM k hk)

end CAS.Probability

end
