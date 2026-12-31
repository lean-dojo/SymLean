/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Expectation
public meta import CAS.Tactic.LawRegistry
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Factorial moments of discrete laws, with exponential weights

For a law on the natural numbers with the probabilities `q n`, the expectation of
`x (x - 1) ⋯ (x - k + 1) * exp (t x)` is the sum over `m` of
`(m + k)! / m! * q (m + k) * exp (t (m + k))`. For the laws here this is a power series with a known
sum, and the weight only changes its argument.

## Main results

* `hasExpectation_of_hasSum`: the statement above, for every finite measure on `ℕ`.
* `hasMoments_poisson`, `hasMoments_binomial`, `hasMoments_geometric`: the moments of the
  laws of Mathlib, for every order `k` and every `t` for which they exist.
* `hasMoments_uniformOn`: the uniform law on the integers `a, …, b`.
* `hasMoments_bernoulli`, `hasMoments_dirac`: a law on two points or one point, with any weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped Nat NNReal unitInterval

namespace CAS.Probability

/-- The expectation of a factorial moment with a weight, from the sum over the shifted index. -/
theorem hasExpectation_of_hasSum {ν : Measure ℕ} [IsFiniteMeasure ν] {k : ℕ} {t S : ℝ}
    (h : HasSum (fun m ↦
      ν.real {m + k} * (((m + k).descFactorial k : ℕ) * exp (t * (m + k : ℕ)))) S) :
    HasExpectation (ν.map (Nat.cast : ℕ → ℝ))
      (fun x ↦ newton (fun i ↦ (i : ℝ)) k x * exp (t * x)) S := by
  have hall : HasSum (fun m : ℕ ↦ ν.real {m} * (m.descFactorial k * exp (t * m))) S := by
    rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]; simp, sub_zero]
    exact h
  have hf : (fun x : ℝ ↦ newton (fun i ↦ (i : ℝ)) k x * exp (t * x)) ∘ (Nat.cast : ℕ → ℝ) =
      fun m : ℕ ↦ (m.descFactorial k : ℝ) * exp (t * m) := by
    funext m
    simp [newton_natCast]
  have hint : Integrable (fun m : ℕ ↦ (m.descFactorial k : ℝ) * exp (t * m)) ν := by
    rw [← ν.sum_smul_dirac]
    refine integrable_sum_dirac (fun m ↦ measure_ne_top ν {m}) ?_
    refine hall.summable.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    rfl
  have hm : Measurable (fun x : ℝ ↦ newton (fun i ↦ (i : ℝ)) k x * exp (t * x)) := by
    unfold newton
    fun_prop
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) (ν.map Nat.cast) ν :=
    ⟨measurable_from_top.aemeasurable, rfl⟩
  constructor
  · rw [integrable_map_measure hm.aestronglyMeasurable measurable_from_top.aemeasurable, hf]
    exact hint
  · rw [← hlaw.integral_comp hm.aestronglyMeasurable, hf]
    refine (integral_countable hint).trans ?_
    exact hall.tsum_eq

/-- The factorial moments of the Poisson law with the weight `exp (t x)`. -/
@[cas_law]
theorem hasMoments_poisson (r : ℝ≥0) (t : ℝ) (d : ℕ) :
    HasMoments ((poissonMeasure r).map Nat.cast) (fun x ↦ exp (t * x)) (fun i ↦ (i : ℝ))
      (fun k ↦ exp (r * (exp t - 1)) * (r * exp t) ^ k) d := by
  refine fun k _ ↦ hasExpectation_of_hasSum ?_
  have h := (NormedSpace.expSeries_div_hasSum_exp (r * exp t : ℝ)).mul_left
    (exp (-r) * (r * exp t) ^ k)
  rw [← Real.exp_eq_exp_ℝ] at h
  have hS : exp (r * (exp t - 1)) * (r * exp t) ^ k =
      exp (-r) * (r * exp t) ^ k * exp (r * exp t) := by
    rw [mul_right_comm, ← exp_add]
    ring_nf
  beta_reduce
  rw [hS]
  refine h.congr_fun fun m ↦ ?_
  have hd : ((m + k).descFactorial k : ℝ) * m ! = (m + k)! := by
    exact_mod_cast (Nat.add_sub_cancel (n := m) (m := k) ▸
      (mul_comm _ _).trans (Nat.factorial_mul_descFactorial (Nat.le_add_left k m)))
  have h₁ : (m ! : ℝ) ≠ 0 := by positivity
  rw [poissonMeasure_real_singleton, ← hd, mul_comm t, exp_natCast_mul]
  have h₂ : ((m + k).descFactorial k : ℝ) ≠ 0 := fun h₀ ↦ by
    rw [h₀, zero_mul] at hd
    exact absurd hd.symm (by positivity)
  field_simp
  ring

/-- The factorial moments of the Poisson law are the powers of its rate. -/
@[cas_law]
theorem hasMoments_poisson_one (r : ℝ≥0) (d : ℕ) :
    HasMoments ((poissonMeasure r).map Nat.cast) (fun _ ↦ 1) (fun i ↦ (i : ℝ))
      (fun k ↦ (r : ℝ) ^ k) d :=
  (hasMoments_poisson r 0 d).congr (fun _ ↦ by simp) fun _ _ ↦ by simp

/-- The factorial moments of the geometric law, the number of failures before the first success,
with the weight `exp (t x)`. -/
@[cas_law]
theorem hasMoments_geometric {p : I} {t : ℝ} (hp : 0 < (p : ℝ)) (ht : (1 - p) * exp t < 1)
    (d : ℕ) :
    HasMoments ((geometricMeasure p).map Nat.cast) (fun x ↦ exp (t * x)) (fun i ↦ (i : ℝ))
      (fun k ↦ p / (1 - (1 - p) * exp t) * (k ! * ((1 - p) * exp t / (1 - (1 - p) * exp t)) ^ k))
      d := by
  refine fun k _ ↦ hasExpectation_of_hasSum ?_
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have h0 : 0 ≤ (1 - p) * exp t := mul_nonneg (sub_nonneg.mpr p.property.2) (exp_pos t).le
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k (r := (1 - p) * exp t)
    (by rwa [Real.norm_of_nonneg h0])).mul_left ((p : ℝ) * k ! * ((1 - p) * exp t) ^ k)
  have h1 : 1 - (1 - p) * exp t ≠ 0 := (sub_pos.mpr ht).ne'
  convert h using 1
  · funext m
    rw [geometricMeasure_real_singleton hp0, Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm t, exp_natCast_mul, mul_pow, mul_pow]
    generalize (1 - p : ℝ) = q
    push_cast
    ring
  · beta_reduce
    generalize (1 - p) * exp t = z at h1 ⊢
    rw [div_pow]
    field_simp
    ring

/-- The factorial moments of the geometric law. -/
@[cas_law]
theorem hasMoments_geometric_one {p : I} (hp : 0 < (p : ℝ)) (d : ℕ) :
    HasMoments ((geometricMeasure p).map Nat.cast) (fun _ ↦ 1) (fun i ↦ (i : ℝ))
      (fun k ↦ k ! * ((1 - p) / p) ^ k) d :=
  (hasMoments_geometric (t := 0) hp (by simpa using hp) d).congr (fun _ ↦ by simp) fun _ _ ↦ by
    simp [hp.ne']

/-- The factorial moments of the binomial law with the weight `exp (t x)`. -/
@[cas_law]
theorem hasMoments_binomial (n : ℕ) (p : I) (t : ℝ) (d : ℕ) :
    HasMoments ((ProbabilityTheory.binomial n p).map Nat.cast) (fun x ↦ exp (t * x))
      (fun i ↦ (i : ℝ))
      (fun k ↦ (1 - p + p * exp t) ^ n *
        ((∏ i ∈ range k, ((n : ℝ) - i)) * (p * exp t / (1 - p + p * exp t)) ^ k)) d := by
  refine fun k _ ↦ hasExpectation_of_hasSum ?_
  have hB : 0 < 1 - p + p * exp t := by
    rcases p.property.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr p.property.2) (mul_pos h (exp_pos t))
  have hn : ∏ i ∈ range k, ((n : ℝ) - i) = n.descFactorial k := newton_natCast k n
  beta_reduce
  rw [hn]
  rcases lt_or_ge n k with hk | hk
  · rw [Nat.descFactorial_of_lt hk]
    convert hasSum_zero using 1
    · funext m
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by lia)]
      simp
    · simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hzero : ∀ m ∉ range (j + 1), (Bin(k + j, p)).real {m + k} *
      ((m + k).descFactorial k * exp (t * (m + k : ℕ))) = 0 := fun m hm ↦ by
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by simp at hm; lia)]
    simp
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
  convert h using 1
  have hterm : ∀ m ∈ range (j + 1), (Bin(k + j, p)).real {m + k} *
      ((m + k).descFactorial k * exp (t * (m + k : ℕ))) =
      (k + j).descFactorial k * (p * exp t) ^ k *
        ((p * exp t) ^ m * (1 - p) ^ (j - m) * (j.choose m)) := fun m hm ↦ by
    have hc : ((k + j).choose (m + k) : ℝ) * (m + k).descFactorial k =
        (k + j).descFactorial k * j.choose m := by
      have := Nat.choose_mul (n := k + j) (k := m + k) (s := k) (by lia)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at this
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast by
        calc (k + j).choose (m + k) * (k ! * (m + k).choose k)
            = k ! * ((k + j).choose (m + k) * (m + k).choose k) := by ring
          _ = k ! * (k + j).choose k * j.choose m := by rw [this]; ring
    rw [binomial_real_singleton, mul_comm t, exp_natCast_mul,
      show k + j - (m + k) = j - m by lia]
    linear_combination (p : ℝ) ^ (m + k) * (1 - p) ^ (j - m) * exp t ^ (m + k) * hc
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, add_comm (p * exp t : ℝ), pow_add,
    div_pow]
  field_simp

/-- The factorial moments of the binomial law. -/
@[cas_law]
theorem hasMoments_binomial_one (n : ℕ) (p : I) (d : ℕ) :
    HasMoments ((ProbabilityTheory.binomial n p).map Nat.cast) (fun _ ↦ 1) (fun i ↦ (i : ℝ))
      (fun k ↦ (∏ i ∈ range k, ((n : ℝ) - i)) * p ^ k) d :=
  (hasMoments_binomial n p 0 d).congr (fun _ ↦ by simp) fun _ _ ↦ by simp

/-- The moments of the uniform law on the integers `a, …, b` in the basis of falling factorials of
`x - a`. -/
@[cas_law]
theorem hasMoments_uniformOn {a b : ℤ} (h : (a : ℝ) ≤ b) (d : ℕ) :
    HasMoments ((uniformOn (Set.Icc a b)).map Int.cast) (fun _ ↦ 1) (fun i ↦ a + i)
      (fun k ↦ (∏ i ∈ range (k + 1), ((b : ℝ) - a + 1 - i)) / ((k + 1) * (b - a + 1))) d := by
  intro k _
  obtain ⟨N, rfl⟩ := Int.le.dest (Int.cast_le.mp h)
  have hsum : ∀ n : ℕ, ((k : ℝ) + 1) * ∑ i ∈ range n, newton (fun i ↦ (i : ℝ)) k i =
      newton (fun i ↦ (i : ℝ)) (k + 1) n := fun n ↦ by
    induction n with
    | zero => rw [newton_natCast]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h₁ := newton_natCast (k + 1) (n + 1)
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, ← newton_natCast] at h₁
      rw [h₁, newton_succ]
      push_cast
      ring
  have hcard : (#(Icc a (a + N)) : ℝ) = N + 1 := by
    rw [Int.card_Icc, show a + N + 1 - a = ((N + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    rfl
  have hvalue : ∑ i ∈ Icc a (a + N), newton (fun i ↦ (a : ℝ) + i) k (i : ℝ) =
      ∑ i ∈ range (N + 1), newton (fun i ↦ (i : ℝ)) k i := by
    refine (Finset.sum_nbij (fun i : ℕ ↦ a + i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [mem_range, mem_Icc] at hi ⊢
      lia
    · intro i _ j _ hij
      simpa using hij
    · intro i hi
      simp only [coe_Icc, Set.mem_Icc] at hi
      exact ⟨(i - a).toNat, by simp; lia, by simp; lia⟩
    · intro i _
      simp [newton]
  have hμ : uniformOn (Set.Icc a (a + N)) =
      (Measure.count (Set.Icc a (a + N)))⁻¹ •
        Measure.count.restrict (Icc a (a + N) : Finset ℤ) := by
    rw [Finset.coe_Icc]
    rfl
  have hint : IntegrableOn (fun i : ℤ ↦ newton (fun i ↦ (a : ℝ) + i) k (i : ℝ) * 1)
      (Icc a (a + N) : Finset ℤ) Measure.count := by
    rw [← Finset.biUnion_singleton_eq_self (s := Icc a (a + N))]
    simp only [Finset.coe_biUnion, Finset.coe_singleton, Finset.mem_coe]
    exact (integrableOn_finset_iUnion (s := Icc a (a + N)) (t := fun i ↦ {i})).mpr
      fun i _ ↦ integrableOn_singleton eNorm_ne_top (by rw [Measure.count_singleton]; simp)
  have hcount : Measure.count (Set.Icc a (a + N)) = #(Icc a (a + N)) := by
    rw [← Finset.coe_Icc, Measure.count_apply_finset]
  have hm : Measurable (fun x : ℝ ↦ newton (fun i ↦ (a : ℝ) + i) k x * 1) := by
    unfold newton
    fun_prop
  have hlaw : HasLaw (Int.cast : ℤ → ℝ) ((uniformOn (Set.Icc a (a + N))).map Int.cast)
      (uniformOn (Set.Icc a (a + N))) := ⟨measurable_from_top.aemeasurable, rfl⟩
  constructor
  · rw [integrable_map_measure hm.aestronglyMeasurable measurable_from_top.aemeasurable, hμ]
    exact hint.smul_measure (by rw [hcount]; simp)
  · rw [← hlaw.integral_comp hm.aestronglyMeasurable, hμ, integral_smul_measure]
    simp only [Function.comp_def]
    rw [integral_countable hint, tsum_eq_sum (s := Icc a (a + N)) fun i hi ↦ by
      rw [measureReal_def, Measure.restrict_apply (measurableSet_singleton i),
        Set.singleton_inter_eq_empty.mpr (by simpa using hi)]
      simp, hcount]
    have hone : ∀ i ∈ Icc a (a + N),
        (Measure.count.restrict (Icc a (a + N) : Finset ℤ)).real {i} = 1 := fun i hi ↦ by
      rw [measureReal_def, Measure.restrict_apply (measurableSet_singleton i),
        Set.inter_eq_left.mpr (by simpa using hi)]
      simp
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hone i hi]]
    have := hsum (N + 1)
    rw [← hvalue, newton] at this
    simp only [mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hcard]
    push_cast at this ⊢
    rw [show (a : ℝ) + N - a + 1 = N + 1 by ring, ← this]
    field_simp

/-- The moments of a law on two points, with any weight. -/
@[cas_law]
theorem hasMoments_bernoulli (x y : ℝ) (p : I) (w : ℝ → ℝ) (d : ℕ) :
    HasMoments (bernoulliMeasure x y p) w (fun _ ↦ 0)
      (fun k ↦ p * (x ^ k * w x) + (1 - p) * (y ^ k * w y)) d := fun k _ ↦
  ⟨integrable_bernoulliMeasure .., by simp [integral_bernoulliMeasure, newton_const]⟩

/-- The moments of the law of a constant, with any weight. -/
@[cas_law]
theorem hasMoments_dirac (a : ℝ) (w : ℝ → ℝ) (d : ℕ) :
    HasMoments (Measure.dirac a) w (fun _ ↦ 0) (fun k ↦ a ^ k * w a) d := fun k _ ↦
  ⟨integrable_dirac eNorm_lt_top, by simp [newton_const]⟩

end CAS.Probability

end
