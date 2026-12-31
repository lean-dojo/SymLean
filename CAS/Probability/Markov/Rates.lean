/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Markov.Certificate
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite Markov chains in continuous time

A chain in continuous time is given by its rates: the entry `G i j` of the rate matrix is the rate
at which it goes from the state `i` to the state `j`, and the rows have sum `0`. The transition
probabilities in the time `t` are the entries of `exp (t • G)`. With a number `r` that is larger
than all rates of leaving a state, `uniform G = 1 + r⁻¹ • G` is the matrix of a chain in discrete
time, and `exp (t • G)` is the average of its powers for a Poisson number of steps with the mean
`r * t`. So the long run follows from that of `uniform G`, which has no periodic class.

## Main definitions

* `IsRateMatrix G`: the entries outside the diagonal are not negative, and the rows have sum `0`.
* `uniform G`: the chain in discrete time.

## Main results

* `IsLongRun.exists_abs_exp_sub_le`, `IsLongRun.tendsto_exp`: `exp (t • G)` tends to `H * Q`, with
  an exponential rate.
* `IsLongRun.tendsto_of_hasDerivAt`: the solutions of `p' = p ᵥ* G` tend to `p 0 ᵥ* (H * Q)`.
* `rates_nonneg_and_iff`, `rates_nonneg_and_iff_exists`: the stationary distributions, the solutions
  of `q ᵥ* G = 0`.

## References

* James R. Norris, *Markov Chains*, Cambridge University Press (1997), Chapters 2 and 3,
  <https://doi.org/10.1017/CBO9780511810633>.
* Arne Jensen, *Markoff chains as an aid in the study of Markoff processes*, Skandinavisk
  Aktuarietidskrift 36 (1953), 87–91.
-/

@[expose] public section

open Matrix Finset Filter Topology
open NormedSpace (exp)

namespace CAS.Probability.Markov

section Finite

variable {S C : Type*} [Fintype S] [DecidableEq S] {G : Matrix S S ℝ} {H : Matrix S C ℝ}
  {Q : Matrix C S ℝ}

/-- The matrix of the rates of a chain in continuous time. -/
structure IsRateMatrix (G : Matrix S S ℝ) : Prop where
  /-- The rates from a state to another one are not negative. -/
  nonneg : ∀ i j, i ≠ j → 0 ≤ G i j
  /-- The entry on the diagonal is minus the rate of leaving the state. -/
  sum_eq_zero : ∀ i, ∑ j, G i j = 0

/-- A number larger than the rates of leaving the states. -/
noncomputable def maxRate (G : Matrix S S ℝ) : ℝ := 1 + ∑ i, |G i i|

/-- The chain in discrete time that makes a step at the times of a Poisson process with the rate
`maxRate G`. -/
noncomputable def uniform (G : Matrix S S ℝ) : Matrix S S ℝ := 1 + (maxRate G)⁻¹ • G

omit [DecidableEq S] in
/-- `maxRate G` is positive. -/
theorem maxRate_pos (G : Matrix S S ℝ) : 0 < maxRate G := by
  have := sum_nonneg fun i (_ : i ∈ univ) ↦ abs_nonneg (G i i)
  unfold maxRate
  linarith

/-- The chain in discrete time stays in each state with positive probability. -/
theorem uniform_apply_self_pos (G : Matrix S S ℝ) (i : S) : 0 < uniform G i i := by
  have hr := maxRate_pos G
  have : |G i i| < maxRate G := by
    have := single_le_sum (f := fun i ↦ |G i i|) (fun i _ ↦ abs_nonneg _) (mem_univ i)
    unfold maxRate
    linarith
  have : -maxRate G < G i i := (abs_lt.mp this).1
  have entry : uniform G i i = (maxRate G + G i i) / maxRate G := by
    simp [uniform]
    field_simp
  rw [entry]
  exact div_pos (by linarith) hr

/-- The probability of a step to another state is the rate divided by `maxRate G`. -/
theorem uniform_apply_of_ne (G : Matrix S S ℝ) {i j : S} (h : i ≠ j) :
    uniform G i j = (maxRate G)⁻¹ * G i j := by
  simp [uniform, h]

/-- The rates of `G` in terms of the steps. -/
theorem maxRate_smul_uniform (G : Matrix S S ℝ) : maxRate G • uniform G = maxRate G • 1 + G := by
  rw [uniform, smul_add, smul_smul, mul_inv_cancel₀ (maxRate_pos G).ne', one_smul]

/-- The chain in discrete time of a rate matrix has a transition matrix. -/
theorem IsRateMatrix.uniform_mem (h : IsRateMatrix G) : uniform G ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · exact hij ▸ (uniform_apply_self_pos G i).le
    · rw [uniform_apply_of_ne G hij]
      exact mul_nonneg (inv_nonneg.mpr (maxRate_pos G).le) (h.nonneg i j hij)
  · simp [uniform, sum_add_distrib, ← mul_sum, h.sum_eq_zero, Matrix.one_apply]

/-- The stationary row vectors of both chains are the same. -/
theorem vecMul_uniform_eq_self_iff (q : S → ℝ) : q ᵥ* uniform G = q ↔ q ᵥ* G = 0 := by
  rw [uniform, vecMul_add, vecMul_one, vecMul_smul, add_eq_left, smul_eq_zero]
  simp [(maxRate_pos G).ne']

/-- The equations for the long run in terms of the rates. -/
theorem isLongRun_uniform [DecidableEq C] (left : G * H = 0) (right : Q * G = 0)
    (orthogonal : Q * H = 1) (sum : ∀ c, ∑ i, Q c i = 1) : IsLongRun (uniform G) H Q where
  mul_left := by rw [uniform, Matrix.add_mul, Matrix.smul_mul, left, smul_zero, add_zero,
    Matrix.one_mul]
  mul_right := by rw [uniform, Matrix.mul_add, Matrix.mul_smul, right, smul_zero, add_zero,
    Matrix.mul_one]
  orthogonal := orthogonal
  sum_eq_one := sum

/-- The transition probabilities in the time `t` as averages of the powers of `uniform G`. -/
theorem hasSum_exp_smul (G : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasSum (fun n : ℕ ↦ Real.exp (-(maxRate G * t)) * ((maxRate G * t) ^ n / n.factorial) *
      (uniform G ^ n) i j) (exp (t • G) i j) := by
  have split : t • G = (-(maxRate G * t)) • (1 : Matrix S S ℝ) + (maxRate G * t) • uniform G := by
    rw [mul_comm (maxRate G) t, mul_smul, maxRate_smul_uniform, smul_add, smul_smul, neg_smul]
    abel
  have scalar : exp ((-(maxRate G * t)) • (1 : Matrix S S ℝ)) =
      Real.exp (-(maxRate G * t)) • (1 : Matrix S S ℝ) := by
    open scoped Matrix.Norms.Operator in
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have series : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • ((maxRate G * t) • uniform G) ^ n)
      (exp ((maxRate G * t) • uniform G)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  rw [split, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), scalar,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  have entry := (Pi.hasSum.mp (Pi.hasSum.mp series i) j).mul_left (Real.exp (-(maxRate G * t)))
  refine entry.congr_fun fun n ↦ ?_
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Convergence with an exponential rate.** The transition probabilities in the time `t` are close
to `H * Q` when `m` steps lead from every state to every state of some class. -/
theorem IsLongRun.exists_abs_exp_sub_le [Fintype C] [DecidableEq C] (h : IsLongRun (uniform G) H Q)
    (hG : IsRateMatrix G) {m : ℕ} (hm : Reaches (uniform G) Q m) :
    ∃ s, 0 < s ∧ ∃ B, ∀ t, 0 ≤ t → ∀ i j,
      |exp (t • G) i j - (H * Q) i j| ≤ B * Real.exp (-(s * t)) := by
  obtain ⟨r, hr, hr', B, hB⟩ := h.exists_abs_pow_sub_le hG.uniform_mem hm
  have hR := maxRate_pos G
  refine ⟨maxRate G * (1 - r), mul_pos hR (by linarith), B, fun t ht i j ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, maxRate G * t = x := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ mul_nonneg hR.le ht
  have weights (y : ℝ) : HasSum (fun n : ℕ ↦ y ^ n / n.factorial) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have first := hasSum_exp_smul G t i j
  rw [hx] at first
  have second : HasSum (fun n : ℕ ↦ Real.exp (-x) * (x ^ n / n.factorial) * (H * Q) i j)
      ((H * Q) i j) := by
    have := ((weights x).mul_left (Real.exp (-x))).mul_right ((H * Q) i j)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  have third : HasSum (fun n : ℕ ↦ B * Real.exp (-x) * ((x * r) ^ n / n.factorial))
      (B * Real.exp (-(maxRate G * (1 - r) * t))) := by
    have := (weights (x * r)).mul_left (B * Real.exp (-x))
    rw [mul_assoc, ← Real.exp_add] at this
    convert this using 3
    rw [← hx]
    ring
  refine (first.sub second).norm_le_of_bounded third fun n ↦ ?_
  have hw : 0 ≤ Real.exp (-x) * (x ^ n / n.factorial) := by positivity
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
  calc Real.exp (-x) * (x ^ n / n.factorial) * |(uniform G ^ n) i j - (H * Q) i j|
      ≤ Real.exp (-x) * (x ^ n / n.factorial) * (B * r ^ n) :=
        mul_le_mul_of_nonneg_left (hB n i j) hw
    _ = B * Real.exp (-x) * ((x * r) ^ n / n.factorial) := by rw [mul_pow]; ring

/-- The transition probabilities tend to the probabilities to end in the classes times their
stationary distributions. -/
theorem IsLongRun.tendsto_exp [Fintype C] [DecidableEq C] (h : IsLongRun (uniform G) H Q)
    (hG : IsRateMatrix G) {m : ℕ} (hm : Reaches (uniform G) Q m) :
    Tendsto (fun t : ℝ ↦ exp (t • G)) atTop (𝓝 (H * Q)) := by
  obtain ⟨s, hs, B, hB⟩ := h.exists_abs_exp_sub_le hG hm
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht ↦ hB t ht i j) ?_
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hs)).const_mul B
  simpa using this

/-- The entries of the matrix exponential solve a linear differential equation. -/
theorem hasDerivAt_exp_smul_apply (G : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun t : ℝ ↦ exp (t • G) i j) ((G * exp (t • G)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let entry := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact HasFDerivAt.comp_hasDerivAt t entry.hasFDerivAt (hasDerivAt_exp_smul_const' (𝕂 := ℝ) G t)

/-- A solution of `p' = p ᵥ* G` is `p 0 ᵥ* exp (t • G)`. -/
theorem eq_vecMul_exp_of_hasDerivAt {p : ℝ → S → ℝ} (hp : ∀ t, HasDerivAt p (p t ᵥ* G) t) (t : ℝ) :
    p t = p 0 ᵥ* exp (t • G) := by
  funext j
  have deriv (s : ℝ) : HasDerivAt (fun s ↦ ∑ i, p s i * exp ((t - s) • G) i j) 0 s := by
    have terms (i : S) : HasDerivAt (fun s ↦ p s i * exp ((t - s) • G) i j)
        ((p s ᵥ* G) i * exp ((t - s) • G) i j + p s i * -(G * exp ((t - s) • G)) i j) s :=
      (hasDerivAt_pi.mp (hp s) i).mul ((hasDerivAt_exp_smul_apply G (t - s) i j).comp_const_sub t s)
    have cancel : ∑ i, (p s ᵥ* G) i * exp ((t - s) • G) i j =
        ∑ i, p s i * (G * exp ((t - s) • G)) i j :=
      congrFun (vecMul_vecMul (p s) G (exp ((t - s) • G))) j
    refine (HasDerivAt.fun_sum fun i _ ↦ terms i).congr_deriv ?_
    simp only [sum_add_distrib, mul_neg, sum_neg_distrib, cancel, add_neg_cancel]
  have const := is_const_of_deriv_eq_zero (fun s ↦ (deriv s).differentiableAt)
    (fun s ↦ (deriv s).deriv) t 0
  simpa [vecMul, dotProduct, Matrix.one_apply] using const

/-- The solutions of `p' = p ᵥ* G`, the distributions of the chain at the times `t`, tend to a
stationary vector. -/
theorem IsLongRun.tendsto_of_hasDerivAt [Fintype C] [DecidableEq C] (h : IsLongRun (uniform G) H Q)
    (hG : IsRateMatrix G) {m : ℕ} (hm : Reaches (uniform G) Q m) {p : ℝ → S → ℝ}
    (hp : ∀ t, HasDerivAt p (p t ᵥ* G) t) : Tendsto p atTop (𝓝 (p 0 ᵥ* (H * Q))) :=
  (((continuous_const.matrix_vecMul continuous_id (A := fun _ ↦ p 0)).tendsto _).comp
    (h.tendsto_exp hG hm)).congr fun t ↦ (eq_vecMul_exp_of_hasDerivAt hp t).symm

end Finite

/-! ## Certificates -/

section Certificate

variable {n : ℕ} {M : List ℕ} {R G : Matrix (Fin n) (Fin n) ℝ}

/-- A matrix is a rate matrix when its entries outside the diagonal are those of a matrix `R` with a
pattern, and its rows have sum `0`. -/
theorem Pattern.isRateMatrix (h : Pattern M R)
    (off : ∀ i j, if i = j then True else G i j = R i j)
    (sum : ∀ i, (List.ofFn (G i)).sum = 0) : IsRateMatrix G where
  nonneg i j hij := by
    have := off i j
    rw [ite_eq_right hij] at this
    exact this ▸ h.nonneg i j
  sum_eq_zero i := List.sum_ofFn.symm.trans (sum i)

/-- The chain in discrete time goes to the states with a positive rate, or stays. -/
theorem Pattern.uniform (h : Pattern M R) (hM : M.length = n)
    (off : ∀ i j, if i = j then True else G i j = R i j) :
    Pattern (lazyBits M) (Markov.uniform G) := by
  intro i j
  have hi : (i : ℕ) < M.length := hM ▸ i.isLt
  have row : (lazyBits M).getD i 0 = M.getD i 0 ||| 1 <<< (i : ℕ) := by
    simp [lazyBits, List.getD, hi]
  rw [row, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases hij : i = j
  · simpa [hij] using uniform_apply_self_pos G j
  · have hij' : (i : ℕ) ≠ j := fun e ↦ hij (Fin.ext e)
    have same := off i j
    rw [ite_eq_right hij] at same
    have entry := h i j
    have hr := inv_pos.mpr (maxRate_pos G)
    rw [uniform_apply_of_ne G hij, same]
    simp only [hij', decide_false, Bool.or_false]
    split_ifs at entry ⊢ with hb
    · exact mul_pos hr entry
    · rw [entry, mul_zero]

/-- The equations for the long run of a chain with rates, entry by entry. -/
theorem isLongRun_uniform_of_forall {r : ℕ} {H : Matrix (Fin n) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (left : ∀ i c, (List.ofFn fun j ↦ G i j * H j c).sum = 0)
    (right : ∀ c j, (List.ofFn fun i ↦ Q c i * G i j).sum = 0)
    (orthogonal : ∀ c d, (List.ofFn fun i ↦ Q c i * H i d).sum = if c = d then 1 else 0)
    (sum : ∀ c, (List.ofFn (Q c)).sum = 1) : IsLongRun (Markov.uniform G) H Q := by
  refine isLongRun_uniform ?_ ?_ ?_ fun c ↦ List.sum_ofFn.symm.trans (sum c)
  · ext i c
    rw [Matrix.mul_apply, Matrix.zero_apply, ← left i c, List.sum_ofFn]
  · ext c j
    rw [Matrix.mul_apply, Matrix.zero_apply, ← right c j, List.sum_ofFn]
  · ext c d
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthogonal, List.sum_ofFn]

/-- The data of a chain with rates and one closed class as those for several classes. -/
theorem isLongRun_uniform_of_stationary (hG : IsRateMatrix G) {π : Fin n → ℝ}
    (stationary : ∀ j, (List.ofFn fun i ↦ π i * G i j).sum = 0) (sum : (List.ofFn π).sum = 1) :
    IsLongRun (Markov.uniform G) (Matrix.of fun _ _ ↦ 1 : Matrix (Fin n) (Fin 1) ℝ)
      (Matrix.of fun _ ↦ π) :=
  isLongRun_uniform_of_forall
    (fun i _ ↦ by simpa [List.sum_ofFn] using hG.sum_eq_zero i) (fun _ j ↦ stationary j)
    (fun c d ↦ by simpa [Subsingleton.elim c d, List.sum_ofFn] using sum) (fun _ ↦ sum)

/-- **Rates, several classes.** The rows of `Q` are stationary distributions. The row vectors with
`q ᵥ* G = 0` are their combinations, and the stationary distributions are their convex
combinations. -/
theorem rates_nonneg_and_iff_exists {r : ℕ} {H : Matrix (Fin n) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (h : IsLongRun (Markov.uniform G) H Q) (hG : IsRateMatrix G)
    {m : ℕ} (hm : Reaches (Markov.uniform G) Q m) {a : Fin r → Fin n}
    (inside : ∀ c d, H (a c) d = if c = d then 1 else 0) :
    (∀ c, (∀ i, 0 ≤ Q c i) ∧ ∑ i, Q c i = 1) ∧
      (∀ q : Fin n → ℝ, q ᵥ* G = 0 ↔ ∃ b, q = b ᵥ* Q) ∧
        ∀ q : Fin n → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ q ᵥ* G = 0) ↔
          ∃ b, (∀ c, 0 ≤ b c) ∧ ∑ c, b c = 1 ∧ q = b ᵥ* Q := by
  simpa only [vecMul_uniform_eq_self_iff] using
    h.nonneg_and_iff_exists hG.uniform_mem (hm.lazy hG.uniform_mem) inside

section OneClass

variable {π : Fin n → ℝ} (h : IsLongRun (Markov.uniform G)
  (Matrix.of fun _ _ ↦ 1 : Matrix (Fin n) (Fin 1) ℝ) (Matrix.of fun _ ↦ π)) (hG : IsRateMatrix G)
  {m : ℕ} (hm : Reaches (Markov.uniform G) (Matrix.of fun _ ↦ π : Matrix (Fin 1) (Fin n) ℝ) m)

include h hG hm

/-- **Rates, one class.** The chain has exactly one stationary distribution. -/
theorem rates_nonneg_and_iff :
    (∀ i, 0 ≤ π i) ∧ ∀ q : Fin n → ℝ, q ᵥ* G = 0 ∧ ∑ i, q i = 1 ↔ q = π := by
  simpa only [vecMul_uniform_eq_self_iff] using
    h.nonneg_and_iff hG.uniform_mem (hm.lazy hG.uniform_mem)

/-- Every row of the matrix of the transition probabilities tends to the stationary
distribution. -/
theorem tendsto_exp_of_stationary :
    Tendsto (fun t : ℝ ↦ exp (t • G)) atTop (𝓝 (Matrix.of fun _ ↦ π)) := by
  rw [← ones_mul]
  exact h.tendsto_exp hG hm

/-- Every solution of `p' = p ᵥ* G` with the sum `1` tends to the stationary distribution. -/
theorem tendsto_of_hasDerivAt_of_stationary : ∀ p : ℝ → Fin n → ℝ,
    (∀ t, HasDerivAt p (p t ᵥ* G) t) → ∑ i, p 0 i = 1 → Tendsto p atTop (𝓝 π) := by
  intro p hp sum
  have limit := h.tendsto_of_hasDerivAt hG hm hp
  rw [ones_mul] at limit
  convert limit
  funext j
  simp [vecMul, dotProduct, ← sum_mul, sum]

end OneClass

end Certificate

end CAS.Probability.Markov
