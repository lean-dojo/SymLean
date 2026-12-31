/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Probability.Markov.LongRun
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Finite Markov chains as random processes

`IsMarkovChain P X μ` says that the random variables `X 0, X 1, …` form a Markov chain with the
transition matrix `P`: the probability of a path is the product of its transition probabilities and
of the probability of its first state.

## Main results

* `exists_isMarkovChain`: a chain exists for every stochastic matrix and every initial distribution.
* `IsMarkovChain.real_eq`: the distribution of `X n` is given by `P ^ n`.
* `IsMarkovChain.real_forall_notMem`: the probability to stay outside a set for `n` steps is given
  by the powers of `absorbing A P`, the chain that stops in `A`.
* `IsMarkovChain.tendsto_real`: the distribution of `X n` tends to a combination of the stationary
  distributions.

## References

* James R. Norris, *Markov Chains*, Cambridge University Press (1997), Sections 1.1 and 1.3,
  <https://doi.org/10.1017/CBO9780511810633>.
-/

@[expose] public section

open Matrix Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CAS.Probability.Markov

variable {S Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Matrix S S ℝ} {X : ℕ → Ω → S} {μ : Measure Ω}

/-- The random variables `X 0, X 1, …` form a Markov chain with the transition matrix `P`: a path of
length `n + 1` has the probability of its first `n` steps times the entry of `P` for the last
one. -/
structure IsMarkovChain (P : Matrix S S ℝ) (X : ℕ → Ω → S) (μ : Measure Ω) : Prop where
  /-- Every `X n` is a random variable. -/
  measurable (n : ℕ) : Measurable (X n)
  /-- The probability of a path. -/
  path (n : ℕ) (x : ℕ → S) : μ.real {ω | ∀ k ≤ n + 1, X k ω = x k} =
    μ.real {ω | ∀ k ≤ n, X k ω = x k} * P (x n) (x (n + 1))

section Absorbing

omit [MeasurableSpace S]

/-- The chain with the transition matrix `P` that stops in the set `A`. -/
def absorbing [DecidableEq S] (A : Set S) [DecidablePred (· ∈ A)] (P : Matrix S S ℝ) :
    Matrix S S ℝ :=
  fun i j ↦ if i ∈ A then (1 : Matrix S S ℝ) i j else P i j

variable [Fintype S] [DecidableEq S]

/-- Stopping in `A` turns a transition matrix into a transition matrix. -/
theorem absorbing_mem_rowStochastic (A : Set S) [DecidablePred (· ∈ A)]
    (hP : P ∈ rowStochastic ℝ S) : absorbing A P ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;> unfold absorbing <;>
    split_ifs
  · exact nonneg_of_mem_rowStochastic (one_mem (rowStochastic ℝ S))
  · exact hP.1 i j
  · exact sum_row_of_mem_rowStochastic (one_mem (rowStochastic ℝ S)) i
  · exact sum_row_of_mem_rowStochastic hP i

end Absorbing

namespace IsMarkovChain

section Paths

/-- The path up to the time `n`. -/
private def history (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Fin (n + 1) → S := fun k ↦ X k ω

private theorem measurable_history (h : IsMarkovChain P X μ) (n : ℕ) : Measurable (history X n) :=
  measurable_pi_iff.mpr fun k ↦ h.measurable k

variable [MeasurableSingletonClass S] [Finite S]

/-- To avoid a set up to the time `n` is an event. -/
theorem measurableSet_forall_notMem (h : IsMarkovChain P X μ) (A : Set S) (n : ℕ) :
    MeasurableSet {ω | ∀ k ≤ n, X k ω ∉ A} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun k ↦ .iInter fun _ ↦ h.measurable k (Set.toFinite A).measurableSet.compl

variable [IsProbabilityMeasure μ]

/-- The Markov property for a set of paths: whatever is known about the past, the chain goes from
`i` to `j` with probability `P i j`. -/
theorem real_and_step (h : IsMarkovChain P X μ) (n : ℕ) (T : Set (Fin (n + 1) → S)) (i j : S) :
    μ.real {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ T ∧ X n ω = i ∧ X (n + 1) ω = j} =
      μ.real {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ T ∧ X n ω = i} * P i j := by
  classical
  have := Fintype.ofFinite S
  have measurable_past := measurable_history h n
  let U : Finset (Fin (n + 1) → S) := {x | x ∈ T ∧ x (Fin.last n) = i}
  have past : {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ T ∧ X n ω = i} = history X n ⁻¹' U := by
    ext ω
    simp only [U, history, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_preimage]
    rfl
  have next : {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ T ∧ X n ω = i ∧ X (n + 1) ω = j} =
      history X n ⁻¹' U ∩ X (n + 1) ⁻¹' {j} := by
    ext ω
    simp only [U, history, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_singleton_iff, and_assoc]
    rfl
  have single (x : Fin (n + 1) → S) (hx : x ∈ U) :
      μ.real (history X n ⁻¹' {x} ∩ X (n + 1) ⁻¹' {j}) = μ.real (history X n ⁻¹' {x}) * P i j := by
    let y (k : ℕ) : S := if hk : k < n + 1 then x ⟨k, hk⟩ else j
    have hy : ∀ k (hk : k ≤ n), y k = x ⟨k, by omega⟩ := fun k hk ↦ dite_eq_left (by omega)
    have hj : y (n + 1) = j := dite_eq_right (by omega)
    have hi : y n = i := (hy n le_rfl).trans (mem_filter.mp hx).2.2
    have first : history X n ⁻¹' {x} = {ω | ∀ k ≤ n, X k ω = y k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, history, Fin.forall_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun hω k hk ↦ (hω k (by omega)).trans (hy k hk).symm,
        fun hω k hk ↦ (hω k (by omega)).trans (hy k (by omega))⟩
    have both : history X n ⁻¹' {x} ∩ X (n + 1) ⁻¹' {j} = {ω | ∀ k ≤ n + 1, X k ω = y k} := by
      rw [first]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hω, hω'⟩ k hk
        rcases hk.lt_or_eq with hk | rfl
        · exact hω k (by omega)
        · exact hω'.trans hj.symm
      · exact fun hω ↦ ⟨fun k hk ↦ hω k (by omega), (hω _ le_rfl).trans hj⟩
    rw [both, first, h.path n y, hi, hj]
  have cover (E : Set Ω) (hE : MeasurableSet E) : μ.real (history X n ⁻¹' U ∩ E) =
      ∑ x ∈ U, μ.real (history X n ⁻¹' {x} ∩ E) := by
    have : history X n ⁻¹' U ∩ E = ⋃ x ∈ U, history X n ⁻¹' {x} ∩ E := by
      ext ω
      simp
    rw [this, measureReal_biUnion_finset]
    · intro x _ y _ hxy
      refine Set.disjoint_left.mpr fun ω hx hy ↦ hxy ?_
      exact hx.1.symm.trans hy.1
    · exact fun x _ ↦ (measurable_past (measurableSet_singleton x)).inter hE
  have total := cover Set.univ .univ
  simp only [Set.inter_univ] at total
  rw [next, past, cover _ (h.measurable _ (measurableSet_singleton j)), total, sum_mul]
  exact sum_congr rfl single

end Paths

section Distribution

variable [MeasurableSingletonClass S] [IsProbabilityMeasure μ] [Fintype S] [DecidableEq S]

/-- The probability to avoid `A` up to the time `n` and to be in a state `j` outside `A`. -/
theorem real_forall_notMem_and (h : IsMarkovChain P X μ) (A : Set S) [DecidablePred (· ∈ A)]
    (n : ℕ) {j : S} (hj : j ∉ A) : μ.real {ω | (∀ k ≤ n, X k ω ∉ A) ∧ X n ω = j} =
      ((fun i ↦ μ.real {ω | X 0 ω = i}) ᵥ* absorbing A P ^ n) j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, vecMul_one]
    congr 1
    ext ω
    simp only [Nat.le_zero, forall_eq, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    rintro rfl
    exact hj
  | succ n ih =>
    have split : {ω | (∀ k ≤ n + 1, X k ω ∉ A) ∧ X (n + 1) ω = j} = ⋃ i ∈ (univ : Finset S),
        {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ {x | ∀ k, x k ∉ A} ∧ X n ω = i ∧
          X (n + 1) ω = j} := by
      ext ω
      simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, Fin.forall_iff,
        exists_and_left, exists_and_right, exists_eq', true_and]
      constructor
      · exact fun hω ↦ ⟨fun k hk ↦ hω.1 k (by omega), hω.2⟩
      · rintro ⟨hω, hω'⟩
        refine ⟨fun k hk ↦ ?_, hω'⟩
        rcases hk.lt_or_eq with hk | rfl
        · exact hω k hk
        · rwa [hω']
    have measurable_past := measurable_history h n
    rw [split, measureReal_biUnion_finset, pow_succ, ← vecMul_vecMul]
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [h.real_and_step n]
      by_cases hi : i ∈ A
      · have none : {ω | (fun k : Fin (n + 1) ↦ X k ω) ∈ {x | ∀ k, x k ∉ A} ∧ X n ω = i} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
          have := hω.1 (Fin.last n)
          exact this (by simpa [hω.2] using hi)
        have : absorbing A P i j = 0 := by
          rw [absorbing, ite_eq_left hi, Matrix.one_apply_ne]
          rintro rfl
          exact hj hi
        simp only [none, this, measureReal_empty, zero_mul, mul_zero]
      · have : absorbing A P i j = P i j := ite_eq_right hi
        simp only [← ih hi, this]
        congr 2
        ext ω
        simp only [Set.mem_ofPred_eq, Fin.forall_iff, Nat.lt_succ_iff]
    · intro a _ b _ hab
      exact Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.2.1.symm.trans hb.2.1)
    · intro i _
      exact (measurable_past (Set.toFinite {x | ∀ k, x k ∉ A}).measurableSet).inter
        ((h.measurable n (measurableSet_singleton i)).inter
          (h.measurable (n + 1) (measurableSet_singleton j)))

/-- **The distribution after `n` steps** is the initial distribution times `P ^ n`. -/
theorem real_eq (h : IsMarkovChain P X μ) (n : ℕ) (j : S) :
    μ.real {ω | X n ω = j} = ((fun i ↦ μ.real {ω | X 0 ω = i}) ᵥ* P ^ n) j := by
  have := h.real_forall_notMem_and ∅ n (Set.notMem_empty j)
  have none : absorbing (∅ : Set S) P = P := by
    ext i j
    simp [absorbing]
  simpa [none] using this

omit [MeasurableSpace S] [DecidableEq S] [MeasurableSingletonClass S] in
/-- An average over the first state is the value at the first state when it is known. -/
theorem sum_real_mul {i : S} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (f : S → ℝ) :
    ∑ a, μ.real {ω | X 0 ω = a} * f a = f i := by
  rw [Finset.sum_eq_single i]
  · have : μ.real {ω | X 0 ω = i} = 1 := by
      rw [measureReal_def, (measure_congr (eventuallyEqSet_univ.mpr h0)).trans measure_univ,
        ENNReal.toReal_one]
    rw [this, one_mul]
  · intro a _ ha
    have : μ.real {ω | X 0 ω = a} = 0 := by
      rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
      filter_upwards [h0] with ω hω hω'
      exact ha (hω'.symm.trans hω)
    rw [this, zero_mul]
  · simp

/-- The distribution after `n` steps from the state `i` is the row `i` of `P ^ n`. -/
theorem real_eq_of_ae (h : IsMarkovChain P X μ) {i : S} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (n : ℕ) (j : S) :
    μ.real {ω | X n ω = j} = (P ^ n) i j :=
  (h.real_eq n j).trans (sum_real_mul h0 fun a ↦ (P ^ n) a j)

/-- **Staying outside a set.** From `i`, the probability to avoid `A` up to the time `n` is the sum
of the entries of `absorbing A P ^ n` in the row `i` outside `A`. -/
theorem real_forall_notMem (h : IsMarkovChain P X μ) (A : Set S) [DecidablePred (· ∈ A)] {i : S}
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (n : ℕ) : μ.real {ω | ∀ k ≤ n, X k ω ∉ A} =
      (absorbing A P ^ n *ᵥ fun j ↦ if j ∈ A then 0 else 1) i := by
  have split : {ω | ∀ k ≤ n, X k ω ∉ A} =
      ⋃ j ∈ univ.filter (· ∉ A), {ω | (∀ k ≤ n, X k ω ∉ A) ∧ X n ω = j} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hω ↦ ⟨X n ω, hω n le_rfl, hω, rfl⟩, fun ⟨_, _, hω, _⟩ ↦ hω⟩
  rw [split, measureReal_biUnion_finset]
  · rw [sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ A
    · simp [hj]
    · simp only [hj, not_false_eq_true, ite_true, ite_false, mul_one]
      rw [h.real_forall_notMem_and A n hj]
      exact sum_real_mul h0 fun a ↦ (absorbing A P ^ n) a j
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.2.symm.trans hb.2)
  · intro j _
    exact (h.measurableSet_forall_notMem A n).inter (h.measurable n (measurableSet_singleton j))

/-- **Convergence in distribution.** From `i`, the probability of `j` at the time `n` tends to
`(H * Q) i j`. -/
theorem tendsto_real {C : Type*} [Fintype C] [DecidableEq C] {H : Matrix S C ℝ} {Q : Matrix C S ℝ}
    (h : IsMarkovChain P X μ) (hP : P ∈ rowStochastic ℝ S) (hrun : IsLongRun P H Q) {m : ℕ}
    (hm : Reaches P Q m) {i : S} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (j : S) :
    Tendsto (fun n ↦ μ.real {ω | X n ω = j}) atTop (𝓝 ((H * Q) i j)) :=
  (((continuous_id.matrix_elem i j).tendsto _).comp (hrun.tendsto_pow hP hm)).congr fun n ↦
    (h.real_eq_of_ae h0 n j).symm

end Distribution

end IsMarkovChain

/-! ## Existence -/

variable [Fintype S] [MeasurableSingletonClass S]

/-- The measure on `S` with the probabilities `q j`. -/
noncomputable def pointMeasure (q : S → ℝ) : Measure S :=
  ∑ j, ENNReal.ofReal (q j) • Measure.dirac j

/-- The measure of a state is its probability, `0` for a negative number. -/
theorem pointMeasure_singleton (q : S → ℝ) (j : S) :
    pointMeasure q {j} = ENNReal.ofReal (q j) := by
  classical
  simp [pointMeasure, Set.indicator_apply]

omit [MeasurableSingletonClass S] in
/-- Nonnegative probabilities with the sum `1` give a probability measure. -/
theorem isProbabilityMeasure_pointMeasure {q : S → ℝ} (hq : ∀ j, 0 ≤ q j) (hsum : ∑ j, q j = 1) :
    IsProbabilityMeasure (pointMeasure q) := by
  refine ⟨?_⟩
  simp [pointMeasure, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hq j, hsum]

/-- The first state of a trajectory has the initial distribution. -/
private theorem real_trajMeasure_zero {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (μ₀ : Measure (Y 0)) (κ : (n : ℕ) → Kernel (Π i : Iic n, Y i) (Y (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {E : Set (Y 0)} (hE : MeasurableSet E) :
    (Kernel.trajMeasure μ₀ κ).real {x | x 0 ∈ E} = μ₀.real E := by
  have first : (Kernel.trajMeasure μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun i : Iic 0 ↦ Y i).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have measurable :=
    (by fun_prop : Measurable fun y : Π i : Iic 0, Y i ↦ y ⟨0, mem_Iic.mpr le_rfl⟩) hE
  exact (map_measureReal_apply (Preorder.measurable_frestrictLe 0) measurable).symm.trans <|
    (congrArg (fun ν ↦ ν.real ((fun y ↦ y ⟨0, mem_Iic.mpr le_rfl⟩) ⁻¹' E)) first).trans <|
      map_measureReal_apply (MeasurableEquiv.measurable _) measurable

/-- **Existence.** For every stochastic matrix `P` and all probabilities `q` of the first state,
there is a chain with the transition matrix `P`, on the space of the paths. -/
theorem exists_isMarkovChain [DecidableEq S] (hP : P ∈ rowStochastic ℝ S) {q : S → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hsum : ∑ j, q j = 1) : ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
      IsMarkovChain P (fun n x ↦ x n) μ ∧ ∀ i, μ.real {x | x 0 = i} = q i := by
  have := isProbabilityMeasure_pointMeasure hq hsum
  have (i : S) : IsProbabilityMeasure (pointMeasure (P i)) :=
    isProbabilityMeasure_pointMeasure (hP.1 i) (sum_row_of_mem_rowStochastic hP i)
  let κ (n : ℕ) : Kernel (Π _ : Iic n, S) S :=
    Kernel.ofFunOfCountable fun x ↦ pointMeasure (P (x ⟨n, mem_Iic.mpr le_rfl⟩))
  have (n : ℕ) : IsMarkovKernel (κ n) := ⟨fun x ↦ by
    change IsProbabilityMeasure (pointMeasure _)
    infer_instance⟩
  let μ := Kernel.trajMeasure (X := fun _ ↦ S) (pointMeasure q) κ
  have cylinder (n : ℕ) (x : ℕ → S) : {y : ℕ → S | ∀ k ≤ n, y k = x k} =
      Preorder.frestrictLe (π := fun _ ↦ S) n ⁻¹' {Preorder.frestrictLe (π := fun _ ↦ S) n x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Preorder.frestrictLe_apply, Subtype.forall, mem_Iic]
  refine ⟨μ, inferInstance, ⟨fun n ↦ measurable_pi_apply n, fun n x ↦ ?_⟩, fun i ↦ ?_⟩
  · have joint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ S) (μ₀ := pointMeasure q) (κ := κ) (a := n)
    have joint := congrArg (· ({Preorder.frestrictLe (π := fun _ ↦ S) n x} ×ˢ
      {x (n + 1)})) joint
    have both : {y : ℕ → S | ∀ k ≤ n + 1, y k = x k} =
        (fun y ↦ (Preorder.frestrictLe (π := fun _ ↦ S) n y, y (n + 1))) ⁻¹'
          ({Preorder.frestrictLe (π := fun _ ↦ S) n x} ×ˢ {x (n + 1)}) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        funext_iff, Preorder.frestrictLe_apply, Subtype.forall, mem_Iic]
      constructor
      · exact fun hy ↦ ⟨fun k hk ↦ hy k (by omega), hy _ le_rfl⟩
      · rintro ⟨hy, hy'⟩ k hk
        rcases hk.lt_or_eq with hk | rfl
        · exact hy k (by omega)
        · exact hy'
    rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (by fun_prop)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)), ← both, ← cylinder] at joint
    have row : κ n (Preorder.frestrictLe n x) {x (n + 1)} = ENNReal.ofReal (P (x n) (x (n + 1))) :=
      pointMeasure_singleton _ _
    rw [measureReal_def, measureReal_def, ← joint, row, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hP.1 _ _)]
  · have first := real_trajMeasure_zero (Y := fun _ ↦ S) (pointMeasure q) κ
      (measurableSet_singleton i)
    exact first.trans ((congrArg ENNReal.toReal (pointMeasure_singleton q i)).trans
      (ENNReal.toReal_ofReal (hq i)))

end CAS.Probability.Markov
