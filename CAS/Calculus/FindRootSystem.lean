/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.FDeriv
public import CAS.Continuum.IntervalEval.Digits
public import CAS.Continuum.MatrixVerification.IntegerCheck

/-!
# Certified zeros of systems and certified solutions of linear systems

Two checks in integer arithmetic on enclosures computed by `DigitsEval.eval`:

* `systemCheck` for `n` checked expressions in `n` variables: `existsUnique_zero_of_systemCheck`
  gives exactly one common zero within `radius` of `center` in every coordinate.
* `linearCheck` for a linear system `A x = b` whose entries are closed expressions:
  `solution_of_linearCheck` gives exactly one solution, within `radius` of `center` in every
  coordinate.

Both use the approximate inverse of a `MatrixVerification.ScaledInverse`, for the Jacobian on the
box in the first case and for `A` in the second.

## Implementation notes

`encloseTest` compares the enclosure of one expression with an integer midpoint and radius, and
`validTest` checks on a box that no denominator or argument of a logarithm vanishes and that every
argument of a square root and base of a real power is positive, as `Verified.Expr.ValidAt` asks for
the derivative. The partial derivatives are the simplified ones, `closedPartial`. Everything else is
integer arithmetic (`ScaledInverse.matrixTest`, `ScaledInverse.stepTest`). Existence and uniqueness
are `CAS.Analysis.Stability.existsUnique_zero` in the maximum norm, whose closed balls are the boxes
of the statement.

The one-variable command `#cas [findRoot x in [a, b]] f` keeps its own check
(`CAS/Calculus/FindRoot.lean`), which needs only signs and no approximate inverse.

## References

* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>. Sections 10
  and 13 for linear and nonlinear systems.
* R. Krawczyk, "Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken",
  *Computing* 4 (1969), pp. 187-201, <https://doi.org/10.1007/BF02234767>.
-/

@[expose] public section

namespace CAS.Verified.Expr

open CAS.Continuum
open CAS.Continuum.MatrixVerification
open Metric

variable {n : ℕ}

/-! ## Tests of one expression -/

/-- The enclosure of `expr` on `env` lies within `rad / 2 ^ bits` of `mid / 2 ^ bits`. -/
def encloseTest {ι : Type*} (p : DigitsEval.Precision) (env : ι → RationalInterval)
    (expr : Verified.Expr ι) (bits : ℕ) (mid : ℤ) (rad : ℕ) : Bool :=
  match DigitsEval.eval p env expr with
  | some I => decide (((mid - rad : ℤ) : ℚ) ≤ 2 ^ bits * I.lo) &&
      decide (2 ^ bits * I.hi ≤ ((mid + rad : ℤ) : ℚ))
  | none => false

/-- If `encloseTest` passes, the value of the expression is within the radius of the midpoint. -/
theorem abs_eval_sub_le_of_encloseTest {ι : Type*} {p : DigitsEval.Precision}
    {env : ι → RationalInterval} {expr : Verified.Expr ι} {bits : ℕ} {mid : ℤ} {rad : ℕ}
    (h : encloseTest p env expr bits mid rad = true) {ρ : ι → ℝ}
    (hρ : ∀ i, (env i).MemReal (ρ i)) : |2 ^ bits * expr.eval ρ - mid| ≤ rad := by
  unfold encloseTest at h
  split at h
  · rename_i I hI
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hmem := DigitsEval.eval_sound p env ρ hρ expr hI
    have hlo : ((mid - rad : ℤ) : ℝ) ≤ 2 ^ bits * I.lo := by exact_mod_cast h.1
    have hhi : (2 : ℝ) ^ bits * I.hi ≤ ((mid + rad : ℤ) : ℝ) := by exact_mod_cast h.2
    push_cast at hlo hhi
    have hpow : (0 : ℝ) ≤ 2 ^ bits := by positivity
    rw [abs_le]
    constructor <;>
      linarith [mul_le_mul_of_nonneg_left hmem.1 hpow, mul_le_mul_of_nonneg_left hmem.2 hpow]
  · cases h

/-- Every denominator and logarithm argument of `expr` has an enclosure on `env` without `0`, and
every square root argument and real power base a positive one. -/
def validTest {ι : Type*} (p : DigitsEval.Precision) (env : ι → RationalInterval)
    (expr : Verified.Expr ι) : Bool :=
  expr.validityRequirements.nonzero.all (fun a ↦ match DigitsEval.eval p env a with
    | some I => decide (0 < I.lo) || decide (I.hi < 0)
    | none => false) &&
  expr.validityRequirements.positive.all fun a ↦ match DigitsEval.eval p env a with
    | some I => decide (0 < I.lo)
    | none => false

/-- If `validTest` passes, the expression is valid at every point of the box. -/
theorem validAt_of_validTest {ι : Type*} {p : DigitsEval.Precision} {env : ι → RationalInterval}
    {expr : Verified.Expr ι} (h : validTest p env expr = true) {ρ : ι → ℝ}
    (hρ : ∀ i, (env i).MemReal (ρ i)) : expr.ValidAt ρ := by
  simp only [validTest, Bool.and_eq_true, List.all_eq_true] at h
  refine ValidityRequirements.validAt_of_holds ρ expr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hnz := h.1 a ha
    split at hnz
    · rename_i I hI
      have hmem := DigitsEval.eval_sound p env ρ hρ a hI
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnz
      rcases hnz with hlo | hhi
      · exact (lt_of_lt_of_le (by exact_mod_cast hlo) hmem.1).ne'
      · exact (lt_of_le_of_lt hmem.2 (by exact_mod_cast hhi)).ne
    · cases hnz
  · have hpos := h.2 a ha
    split at hpos
    · rename_i I hI
      exact lt_of_lt_of_le (by exact_mod_cast of_decide_eq_true hpos)
        (DigitsEval.eval_sound p env ρ hρ a hI).1
    · cases hpos

/-! ## Systems of equations -/

/-- The Jacobian matrix of a system of expressions, from the simplified partial derivatives. -/
noncomputable def jacobian (f : Fin n → Verified.Expr (Fin n)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (closedPartial j (f i)).eval x

/-- At a point where every expression is valid, the system has the derivative `jacobian f x`, for
the maximum norm on `Fin n → ℝ`. -/
theorem hasFDerivAt_system {f : Fin n → Verified.Expr (Fin n)} {x : Fin n → ℝ}
    (h : ∀ i, (f i).ValidAt x) :
    HasFDerivAt (fun y i ↦ (f i).eval y) (jacobian f x).mulVecLin.toContinuousLinearMap x := by
  rw [hasFDerivAt_pi']
  intro i
  have hval : (f i).ValidAt (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) := h i
  have houter := (hasFDerivAt_eval (f i) (WithLp.toLp 2 x) hval).differentiableAt.hasFDerivAt
  have hcomp := houter.comp x
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm.hasFDerivAt
  refine (hcomp.congr_fderiv ?_ : HasFDerivAt (fun y : Fin n → ℝ ↦ (f i).eval y) _ x)
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  refine (fderiv_eval_apply_eq_sum_closedPartial (f i) (WithLp.toLp 2 x) _ hval).trans ?_
  simp [jacobian, Matrix.mulVec, dotProduct, mul_comm]

/-- The box of the points within `radius` of `center`, for `0 ≤ radius`. -/
def boxAround (center : Fin n → ℚ) (radius : ℚ) (h : 0 ≤ radius) (i : Fin n) : RationalInterval :=
  .ofBounds (center i - radius) (center i + radius) (by linarith)

/-- The check of a zero of the system `f` within `radius` of `center`: the expressions are valid on
the box, `data` encloses the Jacobian there, `mid` and `rad` enclose the values at the center, and
the two integer tests of `data` pass. -/
def systemCheck (p : DigitsEval.Precision) (f : Fin n → Verified.Expr (Fin n))
    (center : Fin n → ℚ) (radius : ℚ) (data : ScaledInverse n) (mid : Fin n → ℤ)
    (rad : Fin n → ℕ) : Bool :=
  if h : 0 ≤ radius then
    data.matrixTest && data.stepTest mid rad radius &&
    decide (∀ i, encloseTest p (fun k ↦ .const (center k)) (f i) data.bits (mid i) (rad i) = true ∧
      validTest p (boxAround center radius h) (f i) = true ∧
      ∀ j, encloseTest p (boxAround center radius h) (closedPartial j (f i)) data.bits
        (data.mid i j) (data.rad i j) = true)
  else false

/-- **Certified zeros of systems.** If `systemCheck` passes, the expressions `f` have exactly one
common zero whose coordinates are within `radius` of those of `center`. The statement takes the
center as real numbers `c` and the system as an equivalent proposition `P`, in the notation of the
caller. -/
theorem existsUnique_zero_of_systemCheck {p : DigitsEval.Precision}
    {f : Fin n → Verified.Expr (Fin n)} {center : Fin n → ℚ} {radius : ℚ} {data : ScaledInverse n}
    {mid : Fin n → ℤ} {rad : Fin n → ℕ}
    (h : systemCheck p f center radius data mid rad = true) {c : Fin n → ℝ}
    (hc : (fun i ↦ (center i : ℝ)) = c) {P : (Fin n → ℝ) → Prop}
    (hP : ∀ x, (∀ i, (f i).eval x = 0) ↔ P x) :
    ∃! x : Fin n → ℝ, (∀ i, |x i - c i| ≤ radius) ∧ P x := by
  subst hc
  simp only [← hP]
  unfold systemCheck at h
  split_ifs at h with hradius
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hmatrix, hstep⟩, hall⟩ := h
  have hradius' : (0 : ℝ) ≤ radius := by exact_mod_cast hradius
  set c : Fin n → ℝ := fun i ↦ center i with hc
  set R := data.realInverse.mulVecLin.toContinuousLinearMap
  have hball (x : Fin n → ℝ) : x ∈ closedBall c radius ↔ ∀ i, |x i - center i| ≤ radius := by
    rw [mem_closedBall, dist_pi_le_iff hradius']
    rfl
  have hbox {x : Fin n → ℝ} (hx : x ∈ closedBall c radius) (i : Fin n) :
      (boxAround center radius hradius i).MemReal (x i) := by
    have hi := abs_le.mp ((hball x).mp hx i)
    refine RationalInterval.memReal_ofBounds _ ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hcert {x : Fin n → ℝ} (hx : x ∈ closedBall c radius) :
      data.entryBounds.IsCertified (data.candidate (jacobian f x)) :=
    ScaledInverse.isCertified hmatrix fun i j ↦
      abs_eval_sub_le_of_encloseTest ((hall i).2.2 j) (hbox hx)
  have hres {x : Fin n → ℝ} (hx : x ∈ closedBall c radius) :
      ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) -
        R.comp (jacobian f x).mulVecLin.toContinuousLinearMap‖₊ ≤
          (data.candidate 0).residualBound :=
    ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun z ↦
      data.entryBounds.norm_sub_mulVec_le _ (hcert hx) z
  have hcenter : c ∈ closedBall c radius := mem_closedBall_self hradius'
  have hq : (data.candidate 0).residualBound < 1 := by exact_mod_cast (hcert hcenter).2.2
  have hvalue := ScaledInverse.norm_mulVec_le (J := 0) hmatrix hstep hradius
    (v := fun i ↦ (f i).eval c) fun k ↦
      abs_eval_sub_le_of_encloseTest (hall k).1 fun i ↦ RationalInterval.memReal_const _
  have hzero := CAS.Analysis.Stability.existsUnique_zero (R := R) (f := fun y i ↦ (f i).eval y)
    (CAS.Analysis.Stability.injective_of_comp (𝕜 := ℝ) rfl
      ((hres hcenter).trans_lt hq)) hq (c := c) (r := radius)
    (CAS.Analysis.Stability.lipschitzOnWith_of_hasFDerivWithinAt (𝕜 := ℝ) (convex_closedBall _ _)
      (fun x hx ↦ (hasFDerivAt_system fun i ↦
        validAt_of_validTest (hall i).2.1 (hbox hx)).hasFDerivWithinAt) fun x hx ↦ hres hx)
    (by
      have : ‖R fun i ↦ (f i).eval c‖ ≤ (1 - (data.candidate 0).residualBound) * radius := hvalue
      linarith)
  simpa only [hball, funext_iff, Pi.zero_apply] using hzero

/-! ## Linear systems -/

/-- The check of a linear system with closed entries: `data` encloses the matrix `A`, `mid` and
`rad` enclose the residual `A center - b`, and the two integer tests of `data` pass. -/
def linearCheck (p : DigitsEval.Precision) (A : Fin n → Fin n → Verified.Expr (Fin 0))
    (b : Fin n → Verified.Expr (Fin 0)) (center : Fin n → ℚ) (radius : ℚ) (data : ScaledInverse n)
    (mid : Fin n → ℤ) (rad : Fin n → ℕ) : Bool :=
  decide (0 ≤ radius) && data.matrixTest && data.stepTest mid rad radius &&
    decide (∀ i, encloseTest p DigitsEval.closedEnv
      (.sub (addList (List.ofFn fun j ↦ .mul (A i j) (.rat (center j).num (center j).den))) (b i))
        data.bits (mid i) (rad i) = true ∧
      ∀ j, encloseTest p DigitsEval.closedEnv (A i j) data.bits (data.mid i j) (data.rad i j) =
        true)

/-- **Certified solutions of linear systems.** If `linearCheck` passes, the real system `A x = b`
has exactly one solution, and its coordinates are within `radius` of those of `center`. The
statement takes the matrix `M`, the right side `v` and the center `c` in the notation of the
caller. -/
theorem solution_of_linearCheck {p : DigitsEval.Precision}
    {A : Fin n → Fin n → Verified.Expr (Fin 0)} {b : Fin n → Verified.Expr (Fin 0)}
    {center : Fin n → ℚ} {radius : ℚ} {data : ScaledInverse n} {mid : Fin n → ℤ} {rad : Fin n → ℕ}
    (h : linearCheck p A b center radius data mid rad = true) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : (fun i j ↦ (A i j).eval Fin.elim0) = M) {v : Fin n → ℝ}
    (hv : (fun i ↦ (b i).eval Fin.elim0) = v) {c : Fin n → ℝ}
    (hc : (fun i ↦ (center i : ℝ)) = c) :
    (∃! x : Fin n → ℝ, M.mulVec x = v) ∧
      ∀ x : Fin n → ℝ, M.mulVec x = v → ∀ i, |x i - c i| ≤ radius := by
  subst hc
  simp only [linearCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hradius, hmatrix⟩, hstep⟩, hall⟩ := h
  have hclosed : ∀ i : Fin 0, (DigitsEval.closedEnv i).MemReal ((Fin.elim0 : Fin 0 → ℝ) i) :=
    fun i ↦ i.elim0
  have hencloses : data.Encloses M := fun i j ↦ by
    simpa [← hM] using abs_eval_sub_le_of_encloseTest ((hall i).2 j) hclosed
  have hunit : IsUnit M :=
    data.entryBounds.matrix_isUnit (data.candidate M) (ScaledInverse.isCertified hmatrix hencloses)
  have hres (k : Fin n) :
      |2 ^ data.bits * (M.mulVec (fun i ↦ (center i : ℝ)) - v) k - mid k| ≤ rad k := by
    have hk := abs_eval_sub_le_of_encloseTest (hall k).1 hclosed
    rw [show ∀ (x y : Verified.Expr (Fin 0)) (ρ : Fin 0 → ℝ), (x.sub y).eval ρ =
      x.eval ρ - y.eval ρ from fun _ _ _ ↦ rfl, eval_addList_ofFn] at hk
    simpa [← hM, ← hv, Verified.Expr.eval, Matrix.mulVec, dotProduct,
      Rat.num_div_den, ← Rat.cast_def] using hk
  have hinverse : M.mulVec (M⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      Matrix.one_mulVec]
  exact ⟨⟨_, hinverse, fun y hy ↦ Matrix.mulVec_injective_of_isUnit hunit (hy.trans hinverse.symm)⟩,
    fun x hx i ↦ ScaledInverse.abs_sub_le_of_mulVec_eq hmatrix hstep hradius hencloses hres hx i⟩

end CAS.Verified.Expr
