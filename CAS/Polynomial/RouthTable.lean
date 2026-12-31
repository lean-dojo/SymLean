/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.ClosedStability
public import CAS.Polynomial.Hurwitz
public import CAS.Polynomial.PointIdentity
public import CAS.Polynomial.Sparse
public import CAS.Polynomial.Sparse.MultivariateGcd

/-!
# Routh's table with parameters

The coefficients of the polynomial are polynomials in parameters with rational coefficients. A
table is a list of steps that the kernel checks by polynomial identities, with no division, and
its first column gives the conditions on the parameters under which every root has negative real
part, or for `schurTable` absolute value less than `1`.

## Main definitions

* `RouthStep`: one row of the table, with the condition that it adds.
* `routhTable`, `schurTable`: the check of a table.
* `stabilityCertified`: the check of a whole test, for a `StabilityRegion`.
* `routhSteps`, `schurSteps`: the untrusted search for the steps.

## Main results

* `hurwitzStable_iff_of_routhTable`, `schurStable_iff_of_schurTable`: at every value of the
  parameters where the polynomials assumed positive are positive, the polynomial is stable exactly
  when each condition of the table holds.
* `forall_contains_iff_of_stabilityCertified`: the same about any predicate that holds exactly at
  the roots, for a checked test.

## Implementation notes

The polynomials of a certificate are expressions, and the checks take the test for zero as an
argument. In a proof it is `vanishesAt` at one point for all identities of the table
(`commonExponents`): the kernel evaluates the products of the table at integers, where a product of
sparse polynomials would compare the monomials of all products of terms.

In Routh's table the entries of row `i + 1` are quotients by the first entry of row `i`, a
polynomial in the parameters. We keep the entries polynomial: `RouthRow` multiplies the new row by
the first entry, and a step may divide the row by any product of a positive rational and
polynomials that are positive under the assumptions and the conditions so far. With these
divisions the first column consists of divisors of Hurwitz's determinants, since the row before
the division is one of these determinants times the row of determinants (Gantmacher, Chapter XV).
A step divides the first entry of its row in the same way before it becomes a condition.

A table ends early at a condition that is a constant `c ≤ 0`: the polynomial is then unstable for
every value of the parameters.

## References

* Felix R. Gantmacher, *The Theory of Matrices*, vol. 2, Chelsea (1959), Chapter XV, Sections 3
  and 6.
-/

@[expose] public section

namespace CAS.Polynomial

open CAS.Verified CAS.Verified.Expr.Alg
open Sparse (isZero storeExponents)

variable {n : ℕ}

/-- A positive factor: a rational number times a product of polynomials, given by their positions
in the list of the polynomials known to be positive. -/
structure PositiveFactor where
  /-- The rational factor, which the check requires to be positive. -/
  scale : ℚ
  /-- The positions of the polynomial factors, with repetition. A position past the end of the
  list stands for `1`. -/
  positions : List ℕ

/-- The polynomial of a positive factor over the polynomials `known`. -/
def PositiveFactor.expr (known : List (Expr (Fin n))) (f : PositiveFactor) : Expr (Fin n) :=
  f.positions.foldl (fun p i ↦ .mul p (known.getD i (.nat 1))) (.rat f.scale.num f.scale.den)

/-- One step of the table for the coefficients `a :: b :: xs`, with polynomials of the type `P`. -/
structure RouthStep (P : Type) where
  /-- The condition `0 < condition`, equivalent to `0 < b`. -/
  condition : P
  /-- The positive factor `b / condition`. -/
  conditionFactor : PositiveFactor
  /-- The coefficients after `b` in the next polynomial. -/
  row : List P
  /-- The positive factor `c` of `RouthRow a b c xs row`. -/
  rowFactor : PositiveFactor

/-- The step with the function `f` applied to its polynomials. -/
def RouthStep.map {P Q : Type} (f : P → Q) (step : RouthStep P) : RouthStep Q :=
  { step with condition := f step.condition, row := step.row.map f }

/-- The check of `RouthRow` on polynomials in the parameters. Here and below, `zero` is a test for
polynomials that are zero. -/
def routhRowHolds (zero : Expr (Fin n) → Bool) (a b c : Expr (Fin n)) :
    List (Expr (Fin n)) → List (Expr (Fin n)) → Bool
  | [], [] => true
  | [x], [y] => zero (.sub (.mul c y) (.mul b x))
  | x :: x' :: xs, y :: y' :: ys =>
      zero (.sub (.mul c y) (.sub (.mul b x) (.mul a x'))) &&
        zero (.sub y' x') && routhRowHolds zero a b c xs ys
  | _, _ => false

/-- Whether an expression is a constant `c ≤ 0`. -/
def isNonpositiveConstant (p : Expr (Fin n)) : Bool :=
  p.constant?.any (· ≤ 0)

/-- Check the steps for the coefficients `a :: rest`, where `a` and the polynomials `known` are
positive. The steps end at the constant polynomial, or at a condition that is a constant
`c ≤ 0`. -/
def routhTable (zero : Expr (Fin n) → Bool) : List (Expr (Fin n)) → Expr (Fin n) →
    List (Expr (Fin n)) → List (RouthStep (Expr (Fin n))) → Bool
  | _, _, [], [] => true
  | known, a, b :: xs, step :: steps =>
      decide (0 < step.conditionFactor.scale) &&
        zero (.sub b (.mul step.condition (step.conditionFactor.expr known))) &&
        ((isNonpositiveConstant step.condition && steps.isEmpty) ||
          (decide (0 < step.rowFactor.scale) &&
            routhRowHolds zero a b (step.rowFactor.expr (step.condition :: known)) xs step.row &&
            routhTable zero (step.condition :: known) b step.row steps))
  | _, _, _, _ => false

/-- An expression that passes `isNonpositiveConstant` is positive at no parameter values. -/
theorem not_pos_of_isNonpositiveConstant {p : Expr (Fin n)} (h : isNonpositiveConstant p = true)
    (ρ : Fin n → ℝ) : ¬ 0 < p.eval ρ := by
  obtain ⟨c, hc, h0⟩ := (Option.any_eq_true ..).mp h
  rw [Expr.eval_eq_of_constant? hc, not_lt]
  exact_mod_cast of_decide_eq_true h0

/-- A factor with a positive scale is positive at `ρ` when the polynomials `known` are. -/
theorem PositiveFactor.expr_pos {known : List (Expr (Fin n))} {ρ : Fin n → ℝ}
    (hknown : ∀ p ∈ known, 0 < p.eval ρ) {f : PositiveFactor} (hf : 0 < f.scale) :
    0 < (f.expr known).eval ρ := by
  have key : ∀ (is : List ℕ) (p : Expr (Fin n)), 0 < p.eval ρ → 0 <
      (is.foldl (fun p i ↦ .mul p (known.getD i (.nat 1))) p).eval ρ := by
    intro is
    induction is with
    | nil => exact fun p hp ↦ hp
    | cons i is ih =>
        refine fun p hp ↦ ih _ (mul_pos hp ?_)
        rcases lt_or_ge i known.length with hi | hi
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hknown _ (List.getElem_mem hi)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]
          simp
  refine key _ _ ?_
  rw [Expr.eval, ← Rat.cast_def]
  exact_mod_cast hf

/-- Rows that pass `routhRowHolds` satisfy `RouthRow` at the parameter values `ρ`, when `zero`
accepts only polynomials that are `0` at `ρ`. -/
theorem routhRow_of_routhRowHolds {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0) {a b c : Expr (Fin n)} :
    ∀ {xs ys : List (Expr (Fin n))}, routhRowHolds zero a b c xs ys = true →
      RouthRow (a.eval ρ) (b.eval ρ) (c.eval ρ) (xs.map (·.eval ρ)) (ys.map (·.eval ρ))
  | [], [], _ => trivial
  | [_], [_], h => (sub_eq_zero.mp (hzero _ h))
  | _ :: _ :: _, _ :: _ :: _, h => by
      simp only [routhRowHolds, Bool.and_eq_true] at h
      exact ⟨(sub_eq_zero.mp (hzero _ h.1.1)), (sub_eq_zero.mp (hzero _ h.1.2)),
        routhRow_of_routhRowHolds hzero h.2⟩
  | [], _ :: _, h => by simp [routhRowHolds] at h
  | _ :: _, [], h => by simp [routhRowHolds] at h
  | [_], _ :: _ :: _, h => by simp [routhRowHolds] at h
  | _ :: _ :: _, [_], h => by simp [routhRowHolds] at h

/-- Routh's criterion from a checked table: where the polynomials `known` and the leading
coefficient `a` are positive, every root of `a :: rest` has negative real part exactly when each
condition of the table is positive. -/
theorem hurwitzStable_iff_of_routhTable {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0) :
    ∀ {steps : List (RouthStep (Expr (Fin n)))} {known : List (Expr (Fin n))} {a : Expr (Fin n)}
    {rest : List (Expr (Fin n))}, routhTable zero known a rest steps = true →
    (∀ p ∈ known, 0 < p.eval ρ) → 0 < a.eval ρ →
    (HurwitzStable ((a :: rest).map (·.eval ρ)) ↔
      ∀ step ∈ steps, 0 < step.condition.eval ρ)
  | [], _, _, [], _, _, ha => by simpa using hurwitzStable_singleton ha.ne'
  | step :: steps, known, a, b :: xs, h, hknown, ha => by
      simp only [routhTable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hscale, hb⟩, h⟩ := h
      have hfactor := PositiveFactor.expr_pos hknown hscale
      have hb := (sub_eq_zero.mp (hzero _ hb))
      rw [Expr.eval] at hb
      have hbpos : 0 < b.eval ρ ↔ 0 < step.condition.eval ρ := by
        rw [hb]; exact mul_pos_iff_of_pos_right hfactor
      rw [List.forall_mem_cons]
      rcases h with ⟨hconst, -⟩ | ⟨⟨hrow, hholds⟩, htable⟩
      · -- A condition that is a constant `c ≤ 0`: neither side holds.
        have hle := not_pos_of_isNonpositiveConstant hconst ρ
        refine iff_of_false (fun hst ↦ hle (hbpos.mp ?_)) fun h ↦ hle h.1
        simpa using (HurwitzStable.routh_inequality ha hst).1 (by simp)
      · by_cases hpos : 0 < step.condition.eval ρ
        · have hknown' : ∀ p ∈ step.condition :: known, 0 < p.eval ρ :=
            List.forall_mem_cons.mpr ⟨hpos, hknown⟩
          simp only [List.map_cons]
          rw [HurwitzStable.routh_step ha (fun _ ↦ PositiveFactor.expr_pos hknown' hrow)
            (routhRow_of_routhRowHolds hzero hholds), hbpos, ← List.map_cons,
            hurwitzStable_iff_of_routhTable hzero htable hknown' (hbpos.mpr hpos)]
        · refine iff_of_false (fun hst ↦ hpos (hbpos.mp ?_)) fun h ↦ hpos h.1
          simpa using (HurwitzStable.routh_inequality ha hst).1 (by simp)
  | [], _, _, _ :: _, h, _, _ => by simp [routhTable] at h
  | _ :: _, _, _, [], h, _, _ => by simp [routhTable] at h

/-- The transform of `schurTransform` for coefficients that are expressions. -/
def schurExprs (coefficients : List (Expr (Fin n))) : List (Expr (Fin n)) :=
  schurTransformWith .add .sub (.nat 0) coefficients

/-- The values of the transformed expressions are the transform of the values. -/
theorem map_eval_schurExprs (ρ : Fin n → ℝ) (coefficients : List (Expr (Fin n))) :
    (schurExprs coefficients).map (·.eval ρ) = schurTransform (coefficients.map (·.eval ρ)) :=
  map_schurTransformWith (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp) coefficients

/-- The check of a table for the unit disc: the first step has the leading coefficient of
`schurExprs` as its condition, with its factor, and the others are a table for the transform. -/
def schurTable (zero : Expr (Fin n) → Bool) (known coefficients : List (Expr (Fin n))) :
    List (RouthStep (Expr (Fin n))) → Bool
  | [] => false
  | step :: steps =>
      match schurExprs coefficients with
      | [] => false
      | d :: m =>
          decide (0 < step.conditionFactor.scale) &&
            zero (.sub d (.mul step.condition (step.conditionFactor.expr known))) &&
            ((isNonpositiveConstant step.condition && steps.isEmpty) ||
              routhTable zero (step.condition :: known) d m steps)

/-- The criterion for the unit disc from a checked table: where the polynomials `known` and the
leading coefficient `a` are positive, every root of `a :: rest` has absolute value less than `1`
exactly when each condition of the table is positive. -/
theorem schurStable_iff_of_schurTable {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0)
    {steps : List (RouthStep (Expr (Fin n)))} {known : List (Expr (Fin n))} {a : Expr (Fin n)}
    {rest : List (Expr (Fin n))} (h : schurTable zero known (a :: rest) steps = true)
    (hknown : ∀ p ∈ known, 0 < p.eval ρ) (ha : 0 < a.eval ρ) :
    SchurStable ((a :: rest).map (·.eval ρ)) ↔ ∀ step ∈ steps, 0 < step.condition.eval ρ := by
  cases steps with
  | nil => simp [schurTable] at h
  | cons step steps =>
      have hmap := map_eval_schurExprs ρ (a :: rest)
      simp only [schurTable] at h
      split at h
      · cases h
      next d m hd =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hscale, hcond⟩, h⟩ := h
        rw [hd] at hmap
        have hdpos : 0 < d.eval ρ ↔ 0 < step.condition.eval ρ := by
          rw [(sub_eq_zero.mp (hzero _ hcond)), Expr.eval]
          exact mul_pos_iff_of_pos_right (PositiveFactor.expr_pos hknown hscale)
        rw [List.map_cons, List.map_cons] at hmap
        rw [List.map_cons, schurStable_iff ha hmap.symm, List.forall_mem_cons, hdpos]
        refine and_congr_right fun hpos ↦ ?_
        rcases h with ⟨hconst, -⟩ | htable
        · exact absurd hpos (not_pos_of_isNonpositiveConstant hconst ρ)
        · rw [← List.map_cons, hurwitzStable_iff_of_routhTable hzero htable
            (List.forall_mem_cons.mpr ⟨hpos, hknown⟩) (hdpos.mpr hpos)]

/-! ## Certificates about expressions -/

/-- The regions of the complex plane whose stability tests we certify. -/
inductive StabilityRegion where
  /-- The open left half-plane `Re s < 0`, for equations in continuous time. -/
  | leftHalfPlane
  /-- The open unit disc `‖z‖ < 1`, for recurrences and digital filters. -/
  | unitDisc
deriving DecidableEq

/-- The points of the region. -/
def StabilityRegion.Contains : StabilityRegion → ℂ → Prop
  | .leftHalfPlane, s => s.re < 0
  | .unitDisc, z => ‖z‖ < 1

/-- The points outside the region. -/
def StabilityRegion.Excludes : StabilityRegion → ℂ → Prop
  | .leftHalfPlane, s => 0 ≤ s.re
  | .unitDisc, z => 1 ≤ ‖z‖

/-- A point is outside the region exactly when it satisfies `Excludes`. -/
theorem StabilityRegion.not_contains_iff (region : StabilityRegion) (s : ℂ) :
    ¬ region.Contains s ↔ region.Excludes s := by
  cases region <;> exact not_lt

/-- A checked stability test: the leading coefficient of `coefficients` is a positive factor of the
polynomials `positive`, and the steps are a table for the region. -/
def stabilityCertified (zero : Expr (Fin n) → Bool) (region : StabilityRegion)
    (positive coefficients : List (Expr (Fin n))) (leading : PositiveFactor)
    (steps : List (RouthStep (Expr (Fin n)))) : Bool :=
  match coefficients with
  | [] => false
  | a :: rest =>
      decide (0 < leading.scale) && zero (.sub a (leading.expr positive)) &&
        match region with
          | .leftHalfPlane => routhTable zero positive a rest steps
          | .unitDisc => schurTable zero positive (a :: rest) steps

/-- A checked stability test has a positive leading coefficient. -/
theorem headD_pos_of_stabilityCertified {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0) {region : StabilityRegion}
    {positive coefficients : List (Expr (Fin n))} {leading : PositiveFactor}
    {steps : List (RouthStep (Expr (Fin n)))}
    (h : stabilityCertified zero region positive coefficients leading steps = true)
    (hpositive : ∀ c ∈ positive, 0 < c.eval ρ) : 0 < (coefficients.map (·.eval ρ)).headD 0 := by
  cases coefficients with
  | nil => simp [stabilityCertified] at h
  | cons a rest =>
      simp only [stabilityCertified, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.map_cons, List.headD_cons, sub_eq_zero.mp (hzero _ h.1.2)]
      exact PositiveFactor.expr_pos hpositive h.1.1

/-- The meaning of a checked stability test. Let `Q` hold exactly at the roots of the polynomial
with the coefficients `coefficients` at the parameters `ρ`, where the expressions `positive` are
positive. Then `Q` implies membership in the region exactly when the conditions of all steps are
positive. -/
theorem forall_contains_iff_of_stabilityCertified {region : StabilityRegion}
    {positive coefficients : List (Expr (Fin n))} {leading : PositiveFactor}
    {steps : List (RouthStep (Expr (Fin n)))} {es : List ℕ}
    (h : stabilityCertified (vanishesAt · es) region positive coefficients leading steps = true)
    (ρ : Fin n → ℝ) (hpositive : List.Forall (fun c ↦ 0 < c.eval ρ) positive) {Q : ℂ → Prop}
    (hQ : ∀ s, descEval (coefficients.map (·.eval ρ)) s = 0 ↔ Q s) :
    (∀ s, Q s → region.Contains s) ↔
      List.Forall (fun c ↦ 0 < c.eval ρ) (steps.map (·.condition)) := by
  have hzero (f : Expr (Fin n)) (h : vanishesAt f es = true) := eval_eq_zero_of_vanishesAt h ρ
  rw [List.forall_iff_forall_mem] at hpositive
  have ha := headD_pos_of_stabilityCertified hzero h hpositive
  rw [List.forall_iff_forall_mem, List.forall_mem_map]
  simp only [← hQ]
  cases coefficients with
  | nil => simp at ha
  | cons a rest =>
      simp only [stabilityCertified, Bool.and_eq_true] at h
      cases region with
      | leftHalfPlane => exact hurwitzStable_iff_of_routhTable hzero h.2 hpositive ha
      | unitDisc => exact schurStable_iff_of_schurTable hzero h.2 hpositive ha

/-- When the conditions of a stability test cannot hold, there is a root outside the region. -/
theorem exists_excludes_of_forall_contains_iff {region : StabilityRegion} {Q : ℂ → Prop}
    (h : (∀ s, Q s → region.Contains s) ↔ False) : ∃ s, Q s ∧ region.Excludes s := by
  simpa [StabilityRegion.not_contains_iff] using h

/-! ## Roots beyond the closed region -/

/-- The points outside the closure of the region. -/
def StabilityRegion.Beyond : StabilityRegion → ℂ → Prop
  | .leftHalfPlane, s => 0 < s.re
  | .unitDisc, z => 1 < ‖z‖

/-- The coefficients which decide about the closed region: those of the polynomial for the left
half-plane, and those of its transform for the unit disc. -/
def StabilityRegion.coefficients : StabilityRegion → List ℝ → List ℝ
  | .leftHalfPlane, l => l
  | .unitDisc, l => schurTransform l

/-- Of the numbers `l`, the first one that is not positive exists and is negative. -/
def FirstNegative : List ℝ → Prop
  | [] => False
  | c :: cs => c < 0 ∨ 0 < c ∧ FirstNegative cs

/-- Without a root beyond the closed region, the coefficients are limits of stable ones. -/
theorem StabilityRegion.limitOfHurwitz (region : StabilityRegion) {l : List ℝ}
    (ha : 0 < l.headD 0) (h : ¬ ∃ s, descEval l s = 0 ∧ region.Beyond s) :
    LimitOfHurwitz (region.coefficients l) := by
  cases l with
  | nil => simp at ha
  | cons a l =>
      cases region with
      | leftHalfPlane =>
          exact limitOfHurwitz_of_re_nonpos ha fun s hs ↦ not_lt.mp fun h1 ↦ h ⟨s, hs, h1⟩
      | unitDisc =>
          exact limitOfHurwitz_schurTransform ha fun s hs ↦ not_lt.mp fun h1 ↦ h ⟨s, hs, h1⟩

/-- A negative coefficient puts a root beyond the closed region: one of the polynomial for the left
half-plane, and one of its transform for the unit disc. -/
theorem exists_beyond_of_coefficient_neg (region : StabilityRegion) {l : List ℝ}
    (ha : 0 < l.headD 0) (i : ℕ) (hi : (region.coefficients l).getD i 0 < 0) {Q : ℂ → Prop}
    (hQ : ∀ s, descEval l s = 0 ↔ Q s) : ∃ s, Q s ∧ region.Beyond s := by
  simp only [← hQ]
  by_contra h
  refine hi.not_ge ?_
  rw [List.getD_eq_getElem?_getD]
  cases hget : (region.coefficients l)[i]? with
  | none => exact le_rfl
  | some c => exact (region.limitOfHurwitz ha h).coeff_nonneg _ (List.mem_of_getElem? hget)

/-- Of the conditions of a table for a limit of Hurwitz stable polynomials, the first one that is
not positive is zero. -/
theorem not_firstNegative_of_routhTable {zero : Expr (Fin n) → Bool} {ρ : Fin n → ℝ}
    (hzero : ∀ f, zero f = true → f.eval ρ = 0) :
    ∀ {steps : List (RouthStep (Expr (Fin n)))} {known : List (Expr (Fin n))} {a : Expr (Fin n)}
    {rest : List (Expr (Fin n))}, routhTable zero known a rest steps = true →
    (∀ p ∈ known, 0 < p.eval ρ) → LimitOfHurwitz ((a :: rest).map (·.eval ρ)) →
    ¬ FirstNegative (steps.map fun step ↦ step.condition.eval ρ)
  | [], _, _, [], _, _, _ => id
  | step :: steps, known, a, b :: xs, h, hknown, hlim => by
      simp only [routhTable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hscale, hb⟩, h⟩ := h
      have hfactor := PositiveFactor.expr_pos hknown hscale
      have hb := (sub_eq_zero.mp (hzero _ hb))
      rw [Expr.eval] at hb
      obtain ⟨hb0, hstep⟩ := LimitOfHurwitz.routh_step hlim
      have h0 : 0 ≤ step.condition.eval ρ :=
        nonneg_of_mul_nonneg_left (hb ▸ hb0) hfactor
      rintro (hneg | ⟨hpos, hrest⟩)
      · exact h0.not_gt hneg
      · rcases h with ⟨hconst, -⟩ | ⟨⟨hrow, hholds⟩, htable⟩
        · exact not_pos_of_isNonpositiveConstant hconst ρ hpos
        · have hknown' : ∀ p ∈ step.condition :: known, 0 < p.eval ρ :=
            List.forall_mem_cons.mpr ⟨hpos, hknown⟩
          exact not_firstNegative_of_routhTable hzero htable hknown'
            (hstep (PositiveFactor.expr_pos hknown' hrow) (routhRow_of_routhRowHolds hzero hholds))
            hrest
  | [], _, _, _ :: _, h, _, _ => by simp [routhTable] at h
  | _ :: _, _, _, [], h, _, _ => by simp [routhTable] at h

/-- **A violated condition puts a root beyond the closed region.** If, of the conditions of a
checked stability test, the first one that is not positive is negative, then some root lies outside
the closed region: in the open right half-plane, or outside the closed unit disc. -/
theorem exists_beyond_of_stabilityCertified {region : StabilityRegion}
    {positive coefficients : List (Expr (Fin n))} {leading : PositiveFactor}
    {steps : List (RouthStep (Expr (Fin n)))} {es : List ℕ}
    (h : stabilityCertified (vanishesAt · es) region positive coefficients leading steps = true)
    (ρ : Fin n → ℝ) (hpositive : List.Forall (fun c ↦ 0 < c.eval ρ) positive) {Q : ℂ → Prop}
    (hQ : ∀ s, descEval (coefficients.map (·.eval ρ)) s = 0 ↔ Q s)
    (hneg : FirstNegative ((steps.map (·.condition)).map (·.eval ρ))) :
    ∃ s, Q s ∧ region.Beyond s := by
  have hzero (f : Expr (Fin n)) (h : vanishesAt f es = true) := eval_eq_zero_of_vanishesAt h ρ
  rw [List.forall_iff_forall_mem] at hpositive
  have ha := headD_pos_of_stabilityCertified hzero h hpositive
  simp only [← hQ]
  by_contra hbeyond
  have hlim := region.limitOfHurwitz ha hbeyond
  rw [List.map_map] at hneg
  cases coefficients with
  | nil => simp at ha
  | cons a rest =>
  simp only [stabilityCertified, Bool.and_eq_true] at h
  replace h := h.2
  cases region with
  | leftHalfPlane => exact not_firstNegative_of_routhTable hzero h hpositive hlim hneg
  | unitDisc =>
      cases steps with
      | nil => simp [schurTable] at h
      | cons step steps =>
          simp only [schurTable] at h
          split at h
          · cases h
          next d m hd =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hscale, hcond⟩, h⟩ := h
            have hfactor := PositiveFactor.expr_pos hpositive hscale
            have hcond := sub_eq_zero.mp (hzero _ hcond)
            rw [Expr.eval] at hcond
            rw [StabilityRegion.coefficients, ← map_eval_schurExprs, hd] at hlim
            have h0 : 0 ≤ step.condition.eval ρ :=
              nonneg_of_mul_nonneg_left (hcond ▸ hlim.coeff_nonneg _ (by simp)) hfactor
            rcases hneg with hneg | ⟨hpos, hrest⟩
            · exact h0.not_gt hneg
            · rcases h with ⟨hconst, -⟩ | htable
              · exact not_pos_of_isNonpositiveConstant hconst ρ hpos
              · exact not_firstNegative_of_routhTable hzero htable
                  (List.forall_mem_cons.mpr ⟨hpos, hpositive⟩) hlim hrest

/-! ## The search -/

/-- Whether two sparse polynomials are equal. -/
def polyEq (p q : MvPoly n) : Bool := isZero (mvSub p q)

/-- Whether a sparse polynomial is a constant `c ≤ 0`. -/
def isNonpositive (p : MvPoly n) : Bool :=
  isZero p || (mvConstant? p).any (· ≤ 0)

/-- The positive rational `c` for which `p / c` has coprime integer coefficients, for `p ≠ 0`. -/
def rationalContent (ps : List (MvPoly n)) : ℚ :=
  let coefficients := ps.flatMap fun p ↦ (mvNormalize p).map (·.1)
  let numerator := coefficients.foldl (fun g c ↦ Nat.gcd g c.num.natAbs) 0
  let denominator := coefficients.foldl (fun l c ↦ Nat.lcm l c.den) 1
  if numerator = 0 then 1 else (numerator : ℚ) / denominator

/-- Divide the polynomials `ps` by each nonconstant polynomial of `known` as long as all quotients
are exact, and by their rational content. Returns the quotients with the factor. -/
def dividePositive (known : List (MvPoly n)) (ps : List (MvPoly n)) :
    List (MvPoly n) × PositiveFactor := Id.run do
  let mut ps := ps
  let mut positions : List ℕ := []
  if ps.all isZero then return (ps.map fun _ ↦ [], { scale := 1, positions := [] })
  for (p, i) in known.zipIdx do
    if (mvConstant? (mvNormalize p)).isNone then
      -- Each division lowers the total degree of every polynomial that is not zero.
      let degree := (ps.flatMap fun p ↦ p.map (mvTotalDegree ·.2)).foldl max 0
      for _ in [0:degree] do
        let some quotients := ps.mapM (Sparse.Multivariate.exactQuotient? · p) | break
        ps := quotients
        positions := i :: positions
  let content := rationalContent ps
  return (ps.map (storeExponents ∘ Sparse.scale content⁻¹), { scale := content, positions })

/-- The new entries of `RouthRow a b 1 xs`, at the even positions. -/
def newEntries (a b : MvPoly n) : List (MvPoly n) → List (MvPoly n)
  | [] => []
  | [x] => [mvMulPoly b x]
  | x :: x' :: xs => mvSub (mvMulPoly b x) (mvMulPoly a x') :: newEntries a b xs

/-- The row with the entries `new` at the even positions and those of `xs` at the odd ones. -/
def interleave : List (MvPoly n) → List (MvPoly n) → List (MvPoly n)
  | y :: new, _ :: x' :: xs => y :: x' :: interleave new xs
  | y :: _, [_] => [y]
  | _, _ => []

variable {m : Type → Type} [Monad m]

/-- Search for the steps of `routhTable known a rest`, at most `fuel` of them, where the length of
`rest` is enough. The action `check` runs before each step, so that a caller can stop the search.
The result is not trusted: the kernel checks it with `routhTable`, on
expressions. -/
def routhSteps (check : m Unit) : ℕ → List (MvPoly n) → MvPoly n → List (MvPoly n) →
    m (List (RouthStep (MvPoly n)))
  | fuel + 1, known, a, b :: xs => do
      check
      let (conditions, conditionFactor) := dividePositive known [b]
      let condition := conditions.headD []
      if isNonpositive condition then
        return [{ condition, conditionFactor, row := [],
                  rowFactor := { scale := 1, positions := [] } }]
      let known := condition :: known
      let (new, rowFactor) := dividePositive known (newEntries a b xs)
      let row := interleave new xs
      return { condition, conditionFactor, row, rowFactor } :: (← routhSteps check fuel known b row)
  | _, _, _, _ => return []

/-- Search for the steps of `schurTable known coefficients`, checked by the kernel as well. -/
def schurSteps (check : m Unit) (known : List (MvPoly n)) (coefficients : List (MvPoly n)) :
    m (List (RouthStep (MvPoly n))) := do
  match (schurTransformWith mvAdd mvSub [] coefficients).map storeExponents with
  | [] => return []
  | d :: rest =>
      let (conditions, conditionFactor) := dividePositive known [d]
      let condition := conditions.headD []
      let first := { condition, conditionFactor, row := [],
                     rowFactor := { scale := 1, positions := [] } }
      if isNonpositive condition then return [first]
      return first :: (← routhSteps check rest.length (condition :: known) d rest)

end CAS.Polynomial
