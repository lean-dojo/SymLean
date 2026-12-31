/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.Fourier.Series
public import CAS.Command.Expectation
public import CAS.Command.PiecewiseIntegral
public meta import CAS.Command.Expectation
public meta import CAS.Command.PiecewiseIntegral

/-!
# The computation behind `#cas [fourierSeries x n in [a, b]]`

`solve` finds the Fourier series of a function on an interval, or its sine or cosine series, and
proves the values of the coefficients, the convergence of the partial sums at every point of the
interval, and Parseval's identity.

## Main definitions

* `Problem`, `Problem.value`: a function on an interval, and one coefficient of its series.
* `Solution`, `solve`: the series with its theorems.

## Implementation notes

The function is divided into pieces (`Piecewise.piecesOf`), and each coefficient is a sum of
integrals over these, with the index `n` as a parameter. An integral can need a condition on `n`,
such as `n ≠ 2` for the product of `sin (2 * x)` and `sin (n * x)`. A condition that excludes a
single index gives this index a value of its own, which is computed separately, and the coefficient
is written with `if n = 2 then … else …`. A condition that involves parameters becomes a hypothesis
for all `n`.

The convergence is Dini's test on each piece (`Fourier.Piece`), with the means of the one-sided
limits at the points between two pieces. `Setting.convergence` decides by cases where a point of the
interval lies.
-/

@[expose] public section

namespace CAS.Command.FourierSeries

open MeasureTheory Set Filter Topology Real CAS.Fourier CAS.Probability
open CAS.Command.Piecewise (intervalIntegrable_of)
open CAS.Command.DefiniteIntegral (eq_of_hasExpectation)

variable {f : ℝ → ℝ} {p q L c v w A x : ℝ} {n : ℕ} {θ : ℝ → ℝ}

/-! ## The coefficients with simplified arguments

`c` is the simplified factor `2 / (q - p)`, and `θ` the simplified argument. -/

/-- The cosine coefficient as an integral with a simplified factor and argument. -/
theorem cosCoeff_eq (hc : 2 / (q - p) = c) (hθ : ∀ x, 2 * π * n * x / (q - p) = θ x) :
    cosCoeff f p q n = c * ∫ x in p..q, f x * cos (θ x) := by
  simp only [cosCoeff, hc, hθ]

/-- The sine coefficient as an integral with a simplified factor and argument. -/
theorem sinCoeff_eq (hc : 2 / (q - p) = c) (hθ : ∀ x, 2 * π * n * x / (q - p) = θ x) :
    sinCoeff f p q n = c * ∫ x in p..q, f x * sin (θ x) := by
  simp only [sinCoeff, hc, hθ]

/-- At the ends of the interval the sines and cosines of the series have the same value. -/
theorem trig_upper {u a : ℝ} (hpq : p < q) (hu : u = 2 * π * n * q / (q - p))
    (ha : 2 * π * n * p / (q - p) = a) : sin u = sin a ∧ cos u = cos a := by
  have h : u = a + n * (2 * π) := by
    rw [hu, ← ha]
    field_simp [(sub_pos.mpr hpq).ne']
    ring
  rw [h, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- The coefficient of the cosine series with a simplified factor and argument. -/
theorem halfCosCoeff_eq (hc : 2 / (L - 0) = c) (hθ : ∀ x, n * π * x / L = θ x) :
    halfCosCoeff f L n = c * ∫ x in 0..L, f x * cos (θ x) := by
  simp only [halfCosCoeff, ← hc, hθ, sub_zero]

/-- The coefficient of the sine series with a simplified factor and argument. -/
theorem halfSinCoeff_eq (hc : 2 / (L - 0) = c) (hθ : ∀ x, n * π * x / L = θ x) :
    halfSinCoeff f L n = c * ∫ x in 0..L, f x * sin (θ x) := by
  simp only [halfSinCoeff, ← hc, hθ, sub_zero]

/-- The coefficient of index `0` is a multiple of the integral of the function. -/
theorem cosCoeff_zero (hc : 2 / (q - p) = c) : cosCoeff f p q 0 = c * ∫ x in p..q, f x := by
  simp [cosCoeff, hc]

/-- The coefficient of index `0` of the cosine series. -/
theorem halfCosCoeff_zero (hc : 2 / (L - 0) = c) :
    halfCosCoeff f L 0 = c * ∫ x in 0..L, f x := by
  simp [halfCosCoeff, ← hc]

/-- A coefficient from its half. -/
theorem eq_two_mul_of {a : ℝ} (h : a / 2 = A) : a = A * 2 := by
  rw [← h, div_mul_cancel₀ a two_ne_zero]

/-- A coefficient whose formula has an exception. -/
theorem eq_ite_of {F G : ℕ → ℝ} {k : ℕ} (hk : F k = v) (h : n ≠ k → F n = G n) :
    F n = if n = k then v else G n := by
  split_ifs with h'
  · rw [h', hk]
  · exact h h'

/-! ## The partial sums with the values of the coefficients -/

/-- The partial sums of a Fourier series, from its constant term and its terms. -/
theorem partialSum_eq {t : ℕ → ℝ → ℝ} (h₀ : cosCoeff f p q 0 / 2 = A)
    (h : ∀ n, 0 < n → ∀ x, cosCoeff f p q n * cos (2 * π * n * x / (q - p)) +
      sinCoeff f p q n * sin (2 * π * n * x / (q - p)) = t n x) (N : ℕ) (x : ℝ) :
    partialSum f p q N x = A + ∑ n ∈ Finset.Icc 1 N, t n x := by
  rw [partialSum, h₀]
  exact congrArg _ (Finset.sum_congr rfl fun n hn ↦ h n (Finset.mem_Icc.mp hn).1 x)

/-- The partial sums of a cosine series, from its constant term and its terms. -/
theorem halfCosSum_eq {t : ℕ → ℝ → ℝ} (h₀ : halfCosCoeff f L 0 / 2 = A)
    (h : ∀ n, 0 < n → ∀ x, halfCosCoeff f L n * cos (n * π * x / L) = t n x) (N : ℕ) (x : ℝ) :
    halfCosSum f L N x = A + ∑ n ∈ Finset.Icc 1 N, t n x := by
  rw [halfCosSum, h₀]
  exact congrArg _ (Finset.sum_congr rfl fun n hn ↦ h n (Finset.mem_Icc.mp hn).1 x)

/-- The partial sums of a sine series, from its terms. -/
theorem halfSinSum_eq {t : ℕ → ℝ → ℝ}
    (h : ∀ n, 0 < n → ∀ x, halfSinCoeff f L n * sin (n * π * x / L) = t n x) (N : ℕ) (x : ℝ) :
    halfSinSum f L N x = ∑ n ∈ Finset.Icc 1 N, t n x := by
  rw [halfSinSum]
  exact Finset.sum_congr rfl fun n hn ↦ h n (Finset.mem_Icc.mp hn).1 x

/-- Partial sums whose constant term is zero. -/
theorem drop_constant {S T : ℕ → ℝ → ℝ} (h : ∀ N x, S N x = 0 + T N x) (N : ℕ) (x : ℝ) :
    S N x = T N x := (h N x).trans (zero_add _)

/-- A coefficient with the same value in the exceptional case. -/
theorem eq_of_ne {F G : ℕ → ℝ} {k : ℕ} (hk : F k = G k) (h : n ≠ k → F n = G n) :
    F n = G n := by
  by_cases h' : n = k
  · rw [h', hk]
  · exact h h'

/-! ## Convergence -/

/-- The functions `S N` converge to the mean of the one-sided limits of `f` at each point of
`(p, q)` where Dini's condition holds on both sides. -/
def Converges (f : ℝ → ℝ) (p q : ℝ) (S : ℕ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo p q, ∀ c₁ c₂, Dini f x (𝓝[>] x) c₁ → Dini f x (𝓝[<] x) c₂ →
    Tendsto (fun N ↦ S N x) atTop (𝓝 ((c₁ + c₂) / 2))

variable {S : ℕ → ℝ → ℝ} {g g₁ g₂ : ℝ → ℝ} {a b c' : ℝ}

/-- Dini's test for sums that are equal to the partial sums of the Fourier series. -/
theorem converges_full (hf : IntervalIntegrable f volume p q)
    (hS : ∀ N x, partialSum f p q N x = S N x) : Converges f p q S :=
  fun x hx _ _ h₁ h₂ ↦ (tendsto_partialSum hx hf h₁ h₂).congr fun N ↦ hS N x

/-- Dini's test for sums that are equal to the partial sums of the cosine series. -/
theorem converges_cosine (hf : IntervalIntegrable f volume 0 L)
    (hS : ∀ N x, halfCosSum f L N x = S N x) : Converges f 0 L S :=
  fun x hx _ _ h₁ h₂ ↦ (tendsto_halfSum hx hf h₁ h₂).1.congr fun N ↦ hS N x

/-- Dini's test for sums that are equal to the partial sums of the sine series. -/
theorem converges_sine (hf : IntervalIntegrable f volume 0 L)
    (hS : ∀ N x, halfSinSum f L N x = S N x) : Converges f 0 L S :=
  fun x hx _ _ h₁ h₂ ↦ (tendsto_halfSum hx hf h₁ h₂).2.congr fun N ↦ hS N x

/-- A piece of a function with a differentiable formula. -/
theorem piece_of (h : p < q) (e : ∀ x, p < x → x < q → f x = g x) (hg : Differentiable ℝ g) :
    Fourier.Piece f p q g :=
  ⟨h, fun x hx ↦ e x hx.1 hx.2, hg.differentiableOn⟩

/-- Inside of a piece the series converges to the function. -/
theorem Converges.inside (h : Converges f p q S) (hg : Fourier.Piece f a b g) (ha : p ≤ a)
    (hb : b ≤ q) (h₁ : a < x) (h₂ : x < b) : Tendsto (fun N ↦ S N x) atTop (𝓝 (f x)) := by
  have := h x ⟨ha.trans_lt h₁, h₂.trans_le hb⟩ _ _ (hg.dini_right ⟨h₁.le, h₂⟩)
    (hg.dini_left ⟨h₁, h₂.le⟩)
  rwa [add_self_div_two, ← hg.eqOn ⟨h₁, h₂⟩] at this

/-- Between two pieces it converges to the mean of the values of their formulas. -/
theorem Converges.between (h : Converges f p q S) (h₁ : Fourier.Piece f a x g₁)
    (h₂ : Fourier.Piece f x b g₂) (ha : p ≤ a) (hb : b ≤ q) (hv : (g₁ x + g₂ x) / 2 = v) :
    Tendsto (fun N ↦ S N x) atTop (𝓝 v) := by
  have := h x ⟨ha.trans_lt h₁.lt, h₂.lt.trans_le hb⟩ _ _ (h₂.dini_right ⟨le_rfl, h₂.lt⟩)
    (h₁.dini_left ⟨h₁.lt, le_rfl⟩)
  rwa [add_comm, hv] at this

/-- At both ends the Fourier series converges to the mean of the values of the outer formulas. -/
theorem ends_full (hf : IntervalIntegrable f volume p q)
    (hS : ∀ N x, partialSum f p q N x = S N x) (h₁ : Fourier.Piece f p b g₁)
    (h₂ : Fourier.Piece f a q g₂) (hpq : p < q) (hv : (g₁ p + g₂ q) / 2 = v) :
    Tendsto (fun N ↦ S N p) atTop (𝓝 v) ∧ Tendsto (fun N ↦ S N q) atTop (𝓝 v) := by
  have main {x : ℝ} (hx : x = p ∨ x = q) : Tendsto (fun N ↦ S N x) atTop (𝓝 v) :=
    hv ▸ (tendsto_partialSum_ends hpq hx hf (h₁.dini_right ⟨le_rfl, h₁.lt⟩)
      (h₂.dini_left ⟨h₂.lt, le_rfl⟩)).congr fun N ↦ hS N x
  exact ⟨main (.inl rfl), main (.inr rfl)⟩

/-- At the ends the cosine series converges to the values of the outer formulas. -/
theorem ends_cosine (hf : IntervalIntegrable f volume 0 L)
    (hS : ∀ N x, halfCosSum f L N x = S N x) (h₁ : Fourier.Piece f 0 b g₁)
    (h₂ : Fourier.Piece f a L g₂) (hL : 0 < L) (hv : g₁ 0 = v) (hw : g₂ L = w) :
    Tendsto (fun N ↦ S N 0) atTop (𝓝 v) ∧ Tendsto (fun N ↦ S N L) atTop (𝓝 w) := by
  have h := tendsto_halfCosSum_ends hL hf (h₁.dini_right ⟨le_rfl, h₁.lt⟩)
    (h₂.dini_left ⟨h₂.lt, le_rfl⟩)
  exact ⟨hv ▸ h.1.congr fun N ↦ hS N 0, hw ▸ h.2.congr fun N ↦ hS N L⟩

/-- At the ends the sine series converges to `0`. -/
theorem ends_sine (hS : ∀ N x, halfSinSum f L N x = S N x) (hL : 0 < L) :
    Tendsto (fun N ↦ S N 0) atTop (𝓝 0) ∧ Tendsto (fun N ↦ S N L) atTop (𝓝 0) := by
  simp only [← hS, halfSinSum_ends hL.ne', tendsto_const_nhds, and_self]

/-! ## Parseval's identity -/

/-- Parseval's identity for a Fourier series, with the values of all parts. -/
theorem parseval_full {s : ℕ → ℝ} (hpq : p < q) (hf : IntervalIntegrable f volume p q)
    (h2 : HasExpectation (volume.restrict (Ioc p q)) (fun x ↦ f x ^ 2) w)
    (hc : 2 / (q - p) = c) (h₀ : cosCoeff f p q 0 / 2 = A)
    (hs : ∀ n, 0 < n → cosCoeff f p q n ^ 2 + sinCoeff f p q n ^ 2 = s n)
    (hv : c * w - 2 * A ^ 2 = v) : HasSum (fun n ↦ s (n + 1)) v := by
  have h := hasSum_sq_coeff hpq hf (intervalIntegrable_of hpq.le h2)
  rw [eq_of_hasExpectation hpq.le h2, hc] at h
  rw [← hv, ← h₀]
  convert h using 1
  · exact funext fun n ↦ (hs (n + 1) n.succ_pos).symm
  · ring

/-- Parseval's identity for a cosine series, with the values of all parts. -/
theorem parseval_cosine {s : ℕ → ℝ} (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (h2 : HasExpectation (volume.restrict (Ioc 0 L)) (fun x ↦ f x ^ 2) w)
    (hc : 2 / (L - 0) = c) (h₀ : halfCosCoeff f L 0 / 2 = A)
    (hs : ∀ n, 0 < n → halfCosCoeff f L n ^ 2 = s n)
    (hv : c * w - 2 * A ^ 2 = v) : HasSum (fun n ↦ s (n + 1)) v := by
  have h := hasSum_sq_halfCosCoeff hL hf (intervalIntegrable_of hL.le h2)
  rw [sub_zero] at hc
  rw [eq_of_hasExpectation hL.le h2, hc] at h
  rw [← hv, ← h₀]
  convert h using 1
  · exact funext fun n ↦ (hs (n + 1) n.succ_pos).symm
  · ring

/-- Parseval's identity for a sine series, with the values of all parts. -/
theorem parseval_sine {s : ℕ → ℝ} (hL : 0 < L) (hf : IntervalIntegrable f volume 0 L)
    (h2 : HasExpectation (volume.restrict (Ioc 0 L)) (fun x ↦ f x ^ 2) w)
    (hc : 2 / (L - 0) = c) (hs : ∀ n, 0 < n → halfSinCoeff f L n ^ 2 = s n)
    (hv : c * w = v) : HasSum (fun n ↦ s (n + 1)) v := by
  have h := hasSum_sq_halfSinCoeff hL hf (intervalIntegrable_of hL.le h2)
  rw [sub_zero] at hc
  rw [eq_of_hasExpectation hL.le h2, hc, hv] at h
  convert h using 1
  exact funext fun n ↦ (hs (n + 1) n.succ_pos).symm

/-! ## Terms that are zero -/

/-- A term without a sine. -/
theorem drop_sin {u C S' : ℝ} : u * C + 0 * S' = u * C := by simp
/-- A term without a cosine. -/
theorem drop_cos {u C S' : ℝ} : 0 * C + u * S' = u * S' := by simp
/-- A term that is zero. -/
theorem drop_both {C S' : ℝ} : 0 * C + 0 * S' = 0 := by simp

end CAS.Command.FourierSeries

end

public meta section

namespace CAS.Command.FourierSeries

open Lean Meta Elab
open CAS.Verified CAS.Polynomial CAS.Polynomial.Sparse
open CAS.Elaboration CAS.Tactic CAS.Tactic.Explanation
open CAS.Elaboration.RealExpression (realNatCast realNumeral)
open CAS.Command.Expectation
open CAS.Command.Piecewise (integralOf withoutSigns)

/-! ## The problem -/

/-- Which series is wanted. -/
inductive Kind where
  /-- The Fourier series on `[p, q]`. -/
  | full
  /-- The cosine series on `[0, L]`. -/
  | cosine
  /-- The sine series on `[0, L]`. -/
  | sine
  deriving BEq, Inhabited

/-- A function on an interval. -/
structure Problem where
  /-- The series. -/
  kind : Kind
  /-- The lower end of the interval. -/
  lower : Lean.Expr
  /-- The upper end. -/
  upper : Lean.Expr
  /-- The function. -/
  function : Lean.Expr
  /-- The name of the variable of the function. -/
  var : Name
  /-- The name of the index of the series. -/
  index : Name
  deriving Inhabited

/-- The parts of the series, `false` for the cosine and `true` for the sine. -/
def Problem.parts (problem : Problem) : Array Bool :=
  match problem.kind with
  | .full => #[false, true]
  | .cosine => #[false]
  | .sine => #[true]

/-- The function `cos` or `sin`. -/
private def trig (isSin : Bool) : Lean.Expr :=
  mkConst (if isSin then ``Real.sin else ``Real.cos)

/-- The argument `2 * π * n * x / (q - p)` or `n * π * x / L` of the sine and cosine. -/
def Problem.angle (problem : Problem) (n x : Lean.Expr) : MetaM Lean.Expr := do
  let mul (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
  let pi := mkConst ``Real.pi
  match problem.kind with
  | .full =>
      mkAppM ``HDiv.hDiv #[← mul (← mul (← mul (← realNumeral 2) pi) (← realNatCast n)) x,
        ← mkAppM ``HSub.hSub #[problem.upper, problem.lower]]
  | _ => mkAppM ``HDiv.hDiv #[← mul (← mul (← realNatCast n) pi) x, problem.upper]

/-- The coefficient of index `n`, as it is defined in `CAS.Fourier`. -/
def Problem.coefficient (problem : Problem) (isSin : Bool) (n : Lean.Expr) : MetaM Lean.Expr :=
  let ends := match problem.kind with
    | .full => #[problem.lower, problem.upper]
    | _ => #[problem.upper]
  let name := match problem.kind, isSin with
    | .full, false => ``Fourier.cosCoeff
    | .full, true => ``Fourier.sinCoeff
    | _, false => ``Fourier.halfCosCoeff
    | _, true => ``Fourier.halfSinCoeff
  mkAppM name (#[problem.function] ++ ends ++ #[n])

/-! ## Integrals -/

/-- The integral of `weight x (f x)` over the interval. -/
def Problem.integral (problem : Problem) (unmet : Unmet) (pieces : Array Piecewise.Piece)
    (weight : (x y : Lean.Expr) → MetaM Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let whole ← withLocalDeclD problem.var (mkConst ``Real) fun x ↦ do
    mkLambdaFVars #[x] (← weight x (problem.function.beta #[x]))
  integralOf unmet problem.var pieces whole weight

/-- Write squares of cosines by those of the sines with the same argument when this makes a term
shorter. -/
private def withoutSquares (unmet : Unmet) (e : Lean.Expr) (order : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let squares := subterms e fun e ↦ match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, base, k]) => k.nat? == some 2 &&
        (base.isAppOf ``Real.sin || base.isAppOf ``Real.cos)
    | _ => false
  let bases := squares.map (·.getAppArgs[4]!)
  let equations := (squares.zip bases).filterMap fun (square, base) ↦ do
    guard (base.isAppOf ``Real.cos && bases.contains (mkApp (mkConst ``Real.sin) base.appArg!))
    return (square, mkApp (mkConst ``Real.cos_sq') base.appArg!)
  if equations.isEmpty then return (e, ← mkEqRefl e)
  let equations ← equations.mapM fun (square, proof) ↦ do
    let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq?
      | throwError "internal error: a square"
    return (square, value, proof)
  let (changed, step) ← replaceTerms equations e
  let (value, proof) ← simplifyValue unmet changed order
  if (← renderTerm e).length ≤ (← renderTerm value).length then return (e, ← mkEqRefl e)
  return (value, ← mkEqTrans step proof)

/-- What is known about the function: the pieces, the simplified factor of the integrals with its
proof, and the simplified argument. -/
structure Setting extends Problem where
  /-- The proof of `lower < upper`. -/
  ordered : Lean.Expr
  /-- The pieces. -/
  pieces : Array Piecewise.Piece
  /-- The factor `2 / (q - p)`. -/
  factor : Lean.Expr
  /-- The proof that it is. -/
  hfactor : Lean.Expr
  deriving Inhabited

/-- The simplified argument at `n` and `x`, with the proof of the equation. -/
def Setting.phase (s : Setting) (unmet : Unmet) (n x : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  simplifyValue unmet (← s.angle n x) #[← realNatCast n, mkConst ``Real.pi]

/-- The integral behind a coefficient: the term `c * ∫ x in p..q, f x * cos (θ x)` with the proof
that it is the coefficient. -/
def Setting.written (s : Setting) (unmet : Unmet) (isSin : Bool) (n : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let (θ, hθ) ← withLocalDeclD s.var (mkConst ``Real) fun x ↦ do
    let (θ, h) ← s.phase unmet n x
    return (← mkLambdaFVars #[x] θ, ← mkLambdaFVars #[x] h)
  let rule := match s.kind, isSin with
    | .full, false => ``cosCoeff_eq
    | .full, true => ``sinCoeff_eq
    | _, false => ``halfCosCoeff_eq
    | _, true => ``halfSinCoeff_eq
  let value ← mkConstWithFreshMVarLevels rule
  let (arguments, _, conclusion) ← forallMetaTelescope (← inferType value)
  let some (_, left, _) := conclusion.eq? | throwError "internal error: a coefficient"
  unless ← isDefEq left (← s.coefficient isSin n) do throwError "internal error: a coefficient"
  let #[hc, hangle] := arguments.extract (arguments.size - 2)
    | throwError "internal error: a coefficient"
  -- The simplified argument first, since the equation only determines its values.
  for argument in arguments do
    if (← inferType argument) == (← mkArrow (mkConst ``Real) (mkConst ``Real)) then
      unless ← argument.mvarId!.isAssigned do argument.mvarId!.assign θ
  unless ← isDefEq (← inferType hc) (← inferType s.hfactor) do
    throwError "internal error: a factor"
  hc.mvarId!.assign s.hfactor
  hangle.mvarId!.assign (← mkExpectedTypeHint hθ (← instantiateMVars (← inferType hangle)))
  let proof ← instantiateMVars (mkAppN value arguments)
  let some (_, _, right) := (← instantiateMVars (← inferType proof)).eq?
    | throwError "internal error: a coefficient"
  let right ← Core.betaReduce right
  return (right, ← mkExpectedTypeHint proof (← mkEq (← s.coefficient isSin n) right))

/-- Replace the sines and cosines at the upper end of the interval by those at the lower end, which
are the same for the full series. -/
private def Setting.periodic (s : Setting) (unmet : Unmet) (n e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  unless s.kind == .full do return (e, ← mkEqRefl e)
  let waves := subterms e fun e ↦
    (e.isAppOfArity ``Real.sin 1 || e.isAppOfArity ``Real.cos 1) && n.occurs e
  if waves.isEmpty then return (e, ← mkEqRefl e)
  let upper ← s.angle n s.upper
  let (_, hlower) ← s.phase unmet n s.lower
  let equations ← waves.filterMapM fun wave ↦ do
    let u := wave.appArg!
    let (difference, h) ← simplifyValue unmet (← mkAppM ``HSub.hSub #[u, upper])
    unless difference.nat? == some 0 do return none
    let both ← mkAppM ``trig_upper #[s.ordered, ← mkAppM ``eq_of_sub_eq_zero #[h], hlower]
    let proof ← mkAppM (if wave.isAppOf ``Real.sin then ``And.left else ``And.right) #[both]
    let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq?
      | throwError "internal error: the ends of the interval"
    return some (wave, value, proof)
  replaceTerms equations e

/-- The value of a coefficient with the proof. -/
private def Setting.value (s : Setting) (unmet : Unmet) (isSin : Bool) (n : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let (_, hwritten) ← s.written unmet isSin n
  let (sum, hsum) ← s.integral unmet s.pieces fun x y ↦ do
    mkAppM ``HMul.hMul #[y, mkApp (trig isSin) (← s.phase unmet n x).1]
  let (sum, hperiodic) ← s.periodic unmet n sum
  let hintegral ← mkEqTrans (← mkAppM ``DefiniteIntegral.eq_of_hasExpectation
    #[← mkAppM ``le_of_lt #[s.ordered], hsum]) hperiodic
  let times ← withLocalDeclD `y (mkConst ``Real) fun y ↦ do
    mkLambdaFVars #[y] (← mkAppM ``HMul.hMul #[s.factor, y])
  let (value, hvalue) ← withoutSigns unmet (times.beta #[sum]) #[← realNatCast n, mkConst ``Real.pi]
  return (value, ← mkEqTrans hwritten (← mkEqTrans (← mkCongrArg times hintegral) hvalue))

/-! ## The coefficients -/

/-- Functions of the index with their values: the general formulas, and the values for the indices
where these have a pole. -/
private structure Table where
  /-- The indices with other values. -/
  exceptions : Array ℕ
  /-- For each part the general formula, a function of `n`. -/
  general : Array Lean.Expr
  /-- For each part the proof of `∀ n, 0 < n → n ≠ k → … → F n = G n`. -/
  proofs : Array Lean.Expr
  /-- For each exception the values of the parts with their proofs. -/
  special : Array (Array (Lean.Expr × Lean.Expr))
  deriving Inhabited

/-- What a condition on the index says. -/
private inductive IndexCondition where
  /-- The index is not this number. -/
  | exception (k : ℕ)
  /-- A condition on the parameters for every index. -/
  | general

/-- Read a condition on the index `n`. -/
private def indexCondition (n condition : Lean.Expr) : MetaM IndexCondition := do
  let (``Ne, #[_, a, b]) := condition.getAppFnArgs | return .general
  let (reading, atoms) ← ((do
    discard <| atom (← realNatCast n)
    return Verified.Expr.sub (← readRational (fun _ ↦ return none) a)
      (← readRational (fun _ ↦ return none) b) : AtomM _).run #[])
  unless atoms.size = 1 do return .general
  let some r := ratFun? (N := 1) (Ideal.overAtoms 1 reading) | return .general
  let constant (k : ℕ) := Algebra.constValue? (Multivariate.coefficientIn (0 : Fin 1) k r.num)
  let (some slope, some rest) := (constant 1, constant 0) | return .general
  unless slope ≠ 0 do return .general
  let root := -rest / slope
  unless root.den = 1 && 0 < root.num do return .general
  return .exception root.num.toNat

/-- Run `k` with the index `n`, a proof of `0 < n`, and `n ≠ k` for the exceptions, and with the
conditions on all indices in the context and those with proofs in `known` for this one. -/
private def withIndex {α : Type} [Inhabited α] (name : Name) (exceptions : Array ℕ)
    (known : Array Lean.Expr)
    (k : (n hn : Lean.Expr) → (different : Array Lean.Expr) →
      (close : Lean.Expr → MetaM Lean.Expr) → MetaM α) : MetaM α := do
  let nat := mkConst ``Nat
  withLocalDeclD name nat fun n ↦ do
  withLocalDeclD `hn (← mkAppM ``LT.lt #[mkNatLit 0, n]) fun hn ↦ do
  withLocalDeclsDND (← exceptions.mapM fun k ↦ do
      return (`hne, ← mkAppM ``Ne #[n, mkNatLit k])) fun different ↦ do
    -- The conditions, for this index and for real numbers.
    let mut facts := #[]
    for fact in known ++ (← getLocalHyps) do
      let .forallE _ (.const ``Nat []) (.forallE _ positive body _) _ :=
        ← instantiateMVars (← inferType fact) | continue
      unless ← withReducible <| isDefEq (positive.instantiate1 n) (← inferType hn) do continue
      facts := facts.push ((body.instantiate1 hn).instantiate1 n, mkApp2 fact n hn)
    for h in different, k in exceptions do
      let condition ← mkAppM ``Ne #[← realNatCast n, ← realNumeral k]
      let some proof ← prove? condition (← `(tactic| (intro h'; revert h'; norm_cast))) #[h]
        | throwError "internal error: an index"
      facts := facts.push (condition, proof)
    withLocalDeclsDND (facts.map fun (type, _) ↦ (`h, type)) fun hypotheses ↦ do
      k n hn different fun e ↦ do
        return (← instantiateMVars e).replaceFVars hypotheses (facts.map (·.2))

/-- The table of functions whose values at an index `compute` finds. The conditions `known` hold for
every index, and further conditions on the parameters are recorded in `unmet`. -/
private partial def table (unmet : Unmet) (name : Name)
    (compute : Unmet → Lean.Expr → MetaM (Array (Lean.Expr × Lean.Expr)))
    (exceptions : Array ℕ := #[]) (known : Array Lean.Expr := #[]) : MetaM Table := do
  let result : (Array Lean.Expr × Array Lean.Expr) ⊕ (Array ℕ × Array Lean.Expr) ←
      withIndex name exceptions known fun n hn different close ↦ do
    let missing ← IO.mkRef #[]
    try
      let values ← compute missing n
      unless (← missing.get).isEmpty do throwError "conditions are missing"
      return .inl (← values.mapM fun (value, _) ↦ mkLambdaFVars #[n] value,
        ← values.mapM fun (_, proof) ↦ do
          mkLambdaFVars (#[n, hn] ++ different) (← close proof))
    catch error =>
      if (← missing.get).isEmpty then throw error
      let mut more := exceptions
      let mut proved := known
      let mut open_ := false
      for condition in ← missing.get do
        let condition ← tidyCondition (← instantiateMVars condition)
        unless n.occurs condition do
          unmet.modify (·.push condition)
          open_ := true
          continue
        if let some proof ← prove? condition (← signTactic) then
          proved := proved.push (← mkLambdaFVars #[n, hn] (← mkExpectedTypeHint proof condition))
          continue
        match ← indexCondition n condition with
        | .exception k => unless more.contains k do more := more.push k
        | .general =>
            let condition ← mkForallFVars #[n, hn] condition
            unless condition.hasFVar do
              throwError "it was not decided whether {← renderProp condition}"
            unmet.modify (·.push condition)
            open_ := true
      if open_ then throwError "conditions are missing"
      if more.size + proved.size = exceptions.size + known.size || 50 < more.size then throw error
      return .inr (more.qsort (· < ·), proved)
  match result with
  | .inr (more, proved) => table unmet name compute more proved
  | .inl (general, proofs) => do
      let special ← exceptions.mapM fun k ↦ compute unmet (mkNatLit k)
      return { exceptions, general, proofs, special }

/-- One function of a table by one formula, with `if` for the exceptions: the formula, a function of
`n`, and the proof of `∀ n, 0 < n → F n = G n`. -/
private def Table.formula (t : Table) (part : ℕ) (function : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let nat := mkConst ``Nat
  let general := t.general[part]!
  -- The formulas after the exceptions from `i` on are taken into account.
  let mut formulas := #[general]
  let isZero (e : Lean.Expr) := e.nat? == some 0
  for i in (List.range t.exceptions.size).reverse do
    let (value, _) := (t.special[i]!)[part]!
    let later := formulas.back!
    let formula ← withLocalDeclD general.bindingName! nat fun n ↦ do
      let rest := later.beta #[n]
      if isZero value && isZero rest then return later
      let condition ← mkEq n (mkNatLit t.exceptions[i]!)
      mkLambdaFVars #[n] (← mkAppM ``ite #[condition, value, rest])
    formulas := formulas.push formula
  let table := formulas.reverse
  let proof ← withLocalDeclD general.bindingName! nat fun n ↦ do
    withLocalDeclD `hn (← mkAppM ``LT.lt #[mkNatLit 0, n]) fun hn ↦ do
      let rec go (i : ℕ) (different : Array Lean.Expr) (fuel : ℕ) : MetaM Lean.Expr := do
        match fuel, t.exceptions[i]? with
        | fuel + 1, some k => do
            let (value, hvalue) := (t.special[i]!)[part]!
            let rest ← withLocalDeclD `hne (← mkAppM ``Ne #[n, mkNatLit k]) fun hne ↦ do
              mkLambdaFVars #[hne] (← go (i + 1) (different.push hne) fuel)
            let later := table[i + 1]!
            if table[i]! == later then
              mkAppOptM ``eq_of_ne #[n, function, later, mkNatLit k, hvalue, rest]
            else
              mkAppOptM ``eq_ite_of #[value, n, function, later, mkNatLit k, hvalue, rest]
        | _, _ => return mkAppN t.proofs[part]! (#[n, hn] ++ different)
      let proof ← go 0 #[] t.exceptions.size
      let type ← mkEq (function.beta #[n]) (table[0]!.beta #[n])
      mkLambdaFVars #[n, hn] (← mkExpectedTypeHint proof type)
  return (table[0]!, proof)

/-! ## The solution -/

/-- A Fourier series with its limits. -/
structure Solution where
  /-- The constant term, `0` for a sine series. -/
  constant : Lean.Expr
  /-- The coefficients, functions of `n`, `false` for those of the cosine. -/
  coefficients : Array (Bool × Lean.Expr)
  /-- The indices with values of their own. -/
  exceptions : Array ℕ
  /-- The term of the series, a function of `n` and `x`. -/
  term : Lean.Expr
  /-- The values of the coefficients, a proposition and its proof. -/
  values : Lean.Expr × Lean.Expr
  /-- The convergence on the interval, a proposition and its proof. -/
  convergence : Lean.Expr × Lean.Expr
  /-- Whether the series has the value of the function at the lower end. -/
  atLower : Bool
  /-- Whether it has at the upper end. -/
  atUpper : Bool
  /-- The points where the series has another value, with this value. -/
  exceptional : Array (Lean.Expr × Lean.Expr)
  /-- The squares of the coefficients, a function of `n`, and their sum, with Parseval's identity
  and its proof. This is `none` when the integral of the square is not found, and for a constant. -/
  parseval? : Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)
  deriving Inhabited

/-- The conjunction of propositions with proofs. -/
private def conjunction (parts : Array (Lean.Expr × Lean.Expr)) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let some last := parts.back? | throwError "internal error: no statements"
  parts.pop.foldrM (init := last) fun (p, h) (q, k) ↦ do
    return (← mkAppM ``And #[p, q], ← mkAppM ``And.intro #[h, k])

/-- The proof that the formula of a piece is the function, with a differentiable formula. -/
private def Setting.piece (s : Setting) (piece : Piecewise.Piece) : MetaM Lean.Expr := do
  let some smooth ← prove? (← mkAppOptM ``Differentiable
        #[mkConst ``Real, none, mkConst ``Real, none, none, none, mkConst ``Real, none, none, none,
          piece.formula]) (← `(tactic| fun_prop))
    | throwError "the function is not known to be differentiable between \
        {← renderTerm piece.lower} and {← renderTerm piece.upper}"
  mkAppOptM ``piece_of #[s.function, piece.lower, piece.upper, piece.formula, piece.ordered,
    piece.agree, smooth]

/-- The term `a n * cos θ + b n * sin θ` of the series without the parts that are zero, a function
of `n` and `x`, and the proof of `∀ n, 0 < n → ∀ x, … = t n x` for the terms of the partial sums. -/
private def Setting.term (s : Setting) (unmet : Unmet)
    (coefficients : Array (Bool × Lean.Expr × Lean.Expr)) : MetaM (Lean.Expr × Lean.Expr) := do
  let real := mkConst ``Real
  withLocalDeclD s.index (mkConst ``Nat) fun n ↦ do
  withLocalDeclD `hn (← mkAppM ``LT.lt #[mkNatLit 0, n]) fun hn ↦ do
  withLocalDeclD s.var real fun x ↦ do
    let (θ, hθ) ← s.phase unmet n x
    let parts ← coefficients.mapM fun (isSin, formula, proof) ↦ do
      let step ← mkAppM ``congrArg₂ #[← mkMul, mkApp2 proof n hn, ← mkCongrArg (trig isSin) hθ]
      return ((formula.beta #[n]).nat? == some 0, formula.beta #[n], mkApp (trig isSin) θ, step)
    let product (a b : Lean.Expr) := mkAppM ``HMul.hMul #[a, b]
    let (value, proof) ← match parts with
      | #[(zero, a, u, step)] =>
          if zero then pure (a, ← mkEqTrans step (← mkAppM ``zero_mul #[u]))
          else pure (← product a u, step)
      | #[(zero, a, u, step), (zero', b, v, step')] => do
          let add ← withLocalDeclD `y real fun y ↦ withLocalDeclD `z real fun z ↦ do
            mkLambdaFVars #[y, z] (← mkAppM ``HAdd.hAdd #[y, z])
          let both ← mkAppM ``congrArg₂ #[add, step, step']
          match zero, zero' with
          | true, true => pure (a, ← mkEqTrans both (← mkAppOptM ``drop_both #[u, v]))
          | true, false =>
              pure (← product b v, ← mkEqTrans both (← mkAppOptM ``drop_cos #[b, u, v]))
          | false, true =>
              pure (← product a u, ← mkEqTrans both (← mkAppOptM ``drop_sin #[a, u, v]))
          | false, false =>
              pure (← mkAppM ``HAdd.hAdd #[← product a u, ← product b v], both)
      | _ => throwError "internal error: the parts of the series"
    return (← mkLambdaFVars #[n, x] value, ← mkLambdaFVars #[n, hn, x] proof)
where
  /-- The multiplication as a function. -/
  mkMul : MetaM Lean.Expr := do
    let real := mkConst ``Real
    withLocalDeclD `y real fun y ↦ withLocalDeclD `z real fun z ↦ do
      mkLambdaFVars #[y, z] (← mkAppM ``HMul.hMul #[y, z])

/-- The term `A + ∑ n ∈ Finset.Icc 1 N, t n x`, without `A` when this is `0`. -/
def partialSum (index : Name) (constant term N x : Lean.Expr) : MetaM Lean.Expr := do
  let function ← withLocalDeclD index (mkConst ``Nat) fun n ↦ do
    mkLambdaFVars #[n] (term.beta #[n, x])
  let sum ← mkAppM ``Finset.sum #[← mkAppM ``Finset.Icc #[mkNatLit 1, N], function]
  if constant.nat? == some 0 then return sum
  mkAppM ``HAdd.hAdd #[constant, sum]

/-- The statement that the partial sums converge at `x` to `limit`. -/
def tendsto (sums x limit : Lean.Expr) : MetaM Lean.Expr := do
  let sequence ← withLocalDeclD `N (mkConst ``Nat) fun N ↦ do
    mkLambdaFVars #[N] (sums.beta #[N, x])
  mkAppM ``Filter.Tendsto #[sequence, ← mkAppOptM ``Filter.atTop #[mkConst ``Nat, none],
    ← mkAppM ``nhds #[limit]]

/-- The convergence on the interval: a proof of
`(∀ x ∈ Set.Icc p q, x ≠ c → … → Tendsto (S · x) atTop (𝓝 (f x))) ∧ Tendsto (S · c) atTop (𝓝 v) ∧ …`
with the points where the series has another value than the function. -/
private def Setting.convergence (s : Setting) (unmet : Unmet)
    (sums converges integrable hsums : Lean.Expr) (pieces : Array Lean.Expr) :
    MetaM ((Lean.Expr × Lean.Expr) × Bool × Bool × Array (Lean.Expr × Lean.Expr)) := do
  let real := mkConst ``Real
  let count := pieces.size
  let two ← realNumeral 2
  let simplify (e : Lean.Expr) := do
    let (known, proof) ← DefiniteIntegral.valuesAt unmet e
    let (value, step) ← simplifyValue unmet known #[mkConst ``Real.pi]
    return (value, ← mkEqTrans proof step)
  let valueOf (i : ℕ) (x : Lean.Expr) := s.pieces[i]!.formula.beta #[x]
  let mean (a b : Lean.Expr) := do
    mkAppM ``HDiv.hDiv #[← mkAppM ``HAdd.hAdd #[a, b], two]
  -- `lower ≤ a` and `b ≤ upper` for the pieces.
  let mut lows := #[← mkAppM ``le_refl #[s.lower]]
  for piece in s.pieces do
    lows := lows.push (← mkAppM ``le_trans #[lows.back!, ← mkAppM ``le_of_lt #[piece.ordered]])
  let mut highs := #[← mkAppM ``le_refl #[s.upper]]
  for piece in s.pieces.reverse do
    highs := highs.push (← mkAppM ``le_trans #[← mkAppM ``le_of_lt #[piece.ordered], highs.back!])
  highs := highs.reverse
  -- The limits at the ends of the pieces.
  let mut points : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  let ends ← match s.kind with
    | .full => do
        let (v, hv) ← simplify (← mean (valueOf 0 s.lower) (valueOf (count - 1) s.upper))
        pure (v, v, ← mkAppM ``ends_full
          #[integrable, hsums, pieces[0]!, pieces.back!, s.ordered, hv])
    | .cosine => do
        let (v, hv) ← simplify (valueOf 0 s.lower)
        let (w, hw) ← simplify (valueOf (count - 1) s.upper)
        pure (v, w, ← mkAppM ``ends_cosine
          #[integrable, hsums, pieces[0]!, pieces.back!, s.ordered, hv, hw])
    | .sine => do
        let zero ← realNumeral 0
        pure (zero, zero, ← mkAppM ``ends_sine #[hsums, s.ordered])
  points := points.push (s.lower, ends.1, ← mkAppM ``And.left #[ends.2.2])
  for i in [1:count] do
    let c := s.pieces[i]!.lower
    let (v, hv) ← simplify (← mean (valueOf (i - 1) c) (valueOf i c))
    points := points.push (c, v, ← mkAppM ``Converges.between
      #[converges, pieces[i - 1]!, pieces[i]!, lows[i - 1]!, highs[i + 1]!, hv])
  points := points.push (s.upper, ends.2.1, ← mkAppM ``And.right #[ends.2.2])
  -- The points where the limit is the value of the function.
  let limits ← points.mapM fun (c, v, proof) ↦ do
    let value := s.function.beta #[c]
    let equation? ← do
      let some (w, hw) ← Piecewise.valueAt? unmet value | pure none
      let (w', hw') ← simplify w
      if ← withReducible <| isDefEq v w' then pure (some (← mkEqTrans hw hw')) else pure none
    let general ← mkExpectedTypeHint proof (← tendsto sums c v)
    let own? ← equation?.mapM fun equation ↦ do
      let motive ← withLocalDeclD `y real fun y ↦ do mkLambdaFVars #[y] (← tendsto sums c y)
      mkEqMPR (← mkCongrArg motive equation) general
    return (c, v, general, own?)
  let excluded := (limits.extract 1 count).filter (·.2.2.2.isNone)
  let atLower := limits[0]!.2.2.2.isSome
  let atUpper := limits.back!.2.2.2.isSome
  let interval := match atLower, atUpper with
    | true, true => ``Set.Icc
    | true, false => ``Set.Ico
    | false, true => ``Set.Ioc
    | false, false => ``Set.Ioo
  let main ← withLocalDeclD s.var real fun x ↦ do
    let member ← mkAppM ``Membership.mem #[← mkAppM interval #[s.lower, s.upper], x]
    withLocalDeclD `hx member fun hx ↦ do
    withLocalDeclsDND (← excluded.mapM fun (c, _) ↦ do
        return (`hne, ← mkAppM ``Ne #[x, c])) fun different ↦ do
      let goal ← tendsto sums x (s.function.beta #[x])
      -- The proof at `x = c`.
      let atPoint (i : ℕ) (equation : Lean.Expr) : MetaM Lean.Expr := do
        let (c, _, _, own?) := limits[i]!
        if let some proof := own? then
          let motive ← withLocalDeclD `y real fun y ↦ do
            mkLambdaFVars #[y] (← tendsto sums y (s.function.beta #[y]))
          return ← mkEqMPR (← mkCongrArg motive equation) proof
        let some k := excluded.findIdx? (·.1 == c) | throwError "internal error: a point"
        mkAppOptM ``absurd #[none, goal, equation, different[k]!]
      let onCases (cases : Lean.Expr) (left right : Lean.Expr → MetaM Lean.Expr) := do
        let some (a, b) := (← whnfR (← inferType cases)).app2? ``Or
          | throwError "internal error: cases"
        mkAppM ``Or.elim #[cases,
          ← withLocalDeclD `h a fun h ↦ do mkLambdaFVars #[h] (← left h),
          ← withLocalDeclD `h b fun h ↦ do mkLambdaFVars #[h] (← right h)]
      let rec after (fuel i : ℕ) (above : Lean.Expr) : MetaM Lean.Expr := do
        let inside (below : Lean.Expr) := mkAppM ``Converges.inside
          #[converges, pieces[i]!, lows[i]!, highs[i + 1]!, above, below]
        match fuel with
        | 0 =>
            let bound ← mkAppM ``And.right #[← membership hx]
            if atUpper then
              onCases (← mkAppM ``lt_or_eq_of_le #[bound]) inside (atPoint count)
            else inside bound
        | fuel + 1 =>
            onCases (← mkAppM ``lt_trichotomy #[x, s.pieces[i]!.upper]) inside fun other ↦
              onCases other (atPoint (i + 1)) (after fuel (i + 1))
      let bound ← mkAppM ``And.left #[← membership hx]
      let proof ← if atLower then
          onCases (← mkAppM ``lt_or_eq_of_le #[bound]) (after (count - 1) 0) fun h ↦ do
            atPoint 0 (← mkEqSymm h)
        else after (count - 1) 0 bound
      let binders := #[x, hx] ++ different
      return (← mkForallFVars binders goal,
        ← mkLambdaFVars binders (← mkExpectedTypeHint proof goal))
  let mut statements := #[main]
  let mut exceptional := #[]
  for (c, v, proof, own?) in limits do
    if own?.isSome then continue
    statements := statements.push (← inferType proof, proof)
    exceptional := exceptional.push (c, v)
  return (← conjunction statements, atLower, atUpper, exceptional)
where
  /-- A proof of `x ∈ Set.Icc p q` as one of the inequalities. -/
  membership (hx : Lean.Expr) : MetaM Lean.Expr := do
    let type ← inferType hx
    mkExpectedTypeHint hx (← whnf type)

/-- The constant term `a₀ / 2` of the series, the simplified value with its proof. -/
private def Setting.constant (s : Setting) (unmet : Unmet) : MetaM (Lean.Expr × Lean.Expr) := do
  let real := mkConst ``Real
  let (sum, hsum) ← s.integral unmet s.pieces fun _ y ↦ return y
  let first ← mkAppOptM (if s.kind == .full then ``cosCoeff_zero else ``halfCosCoeff_zero)
    (#[some s.function] ++ (if s.kind == .full then #[some s.lower] else #[]) ++
      #[some s.upper, some s.factor, some s.hfactor])
  let hintegral ← mkAppM ``DefiniteIntegral.eq_of_hasExpectation
    #[← mkAppM ``le_of_lt #[s.ordered], hsum]
  let times ← withLocalDeclD `y real fun y ↦ do
    mkLambdaFVars #[y] (← mkAppM ``HMul.hMul #[s.factor, y])
  let half ← withLocalDeclD `y real fun y ↦ do
    mkLambdaFVars #[y] (← mkAppM ``HDiv.hDiv #[y, ← realNumeral 2])
  let (value, hvalue) ← simplifyValue unmet (half.beta #[times.beta #[sum]]) #[mkConst ``Real.pi]
  let proof ← mkCongrArg half (← mkEqTrans first (← mkCongrArg times hintegral))
  let statement ← mkEq (half.beta #[← s.coefficient false (mkNatLit 0)]) value
  return (value, ← mkExpectedTypeHint (← mkEqTrans proof hvalue) statement)

/-- The sum of the squares of the values of one index. -/
private def sumOfSquares (values : Array Lean.Expr) : MetaM Lean.Expr := do
  let squares ← values.mapM fun value ↦ mkAppM ``HPow.hPow #[value, mkNatLit 2]
  match squares with
  | #[a, b] => mkAppM ``HAdd.hAdd #[a, b]
  | #[a] => return a
  | _ => throwError "internal error: the parts of the series"

/-- The values of the coefficients at an index and of the sum of their squares, with proofs. -/
private def Setting.row (s : Setting) (unmet : Unmet) (n : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let real := mkConst ``Real
  let values ← s.parts.mapM fun isSin ↦ s.value unmet isSin n
  let order := #[← realNatCast n, mkConst ``Real.pi]
  let (value, hvalue) ← withoutSigns unmet (← sumOfSquares (values.map (·.1))) order
  let (value, step) ← withoutSquares unmet value order
  let names := values.map fun _ ↦ (`y, fun _ ↦ pure real)
  let function ← withLocalDeclsD names fun ys ↦ do mkLambdaFVars ys (← sumOfSquares ys)
  let squares ← match values with
    | #[(_, h)] => mkCongrArg function h
    | #[(_, h), (_, h')] => mkAppM ``congrArg₂ #[function, h, h']
    | _ => throwError "internal error: the parts of the series"
  return values.push (value, ← mkEqTrans squares (← mkEqTrans hvalue step))

/-- Parseval's identity: the sums of squares as a function of `n`, their sum, and the statement with
its proof. Here `constant?` is the constant term with its proof. -/
private def Setting.parseval (s : Setting) (unmet : Unmet) (table : Table)
    (constant? : Option (Lean.Expr × Lean.Expr)) (integrable : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let onIndex (k : Lean.Expr → MetaM Lean.Expr) :=
    withLocalDeclD s.index (mkConst ``Nat) fun n ↦ do mkLambdaFVars #[n] (← k n)
  let (squares, hsquares) ← table.formula s.parts.size (← onIndex fun n ↦ do
    sumOfSquares (← s.parts.mapM fun isSin ↦ s.coefficient isSin n))
  let square (e : Lean.Expr) := mkAppM ``HPow.hPow #[e, mkNatLit 2]
  let (sum, hsum) ← s.integral unmet s.pieces fun _ y ↦ square y
  let product ← mkAppM ``HMul.hMul #[s.factor, sum]
  let whole ← match constant? with
    | none => pure product
    | some (first, _) => do
        mkAppM ``HSub.hSub #[product, ← mkAppM ``HMul.hMul #[← realNumeral 2, ← square first]]
  let (value, hvalue) ← simplifyValue unmet whole #[mkConst ``Real.pi]
  let rule := match s.kind with
    | .full => ``parseval_full
    | .cosine => ``parseval_cosine
    | .sine => ``parseval_sine
  let proof ← mkAppM rule (#[s.ordered, integrable, hsum, s.hfactor] ++
    (constant?.map (·.2)).toArray ++ #[hsquares, hvalue])
  let statement ← instantiateMVars (← inferType proof)
  let shifted ← onIndex fun n ↦ do
    return squares.beta #[← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]]
  let statement := mkAppN statement.getAppFn (statement.getAppArgs.set! 4 shifted)
  return (squares, value, statement, ← mkExpectedTypeHint proof statement)

/-- Run `k` with the setting of a problem. `k` also receives a function that removes a local
hypothesis of the setting from a proof. -/
private def Problem.withSetting {α : Type} [Inhabited α] (problem : Problem) (unmet : Unmet)
    (k : Setting → (Lean.Expr → MetaM Lean.Expr) → MetaM α) : MetaM α := do
  let order ← mkAppM ``LT.lt #[problem.lower, problem.upper]
  let some ordered ← try require? unmet order
      catch error => throwError "the interval needs {← renderProp order}: {error.toMessageData}"
    | throwError "conditions are missing"
  let run (close : Lean.Expr → MetaM Lean.Expr) : MetaM α := do
    let pieces ← withLocalDeclD problem.var (mkConst ``Real) fun x ↦
      Piecewise.piecesOf unmet problem.lower problem.upper ordered x (problem.function.beta #[x])
    let length ← mkAppM ``HSub.hSub #[problem.upper, problem.lower]
    let (factor, hfactor) ← simplifyValue unmet (← mkAppM ``HDiv.hDiv #[← realNumeral 2, length])
      #[mkConst ``Real.pi]
    k { problem with ordered, pieces, factor, hfactor } close
  -- The order in its short form, such as `0 < L`, is a hypothesis for the further conditions.
  let short ← tidyCondition order
  let some proof ← prove? short (← `(tactic| linarith)) #[ordered] | return ← run pure
  withLocalDeclD `h short fun h ↦
    run fun e ↦ return (← instantiateMVars e).replaceFVar h proof

/-- The value of the coefficient of index `n` with its proof. -/
def Problem.value (problem : Problem) (unmet : Unmet) (isSin : Bool) (n : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) :=
  problem.withSetting unmet fun s close ↦ do
    if n.nat? == some 0 && !isSin then
      let (half, proof) ← s.constant unmet
      return (← mkAppM ``HMul.hMul #[half, ← realNumeral 2],
        ← close (← mkAppM ``eq_two_mul_of #[proof]))
    let (value, proof) ← s.value unmet isSin n
    return (value, ← close proof)

/-- Solve the problem. The hypotheses on the parameters are those of the context, and missing ones
are recorded in `unmet`. -/
def solve (unmet : Unmet) (problem : Problem) : MetaM Solution :=
  problem.withSetting unmet fun s close ↦ do
  let real := mkConst ``Real
  let nat := mkConst ``Nat
  let table ← table unmet s.index fun unmet n ↦ s.row unmet n
  let coefficients ← s.parts.mapIdxM fun i isSin ↦ do
    let (formula, proof) ← table.formula i (← withLocalDeclD s.index nat fun n ↦ do
      mkLambdaFVars #[n] (← s.coefficient isSin n))
    return (isSin, formula, proof)
  let constant? ← if s.kind == .sine then pure none else some <$> s.constant unmet
  let constant ← constant?.elim (realNumeral 0) fun (constant, _) ↦ pure constant
  -- The partial sums.
  let (term, hterm) ← s.term unmet coefficients
  let hsums ← match s.kind, constant? with
    | .full, some (_, h) =>
        mkAppOptM ``partialSum_eq #[s.function, s.lower, s.upper, constant, term, h, hterm]
    | .cosine, some (_, h) =>
        mkAppOptM ``halfCosSum_eq #[s.function, s.upper, constant, term, h, hterm]
    | _, _ => mkAppOptM ``halfSinSum_eq #[s.function, s.upper, term, hterm]
  let sums ← withLocalDeclD `N nat fun N ↦ withLocalDeclD s.var real fun x ↦ do
    mkLambdaFVars #[N, x] (← partialSum s.index constant term N x)
  let hsums ← if constant?.isSome && constant.nat? == some 0 then
      mkAppOptM ``drop_constant #[none, sums, hsums]
    else pure hsums
  let proofs ← s.pieces.mapM s.piece
  let integrable? ← proofs.foldlM (init := (none : Option Lean.Expr)) fun whole? piece ↦ do
    let part ← mkAppM ``Fourier.Piece.intervalIntegrable #[piece]
    match whole? with
    | none => return some part
    | some whole => return some (← mkAppM ``IntervalIntegrable.trans #[whole, part])
  let some integrable := integrable? | throwError "internal error: no pieces"
  let converges ← match s.kind with
    | .full => mkAppOptM ``converges_full #[s.function, s.lower, s.upper, sums, integrable, hsums]
    | .cosine => mkAppOptM ``converges_cosine #[s.function, s.upper, sums, integrable, hsums]
    | .sine => mkAppOptM ``converges_sine #[s.function, s.upper, sums, integrable, hsums]
  let (convergence, atLower, atUpper, exceptional) ←
    s.convergence unmet sums converges integrable hsums proofs
  -- The statement about the coefficients.
  let mut values ← constant?.toArray.mapM fun (_, h) ↦ return (← inferType h, h)
  for (isSin, formula, proof) in coefficients do
    let statement ← withLocalDeclD s.index nat fun n ↦ do
      withLocalDeclD `hn (← mkAppM ``LT.lt #[mkNatLit 0, n]) fun hn ↦ do
        mkForallFVars #[n, hn] (← mkEq (← s.coefficient isSin n) (formula.beta #[n]))
    values := values.push (statement, ← mkExpectedTypeHint proof statement)
  -- Parseval's identity, when the integral of the square is found.
  let saved ← saveState
  let isConstant := term.bindingBody!.bindingBody!.nat? == some 0
  let parseval? ← if isConstant then pure none else
    try some <$> s.parseval (← IO.mkRef #[]) table constant? integrable
    catch _ =>
      saved.restore
      pure none
  let (statement, hvalues) ← conjunction values
  return {
    constant, term, atLower, atUpper, exceptional
    exceptions := table.exceptions
    coefficients := coefficients.map fun (isSin, formula, _) ↦ (isSin, formula)
    values := (statement, ← close hvalues)
    convergence := (convergence.1, ← close convergence.2)
    parseval? := ← parseval?.mapM fun (squares, value, statement, proof) ↦ do
      return (squares, value, statement, ← close proof) }

end CAS.Command.FourierSeries
