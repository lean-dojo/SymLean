/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.PiecewiseReader
public meta import CAS.Command.PiecewiseReader

/-!
# Integrals of functions with several formulas

`integralOf` integrates a function over an interval that is divided into the pieces of
`Piecewise.piecesOf`, with a proof. `withoutSigns` simplifies a value that contains `(-1) ^ n`.
-/

@[expose] public section

namespace CAS.Command.Piecewise

open MeasureTheory Set Real CAS.Probability

/-- Two functions that agree between the ends have the same integral. -/
theorem hasExpectation_congr {F G : ℝ → ℝ} {p q v : ℝ}
    (h : HasExpectation (volume.restrict (Ioc p q)) G v) (e : ∀ x, p < x → x < q → F x = G x) :
    HasExpectation (volume.restrict (Ioc p q)) F v := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h ⊢
  exact h.congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦ e x hx.1 hx.2))

/-- The integral over two intervals next to each other. -/
theorem hasExpectation_union {F : ℝ → ℝ} {p c q v w : ℝ} (hpc : p ≤ c) (hcq : c ≤ q)
    (h₁ : HasExpectation (volume.restrict (Ioc p c)) F v)
    (h₂ : HasExpectation (volume.restrict (Ioc c q)) F w) :
    HasExpectation (volume.restrict (Ioc p q)) F (v + w) := by
  have i₁ : IntegrableOn F (Ioc p c) := h₁.integrable
  have i₂ : IntegrableOn F (Ioc c q) := h₂.integrable
  have hd : Disjoint (Ioc p c) (Ioc c q) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [← Ioc_union_Ioc_eq_Ioc hpc hcq]
  exact ⟨i₁.union i₂, by
    rw [setIntegral_union hd measurableSet_Ioc i₁ i₂, h₁.integral_eq, h₂.integral_eq]⟩

variable {f : ℝ → ℝ} {p q v : ℝ}

/-- A function with a known integral is integrable. -/
theorem intervalIntegrable_of (hpq : p ≤ q)
    (h : HasExpectation (volume.restrict (Ioc p q)) f v) : IntervalIntegrable f volume p q :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr h.integrable

/-- A function of `(-1) ^ n` is linear in it. -/
theorem linear_in_sign (F : ℝ → ℝ) (n : ℕ) :
    F ((-1) ^ n) = (F 1 + F (-1)) / 2 + (F 1 - F (-1)) / 2 * (-1) ^ n := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring

end CAS.Command.Piecewise

end

public meta section

namespace CAS.Command.Piecewise

open Lean Meta Elab
open CAS.Elaboration CAS.Tactic
open CAS.Command.Expectation

/-- The integral of `weight x (f x)` over the interval of the pieces of `f`, where `whole` is this
function: the value, and the proof as an expectation under the restricted measure. -/
def integralOf (unmet : Unmet) (var : Name) (pieces : Array Piece) (whole : Lean.Expr)
    (weight : (x y : Lean.Expr) → MetaM Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let real := mkConst ``Real
  let mut total? := none
  for piece in pieces do
    let le ← mkAppM ``le_of_lt #[piece.ordered]
    let (value, proof) ← withLocalDeclD var real fun x ↦ do
      let body ← weight x (piece.formula.beta #[x])
      let interval := { lower := piece.lower, upper := piece.upper, ordered := le }
      let (value, proof) ← DefiniteIntegral.definiteIntegral unmet interval x body
      let motive ← withLocalDeclD `y real fun y ↦ do mkLambdaFVars #[y] (← weight x y)
      let agree ← withLocalDeclD `hp (← mkAppM ``LT.lt #[piece.lower, x]) fun hp ↦ do
        withLocalDeclD `hq (← mkAppM ``LT.lt #[x, piece.upper]) fun hq ↦ do
          mkLambdaFVars #[x, hp, hq] (← mkCongrArg motive (mkApp3 piece.agree x hp hq))
      return (value, ← mkAppOptM ``hasExpectation_congr
        #[whole, ← mkLambdaFVars #[x] body, none, none, none, proof, agree])
    total? := some <| ← match total? with
      | none => pure (value, proof, le)
      | some (sum, h, first) => do
          pure (← mkAppM ``HAdd.hAdd #[sum, value],
            ← mkAppM ``hasExpectation_union #[first, le, h, proof],
            ← mkAppM ``le_trans #[first, le])
  let some (value, proof, _) := total? | throwError "internal error: no pieces"
  return (value, proof)

/-- Simplify a term, and write it as a linear function of `(-1) ^ n` when it has powers of this
sign. -/
def withoutSigns (unmet : Unmet) (value : Lean.Expr) (order : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let (first, proof) ← simplifyValue unmet value order
  let isSign (e : Lean.Expr) : Bool := match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, b, n]) =>
        n.nat?.isNone && b.isAppOf ``Neg.neg && b.getAppArgs.back!.nat? == some 1
    | _ => false
  -- A sign in the base of a power.
  let powers := subterms first fun e ↦ match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, base, k]) =>
        k.nat?.isSome && !(subterms base isSign).isEmpty
    | _ => false
  let some sign := (subterms first isSign)[0]? | return (first, proof)
  if powers.isEmpty then return (first, proof)
  let function := .lam `y (mkConst ``Real) (← withReducible <| kabstract first sign) .default
  let step ← mkAppM ``linear_in_sign #[function, sign.appArg!]
  let some (_, _, right) := (← instantiateMVars (← inferType step)).eq?
    | throwError "internal error: a sign"
  let right ← Core.betaReduce right
  let (last, step') ← simplifyValue unmet right order
  let step ← mkExpectedTypeHint step (← mkEq first right)
  return (last, ← mkEqTrans proof (← mkEqTrans step step'))

end CAS.Command.Piecewise
