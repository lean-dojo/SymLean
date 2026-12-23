/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.IteratedDifferentiation

/-!
# Exact values and limits of one-variable expressions

`exactValue? ρ e` evaluates an expression exactly at a rational point when every
transcendental subterm is taken at a point where its value is rational: `sin 0`, `cos 0`,
`exp 0`, `log 1`, `atan 0`, `asin 0`, `acos 1`, and `sqrt` of a rational square. The truncated
Taylor expansions of `CAS.Calculus.Jets` use it for the subterms without the variable.

`tendsto_div_of_isLittleO` gives the limit `c / d` of a quotient whose numerator and denominator
have the leading terms `c (x - a) ^ m` and `d (x - a) ^ m` with `d ≠ 0`.

## Main definitions

* `exactValue?`: exact rational evaluation with the special values above.

## Main results

* `exactValue?_sound`: an exact value is the real value.
* `tendsto_div_of_isLittleO`: limits of quotients.
* `tendsto_of_validIteratesOn`: continuity at a point of validity.

## Implementation notes

The commands `#cas [series x a n]` and `#cas [limit x → a]` take the leading terms from the
truncated power series of `CAS.Calculus.Jets` (`leading_of_jet`), and `CAS.Calculus.Limits` has the
one-sided limits and the poles.

For limits we divide the two leading-term expansions by `(x - a) ^ m`
(`tendsto_div_of_isLittleO`) instead of going through Mathlib's `HasDerivAt.lhopital_zero_nhds`.
That theorem takes the limit of the quotient of the first derivatives as a hypothesis, which for
`m > 1` is a limit of the same kind again, while one expansion per side settles every order at
once.
-/

@[expose] public section

namespace CAS.Verified.Expr

open Filter Asymptotics Topology Set

/-- The rational square root of `q`, when `q` is the square of a nonnegative rational. -/
def ratSqrt? (q : ℚ) : Option ℚ :=
  if 0 ≤ q then
    let s : ℚ := (Nat.sqrt q.num.toNat : ℚ) / Nat.sqrt q.den
    if s * s = q then some s else none
  else none

/-- When `ratSqrt? q` returns `some s`, `s` is a nonnegative rational with `s * s = q`. -/
theorem ratSqrt?_spec {q s : ℚ} (h : ratSqrt? q = some s) : 0 ≤ s ∧ s * s = q := by
  simp only [ratSqrt?] at h
  split_ifs at h with hq hs
  cases h
  exact ⟨by positivity, hs⟩

/-- Exact rational evaluation at a rational point, with the special values of the elementary
functions at `0` and `1` and the square root of a rational square. It returns `none` when the
expression contains `π`, `e`, a real power, or an elementary function at any other argument. -/
def exactValue? {ι : Type*} (ρ : ι → ℚ) : Verified.Expr ι → Option ℚ
  | .nat n => some n
  | .int n => some n
  | .rat p q => some ((p : ℚ) / q)
  | .pi => none
  | .e => none
  | .var i => some (ρ i)
  | .add a b => do return (← exactValue? ρ a) + (← exactValue? ρ b)
  | .sub a b => do return (← exactValue? ρ a) - (← exactValue? ρ b)
  | .mul a b => do return (← exactValue? ρ a) * (← exactValue? ρ b)
  | .div a b => do return (← exactValue? ρ a) / (← exactValue? ρ b)
  | .neg a => do return -(← exactValue? ρ a)
  | .pow a k => do return (← exactValue? ρ a) ^ k
  | .sin a => do if (← exactValue? ρ a) = 0 then some 0 else none
  | .cos a => do if (← exactValue? ρ a) = 0 then some 1 else none
  | .atan a => do if (← exactValue? ρ a) = 0 then some 0 else none
  | .asin a => do if (← exactValue? ρ a) = 0 then some 0 else none
  | .acos a => do if (← exactValue? ρ a) = 1 then some 0 else none
  | .exp a => do if (← exactValue? ρ a) = 0 then some 1 else none
  | .log a => do if (← exactValue? ρ a) = 1 then some 0 else none
  | .sqrt a => do ratSqrt? (← exactValue? ρ a)
  | .rpow _ _ => none

/-- An exact value is the real value: if `exactValue? ρ expr = some q`, then `expr` evaluates
to `q` at the real point `ρ`. -/
theorem exactValue?_sound {ι : Type*} (ρ : ι → ℚ) :
    ∀ (expr : Verified.Expr ι) (q : ℚ), exactValue? ρ expr = some q →
      expr.eval (fun i ↦ (ρ i : ℝ)) = q := by
  intro expr
  induction expr with
  | nat | int | rat | var =>
    rintro q ⟨⟩
    simp
  | pi | e | rpow => rintro q ⟨⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
    intro q h
    simp only [exactValue?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [iha x hx, ihb y hy]
  | neg a ih | pow a k ih =>
    intro q h
    simp only [exactValue?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [ih x hx]
  | sin a ih | cos a ih | atan a ih | asin a ih | acos a ih | exp a ih | log a ih =>
    intro q h
    simp only [exactValue?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    simp [ih _ hx]
  | sqrt a ih =>
    intro q h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hs0, rfl⟩ := ratSqrt?_spec h
    simp [ih _ hx, Real.sqrt_mul_self (Rat.cast_nonneg.mpr hs0)]

/-- The point `!₂[a]` as the function `fun _ ↦ a`. -/
theorem euclideanSingle_eq_const (a : ℝ) : (⇑(!₂[a] : EuclideanSpace ℝ (Fin 1))) = fun _ ↦ a := by
  funext i
  fin_cases i
  simp

/-- The sum with the coefficients `0, …, 0, c` is its last term `c y ^ m`. -/
theorem sum_leading (m : ℕ) (c : ℚ) (y : ℝ) :
    ∑ k ∈ Finset.range (m + 1), ((List.replicate m 0 ++ [c]).getD k 0 : ℝ) * y ^ k =
      c * y ^ m := by
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_]
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, Finset.mem_range.mp hk]

/-- **Limits from leading terms.** If `g (x) = c (x - a) ^ m + o ((x - a) ^ m)` and
`h (x) = d (x - a) ^ m + o ((x - a) ^ m)` with `d ≠ 0`, then `g / h → c / d` as `x → a`,
`x ≠ a`. -/
theorem tendsto_div_of_isLittleO {g h : ℝ → ℝ} {a c d : ℝ} {m : ℕ}
    (hg : (fun x ↦ g x - c * (x - a) ^ m) =o[𝓝 a] fun x ↦ (x - a) ^ m)
    (hh : (fun x ↦ h x - d * (x - a) ^ m) =o[𝓝 a] fun x ↦ (x - a) ^ m) (hd : d ≠ 0) :
    Tendsto (fun x ↦ g x / h x) (𝓝[≠] a) (𝓝 (c / d)) := by
  have hne : ∀ᶠ x in 𝓝[≠] a, (x - a) ^ m ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_ne_zero _ (sub_ne_zero.mpr hx)
  have key {f : ℝ → ℝ} {b : ℝ} (hf : (fun x ↦ f x - b * (x - a) ^ m) =o[𝓝 a] fun x ↦ (x - a) ^ m) :
      Tendsto (fun x ↦ f x / (x - a) ^ m) (𝓝[≠] a) (𝓝 b) := by
    have := (hf.mono (nhdsWithin_le_nhds (s := {a}ᶜ))).tendsto_div_nhds_zero.add_const b
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hne] with x hx
    field_simp
    ring
  refine ((key hg).div (key hh) hd).congr' ?_
  filter_upwards [hne] with x hx
  exact div_div_div_cancel_right₀ hx _ _

/-- An expression is continuous at every rational point where it is valid. -/
theorem tendsto_of_validIteratesOn (expr : Verified.Expr (Fin 1)) (a : ℚ)
    (hvalid : expr.ValidIteratesOn 1 {(a : ℝ)}) :
    Tendsto (fun x ↦ expr.univariateEval x) (𝓝 (a : ℝ)) (𝓝 (expr.univariateEval a)) :=
  (hasDerivAt_univariateEval expr a (hvalid 0 one_pos a rfl)).continuousAt.tendsto

end CAS.Verified.Expr
