/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Numerics.IntervalJets

/-!
# The convexity of `exp x / (1 + x)` near `0`

A jet of order two of `f x = (1 + x)⁻¹ * exp x` on `[0, 1/10]`, built from the jets of the
constant, the identity, the sum, the reciprocal, the exponential and the product. Its last
coefficient encloses `f'' / 2` on the whole interval, and the kernel finds that it is positive,
so `f'' > 0` there (`second_derivative_pos`). At `0` the value of `f'' / 2` is `1/2`.
-/

@[expose] public section

namespace CAS.Examples.Numerics.IntervalJets

open CAS.Continuum CAS.Numerics

/-- The interval `[0, 1/10]`. -/
def domain : RationalInterval := ⟨⟨0, 1 / 10⟩, by decide +kernel⟩

/-- The jet of `1 + x`. -/
def denominator : Array RationalInterval :=
  IntervalJet.add 2 (IntervalJet.const 2 1) (IntervalJet.id 2 domain)

/-- The reciprocal of the jet of `1 + x` exists: its first coefficient does not contain `0`. -/
theorem isSome_inv : (IntervalJet.inv 2 denominator).isSome = true := by decide +kernel

/-- The jet of `(1 + x)⁻¹ * exp x`, with the exponential enclosed at Taylor order `6`. -/
def jet : Array RationalInterval :=
  IntervalJet.mul 2 ((IntervalJet.inv 2 denominator).get isSome_inv)
    (IntervalJet.exp 2 6 (IntervalJet.id 2 domain))

/-- `jet` encloses the Taylor coefficients of `(1 + x)⁻¹ * exp x` on `[0, 1/10]`. -/
theorem jetEncloses_jet :
    JetEncloses 2 jet (fun x ↦ (((1 : ℚ) : ℝ) + x)⁻¹ * Real.exp x) domain :=
  (((JetEncloses.const 2 1 domain).add (.id 2 domain)).inv (Option.some_get isSome_inv).symm).mul
    ((JetEncloses.id 2 domain).exp 6)

/-- The last coefficient of `jet` lies in `[1/20, 9/10]`. -/
theorem jet_two : 1 / 20 ≤ (IntervalJet.get jet 2).lo ∧ (IntervalJet.get jet 2).hi ≤ 9 / 10 := by
  decide +kernel

/-- The second derivative of `(1 + x)⁻¹ * exp x` is positive on `[0, 1/10]`. -/
theorem second_derivative_pos {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 10) :
    0 < iteratedDeriv 2 (fun x : ℝ ↦ (1 + x)⁻¹ * Real.exp x) x := by
  have h := ((jetEncloses_jet x ⟨by simpa [domain] using h₀, by simpa [domain] using h₁⟩).2 2
    le_rfl).1
  have hlo : ((1 / 20 : ℚ) : ℝ) ≤ ((IntervalJet.get jet 2).lo : ℝ) := Rat.cast_le.2 jet_two.1
  have h' := hlo.trans h
  simp only [Rat.cast_one, Nat.factorial_two] at h'
  push_cast at h'
  linarith

end CAS.Examples.Numerics.IntervalJets
