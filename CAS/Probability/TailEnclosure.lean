/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Incomplete
public import FloatLib.Numerics.Enclosure.Special.IncompleteBeta
public import FloatLib.Numerics.Enclosure.Special.IncompleteGamma
public import FloatLib.Numerics.Enclosure.Special.Ndtr

/-!
# Certified values of the tails of laws

The tails of the normal, gamma, beta, Poisson and binomial laws are values of the functions `ndtr`,
`igamma a`, `igammac a` and `betainc a b` of `FloatLib` at one real argument. `FloatLib` encloses
them at rational arguments. The functions are monotone, so bounds `z₁ ≤ z ≤ z₂` of a real argument
give an enclosure too, and the kernel evaluates it.

## Main definitions

* `TailFunction`: one of the functions, with rational parameters.
* `TailFunction.enclose`: an enclosure for the arguments between two rational numbers.
* `TailFunction.isWithin`: the check that the kernel runs.

## Main results

* `TailFunction.bounds_of_isWithin`: the check proves bounds of the real value.
-/

@[expose] public section

open FloatLib.Numerics
open CAS.Analysis.SpecialFunctions

namespace CAS.Probability

/-- A function whose values are the tails of laws. -/
inductive TailFunction where
  /-- The distribution function of the standard normal law. -/
  | normal
  /-- The lower tail `P(a, z)` of a gamma law. -/
  | gammaLower (a : ℚ)
  /-- The upper tail `Q(a, z)` of a gamma law. -/
  | gammaUpper (a : ℚ)
  /-- The lower tail `I_z(a, b)` of a beta law. -/
  | beta (a b : ℚ)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace TailFunction

/-- The function. -/
noncomputable def value : TailFunction → ℝ → ℝ
  | normal => ndtr
  | gammaLower a => igamma a
  | gammaUpper a => igammac a
  | beta a b => betainc a b

/-- The arguments for which the enclosures are proved. -/
def domain : TailFunction → Set ℝ
  | normal => Set.univ
  | gammaLower _ | gammaUpper _ => Set.Ici 0
  | beta _ _ => Set.Icc 0 1

/-- An enclosure of the value at a rational argument. At arguments outside of `domain` it is the
value at the nearest point of `domain`. The incomplete beta function with natural parameters is
evaluated exactly. -/
def enclosure (n : ℕ) (z : ℚ) : TailFunction → RationalInterval
  | normal => Enclosure.ndtr z n
  | gammaLower a => if h : 0 < a ∧ 0 < z then Enclosure.igamma a z h.1 n else .point 0
  | gammaUpper a => if h : 0 < a ∧ 0 < z then Enclosure.igammac a z h.1 n else .point 1
  | beta a b =>
      if h : 0 < a ∧ 0 < b ∧ 0 < z ∧ z < 1 then
        if a.den = 1 ∧ b.den = 1 then .point (Enclosure.betaincNat a.num.toNat b.num.toNat z)
        else Enclosure.betainc a b z h.1 h.2.1 h.2.2.1 h.2.2.2 n
      else if z ≤ 0 then .point 0 else .point 1

/-- An enclosure of the values at the arguments between `z₁` and `z₂`. -/
def enclose (n : ℕ) (z₁ z₂ : ℚ) (T : TailFunction) : RationalInterval :=
  let first := T.enclosure n z₁
  let last := if z₁ = z₂ then first else T.enclosure n z₂
  match T with
  | gammaUpper _ => ⟨last.lo, first.hi⟩
  | _ => ⟨first.lo, last.hi⟩

/-- The parameters are positive. -/
def isValid : TailFunction → Bool
  | normal => true
  | gammaLower a | gammaUpper a => decide (0 < a)
  | beta a b => decide (0 < a) && decide (0 < b)

/-- The check: the enclosure lies between `lo` and `hi`. -/
def isWithin (T : TailFunction) (n : ℕ) (z₁ z₂ lo hi : ℚ) : Bool :=
  T.isValid && let I := T.enclose n z₁ z₂; decide (lo ≤ I.lo) && decide (I.hi ≤ hi)

/-- For positive parameters the enclosure at `z` contains the value at the point of `domain` nearest
to `z`: a point `w` of `domain` that is at most every point of it above `z`, and at least every
point of it below `z`. -/
theorem contains_enclosure {T : TailFunction} (hT : T.isValid = true) (n : ℕ) (z : ℚ) :
    ∃ w ∈ T.domain, (T.enclosure n z).Contains (T.value w) ∧
      (∀ x ∈ T.domain, z ≤ x → w ≤ x) ∧ ∀ x ∈ T.domain, x ≤ z → x ≤ w := by
  cases T with
  | normal => exact ⟨z, trivial, (Enclosure.converges_ndtr z).contains n, fun _ _ h ↦ h,
      fun _ _ h ↦ h⟩
  | gammaLower a =>
    have ha : 0 < a := by simpa [isValid] using hT
    by_cases hz : 0 < z
    · refine ⟨z, by simpa [domain] using hz.le, ?_, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
      simpa only [enclosure, ha, hz, and_self, dite_true, value] using
        (Enclosure.converges_igamma ha hz).contains n
    · refine ⟨0, by simp [domain], ?_, fun _ h _ ↦ h, fun x _ h ↦
        h.trans (by exact_mod_cast not_lt.mp hz)⟩
      simpa [enclosure, hz, value] using RationalInterval.contains_point 0
  | gammaUpper a =>
    have ha : 0 < a := by simpa [isValid] using hT
    by_cases hz : 0 < z
    · refine ⟨z, by simpa [domain] using hz.le, ?_, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
      simpa only [enclosure, ha, hz, and_self, dite_true, value] using
        (Enclosure.converges_igammac ha hz).contains n
    · refine ⟨0, by simp [domain], ?_, fun _ h _ ↦ h, fun x _ h ↦
        h.trans (by exact_mod_cast not_lt.mp hz)⟩
      simpa [enclosure, hz, value, igammac] using RationalInterval.contains_point 1
  | beta a b =>
    have hab : 0 < a ∧ 0 < b := by simpa [isValid] using hT
    obtain ⟨ha, hb⟩ := hab
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    by_cases hz : 0 < z ∧ z < 1
    · have h : 0 < a ∧ 0 < b ∧ 0 < z ∧ z < 1 := ⟨ha, hb, hz⟩
      refine ⟨z, ⟨by exact_mod_cast hz.1.le, by exact_mod_cast hz.2.le⟩, ?_, fun _ _ h ↦ h,
        fun _ _ h ↦ h⟩
      simp only [enclosure, h, and_self, dite_true, value]
      split_ifs with hn
      · have natural (q : ℚ) (hq : 0 < q) (hd : q.den = 1) :
            0 < q.num.toNat ∧ ((q.num.toNat : ℕ) : ℝ) = q := by
          have h0 := Rat.num_pos.mpr hq
          have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg h0.le
          have h2 : (q.num : ℚ) = q := Rat.den_eq_one_iff q |>.mp hd
          refine ⟨by lia, ?_⟩
          rw [← Int.cast_natCast, h1]
          exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h2
        have hb1 := natural b hb hn.2
        have ha1 := natural a ha hn.1
        rw [← ha1.2, ← hb1.2, ← Enclosure.betaincNat_eq ha1.1 hb1.1 hz.1.le hz.2.le]
        exact RationalInterval.contains_point _
      · exact (Enclosure.converges_betainc ha hb hz.1 hz.2).contains n
    · have h : ¬(0 < a ∧ 0 < b ∧ 0 < z ∧ z < 1) := fun h ↦ hz h.2.2
      by_cases h0 : z ≤ 0
      · refine ⟨0, by simp [domain], ?_, fun _ h _ ↦ h.1, fun x _ h ↦
          h.trans (by exact_mod_cast h0)⟩
        simpa only [enclosure, h, h0, dite_false, ite_true, value, betainc_zero, Rat.cast_zero]
          using RationalInterval.contains_point 0
      · have h1 : 1 ≤ z := by
          by_contra h1
          exact hz ⟨not_le.mp h0, not_le.mp h1⟩
        refine ⟨1, by simp [domain], ?_, fun x _ h ↦ le_trans (by exact_mod_cast h1) h,
          fun _ h _ ↦ h.2⟩
        simpa only [enclosure, h, h0, dite_false, ite_false, value, betainc_one haR hbR,
          Rat.cast_one] using RationalInterval.contains_point 1

/-- When the check succeeds, the value at every argument of the domain between `z₁` and `z₂` lies
between `lo` and `hi`. -/
theorem bounds_of_isWithin {T : TailFunction} {n : ℕ} {z₁ z₂ lo hi : ℚ}
    (h : T.isWithin n z₁ z₂ lo hi = true) {z : ℝ} (hz : z ∈ T.domain) (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) :
    lo ≤ T.value z ∧ T.value z ≤ hi := by
  simp only [isWithin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hlo, hhi⟩ := h
  have hlast : (if z₁ = z₂ then T.enclosure n z₁ else T.enclosure n z₂) = T.enclosure n z₂ := by
    split_ifs with h
    · rw [h]
    · rfl
  simp only [enclose, hlast] at hlo hhi
  obtain ⟨w₁, hw₁, contains₁, least, -⟩ := contains_enclosure hT n z₁
  obtain ⟨w₂, hw₂, contains₂, -, greatest⟩ := contains_enclosure hT n z₂
  have below := least z hz h₁
  have above := greatest z hz h₂
  clear least greatest
  cases T with
  | normal =>
    exact ⟨le_trans (by exact_mod_cast hlo) (contains₁.1.trans (strictMono_ndtr.monotone below)),
      ((strictMono_ndtr.monotone above).trans contains₂.2).trans (by exact_mod_cast hhi)⟩
  | gammaLower a =>
    have ha : (0 : ℝ) < a := by simpa [isValid] using hT
    exact ⟨le_trans (by exact_mod_cast hlo) (contains₁.1.trans (igamma_mono ha hw₁ below)),
      ((igamma_mono ha hz above).trans contains₂.2).trans (by exact_mod_cast hhi)⟩
  | gammaUpper a =>
    have ha : (0 : ℝ) < a := by simpa [isValid] using hT
    exact ⟨le_trans (by exact_mod_cast hlo)
        (contains₂.1.trans (sub_le_sub_left (igamma_mono ha hz above) 1)),
      (le_trans (sub_le_sub_left (igamma_mono ha hw₁ below) 1) contains₁.2).trans
        (by exact_mod_cast hhi)⟩
  | beta a b =>
    have hab : (0 : ℝ) < a ∧ (0 : ℝ) < b := by simpa [isValid] using hT
    exact ⟨le_trans (by exact_mod_cast hlo)
        (contains₁.1.trans (betainc_mono hab.1 hab.2 hw₁.1 below hz.2)),
      ((betainc_mono hab.1 hab.2 hz.1 above hw₂.2).trans contains₂.2).trans
        (by exact_mod_cast hhi)⟩

end TailFunction

end CAS.Probability

end
