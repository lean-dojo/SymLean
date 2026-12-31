/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SeriesTail
public import CAS.Polynomial.CoefficientList
public import CAS.Polynomial.IntegerValue
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Certified tails of hypergeometric series

Let `h` be a sequence with `h (k + 1) B(k) = A(k) h(k)` for polynomials `A` and `B`, and let `p / q`
be a rational function. The certificate here encloses `∑ h(k) p(k) / q(k)` over `k ≥ N`. It guesses
the tail that starts at `k` as `T(k) = h(k) w(k) / (Δ (k)_M)`, where
`(k)_M = y (y + d) ⋯ (y + (M - 1) d)` for a linear form `y = d k + s`, and `w` is a polynomial with
integer coefficients. It bounds the error by `U(k) = |h(k)| τ / (Δ (k)_M)`. Then `CAS.SeriesTail`
needs

`|f(k) - (T(k) - T(k + 1))| ≤ U(k) - U(k + 1)` for all `k ≥ N`.

After division by `h(k)` and multiplication by the common denominator `Δ q B (k)_{M + 1}`, the
number between the bars is a polynomial `e`. The denominators `(k)_M` and `(k + 1)_M` have all but
two factors in common, so `e` has a low degree also when `M` and the degree of `w` are large. The
check consists of

* one polynomial identity, which defines `e`, by its value at one large integer (`Sized`);
* signs of polynomials of low degree for `k ≥ N`, from the signs of their coefficients at `N + x`.

So a certificate for many digits stays cheap: the number of digits grows with `N + M`, and only the
integers in the one evaluation grow.

## Main definitions

* `isNonnegFrom`, `isPositiveFrom`, `isNonzeroFrom`: signs of coefficient lists for `x ≥ N`.
* `TailCertificate`: the data `A`, `B`, `p`, `q`, `w`, … with the check `TailCertificate.isValid`.
* `Block`: the first terms of the series and the next value of `h`, added by halves.

## Main results

* `TailCertificate.exists_hasSum`: the tail converges, and its distance from `T(N)` is at most
  `U(N)`.
* `TailCertificate.summable`: the absolute convergence.
-/

@[expose] public section

open Filter Topology

namespace CAS.ClosedForm

open CAS.Polynomial FloatLib.Numerics.Kernel

/-! ## Signs of polynomials for large arguments -/

/-- The polynomial has nonnegative coefficients at `N + x`, so that it is nonnegative for
arguments `≥ N`. -/
def isNonnegFrom (N : ℕ) (l : List ℚ) : Bool := (coeffShift N l).all fun c ↦ decide (0 ≤ c)

/-- A polynomial with nonnegative coefficients is nonnegative for `0 ≤ x`. -/
theorem coeffEval_nonneg_of_all {l : List ℚ} (h : (l.all fun c ↦ decide (0 ≤ c)) = true) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ coeffEval l x := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := mul_nonneg hx (ih h.2)
    have : (0 : ℝ) ≤ c := by exact_mod_cast h.1
    rw [coeffEval_cons]
    positivity

/-- A polynomial that passes `isNonnegFrom N` is nonnegative for every real `x ≥ N`. -/
theorem coeffEval_nonneg {N : ℕ} {l : List ℚ} (h : isNonnegFrom N l = true) {x : ℝ} (hx : N ≤ x) :
    0 ≤ coeffEval l x := by
  have := coeffEval_nonneg_of_all h (sub_nonneg.mpr hx)
  rwa [coeffEval_coeffShift, Rat.cast_natCast, add_sub_cancel] at this

/-- The polynomial has nonnegative coefficients at `N + x` and is positive at `N`. -/
def isPositiveFrom (N : ℕ) (l : List ℚ) : Bool :=
  isNonnegFrom N l && decide (0 < coeffEvalRat l N)

/-- A polynomial that passes `isPositiveFrom N` is positive for every real `x ≥ N`. -/
theorem coeffEval_pos {N : ℕ} {l : List ℚ} (h : isPositiveFrom N l = true) {x : ℝ} (hx : N ≤ x) :
    0 < coeffEval l x := by
  rw [isPositiveFrom, Bool.and_eq_true, decide_eq_true_eq] at h
  have pos : (0 : ℝ) < coeffEval l (N : ℚ) := by
    rw [coeffEval_ratCast]
    exact_mod_cast h.2
  have h1 := h.1
  have hs := coeffEval_coeffShift N l (x - N)
  have h0 := coeffEval_coeffShift N l 0
  rw [Rat.cast_natCast] at hs h0 pos
  rw [add_sub_cancel] at hs
  rw [add_zero] at h0
  rw [← hs]
  rw [← h0] at pos
  rw [isNonnegFrom] at h1
  cases hl : coeffShift N l with
  | nil => simp [hl] at pos
  | cons c m =>
    rw [hl] at h1 pos
    rw [List.all_cons, Bool.and_eq_true] at h1
    have := mul_nonneg (sub_nonneg.mpr hx) (coeffEval_nonneg_of_all h1.2 (sub_nonneg.mpr hx))
    rw [coeffEval_cons, zero_mul, add_zero] at pos
    rw [coeffEval_cons]
    positivity

/-- Integer coefficients as rational ones. -/
def rational (l : List ℤ) : List ℚ := l.map Int.cast

/-- The value at a real number of the polynomial with integer coefficients `l`. -/
noncomputable abbrev realValue (l : List ℤ) (x : ℝ) : ℝ := coeffEval (rational l) x

/-- The integer `hornerInt l k` is the value of the polynomial at the natural number `k`. -/
theorem cast_hornerInt_natCast (l : List ℤ) (k : ℕ) :
    ((hornerInt l k : ℤ) : ℝ) = realValue l k := by
  rw [cast_hornerInt, Int.cast_natCast]
  rfl

/-- The polynomial has no zero at the natural numbers `k ≥ a`: it is positive from `a` on, or it or
its opposite is positive from `N` on and its values at `a, …, N - 1` are not `0`. -/
def isNonzeroFrom (a N : ℕ) (l : List ℤ) : Bool :=
  isPositiveFrom a (rational l) ||
  (isPositiveFrom N (rational l) || isPositiveFrom N (coeffScale (-1) (rational l))) &&
    (List.range (N - a)).all fun i ↦ !Int.beq' (hornerInt l (a + i : ℕ)) 0

/-- A polynomial that passes `isNonzeroFrom a N` is not `0` at the natural numbers `k ≥ a`. -/
theorem coeffEval_ne_zero {a N : ℕ} {l : List ℤ} (h : isNonzeroFrom a N l = true) {k : ℕ}
    (hk : a ≤ k) : realValue l k ≠ 0 := by
  rw [isNonzeroFrom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (coeffEval_pos h (by exact_mod_cast hk)).ne'
  by_cases hN : N ≤ k
  · have hN : (N : ℝ) ≤ k := by exact_mod_cast hN
    rcases h.1 with h | h
    · exact (coeffEval_pos h hN).ne'
    · have := coeffEval_pos h hN
      rw [coeffEval_coeffScale] at this
      intro h0
      simp [h0] at this
  · have := h.2 (k - a) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel' hk, Bool.not_eq_true', ← Bool.not_eq_true, Int.beq'_eq_beq,
      beq_iff_eq] at this
    rw [← cast_hornerInt_natCast]
    exact_mod_cast this

/-! ## The certificate -/

/-- The data that enclose `∑ h(k) p(k) / q(k)` over `k ≥ N`, for `h (k + 1) B(k) = A(k) h(k)`. -/
structure TailCertificate where
  /-- The numerator `A` of the ratio of `h`. -/
  num : List ℤ
  /-- The denominator `B` of the ratio of `h`. -/
  den : List ℤ
  /-- Whether `A` is nonnegative for `k ≥ N`. Otherwise `-A` is. -/
  positive : Bool
  /-- The numerator `p`. -/
  top : List ℤ
  /-- The denominator `q`. -/
  bottom : List ℤ
  /-- The number `d` in the linear form `y = d k + s`. -/
  step : ℕ
  /-- The number `s` in the linear form. -/
  node : ℤ
  /-- The coefficients `c₀, …, c_m` of `w = ∑ cᵢ ∏_{i < j ≤ m} (y + offset + j d)`. -/
  coeffs : List ℤ
  /-- The offset in the basis of `w`. -/
  offset : ℤ
  /-- The number `M` of factors of the denominator `(k)_M`. -/
  length : ℕ
  /-- The number `Δ` in the denominator. -/
  scale : ℕ
  /-- The number `τ` in the bound of the error. -/
  error : ℕ
  /-- The polynomial `e`, which is left of the difference. -/
  remainder : List ℤ
  /-- The exponent of the power of two at which the identity is checked. -/
  exponent : ℕ
  /-- The number `c`: the powers `|h| ^ c k ^ up / k ^ down` do not increase. -/
  power : ℕ
  /-- The exponent `up`. -/
  up : ℕ
  /-- The exponent `down`. -/
  down : ℕ
  /-- The index from which on they do not increase. -/
  start : ℕ
deriving Inhabited

namespace TailCertificate

variable (C : TailCertificate)

/-- The absolute value of the numerator `A` for `k ≥ N`. -/
def absNum : List ℤ := if C.positive then C.num else C.num.map Neg.neg

/-- The polynomial `τ q (B (y + M d) - |A| y)`, which bounds `|e|`. -/
def errorBound : List ℚ :=
  coeffScale C.error (coeffMul (rational C.bottom)
    (coeffAdd (coeffMul [C.node + C.length * C.step, C.step] (rational C.den))
      (coeffScale (-1) (coeffMul [C.node, C.step] (rational C.absNum)))))

/-- The polynomial `Δ p y (k + 1)_M B - q (B w(k) (y + M d) - A y w(k + 1)) - e`. -/
def identity : Sized :=
  let x : Sized := .var (.ofNat (Nat.pow 2 C.exponent))
  let y := (Sized.mul (.const C.step) x).add (.const C.node)
  let next := y.add (.const C.step)
  let offset := Sized.const C.offset
  ((((Sized.const C.scale).mul (.horner C.top x)).mul (.horner C.den x)).mul
      (y.mul (.rising C.step (.replicate C.length 0) (.const 1) next))).sub
    ((Sized.horner C.bottom x).mul
      (((Sized.horner C.den x).mul ((Sized.rising C.step C.coeffs (.const 0) (y.add offset)).mul
          (y.add (.mul (.const C.length) (.const C.step))))).sub
        ((Sized.horner C.num x).mul
          (y.mul (.rising C.step C.coeffs (.const 0) (next.add offset))))))
    |>.sub (.horner C.remainder x)

/-- The polynomial `B ^ c k ^ up (k + 1) ^ down - |A| ^ c (k + 1) ^ up k ^ down`. -/
def decay : List ℚ :=
  coeffAdd (coeffMul (coeffPow (rational C.den) C.power)
      (coeffMul (coeffPow [0, 1] C.up) (coeffPow [1, 1] C.down)))
    (coeffScale (-1) (coeffMul (coeffPow (rational C.absNum) C.power)
      (coeffMul (coeffPow [1, 1] C.up) (coeffPow [0, 1] C.down))))

/-- The check of a certificate for the tail from `N` on. -/
def isValid (N : ℕ) : Bool :=
  decide (0 < N ∧ 0 < C.scale ∧ (0 < C.step ∧ 0 < C.step * N + C.node) ∧ N ≤ C.start ∧
    C.power * (C.coeffs.length - 1) + C.down < C.power * C.length + C.up) &&
  isPositiveFrom N (rational C.den) && isPositiveFrom N (rational C.bottom) &&
  isNonnegFrom N (rational C.absNum) &&
  isNonnegFrom N (coeffAdd C.errorBound (rational C.remainder)) &&
  isNonnegFrom N (coeffAdd C.errorBound (coeffScale (-1) (rational C.remainder))) &&
  isNonnegFrom C.start C.decay &&
  (Int.beq' C.identity.value 0 && Int.blt' C.identity.bound (.ofNat (Nat.pow 2 C.exponent)))

/-- The value `w(x)`. -/
noncomputable def numerator (x : ℝ) : ℝ :=
  risingHorner (C.step : ℝ) (C.coeffs.map (Int.cast : ℤ → ℝ)) 0 (C.step * x + C.node + C.offset)

/-- The value `Δ (x)_M`. -/
noncomputable def denominator (x : ℝ) : ℝ :=
  C.scale * ∏ i ∈ Finset.range C.length, (C.step * x + C.node + i * C.step)

/-- The quotient `p(x) / q(x)`. -/
noncomputable def factor (x : ℝ) : ℝ := realValue C.top x / realValue C.bottom x

variable {C} {N : ℕ}

/-- For a valid certificate, the value of `absNum` is the absolute value of that of the numerator
for `x ≥ N`. -/
theorem coeffEval_absNum (h : C.isValid N = true) {x : ℝ} (hx : N ≤ x) :
    realValue C.absNum x = |realValue C.num x| := by
  simp only [isValid, Bool.and_eq_true] at h
  have := coeffEval_nonneg h.1.1.1.1.2 hx
  unfold absNum at this ⊢
  split_ifs at this ⊢ with hp
  · rw [abs_of_nonneg this]
  · have neg : rational (C.num.map Neg.neg) = coeffScale (-1) (rational C.num) := by
      simp [rational, coeffScale]
    rw [neg, coeffEval_coeffScale] at this
    rw [realValue, neg, coeffEval_coeffScale]
    rw [abs_of_nonpos (by simpa using this)]
    simp

/-- For a valid certificate, the step `d` and the linear form `d x + s` are positive for `x ≥ N`. -/
theorem node_pos (h : C.isValid N = true) {x : ℝ} (hx : N ≤ x) :
    (0 : ℝ) < C.step ∧ 0 < C.step * x + C.node := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hy⟩ := h.1.1.1.1.1.1.1.2.2.1
  have hd : (0 : ℝ) < C.step := by exact_mod_cast hd
  have hy : (0 : ℝ) < C.step * N + C.node := by exact_mod_cast hy
  exact ⟨hd, by nlinarith⟩

/-- For a valid certificate, the value `Δ (x)_M` is positive for `x ≥ N`. -/
theorem denominator_pos (h : C.isValid N = true) {x : ℝ} (hx : N ≤ x) : 0 < C.denominator x := by
  obtain ⟨hd, hy⟩ := node_pos h hx
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have : (0 : ℝ) < C.scale := by exact_mod_cast h.1.1.1.1.1.1.1.2.1
  exact mul_pos this (Finset.prod_pos fun i _ ↦ by positivity)

/-- The two conditions on neighbouring terms, divided by `h(k)`. -/
theorem abs_factor_sub_le (h : C.isValid N = true) {x : ℝ} (hx : N ≤ x) :
    |C.factor x - (C.numerator x / C.denominator x - realValue C.num x / realValue C.den x *
        (C.numerator (x + 1) / C.denominator (x + 1)))| ≤
      C.error / C.denominator x -
        |realValue C.num x| / realValue C.den x * (C.error / C.denominator (x + 1)) := by
  obtain ⟨hd, hy⟩ := node_pos h hx
  have hA := coeffEval_absNum h hx
  have D0 := denominator_pos h hx
  have D1 := denominator_pos h (show (N : ℝ) ≤ x + 1 by linarith)
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hscale, -, -⟩, hB⟩, hq⟩, -⟩, hplus⟩, hminus⟩, -⟩, hid⟩ := h
  have hB := coeffEval_pos hB hx
  have hq := coeffEval_pos hq hx
  have hplus := coeffEval_nonneg hplus hx
  have hminus := coeffEval_nonneg hminus hx
  have hid := by
    have hx := Sized.Represents.var (x := Int.ofNat (Nat.pow 2 C.exponent))
    have hy := ((Sized.Represents.const C.step).mul hx).add (.const C.node)
    have hn := hy.add (.const C.step)
    have hw := Sized.Represents.rising C.step C.coeffs (.const 0) (hy.add (.const C.offset))
    have hv := Sized.Represents.rising C.step C.coeffs (.const 0) (hn.add (.const C.offset))
    exact ((((((Sized.Represents.const C.scale).mul (.horner C.top hx)).mul (.horner C.den hx)).mul
        (hy.mul (.rising C.step (.replicate C.length 0) (.const 1) hn))).sub
      ((Sized.Represents.horner C.bottom hx).mul
        (((Sized.Represents.horner C.den hx).mul
            (hw.mul (hy.add ((Sized.Represents.const C.length).mul (.const C.step))))).sub
          ((Sized.Represents.horner C.num hx).mul (hy.mul hv))))).sub
      (.horner C.remainder hx)).eq_zero ((Z.beq'_iff _ _).mp hid.1) ((Z.blt'_iff _ _).mp hid.2) x
  have hv : C.numerator (x + 1) = risingHorner (C.step : ℝ) (C.coeffs.map (Int.cast : ℤ → ℝ)) 0
      (C.step * x + C.node + C.step + C.offset) := by
    rw [numerator]
    congr 1
    ring
  have hE : C.denominator (x + 1) = C.scale * ∏ i ∈ Finset.range C.length,
      (C.step * x + C.node + C.step + i * C.step) := by
    rw [denominator]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    ring
  set y := C.step * x + C.node
  have step : y * C.denominator (x + 1) = C.denominator x * (y + C.length * C.step) := by
    have h1 := Finset.prod_range_succ (fun i : ℕ ↦ y + i * C.step) C.length
    rw [Finset.prod_range_succ'] at h1
    have h2 (i : ℕ) : y + (i + 1 : ℕ) * C.step = C.step * (x + 1) + C.node + i * C.step := by
      push_cast
      ring
    simp only [h2, Nat.cast_zero, zero_mul, add_zero] at h1
    unfold denominator
    linear_combination (C.scale : ℝ) * h1
  simp only [errorBound, coeffEval_coeffAdd, coeffEval_coeffScale, coeffEval_coeffMul,
    coeffEval_cons, coeffEval_nil, hA] at hplus hminus
  simp only [List.map_replicate, Int.cast_zero, risingHorner_replicate, Int.cast_one, one_mul,
    Int.cast_natCast] at hid
  change _ - _ * (_ * (C.numerator x * _) - _ * (y * _)) - _ = 0 at hid
  rw [← hv] at hid
  simp only [show ∀ l : List ℤ, l.map Int.cast = rational l from fun _ ↦ rfl] at hid
  simp only [realValue]
  set b := coeffEval (rational C.den) x
  set a := coeffEval (rational C.num) x
  set p := coeffEval (rational C.top) x
  set q := coeffEval (rational C.bottom) x
  set w := C.numerator x
  set v := C.numerator (x + 1)
  set D := C.denominator x
  set E := C.denominator (x + 1)
  have total : C.factor x - (w / D - a / b * (v / E)) =
      coeffEval (rational C.remainder) x / (q * b * (y * E)) := by
    have hw : w / D = w * (y + C.length * C.step) / (y * E) := by
      rw [step]
      have : (0 : ℝ) < y + C.length * C.step := by positivity
      field_simp
    rw [hw, show C.factor x = p / q from rfl]
    field_simp
    rw [hE]
    linear_combination hid
  have bound : C.error / D - |a| / b * (C.error / E) =
      C.error * q * (b * (y + C.length * C.step) - |a| * y) / (q * b * (y * E)) := by
    have hw : C.error / D = C.error * (y + C.length * C.step) / (y * E) := by
      rw [step]
      have : (0 : ℝ) < y + C.length * C.step := by positivity
      field_simp
    rw [hw]
    field_simp
  have : 0 < q * b * (y * E) := by positivity
  rw [total, bound, abs_div, abs_of_pos this]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) this.le
  · push_cast at hplus
    linarith
  · push_cast at hminus
    linarith

/-- The guess `h(k) w(k) / (Δ (k)_M)` for the tails tends to `0`. -/
theorem tendsto_zero (h : C.isValid N = true) {s : ℕ → ℝ}
    (hs : ∀ k ≥ N, |s (k + 1)| * realValue C.den k = |realValue C.num k| * |s k|) :
    Tendsto (fun k : ℕ ↦ s k * (C.numerator k / C.denominator k)) atTop (𝓝 0) := by
  have h' := h
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hscale, ⟨hd, -⟩, hK, hdeg⟩, hB⟩, -⟩, -⟩, -⟩, -⟩, hdecay⟩, -⟩ := h'
  have hscale : (C.scale : ℝ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hstep : (C.step : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine SeriesTail.tendsto_mul_zero_of_pow_mul_antitone (c := C.power) (K := C.start)
    (Z := fun k ↦ (k : ℝ) ^ C.up / (k : ℝ) ^ C.down) (fun k hk ↦ ?_) (fun k hk ↦ ?_) ?_
  · have : (0 : ℝ) < k := by exact_mod_cast hN.trans_le (hK.trans hk)
    positivity
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans_le (hK.trans hk)
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hK.trans hk
    have hB := coeffEval_pos hB hkN
    have hd := coeffEval_nonneg hdecay (x := k) (by exact_mod_cast hk)
    simp only [decay, coeffEval_coeffAdd, coeffEval_coeffScale, coeffEval_coeffMul,
      coeffEval_coeffPow, coeffEval_absNum h hkN, coeffEval_cons, coeffEval_nil] at hd
    have hs : |s (k + 1)| = |realValue C.num k| / realValue C.den k * |s k| := by
      rw [div_mul_eq_mul_div, eq_div_iff hB.ne', hs k (hK.trans hk)]
    rw [hs, mul_pow, mul_comm _ (|s k| ^ C.power), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hd ⊢
    simp only [mul_zero, add_zero, zero_add, mul_one] at hd
    rw [add_comm (1 : ℝ) k] at hd
    linarith
  · obtain ⟨P, hP, value⟩ : ∃ P : Polynomial ℝ, P.natDegree ≤ C.coeffs.length - 1 ∧
        ∀ x, C.numerator x = P.eval x := by
      unfold numerator
      cases C.coeffs with
      | nil => exact ⟨0, by simp, fun x ↦ by simp [risingHorner]⟩
      | cons c cs =>
        obtain ⟨P, hP, value⟩ := exists_polynomial_risingHorner C.step C.step
          (cs.map (Int.cast : ℤ → ℝ)) (.C c) (C.node + C.offset + C.step) (n := 0) (by simp)
        refine ⟨P, by simpa using hP, fun x ↦ ?_⟩
        rw [← value]
        simp [risingHorner, add_assoc]
    set R : Polynomial ℝ := P ^ C.power * .X ^ C.down with hR
    set F : ℕ → Polynomial ℝ := fun i ↦ .C (C.step : ℝ) * .X + .C (C.node + i * C.step : ℝ)
    have hF (i : ℕ) : (F i).natDegree = 1 := Polynomial.natDegree_linear hstep
    have hF0 (i : ℕ) : F i ≠ 0 := fun h ↦ by simpa [h] using hF i
    set S : Polynomial ℝ :=
      (.C (C.scale : ℝ) * ∏ i ∈ Finset.range C.length, F i) ^ C.power * .X ^ C.up with hS
    have hS0 : S ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_)) (pow_ne_zero _ Polynomial.X_ne_zero)
      · simpa using hscale
      · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hF0 i
    have degree : R.degree < S.degree := by
      rw [Polynomial.degree_eq_natDegree hS0]
      refine (Polynomial.degree_le_natDegree).trans_lt ?_
      have h1 : R.natDegree ≤ C.power * (C.coeffs.length - 1) + C.down := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact Nat.add_le_add_right (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hP)) _
      have h2 : S.natDegree = C.power * C.length + C.up := by
        rw [hS, Polynomial.natDegree_mul (left_ne_zero_of_mul hS0) (right_ne_zero_of_mul hS0),
          Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hscale,
          Polynomial.natDegree_prod _ _ fun i _ ↦ hF0 i]
        simp [hF]
      rw [h2]
      exact_mod_cast h1.trans_lt hdeg
    refine ((Polynomial.div_tendsto_atTop_zero_of_degree_lt degree).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans_le hk
    have := denominator_pos h (x := k) (by exact_mod_cast hk)
    unfold denominator at this ⊢
    simp only [Function.comp_apply, hR, hS, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, value, div_pow, Polynomial.eval_prod, F,
      Polynomial.eval_add, ← add_assoc]
    field_simp

/-- **Certified tails.** The series `∑ s(k) p(k) / q(k)` over `k ≥ N` converges, for every sequence
with `s (k + 1) B(k) = A(k) s(k)`, and its sum is `s(N) w(N) / (Δ (N)_M)` up to an error of at
most `|s(N)| τ / (Δ (N)_M)`. -/
theorem exists_hasSum (h : C.isValid N = true) {s : ℕ → ℝ}
    (hs : ∀ k ≥ N, s (k + 1) * realValue C.den k = realValue C.num k * s k) :
    ∃ S, HasSum (fun i ↦ s (N + i) * C.factor (N + i : ℕ)) S (.conditional ℕ) ∧
      |S - s N * (C.numerator N / C.denominator N)| ≤ |s N| * (C.error / C.denominator N) := by
  have h' := h
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hN := h'.1.1.1.1.1.1.1.1
  have hB : ∀ k ≥ N, 0 < realValue C.den k := fun k hk ↦
    coeffEval_pos h'.1.1.1.1.1.1.2 (by exact_mod_cast hk)
  have hs' : ∀ k ≥ N, |s (k + 1)| * realValue C.den k = |realValue C.num k| * |s k| := by
    intro k hk
    rw [← abs_mul, ← hs k hk, abs_mul, abs_of_pos (hB k hk)]
  have limit := (tendsto_add_atTop_iff_nat N).mpr (tendsto_zero h hs')
  refine SeriesTail.exists_hasSum_of_nearly_telescoping
    (T := fun i ↦ s (N + i) * (C.numerator (N + i : ℕ) / C.denominator (N + i : ℕ)))
    (U := fun i ↦ |s (N + i)| * (C.error / C.denominator (N + i : ℕ))) (fun i ↦ ?_) (fun i ↦ ?_)
    (limit.congr fun i ↦ by rw [add_comm i N])
  · have key := abs_factor_sub_le h (x := (N + i : ℕ)) (by exact_mod_cast Nat.le_add_right N i)
    have hb := hB (N + i) (Nat.le_add_right N i)
    have next : s (N + (i + 1)) =
        realValue C.num (N + i : ℕ) / realValue C.den (N + i : ℕ) * s (N + i) := by
      rw [div_mul_eq_mul_div, eq_div_iff hb.ne', ← hs _ (Nat.le_add_right N i), add_assoc]
    have cast : ((N + (i + 1) : ℕ) : ℝ) = (N + i : ℕ) + 1 := by push_cast; ring
    rw [next, abs_mul, abs_div, abs_of_pos hb, cast]
    have := mul_le_mul_of_nonneg_left key (abs_nonneg (s (N + i)))
    rw [← abs_mul] at this
    refine (le_of_eq (congrArg abs ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  · have := denominator_pos h (x := (N + i : ℕ))
      (by exact_mod_cast Nat.le_add_right N i)
    positivity

/-- Whether the numerator `p` keeps its sign from `K` on. -/
def keepsSign (K : ℕ) : Bool :=
  isNonnegFrom K (rational C.top) || isNonnegFrom K (coeffScale (-1) (rational C.top))

/-- **Absolute convergence.** A certificate whose numerator `p` keeps its sign gives the
absolute convergence of `∑ s(k) p(k) / q(k)` for every sequence with
`|s (k + 1)| B(k) = A(k) |s(k)|`. -/
theorem summable (h : C.isValid N = true) {K : ℕ}
    (hK : C.keepsSign K = true) {s : ℕ → ℝ}
    (hs : ∀ k ≥ N, |s (k + 1)| * realValue C.den k = realValue C.num k * |s k|) :
    Summable fun k ↦ s k * C.factor k := by
  obtain ⟨S, hS, -⟩ := exists_hasSum h (s := fun k ↦ |s k|) hs
  have hq : ∀ k ≥ N, 0 < realValue C.bottom k := fun k hk ↦ by
    simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact coeffEval_pos h.1.1.1.1.1.2 (by exact_mod_cast hk)
  -- The terms with `|s k|` have one sign from `N + K` on, so their absolute values are summable.
  have key (t : ℕ → ℝ) (S : ℝ) (ht : HasSum t S (.conditional ℕ)) (h0 : ∀ i ≥ K, 0 ≤ t i) :
      Summable t := by
    rw [SeriesTail.hasSum_conditional_iff] at ht
    rw [← summable_nat_add_iff K]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ h0 _ (Nat.le_add_left K i))
      (S - ∑ k ∈ Finset.range K, t k)).mpr ?_ |>.summable
    refine (((tendsto_add_atTop_iff_nat K).mpr ht).sub_const _).congr fun n ↦ ?_
    rw [add_comm n K, Finset.sum_range_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  have abs_summable : Summable fun i ↦ |s (N + i)| * C.factor (N + i : ℕ) := by
    rcases Bool.or_eq_true _ _ ▸ hK with hK | hK
    · refine key _ S hS fun i hi ↦ mul_nonneg (abs_nonneg _) (div_nonneg ?_ ?_)
      · exact coeffEval_nonneg hK (by exact_mod_cast hi.trans (Nat.le_add_left i N))
      · exact (hq _ (Nat.le_add_right N i)).le
    · have neg : HasSum (fun i ↦ -(|s (N + i)| * C.factor (N + i : ℕ))) (-S) (.conditional ℕ) :=
        hS.neg
      refine summable_neg_iff.mp (key _ _ neg fun i hi ↦ ?_)
      have := coeffEval_nonneg hK (x := (N + i : ℕ))
        (by exact_mod_cast hi.trans (Nat.le_add_left i N))
      rw [coeffEval_coeffScale] at this
      rw [← mul_neg, factor, ← neg_div]
      refine mul_nonneg (abs_nonneg _) (div_nonneg (by simpa using this) ?_)
      exact (hq _ (Nat.le_add_right N i)).le
  rw [← summable_nat_add_iff N]
  refine .of_abs (abs_summable.abs.congr fun i ↦ ?_)
  rw [add_comm i N, abs_mul, abs_mul, abs_abs]

end TailCertificate

/-! ## The first terms -/

/-- A sum of consecutive terms `h(i) p(i) / q(i)` over `k ≤ i < k + n`, relative to
`h(k)`: the sum is `top / bottom`, and `h(k + n) / h(k)` is `num / den`. Nothing is reduced. -/
structure Block where
  /-- The numerator of the sum. -/
  top : ℤ
  /-- The denominator of the sum. -/
  bottom : ℤ
  /-- The numerator of the ratio. -/
  num : ℤ
  /-- The denominator of the ratio. -/
  den : ℤ

namespace Block

/-- The empty sum. -/
def empty : Block := ⟨0, 1, 1, 1⟩

/-- Two neighbouring sums. -/
def append (a b : Block) : Block :=
  ⟨Z.add (Z.mul a.top (Z.mul a.den b.bottom)) (Z.mul a.bottom (Z.mul a.num b.top)),
    Z.mul a.bottom (Z.mul a.den b.bottom), Z.mul a.num b.num, Z.mul a.den b.den⟩

/-- One term. -/
def single (A B p q : List ℤ) (k : ℕ) : Block :=
  ⟨hornerInt p k, hornerInt q k, hornerInt A k, hornerInt B k⟩

/-- The terms from `k` on, one after the other. -/
def linear (A B p q : List ℤ) : ℕ → ℕ → Block
  | 0, _ => empty
  | n + 1, k => (single A B p q k).append (linear A B p q n (k + 1))

/-- The terms of `linear` by halves, so that the kernel multiplies numbers of similar sizes and its
recursion stays flat. The first argument is the number of divisions. -/
def balanced (A B p q : List ℤ) : ℕ → ℕ → ℕ → Block
  | 0, n, k => linear A B p q n k
  | d + 1, n, k => (balanced A B p q d (n / 2) k).append
      (balanced A B p q d (n - n / 2) (k + n / 2))

/-- The block is that of the terms `s(i) p(i) / q(i)` for `k ≤ i < k + n`. -/
structure IsSum (b : Block) (s f : ℕ → ℝ) (n k : ℕ) : Prop where
  /-- The denominator of the sum is not `0`. -/
  bottom_ne : b.bottom ≠ 0
  /-- The denominator of the ratio is not `0`. -/
  den_ne : b.den ≠ 0
  /-- The value of the sum. -/
  sum : ∑ i ∈ Finset.range n, s (k + i) * f (k + i) = s k * (b.top / b.bottom)
  /-- The value after the last term. -/
  last : s (k + n) = s k * (b.num / b.den)

variable {s f : ℕ → ℝ}

/-- The empty block is that of no terms. -/
theorem isSum_empty (k : ℕ) : empty.IsSum s f 0 k := ⟨by decide, by decide, by simp [empty],
  by simp [empty]⟩

/-- The blocks of `m` terms from `k` on and of the next `n` terms give that of the `m + n` terms
from `k` on. -/
theorem IsSum.append {a b : Block} {m n k : ℕ} (ha : a.IsSum s f m k)
    (hb : b.IsSum s f n (k + m)) : (a.append b).IsSum s f (m + n) k := by
  have h1 : (a.bottom : ℝ) ≠ 0 := by exact_mod_cast ha.bottom_ne
  have h2 : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.den_ne
  have h3 : (b.bottom : ℝ) ≠ 0 := by exact_mod_cast hb.bottom_ne
  have h4 : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.den_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Block.append, Z.mul_eq, ha.bottom_ne, ha.den_ne, hb.bottom_ne]
  · simp [Block.append, Z.mul_eq, ha.den_ne, hb.den_ne]
  · simp only [Finset.sum_range_add, ← add_assoc]
    rw [ha.sum, hb.sum, ha.last]
    simp only [Block.append, Z.add_eq, Z.mul_eq]
    push_cast
    field_simp
  · rw [← add_assoc, hb.last, ha.last]
    simp only [Block.append, Z.mul_eq]
    push_cast
    field_simp

variable {A B p q : List ℤ} {a : ℕ}

/-- The block `linear A B p q n k` is that of the terms `s(i) p(i) / q(i)` for `k ≤ i < k + n`, when
`s (i + 1) B(i) = A(i) s(i)` and neither `B` nor `q` vanishes from `a ≤ k` on. -/
theorem isSum_linear (hB : ∀ k ≥ a, realValue B k ≠ 0)
    (hq : ∀ k ≥ a, realValue q k ≠ 0)
    (hs : ∀ k ≥ a, s (k + 1) * realValue B k = realValue A k * s k)
    (n k : ℕ) (hk : a ≤ k) : (linear A B p q n k).IsSum s
      (fun k ↦ realValue p k / realValue q k) n k := by
  induction n generalizing k with
  | zero => exact isSum_empty k
  | succ n ih =>
    have single : (single A B p q k).IsSum s
        (fun k ↦ realValue p k / realValue q k) 1 k := by
      have hB := hB k hk
      have hq := hq k hk
      refine ⟨fun h ↦ hq ?_, fun h ↦ hB ?_, ?_, ?_⟩
      · rw [← cast_hornerInt_natCast]
        exact_mod_cast h
      · rw [← cast_hornerInt_natCast]
        exact_mod_cast h
      · simp [Block.single, cast_hornerInt_natCast]
      · simp only [Block.single, cast_hornerInt_natCast]
        rw [mul_div_assoc', eq_div_iff hB, hs k hk, mul_comm]
    have := single.append (ih (k + 1) (hk.trans k.le_succ))
    rwa [add_comm 1 n] at this

/-- The block `balanced A B p q d n k` is that of the same terms as `linear A B p q n k`, for every
depth `d`. -/
theorem isSum_balanced (hB : ∀ k ≥ a, realValue B k ≠ 0)
    (hq : ∀ k ≥ a, realValue q k ≠ 0)
    (hs : ∀ k ≥ a, s (k + 1) * realValue B k = realValue A k * s k)
    (d n k : ℕ) (hk : a ≤ k) : (balanced A B p q d n k).IsSum s
      (fun k ↦ realValue p k / realValue q k) n k := by
  induction d generalizing n k with
  | zero => exact isSum_linear hB hq hs n k hk
  | succ d ih =>
    have := (ih (n / 2) k hk).append (ih (n - n / 2) (k + n / 2) (hk.trans (Nat.le_add_right _ _)))
    rwa [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at this

end Block

end CAS.ClosedForm
