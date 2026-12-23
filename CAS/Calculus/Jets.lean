/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.Series
public import CAS.Calculus.TaylorSeries
public import CAS.Polynomial.CoefficientEval
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Log

/-!
# Truncated Taylor expansions with rational coefficients

`Verified.Expr.jet? a n e` computes the Taylor coefficients of the one-variable expression `e` at
the rational point `a` through order `n`, by recursion on `e` and with rational arithmetic only.
Sums, products and quotients are those of truncated power series. The elementary functions follow
from their differential equations: `(exp f)' = f' exp f`, `(sin f)' = f' cos f` with
`(cos f)' = -f' sin f`, `(log f)' = f' / f`, `(atan f)' = f' / (1 + f ^ 2)` and
`(asin f)' = f' / √(1 - f ^ 2)`; a square root is `√f = s exp (log (f / s ^ 2) / 2)` for
`f (a) = s ^ 2`, and a real power is `f ^ g = exp (g log f)`. Each needs a point where its value is
rational: the argument `0` for `exp`, `sin`, `cos`, `atan` and `asin`, the argument `1` for `log`
and for the base of a real power, and the square of a positive rational for `sqrt`.

An answer proves that `e` is analytic at `a` (`jet?_sound`), so the Taylor expansions
`series_of_jet` and `leading_of_jet` have no hypothesis besides the computation, which costs
`O (n ^ 2)` rational operations for each node of `e` (`O (n ^ 2 log k)` for the power `k`).

## Main definitions

* `Jet.Agrees`: a list holds the first coefficients of a power series.
* `Jet.mul`, `Jet.div`, `Jet.exp`, …: the operations on lists of coefficients.
* `Jet.IsJet`: a list holds the first Taylor coefficients of a function analytic at a point.
* `Verified.Expr.jet?`, `Verified.Expr.jetCheck`: the expansion of an expression, and its check.

## Main results

* `Verified.Expr.jet?_sound`: `jet?` returns Taylor coefficients.
* `Verified.Expr.series_of_jet`, `Verified.Expr.leading_of_jet`: Taylor expansions with a little-o
  remainder.
-/

@[expose] public section

namespace CAS

open Filter Asymptotics Topology PowerSeries
open CAS.Polynomial (coeffScale)

namespace Jet

/-! ## Lists of coefficients -/

/-- The entries of `l` are the first coefficients of `p`. -/
def Agrees : List ℚ → ℝ⟦X⟧ → Prop
  | [], _ => True
  | c :: l, p => constantCoeff p = c ∧ Agrees l (.mk fun k ↦ coeff (k + 1) p)

/-- `Agrees l p` in terms of the entries of `l`. -/
theorem agrees_iff {l : List ℚ} {p : ℝ⟦X⟧} :
    Agrees l p ↔ ∀ k < l.length, coeff k p = (l.getD k 0 : ℝ) := by
  induction l generalizing p with
  | nil => simp [Agrees]
  | cons c l ih =>
    rw [Agrees, ih]
    constructor
    · rintro ⟨h0, h⟩ (_ | k) hk
      · simpa using h0
      · simpa using h k (by simpa using hk)
    · intro h
      exact ⟨by simpa using h 0 (by simp), fun k hk ↦ by simpa using h (k + 1) (by simpa using hk)⟩

/-- `Agrees` along an equality of series. -/
theorem Agrees.congr {l : List ℚ} {p q : ℝ⟦X⟧} (h : Agrees l p) (e : p = q) : Agrees l q := e ▸ h

/-- The tail of the product, `shift (p q) = p₀ shift q + shift p q`. -/
private theorem shift_mul (p q : ℝ⟦X⟧) :
    (.mk fun k ↦ coeff (k + 1) (p * q) : ℝ⟦X⟧) =
      C (constantCoeff p) * (.mk fun k ↦ coeff (k + 1) q) + (.mk fun k ↦ coeff (k + 1) p) * q := by
  ext k
  conv_lhs => rw [coeff_mk, eq_X_mul_shift_add_const p]
  rw [add_mul, mul_assoc, map_add, coeff_succ_X_mul, coeff_C_mul, map_add, coeff_C_mul, coeff_mk]
  ring

/-- The sum of two lists of coefficients. -/
def add (l m : List ℚ) : List ℚ := List.zipWith (· + ·) l m

/-- The product of two truncated power series, by the first row of the convolution. -/
def mul : List ℚ → List ℚ → List ℚ
  | x :: xs, y :: ys => x * y :: add (coeffScale x ys) (mul xs (y :: ys))
  | _, _ => []

/-- The first `n` coefficients of the quotient of two power series, by long division. -/
def div : ℕ → List ℚ → List ℚ → List ℚ
  | n + 1, x :: xs, y :: ys =>
      let c := x / y
      c :: div n (add xs (coeffScale (-c) ys)) (y :: ys)
  | _, _, _ => []

/-- The entries `w (j + k) l_k`. -/
def weigh (w : ℕ → ℚ) : ℕ → List ℚ → List ℚ
  | _, [] => []
  | j, c :: l => w j * c :: weigh w (j + 1) l

/-- The coefficients of the derivative. -/
def deriv (l : List ℚ) : List ℚ := weigh (fun j ↦ j + 1) 0 l.tail

/-- The coefficients of the primitive with the constant term `c`. -/
def primitive (c : ℚ) (l : List ℚ) : List ℚ := c :: weigh (fun j ↦ 1 / (j + 1)) 0 l

/-- The sum of the products of the entries at the same places. -/
def dot : List ℚ → List ℚ → ℚ
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- `add` adds the series. -/
theorem Agrees.add {l m : List ℚ} {p q : ℝ⟦X⟧} (hp : Agrees l p) (hq : Agrees m q) :
    Agrees (add l m) (p + q) := by
  induction l generalizing m p q with
  | nil => trivial
  | cons x l ih =>
    cases m with
    | nil => trivial
    | cons y m =>
      exact ⟨by simp [hp.1, hq.1], (ih hp.2 hq.2).congr (by ext k; simp)⟩

/-- `coeffScale c` multiplies the series by `c`. -/
theorem Agrees.scale (c : ℚ) {l : List ℚ} {p : ℝ⟦X⟧} (hp : Agrees l p) :
    Agrees (coeffScale c l) (C (c : ℝ) * p) := by
  induction l generalizing p with
  | nil => trivial
  | cons x l ih => exact ⟨by simp [hp.1], (ih hp.2).congr (by ext k; simp)⟩

/-- `mul` multiplies the series. -/
theorem Agrees.mul {l m : List ℚ} {p q : ℝ⟦X⟧} (hp : Agrees l p) (hq : Agrees m q) :
    Agrees (mul l m) (p * q) := by
  induction l generalizing p with
  | nil => trivial
  | cons x l ih =>
    cases m with
    | nil => trivial
    | cons y m =>
      refine ⟨by simp [hp.1, hq.1], ?_⟩
      rw [shift_mul, hp.1]
      exact (hq.2.scale x).add (ih hp.2)

/-- `div` divides the series: `r` is the quotient when `r q = p` and `q` has a nonzero constant
coefficient. -/
theorem Agrees.div {n : ℕ} {l m : List ℚ} {p q r : ℝ⟦X⟧} (hp : Agrees l p) (hq : Agrees m q)
    (h : r * q = p) (h0 : constantCoeff q ≠ 0) : Agrees (div n l m) r := by
  induction n generalizing l p r with
  | zero => simp [Jet.div, Agrees]
  | succ n ih =>
    cases l with
    | nil => simp [Jet.div, Agrees]
    | cons x l =>
      cases m with
      | nil => simp [Jet.div, Agrees]
      | cons y m =>
        have hc : constantCoeff r = ((x / y : ℚ) : ℝ) := by
          rw [Rat.cast_div, ← hp.1, ← hq.1, ← h, map_mul, mul_div_cancel_right₀ _ h0]
        refine ⟨hc, ih (hp.2.add (hq.2.scale _)) ?_⟩
        rw [← h, shift_mul, hc]
        push_cast
        rw [map_neg]
        ring

/-- `weigh` multiplies the coefficient of order `k` by `w (j + k)`. -/
theorem Agrees.weigh {w : ℕ → ℚ} {j : ℕ} {l : List ℚ} {p q : ℝ⟦X⟧} (hp : Agrees l p)
    (h : ∀ k, coeff k q = w (j + k) * coeff k p) : Agrees (weigh w j l) q := by
  induction l generalizing j p q with
  | nil => trivial
  | cons x l ih =>
    refine ⟨?_, ih hp.2 fun k ↦ ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, h, coeff_zero_eq_constantCoeff_apply, hp.1]
      simp
    · simpa [add_assoc, add_comm 1 k] using h (k + 1)

/-- `deriv` differentiates the series. -/
theorem Agrees.deriv {l : List ℚ} {p : ℝ⟦X⟧} (hp : Agrees l p) : Agrees (deriv l) (d⁄dX p) := by
  cases l with
  | nil => trivial
  | cons c l =>
    refine hp.2.weigh fun k ↦ ?_
    rw [coeff_derivative, coeff_mk]
    push_cast
    ring

/-- `primitive` integrates the series. -/
theorem Agrees.primitive {c : ℚ} {l : List ℚ} {p : ℝ⟦X⟧} (hp : Agrees l (d⁄dX p))
    (hc : constantCoeff p = c) : Agrees (primitive c l) p := by
  refine ⟨hc, hp.weigh fun k ↦ ?_⟩
  rw [coeff_mk, coeff_derivative, zero_add]
  push_cast
  field_simp

/-- A list in reverse order, one entry longer. -/
theorem agrees_reverse_cons {c : ℚ} {r : List ℚ} {p : ℝ⟦X⟧} :
    Agrees (c :: r).reverse p ↔ Agrees r.reverse p ∧ coeff r.length p = c := by
  rw [List.reverse_cons, agrees_iff, agrees_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [h k (by simp at hk ⊢; omega), List.getD_append _ _ _ _ hk]
    · rw [h _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
      simp
  · rintro ⟨h, hc⟩ k hk
    rcases Nat.lt_or_ge k r.reverse.length with hk' | hk'
    · rw [h k hk', List.getD_append _ _ _ _ hk']
    · obtain rfl : k = r.length := by simp at hk hk'; omega
      rw [hc, List.getD_append_right _ _ _ _ hk']
      simp

/-- The coefficient of a product, from the coefficients of one factor in reverse order. -/
theorem dot_eq {r g : List ℚ} {p q : ℝ⟦X⟧} (hp : Agrees r.reverse p) (hq : Agrees g q)
    (h : r.length ≤ g.length) : (dot r g : ℝ) = coeff r.length (X * (p * q)) := by
  induction r generalizing g q with
  | nil => simp [dot]
  | cons c r ih =>
    cases g with
    | nil => simp at h
    | cons y g =>
      obtain ⟨hp, hc⟩ := agrees_reverse_cons.mp hp
      rw [dot, Rat.cast_add, ih hp hq.2 (by simpa using h), List.length_cons, coeff_succ_X_mul]
      conv_rhs => rw [eq_X_mul_shift_add_const q, mul_add, map_add, mul_left_comm p X]
      rw [mul_comm p (C _), coeff_C_mul, hc, hq.1]
      push_cast
      ring

/-! ## Differential equations -/

/-- The solution of `y' = g y`, `y (0) = 1`, through order `k`, highest order first. -/
def expRev (g : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 =>
      let r := expRev g k
      dot r g / (k + 1) :: r

/-- The coefficients of `exp f` for `f (a) = 0`. -/
def exp (l : List ℚ) : List ℚ := (expRev (deriv l) (deriv l).length).reverse

/-- The solution of `s' = g c`, `c' = -g s`, `s (0) = 0`, `c (0) = 1`, through order `k`, highest
order first. -/
def sinCosRev (g : List ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([0], [1])
  | k + 1 =>
      let r := sinCosRev g k
      (dot r.2 g / (k + 1) :: r.1, -dot r.1 g / (k + 1) :: r.2)

/-- The coefficients of `sin f` for `f (a) = 0`. -/
def sin (l : List ℚ) : List ℚ := (sinCosRev (deriv l) (deriv l).length).1.reverse

/-- The coefficients of `cos f` for `f (a) = 0`. -/
def cos (l : List ℚ) : List ℚ := (sinCosRev (deriv l) (deriv l).length).2.reverse

/-- One step of a linear recurrence: if `y' = u g`, the next coefficient of `y` comes from those of
`u` and `g`. -/
private theorem coeff_step {r g : List ℚ} {u y q : ℝ⟦X⟧} {k : ℕ} (hu : Agrees r.reverse u)
    (hq : Agrees g q) (hr : r.length = k + 1) (hk : k + 1 ≤ g.length) (h : d⁄dX y = u * q) :
    coeff (k + 1) y = ((dot r g / (k + 1) : ℚ) : ℝ) := by
  have h1 := dot_eq hu hq (hr ▸ hk)
  rw [hr, coeff_succ_X_mul, ← h, coeff_derivative] at h1
  push_cast
  rw [h1]
  field_simp

/-- The recurrence of `expRev` for the equation `y' = y g`. -/
theorem agrees_expRev {g : List ℚ} {q y : ℝ⟦X⟧} (hq : Agrees g q) (h : d⁄dX y = y * q)
    (h0 : constantCoeff y = 1) : ∀ k ≤ g.length,
      (expRev g k).length = k + 1 ∧ Agrees (expRev g k).reverse y
  | 0, _ => ⟨rfl, by simp [expRev, Agrees, h0]⟩
  | k + 1, hk => by
    obtain ⟨hl, hy⟩ := agrees_expRev hq h h0 k (by omega)
    refine ⟨by simp [expRev, hl], agrees_reverse_cons.mpr ⟨hy, ?_⟩⟩
    rw [hl, coeff_step hy hq hl hk h]

/-- The recurrence of `sinCosRev` for the equations `s' = c g` and `c' = -s g`. -/
theorem agrees_sinCosRev {g : List ℚ} {q s c : ℝ⟦X⟧} (hq : Agrees g q) (hs : d⁄dX s = c * q)
    (hc : d⁄dX c = -(s * q)) (hs0 : constantCoeff s = 0) (hc0 : constantCoeff c = 1) :
    ∀ k ≤ g.length, ((sinCosRev g k).1.length = k + 1 ∧ (sinCosRev g k).2.length = k + 1) ∧
      Agrees (sinCosRev g k).1.reverse s ∧ Agrees (sinCosRev g k).2.reverse c
  | 0, _ => ⟨⟨rfl, rfl⟩, by simp [sinCosRev, Agrees, hs0], by simp [sinCosRev, Agrees, hc0]⟩
  | k + 1, hk => by
    obtain ⟨⟨hl1, hl2⟩, h1, h2⟩ := agrees_sinCosRev hq hs hc hs0 hc0 k (by omega)
    refine ⟨⟨by simp [sinCosRev, hl1], by simp [sinCosRev, hl2]⟩,
      agrees_reverse_cons.mpr ⟨h1, ?_⟩, agrees_reverse_cons.mpr ⟨h2, ?_⟩⟩
    · rw [hl1, coeff_step h2 hq hl2 hk hs]
    · have := coeff_step (y := -c) h1 hq hl1 hk (by rw [map_neg, hc, neg_neg])
      rw [map_neg, neg_eq_iff_eq_neg] at this
      rw [hl2, this]
      push_cast
      ring

/-! ## Expansions of functions -/

/-- `l` holds the first Taylor coefficients at `a` of the function `f`, which is analytic there. -/
def IsJet (f : ℝ → ℝ) (a : ℝ) (l : List ℚ) : Prop :=
  AnalyticAt ℝ f a ∧ Agrees l (taylorSeries f a)

/-- The coefficients of a constant through order `n`. -/
def const (n : ℕ) (c : ℚ) : List ℚ := c :: List.replicate n 0

section

variable {f g : ℝ → ℝ} {a : ℝ} {l m : List ℚ}

/-- The first entry is the value at `a`. -/
theorem IsJet.head {c : ℚ} (h : IsJet f a (c :: l)) : f a = c := by
  simpa using h.2.1

/-- The expansion depends on the function near `a` only. -/
theorem IsJet.congr (hf : IsJet f a l) (h : f =ᶠ[𝓝 a] g) : IsJet g a l :=
  ⟨hf.1.congr h, taylorSeries_congr h ▸ hf.2⟩

/-- A list of zeros agrees with the zero series. -/
private theorem agrees_replicate (n : ℕ) : Agrees (List.replicate n 0) 0 :=
  agrees_iff.mpr fun k hk ↦ by
    rw [List.getD_replicate _ (by simpa using hk), map_zero, Rat.cast_zero]

/-- The expansion of a constant. -/
theorem isJet_const (n : ℕ) (c : ℚ) (a : ℝ) : IsJet (fun _ ↦ (c : ℝ)) a (const n c) := by
  refine ⟨analyticAt_const, ?_⟩
  rw [taylorSeries_const]
  exact ⟨by simp, (agrees_replicate n).congr (by ext k; simp)⟩

/-- The expansion of the identity. -/
theorem isJet_id (n : ℕ) (a : ℚ) :
    IsJet (fun x ↦ x) a (add (const n a) (0 :: const n 1)) := by
  refine ⟨analyticAt_id, ?_⟩
  rw [taylorSeries_id]
  refine ((taylorSeries_const (a : ℝ) 0) ▸ (isJet_const n a 0).2).add ⟨by simp, ?_⟩
  refine (isJet_const n 1 0).2.congr ?_
  rw [taylorSeries_const]
  ext k
  simp [coeff_X, coeff_one]

/-- The expansion of a sum. -/
theorem IsJet.add (hf : IsJet f a l) (hg : IsJet g a m) :
    IsJet (fun x ↦ f x + g x) a (add l m) :=
  ⟨hf.1.fun_add hg.1, taylorSeries_add hf.1 hg.1 ▸ hf.2.add hg.2⟩

/-- The expansion of a product. -/
theorem IsJet.mul (hf : IsJet f a l) (hg : IsJet g a m) :
    IsJet (fun x ↦ f x * g x) a (mul l m) :=
  ⟨hf.1.fun_mul hg.1, taylorSeries_mul hf.1 hg.1 ▸ hf.2.mul hg.2⟩

/-- The expansion of a rational multiple. -/
theorem IsJet.scale (c : ℚ) (hf : IsJet f a l) : IsJet (fun x ↦ c * f x) a (coeffScale c l) :=
  ⟨analyticAt_const.fun_mul hf.1, by
    rw [taylorSeries_mul analyticAt_const hf.1, taylorSeries_const]
    exact hf.2.scale c⟩

/-- The expansion of a quotient at a point where the denominator is not zero. -/
theorem IsJet.div (n : ℕ) (hf : IsJet f a l) (hg : IsJet g a m) (h : g a ≠ 0) :
    IsJet (fun x ↦ f x / g x) a (div n l m) := by
  have hq := hf.1.fun_div hg.1 h
  refine ⟨hq, hf.2.div hg.2 ?_ (by simpa using h)⟩
  rw [← taylorSeries_mul hq hg.1]
  refine taylorSeries_congr ?_
  filter_upwards [hg.1.continuousAt.eventually_ne h] with x hx
  exact div_mul_cancel₀ _ hx

/-- The expansion of the derivative. -/
theorem IsJet.deriv (hf : IsJet f a l) : IsJet (_root_.deriv f) a (deriv l) :=
  ⟨hf.1.deriv, derivative_taylorSeries f a ▸ hf.2.deriv⟩

/-- A function analytic at `a`, from its value at `a` and the expansion of its derivative. -/
theorem IsJet.primitive {c : ℚ} (hf : AnalyticAt ℝ f a) (hc : f a = c)
    (h : IsJet (_root_.deriv f) a l) : IsJet f a (primitive c l) :=
  ⟨hf, (derivative_taylorSeries f a ▸ h.2).primitive (by simpa using hc)⟩

/-- The powers `f ^ k` with `k < 2 ^ m`, by repeated squaring, where `one` is the constant `1`. -/
def pow (one l : List ℚ) : ℕ → ℕ → List ℚ
  | 0, _ => one
  | m + 1, k =>
      if k = 0 then one else
      let h := pow one l m (k / 2)
      if k % 2 = 0 then mul h h else mul (mul h h) l

/-- The expansion of a natural power. -/
theorem IsJet.pow (n : ℕ) (hf : IsJet f a l) :
    ∀ m k : ℕ, k < 2 ^ m → IsJet (fun x ↦ f x ^ k) a (pow (const n 1) l m k)
  | 0, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simpa [Jet.pow] using isJet_const n 1 a
  | m + 1, k, hk => by
    rw [Jet.pow]
    split_ifs with h0 h2
    · subst h0
      simpa using isJet_const n 1 a
    · have ih := hf.pow n m (k / 2) (by omega)
      refine (ih.mul ih).congr (.of_forall fun x ↦ ?_)
      simp only [← pow_add]
      congr 1
      omega
    · have ih := hf.pow n m (k / 2) (by omega)
      refine ((ih.mul ih).mul hf).congr (.of_forall fun x ↦ ?_)
      simp only [← pow_add, ← pow_succ]
      congr 1
      omega

/-- The expansion of `exp f` at a zero of `f`. -/
theorem IsJet.exp (hf : IsJet f a l) (h0 : f a = 0) :
    IsJet (fun x ↦ Real.exp (f x)) a (exp l) := by
  have he := hf.1.rexp'
  refine ⟨he, (agrees_expRev hf.deriv.2 ?_ (by simp [h0]) _ le_rfl).2⟩
  rw [derivative_taylorSeries, ← taylorSeries_mul he hf.1.deriv]
  refine taylorSeries_congr ?_
  filter_upwards [hf.1.eventually_analyticAt] with x hx
  exact (hx.differentiableAt.hasDerivAt.exp).deriv

/-- The expansions of `sin f` and `cos f` at a zero of `f`. -/
theorem IsJet.sinCos (hf : IsJet f a l) (h0 : f a = 0) :
    IsJet (fun x ↦ Real.sin (f x)) a (sin l) ∧ IsJet (fun x ↦ Real.cos (f x)) a (cos l) := by
  have hs : AnalyticAt ℝ (fun x ↦ Real.sin (f x)) a := Real.analyticAt_sin.comp hf.1
  have hc : AnalyticAt ℝ (fun x ↦ Real.cos (f x)) a := Real.analyticAt_cos.comp hf.1
  have h := (agrees_sinCosRev (s := taylorSeries (fun x ↦ Real.sin (f x)) a)
    (c := taylorSeries (fun x ↦ Real.cos (f x)) a) hf.deriv.2 ?_ ?_ (by simp [h0]) (by simp [h0])
    _ le_rfl).2
  · exact ⟨⟨hs, h.1⟩, ⟨hc, h.2⟩⟩
  · rw [derivative_taylorSeries, ← taylorSeries_mul hc hf.1.deriv]
    refine taylorSeries_congr ?_
    filter_upwards [hf.1.eventually_analyticAt] with x hx
    exact (hx.differentiableAt.hasDerivAt.sin).deriv
  · have hneg : -(taylorSeries (fun x ↦ Real.sin (f x)) a * taylorSeries (_root_.deriv f) a) =
        taylorSeries (fun x ↦ -1 * (Real.sin (f x) * _root_.deriv f x)) a := by
      rw [taylorSeries_mul analyticAt_const (hs.fun_mul hf.1.deriv), taylorSeries_const,
        taylorSeries_mul hs hf.1.deriv, map_neg, map_one, neg_one_mul]
    rw [derivative_taylorSeries, hneg]
    refine taylorSeries_congr ?_
    filter_upwards [hf.1.eventually_analyticAt] with x hx
    rw [(hx.differentiableAt.hasDerivAt.cos).deriv]
    ring

/-- The coefficients of `log f` for `f (a) = 1`. -/
def log (l : List ℚ) : List ℚ := primitive 0 (div l.length (deriv l) l)

/-- The expansion of `log f` where `f` is `1`. -/
theorem IsJet.log (hf : IsJet f a l) (h1 : f a = 1) :
    IsJet (fun x ↦ Real.log (f x)) a (log l) := by
  refine .primitive (hf.1.log (by simp [h1])) (by simp [h1])
    ((hf.deriv.div _ hf (by simp [h1])).congr ?_)
  filter_upwards [hf.1.eventually_analyticAt, hf.1.continuousAt.eventually_ne (by simp [h1] :
    f a ≠ 0)] with x hx h0
  exact (((Real.hasDerivAt_log h0).comp x hx.differentiableAt.hasDerivAt).deriv.trans
    (by ring)).symm

/-- The coefficients of `√f` for `f (a) = s ^ 2`. -/
def sqrt (s : ℚ) (l : List ℚ) : List ℚ :=
  coeffScale s (exp (coeffScale (1 / 2) (log (coeffScale (1 / (s * s)) l))))

/-- The expansion of `√f` where `f` is the square of a positive rational. -/
theorem IsJet.sqrt {s : ℚ} (hf : IsJet f a l) (hs : 0 < s) (h : f a = s * s) :
    IsJet (fun x ↦ √(f x)) a (sqrt s l) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := (hf.scale (1 / (s * s))).log (by push_cast; rw [h]; field_simp)
  refine (((h1.scale (1 / 2)).exp (by push_cast; rw [h]; field_simp; simp)).scale s).congr ?_
  filter_upwards [hf.1.continuousAt.eventually_const_lt (h ▸ mul_pos hs' hs')] with x hx
  have hx : 0 < f x := hx
  have hq : 0 < 1 / ((s : ℝ) * s) * f x := by positivity
  push_cast
  rw [show (1 / 2 : ℝ) * Real.log (1 / (s * s) * f x) =
      Real.log (√(1 / (s * s) * f x)) by rw [Real.log_sqrt hq.le]; ring,
    Real.exp_log (Real.sqrt_pos.mpr hq), Real.sqrt_mul (by positivity), Real.sqrt_div one_pos.le,
    Real.sqrt_mul_self hs'.le, Real.sqrt_one]
  field_simp

/-- The coefficients of `atan f` for `f (a) = 0`. -/
def atan (l : List ℚ) : List ℚ :=
  primitive 0 (div l.length (deriv l) (add (const l.length 1) (mul l l)))

/-- The expansion of `atan f` at a zero of `f`. -/
theorem IsJet.atan (hf : IsJet f a l) (h0 : f a = 0) :
    IsJet (fun x ↦ Real.arctan (f x)) a (atan l) := by
  refine .primitive (Real.contDiff_arctan.contDiffAt.analyticAt.comp hf.1) (by simp [h0])
    ((hf.deriv.div _ ((isJet_const l.length 1 a).add (hf.mul hf)) (by simp [h0])).congr ?_)
  filter_upwards [hf.1.eventually_analyticAt] with x hx
  rw [(hx.differentiableAt.hasDerivAt.arctan).deriv]
  push_cast
  ring

/-- The coefficients of `asin f` for `f (a) = 0`. -/
def asin (l : List ℚ) : List ℚ :=
  primitive 0 (div l.length (deriv l)
    (sqrt 1 (add (const l.length 1) (coeffScale (-1) (mul l l)))))

/-- The expansion of `asin f` at a zero of `f`. -/
theorem IsJet.asin (hf : IsJet f a l) (h0 : f a = 0) :
    IsJet (fun x ↦ Real.arcsin (f x)) a (asin l) := by
  have hsqrt := ((isJet_const l.length 1 a).add ((hf.mul hf).scale (-1))).sqrt one_pos
    (by simp [h0])
  refine .primitive ((Real.contDiffAt_arcsin (by simp [h0]) (by simp [h0])).analyticAt.comp hf.1)
    (by simp [h0]) ((hf.deriv.div _ hsqrt (by simp [h0])).congr ?_)
  filter_upwards [hf.1.eventually_analyticAt, hf.1.continuousAt.eventually_ne (by simp [h0] :
    f a ≠ -1), hf.1.continuousAt.eventually_ne (by simp [h0] : f a ≠ 1)] with x hx h1 h2
  rw [show _root_.deriv (fun x ↦ Real.arcsin (f x)) x = _ from
    ((Real.hasDerivAt_arcsin h1 h2).comp x hx.differentiableAt.hasDerivAt).deriv]
  push_cast
  rw [show 1 + -1 * (f x * f x) = 1 - f x ^ 2 by ring]
  ring

/-- The expansion of the real power `f ^ g` where the base is `1`. -/
theorem IsJet.rpow (hf : IsJet f a l) (hg : IsJet g a m) (h1 : f a = 1) :
    IsJet (fun x ↦ f x ^ g x) a (Jet.exp (Jet.mul (Jet.log l) m)) := by
  refine (((hf.log h1).mul hg).exp (by simp [h1])).congr ?_
  filter_upwards [hf.1.continuousAt.eventually_const_lt (h1 ▸ one_pos)] with x hx
  exact (Real.rpow_def_of_pos hx _).symm

end

/-- `f l` when the first entry of `l` is `v`. -/
def atValue (v : ℚ) (f : List ℚ → List ℚ) (l : List ℚ) : Option (List ℚ) :=
  if l.head? = some v then some (f l) else none

/-- `atValue v F` returns `F l` for an expansion of a function with the value `v`. -/
theorem of_atValue {v : ℚ} {F : List ℚ → List ℚ} {l m : List ℚ} {f : ℝ → ℝ} {a : ℝ}
    (h : atValue v F l = some m) (hf : IsJet f a l) : f a = v ∧ F l = m := by
  rw [atValue, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h, rfl⟩ := h
  cases l with
  | nil => simp at h
  | cons c l => exact ⟨by rw [hf.head]; simpa using h, rfl⟩

end Jet

namespace Verified.Expr

open Jet

/-- The Taylor coefficients of a one-variable expression at the rational point `a` through order
`n`, or `none` when a subexpression sits at a point without a rational value or without an
expansion. A subexpression without the variable that has an exact value (`exactValue?`) is a
constant. -/
def jet? (a : ℚ) (n : ℕ) : Verified.Expr (Fin 1) → Option (List ℚ)
  | .nat k => some (const n k)
  | .int k => some (const n k)
  | .rat p q => some (const n (p / q))
  | .pi | .e => none
  | .var _ => some (Jet.add (const n a) (0 :: const n 1))
  | .add f g => do return Jet.add (← jet? a n f) (← jet? a n g)
  | .sub f g => do return Jet.add (← jet? a n f) (coeffScale (-1) (← jet? a n g))
  | .mul f g => do return Jet.mul (← jet? a n f) (← jet? a n g)
  | .div f g => do
      let l ← jet? a n f
      let m ← jet? a n g
      if m.headD 0 = 0 then none else some (Jet.div (n + 1) l m)
  | .neg f => do return coeffScale (-1) (← jet? a n f)
  | .pow f k => do return Jet.pow (const n 1) (← jet? a n f) (k.log2 + 1) k
  | .sin f => do atValue 0 Jet.sin (← jet? a n f)
  | .cos f => do atValue 0 Jet.cos (← jet? a n f)
  | .atan f => do atValue 0 Jet.atan (← jet? a n f)
  | .asin f => do atValue 0 Jet.asin (← jet? a n f)
  | .acos f => if containsVar 0 f then none else (exactValue? (fun _ ↦ a) f.acos).map (const n)
  | .exp f => do atValue 0 Jet.exp (← jet? a n f)
  | .log f => do atValue 1 Jet.log (← jet? a n f)
  | .sqrt f =>
      if containsVar 0 f then do
        let l ← jet? a n f
        let s ← ratSqrt? (l.headD 0)
        if s = 0 then none else some (Jet.sqrt s l)
      else (exactValue? (fun _ ↦ a) f.sqrt).map (const n)
  | .rpow f g => do
      let l ← jet? a n f
      let m ← jet? a n g
      atValue 1 (fun l ↦ Jet.exp (Jet.mul (Jet.log l) m)) l

/-- A constant expression with an exact value has the expansion of a constant. -/
private theorem isJet_of_exactValue? {a : ℚ} {n : ℕ} {expr : Verified.Expr (Fin 1)} {l : List ℚ}
    (hvar : containsVar 0 expr = false)
    (h : (exactValue? (fun _ ↦ a) expr).map (const n) = some l) :
    IsJet (fun x ↦ expr.eval fun _ ↦ x) a l := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  refine (isJet_const n q a).congr (.of_forall fun x ↦ ?_)
  rw [← exactValue?_sound _ _ _ hq]
  have h := (eval_eq_eval_zero_of_not_containsVar expr hvar a).trans
    (eval_eq_eval_zero_of_not_containsVar expr hvar x).symm
  rwa [euclideanSingle_eq_const, euclideanSingle_eq_const] at h

/-- **Soundness of the expansions.** If `jet? a n expr = some l`, then `expr` is analytic at `a`
and `l` holds its first Taylor coefficients there. -/
theorem jet?_sound {a : ℚ} {n : ℕ} : ∀ {expr : Verified.Expr (Fin 1)} {l : List ℚ},
    jet? a n expr = some l → IsJet (fun x ↦ expr.eval fun _ ↦ x) a l := by
  intro expr
  induction expr with
  | nat k | int k =>
    rintro l ⟨⟩
    simpa using isJet_const n (k : ℚ) a
  | rat p q =>
    rintro l ⟨⟩
    simpa using isJet_const n ((p : ℚ) / q) a
  | pi | e => rintro l ⟨⟩
  | var =>
    rintro l ⟨⟩
    exact isJet_id n a
  | add f g ihf ihg | mul f g ihf ihg | sub f g ihf ihg =>
    intro l h
    simp only [jet?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    first
      | exact (ihf hx).add (ihg hy)
      | exact (ihf hx).mul (ihg hy)
      | exact ((ihf hx).add ((ihg hy).scale (-1))).congr (.of_forall fun x ↦ by simp; ring)
  | div f g ihf ihg =>
    intro l h
    simp only [jet?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, h0, rfl⟩ := h
    refine (ihf hx).div _ (ihg hy) ?_
    cases y with
    | nil => simp at h0
    | cons c y => rw [(ihg hy).head]; exact_mod_cast h0
  | neg f ih =>
    intro l h
    simp only [jet?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ((ih hx).scale (-1)).congr (.of_forall fun x ↦ by simp)
  | pow f k ih =>
    intro l h
    simp only [jet?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact (ih hx).pow n _ k Nat.lt_log2_self
  | sin f ih | cos f ih | atan f ih | asin f ih | exp f ih | log f ih =>
    intro l h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv, rfl⟩ := of_atValue h (ih hx)
    first
      | exact ((ih hx).sinCos (by simpa using hv)).1
      | exact ((ih hx).sinCos (by simpa using hv)).2
      | exact (ih hx).atan (by simpa using hv)
      | exact (ih hx).asin (by simpa using hv)
      | exact (ih hx).exp (by simpa using hv)
      | exact (ih hx).log (by simpa using hv)
  | acos f ih =>
    intro l h
    rw [jet?, Option.ite_none_left_eq_some] at h
    exact isJet_of_exactValue? (by simpa [containsVar] using h.1) h.2
  | sqrt f ih =>
    intro l h
    rw [jet?] at h
    split_ifs at h with hvar
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
        Option.some.injEq] at h
      obtain ⟨x, hx, s, hs, h0, rfl⟩ := h
      obtain ⟨hs0, hss⟩ := ratSqrt?_spec hs
      refine (ih hx).sqrt (lt_of_le_of_ne hs0 (Ne.symm h0)) ?_
      cases x with
      | nil => exact absurd (mul_self_eq_zero.mp hss) h0
      | cons c x => rw [(ih hx).head]; exact_mod_cast hss.symm
    · exact isJet_of_exactValue? (by simpa [containsVar] using hvar) h
  | rpow f g ihf ihg =>
    intro l h
    simp only [jet?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨hv, rfl⟩ := of_atValue h (ihf hx)
    exact (ihf hx).rpow (ihg hy) (by simpa using hv)

/-- The Boolean check that `cs` holds exactly the Taylor coefficients of `expr` at `a` of the orders
`0, …, n`. -/
def jetCheck (expr : Verified.Expr (Fin 1)) (n : ℕ) (a : ℚ) (cs : List ℚ) : Bool :=
  cs.length == n + 1 && jet? a n expr == some cs

/-- **Taylor expansion.** If `jetCheck expr n a cs` holds, then
`expr (x) = ∑ k ≤ n, cs_k (x - a) ^ k + o ((x - a) ^ n)` as `x → a`. -/
theorem series_of_jet (expr : Verified.Expr (Fin 1)) (n : ℕ) (a : ℚ) (cs : List ℚ)
    (h : jetCheck expr n a cs = true) :
    (fun x ↦ expr.univariateEval x -
        ∑ k ∈ Finset.range (n + 1), (cs.getD k 0 : ℝ) * (x - a) ^ k) =o[𝓝 (a : ℝ)]
      fun x ↦ (x - a) ^ n := by
  simp only [jetCheck, Bool.and_eq_true, beq_iff_eq] at h
  have hj := jet?_sound h.2
  refine (isLittleO_taylorSeries hj.1 n).congr_left fun x ↦ ?_
  rw [univariateEval, euclideanSingle_eq_const]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [agrees_iff.mp hj.2 k (by rw [h.1]; exact Finset.mem_range.mp hk)]

/-- A single leading term: if the Taylor coefficients of `expr` at `a` of the orders `0, …, m` are
`0, …, 0, c`, then `expr (x) = c (x - a) ^ m + o ((x - a) ^ m)` as `x → a`. -/
theorem leading_of_jet (expr : Verified.Expr (Fin 1)) (m : ℕ) (a c : ℚ)
    (h : jetCheck expr m a (List.replicate m 0 ++ [c]) = true) :
    (fun x ↦ expr.univariateEval x - (c : ℝ) * (x - a) ^ m) =o[𝓝 (a : ℝ)]
      fun x ↦ (x - a) ^ m :=
  (series_of_jet expr m a _ h).congr_left fun x ↦ by rw [sum_leading]

end Verified.Expr

end CAS
