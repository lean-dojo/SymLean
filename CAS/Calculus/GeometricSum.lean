/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Calculus.Series
public import CAS.Expr.RationalEvaluation
public import CAS.Polynomial.CoefficientList
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sums of polynomials times geometric terms

`GeoPoly` holds the functions `k ↦ ∑ rᵏ P_r (k)` of a natural number `k`, with rational ratios
`r` and rational coefficient lists `P_r`. `Verified.Expr.geoPoly?` reads an expression in one
variable as such a function, so that two ways of writing it, `2 ^ k / 6 ^ k` and `(1 / 3) ^ k` for
instance, have equal coefficients. Every operation is computable in `ℚ`, and the theorems below
turn one evaluation in the kernel into a statement about the real sums.

## Main definitions

* `GeoPoly.eval`: the value `∑ rⁿ P_r (n)`.
* `Verified.Expr.geoPoly?`: an expression as a `GeoPoly`. It reads the field operations, natural
  powers, quotients by a single term `c rᵏ`, and the powers `c ^ (m k + b)` with a nonzero rational
  `c` and integers `m` and `b`.
* `Verified.Expr.collectPowers`: an expression with the powers in each readable subexpression
  collected.
* `Verified.Expr.sumCheck`: whether `F n - F (n - 1) = f n` for all `n > a`, with the initial value
  of the sum from `a`.
* `Verified.Expr.sumFrom?`: the sum of finitely many rational values of an expression, which may be
  any rational function of `k`, of powers with integer exponents and of elementary functions where
  they have an exact value (`Verified.Expr.exactForm`), such as `√(k ^ 2)`. A term with a division
  by `0` has no value here.

## Main results

* `Verified.Expr.eval_geoPoly?`: the reading is correct at every natural number.
* `Verified.Expr.sum_Icc_eq_of_sumCheck`: `∑ k ∈ Finset.Icc a n, f k = F n` for `n ≥ a - 1`.
* `Verified.Expr.hasSum_of_sumCheck`: `∑ f (k + a) = S` over all natural `k`, when moreover the
  ratios of `f` and of `F - S` are below `1` in absolute value.
* `Verified.Expr.sum_Icc_eq_of_sumFrom?`: the value of a sum with numeral bounds.
-/

@[expose] public section

namespace CAS

open CAS.Polynomial (coeffEval coeffEvalRat coeffAdd coeffMul coeffScale coeffShift coeffAllZero)

/-- The function `k ↦ ∑ rᵏ P_r (k)`, as the list of the pairs of `r` and the coefficients of
`P_r`, lowest degree first. -/
abbrev GeoPoly := List (ℚ × List ℚ)

namespace GeoPoly

/-- The value `∑ rⁿ P_r (n)`. -/
def eval (g : GeoPoly) (n : ℕ) : ℝ :=
  (g.map fun t ↦ (t.1 : ℝ) ^ n * coeffEval t.2 n).sum

/-- The value `∑ rⁿ P_r (n)`, computed in `ℚ`. -/
def evalRat (g : GeoPoly) (n : ℕ) : ℚ :=
  (g.map fun t ↦ t.1 ^ n * coeffEvalRat t.2 n).sum

/-- The empty list is the zero function. -/
@[simp] theorem eval_nil (n : ℕ) : eval [] n = 0 := rfl

/-- The first term is added to the value of the others. -/
@[simp] theorem eval_cons (t : ℚ × List ℚ) (g : GeoPoly) (n : ℕ) :
    eval (t :: g) n = (t.1 : ℝ) ^ n * coeffEval t.2 n + eval g n := by
  simp [eval]

/-- `++` adds the values. -/
theorem eval_append (g h : GeoPoly) (n : ℕ) : eval (g ++ h) n = eval g n + eval h n := by
  simp [eval]

/-- `evalRat` computes `eval`. -/
theorem eval_eq_evalRat (g : GeoPoly) (n : ℕ) : eval g n = evalRat g n := by
  induction g with
  | nil => simp [evalRat]
  | cons t g ih =>
    have h := Polynomial.coeffEval_ratCast t.2 (n : ℚ)
    rw [Rat.cast_natCast] at h
    rw [eval_cons, ih, h]
    simp [evalRat]

/-- Add `rᵏ P (k)`. The polynomials of equal ratios are added, and a zero sum is dropped. -/
def insert (r : ℚ) (p : List ℚ) : GeoPoly → GeoPoly
  | [] => if coeffAllZero p then [] else [(r, p)]
  | (s, q) :: g =>
      if r = s then
        let sum := coeffAdd q p
        if coeffAllZero sum then g else g ++ [(s, sum)]
      else (s, q) :: insert r p g

/-- `insert r p g` adds `rⁿ P (n)` to the value of `g`. -/
theorem eval_insert (r : ℚ) (p : List ℚ) (g : GeoPoly) (n : ℕ) :
    eval (insert r p g) n = (r : ℝ) ^ n * coeffEval p n + eval g n := by
  induction g with
  | nil =>
    rw [insert]
    split_ifs with h
    · simp [Polynomial.coeffEval_eq_zero_of_coeffAllZero h]
    · simp
  | cons t g ih =>
    obtain ⟨s, q⟩ := t
    simp only [insert]
    split_ifs with hr h
    · have h0 := Polynomial.coeffEval_eq_zero_of_coeffAllZero h (n : ℝ)
      rw [Polynomial.coeffEval_coeffAdd] at h0
      rw [eval_cons, hr]
      linear_combination -(s : ℝ) ^ n * h0
    · rw [eval_append, eval_cons, eval_cons, eval_nil, Polynomial.coeffEval_coeffAdd, hr]
      ring
    · rw [eval_cons, eval_cons, ih]
      ring

/-- The sum. -/
def add (g h : GeoPoly) : GeoPoly := h.foldl (fun total t ↦ insert t.1 t.2 total) g

/-- `add` adds the values. -/
theorem eval_add (g h : GeoPoly) (n : ℕ) : eval (add g h) n = eval g n + eval h n := by
  induction h generalizing g with
  | nil => simp [add]
  | cons t h ih =>
    have := ih (insert t.1 t.2 g)
    rw [add] at this
    rw [add, List.foldl_cons, this, eval_insert, eval_cons]
    ring

/-- The product with `c rᵏ P (k)`, given by `c`, `r` and `P`. -/
def mulTerm (r : ℚ) (p : List ℚ) (g : GeoPoly) : GeoPoly :=
  g.map fun t ↦ (r * t.1, coeffMul p t.2)

/-- `mulTerm r p g` multiplies the value of `g` by `rⁿ P (n)`. -/
theorem eval_mulTerm (r : ℚ) (p : List ℚ) (g : GeoPoly) (n : ℕ) :
    eval (mulTerm r p g) n = (r : ℝ) ^ n * coeffEval p n * eval g n := by
  induction g with
  | nil => simp [mulTerm]
  | cons t g ih =>
    rw [mulTerm] at ih
    rw [mulTerm, List.map_cons, eval_cons, ih, eval_cons, Polynomial.coeffEval_coeffMul]
    push_cast
    ring

/-- The product with a rational constant. -/
def scale (c : ℚ) (g : GeoPoly) : GeoPoly := g.map fun t ↦ (t.1, coeffScale c t.2)

/-- `scale c g` multiplies the value of `g` by `c`. -/
theorem eval_scale (c : ℚ) (g : GeoPoly) (n : ℕ) : eval (scale c g) n = c * eval g n := by
  induction g with
  | nil => simp [scale]
  | cons t g ih =>
    rw [scale] at ih
    rw [scale, List.map_cons, eval_cons, ih, eval_cons, Polynomial.coeffEval_coeffScale]
    ring

/-- The product. -/
def mul (g h : GeoPoly) : GeoPoly := g.foldl (fun total t ↦ add total (mulTerm t.1 t.2 h)) []

/-- `mul` multiplies the values. -/
theorem eval_mul (g h : GeoPoly) (n : ℕ) : eval (mul g h) n = eval g n * eval h n := by
  suffices ∀ total, eval (g.foldl (fun total t ↦ add total (mulTerm t.1 t.2 h)) total) n =
      eval total n + eval g n * eval h n by simpa [mul] using this []
  induction g with
  | nil => simp
  | cons t g ih =>
    intro total
    rw [List.foldl_cons, ih, eval_add, eval_mulTerm, eval_cons]
    ring

/-- The rational constant `c`. -/
def const (c : ℚ) : GeoPoly := if c = 0 then [] else [(1, [c])]

/-- `const c` has the value `c` everywhere. -/
theorem eval_const (c : ℚ) (n : ℕ) : eval (const c) n = c := by
  rw [const]
  split_ifs with h <;> simp [h]

/-- A natural power. -/
def pow (g : GeoPoly) : ℕ → GeoPoly
  | 0 => const 1
  | k + 1 => mul (pow g k) g

/-- `pow g k` has the `k`th powers of the values of `g`. -/
theorem eval_pow (g : GeoPoly) (k n : ℕ) : eval (pow g k) n = eval g n ^ k := by
  induction k with
  | zero => simp [pow, eval_const]
  | succ k ih => rw [pow, eval_mul, ih, pow_succ]

/-- The function `k ↦ g (k + 1)`. -/
def shift (g : GeoPoly) : GeoPoly := g.map fun t ↦ (t.1, coeffScale t.1 (coeffShift 1 t.2))

/-- `shift g` has at `n` the value of `g` at `n + 1`. -/
theorem eval_shift (g : GeoPoly) (n : ℕ) : eval (shift g) n = eval g (n + 1) := by
  induction g with
  | nil => simp [shift]
  | cons t g ih =>
    rw [shift] at ih
    rw [shift, List.map_cons, eval_cons, ih, eval_cons, Polynomial.coeffEval_coeffScale,
      Polynomial.coeffEval_coeffShift]
    push_cast
    rw [add_comm (1 : ℝ)]
    ring

/-- `g` as `m k + b` with integers `m` and `b`, returned as `(m, b)`. -/
def linear? : GeoPoly → Option (ℤ × ℤ)
  | [] => some (0, 0)
  | [(r, p)] =>
      let b := p.getD 0 0
      let m := p.getD 1 0
      if r = 1 ∧ b.den = 1 ∧ m.den = 1 ∧ coeffAllZero (p.drop 2) then some (m.num, b.num) else none
  | _ => none

/-- If `linear? g = some (m, b)`, then `g` has the value `m n + b` at `n`. -/
theorem eval_of_linear? {g : GeoPoly} {m b : ℤ} (h : linear? g = some (m, b)) (n : ℕ) :
    eval g n = ((m * n + b : ℤ) : ℝ) := by
  match g, h with
  | [], h =>
    simp only [linear?, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2]
  | [(r, p)], h =>
    simp only [linear?] at h
    split_ifs at h with hc
    obtain ⟨rfl, hb, hm, hp⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have cast (q : ℚ) (hq : q.den = 1) : ((q.num : ℤ) : ℝ) = q := by
      exact_mod_cast Rat.intCast_num_of_den_eq_one hq
    have hzero := Polynomial.coeffEval_eq_zero_of_coeffAllZero hp (n : ℝ)
    match p with
    | [] => simp
    | [b] =>
      have := cast b (by simpa using hb)
      simp [this]
    | b :: m :: p =>
      have h1 := cast b (by simpa using hb)
      have h2 := cast m (by simpa using hm)
      simp only [List.drop_succ_cons, List.drop_zero] at hzero
      simp [h1, h2, hzero]
      ring

/-- `g` as a single term `c rᵏ` with nonzero `c` and `r`, returned as `(r, c)`. -/
def single? : GeoPoly → Option (ℚ × ℚ)
  | [(r, c :: p)] => if r ≠ 0 ∧ c ≠ 0 ∧ coeffAllZero p then some (r, c) else none
  | _ => none

/-- If `single? g = some (r, c)`, then `g` has the value `rⁿ c` at `n`. -/
theorem eval_of_single? {g : GeoPoly} {r c : ℚ} (h : single? g = some (r, c)) (n : ℕ) :
    eval g n = (r : ℝ) ^ n * c := by
  match g, h with
  | [(s, d :: p)], h =>
    simp only [single?] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Polynomial.coeffEval_eq_zero_of_coeffAllZero hc.2.2]

/-- Whether every term with a nonzero polynomial has a ratio below `1` in absolute value. -/
def decays (g : GeoPoly) : Bool := g.all fun t ↦ decide (|t.1| < 1) || coeffAllZero t.2

/-- A `GeoPoly` that `decays` is summable over the natural numbers. -/
theorem summable_eval {g : GeoPoly} (h : g.decays = true) : Summable (eval g) := by
  have key (r : ℚ) (hr : |r| < 1) (p : List ℚ) (j : ℕ) :
      Summable fun n : ℕ ↦ (n : ℝ) ^ j * ((r : ℝ) ^ n * coeffEval p n) := by
    have hr' : ‖(r : ℝ)‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact_mod_cast hr
    induction p generalizing j with
    | nil => simp
    | cons c p ih =>
      refine (((summable_pow_mul_geometric_of_norm_lt_one j hr').mul_left (c : ℝ)).add
        (ih (j + 1))).congr fun n ↦ ?_
      rw [Polynomial.coeffEval_cons]
      ring
  induction g with
  | nil => exact summable_zero
  | cons t g ih =>
    simp only [decays, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have ht : Summable fun n : ℕ ↦ (t.1 : ℝ) ^ n * coeffEval t.2 n := by
      rcases h.1 with hr | hz
      · simpa using key t.1 hr t.2 0
      · simp [Polynomial.coeffEval_eq_zero_of_coeffAllZero hz]
    exact (ht.add (ih h.2)).congr fun n ↦ (eval_cons t g n).symm

end GeoPoly

namespace Verified.Expr

open Filter Topology Finset

/-- The integer power `c ^ z`, written with natural powers so that it evaluates quickly. -/
def ratZPow (c : ℚ) : ℤ → ℚ
  | .ofNat n => c ^ n
  | .negSucc n => (c ^ (n + 1))⁻¹

/-- `ratZPow` is the integer power of Mathlib. -/
theorem ratZPow_eq (c : ℚ) (z : ℤ) : ratZPow c z = c ^ z := by
  cases z with
  | ofNat n => exact (zpow_natCast c n).symm
  | negSucc n => exact (zpow_negSucc c n).symm

/-- An expression in one variable `k` as a sum of terms `c kʲ rᵏ` with rational `c` and `r`. A
quotient is by a single term `c rᵏ`, and a real power has a nonzero rational base and an exponent
`m k + b` with integers `m` and `b`. -/
def geoPoly? : Verified.Expr (Fin 1) → Option GeoPoly
  | .nat n => some (.const n)
  | .int n => some (.const n)
  | .rat p q => if q = 0 then none else some (.const ((p : ℚ) / q))
  | .var _ => some [(1, [0, 1])]
  | .add a b => do
      let x ← geoPoly? a
      let y ← geoPoly? b
      some (x.add y)
  | .sub a b => do
      let x ← geoPoly? a
      let y ← geoPoly? b
      some (x.add (y.scale (-1)))
  | .neg a => do
      let x ← geoPoly? a
      some (x.scale (-1))
  | .mul a b => do
      let x ← geoPoly? a
      let y ← geoPoly? b
      some (x.mul y)
  | .pow a n => do
      let x ← geoPoly? a
      some (x.pow n)
  | .div a b => do
      let x ← geoPoly? a
      let y ← geoPoly? b
      let (r, c) ← y.single?
      some (x.mulTerm r⁻¹ [c⁻¹])
  | .rpow a b => do
      let x ← geoPoly? a
      let y ← geoPoly? b
      let (r, c) ← x.single?
      let (m, k) ← y.linear?
      if r = 1 then some [(ratZPow c m, [ratZPow c k])] else none
  | _ => none

/-- If `f.geoPoly? = some g`, then `f` has the value `g.eval n` at every natural number `n`. -/
theorem eval_geoPoly? {f : Verified.Expr (Fin 1)} {g : GeoPoly} (h : f.geoPoly? = some g)
    (n : ℕ) : f.eval ![(n : ℝ)] = g.eval n := by
  induction f generalizing g with
  | nat | int =>
    simp only [geoPoly?, Option.some.injEq] at h
    simp [← h, GeoPoly.eval_const]
  | rat p q =>
    simp only [geoPoly?, Option.ite_none_left_eq_some, Option.some.injEq] at h
    simp [← h.2, GeoPoly.eval_const]
  | var i =>
    simp only [geoPoly?, Option.some.injEq] at h
    simp [← h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [geoPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [iha hx, ihb hy, GeoPoly.eval_add, GeoPoly.eval_scale, GeoPoly.eval_mul, sub_eq_add_neg]
  | neg a ih | pow a k ih =>
    simp only [geoPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [ih hx, GeoPoly.eval_scale, GeoPoly.eval_pow]
  | div a b iha ihb =>
    simp only [geoPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, ⟨r, c⟩, hrc, rfl⟩ := h
    simp only [Verified.Expr.eval, iha hx, ihb hy, GeoPoly.eval_mulTerm,
      GeoPoly.eval_of_single? hrc, Polynomial.coeffEval_cons, Polynomial.coeffEval_nil]
    push_cast
    rw [inv_pow, mul_zero, add_zero, ← mul_inv, div_eq_inv_mul]
  | rpow a b iha ihb =>
    simp only [geoPoly?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, ⟨r, c⟩, hrc, ⟨m, k⟩, hmk, h⟩ := h
    simp only at h
    split_ifs at h with hr
    subst hr
    have hc : (c : ℝ) ≠ 0 := by
      have hc : c ≠ 0 := by
        match x, hrc with
        | [(s, d :: p)], hrc =>
          simp only [GeoPoly.single?] at hrc
          split_ifs at hrc with hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hrc
          exact hrc.2 ▸ hc.2.1
      exact_mod_cast hc
    rw [Option.some.injEq] at h
    simp only [Verified.Expr.eval, iha hx, ihb hy, GeoPoly.eval_of_single? hrc,
      GeoPoly.eval_of_linear? hmk, ← h, GeoPoly.eval_cons, GeoPoly.eval_nil, ratZPow_eq,
      Polynomial.coeffEval_cons, Polynomial.coeffEval_nil]
    rw [Real.rpow_intCast]
    push_cast
    rw [one_pow, one_mul, mul_zero, add_zero, add_zero, zpow_add₀ hc, zpow_mul, zpow_natCast]
  | _ => simp [geoPoly?] at h

/-- The rational number `q` as a literal. -/
def ofRat (q : ℚ) : Verified.Expr (Fin 1) :=
  if q.den = 1 then .int q.num else .rat q.num q.den

/-- `ofRat q` has the value `q`. -/
theorem eval_ofRat (q : ℚ) (ρ : Fin 1 → ℝ) : (ofRat q).eval ρ = q := by
  rw [ofRat]
  split_ifs with h
  · rw [Verified.Expr.eval]
    exact_mod_cast Rat.intCast_num_of_den_eq_one h
  · simpa using (Rat.cast_def (K := ℝ) q).symm

/-- The polynomial with the given coefficients, by Horner's rule. -/
def ofCoeffs : List ℚ → Verified.Expr (Fin 1)
  | [] => .nat 0
  | [c] => ofRat c
  | c :: l => .add (ofRat c) (.mul (.var 0) (ofCoeffs l))

/-- `ofCoeffs l` has the values of the polynomial `coeffEval l`. -/
theorem eval_ofCoeffs (l : List ℚ) (x : ℝ) : (ofCoeffs l).eval ![x] = coeffEval l x := by
  fun_induction ofCoeffs l with
  | case1 => simp
  | case2 c => simp [eval_ofRat]
  | case3 c l _ ih => simp [eval_ofRat, ih]

/-- The sum `∑ P_r (k) rᵏ` as an expression. -/
def ofGeoPoly : GeoPoly → Verified.Expr (Fin 1)
  | [] => .nat 0
  | [t] => .mul (ofCoeffs t.2) (.rpow (ofRat t.1) (.var 0))
  | t :: g => .add (.mul (ofCoeffs t.2) (.rpow (ofRat t.1) (.var 0))) (ofGeoPoly g)

/-- `ofGeoPoly g` has the values of `g`. -/
theorem eval_ofGeoPoly (g : GeoPoly) (n : ℕ) : (ofGeoPoly g).eval ![(n : ℝ)] = g.eval n := by
  fun_induction ofGeoPoly g with
  | case1 => simp
  | case2 t => simp [eval_ofCoeffs, eval_ofRat, mul_comm]
  | case3 t g _ ih => simp [eval_ofCoeffs, eval_ofRat, ih, mul_comm]

/-- Collect the powers: every subexpression that `geoPoly?` reads with a ratio other than `1`
becomes `∑ P_r (k) rᵏ`, so that `2 ^ k / 6 ^ k` inside a larger expression becomes `(1 / 3) ^ k`. -/
def collectPowers (f : Verified.Expr (Fin 1)) : Verified.Expr (Fin 1) :=
  match f.geoPoly?.filter (·.any (·.1 ≠ 1)) with
  | some g => ofGeoPoly g
  | none => match f with
    | .add a b => .add (collectPowers a) (collectPowers b)
    | .sub a b => .sub (collectPowers a) (collectPowers b)
    | .mul a b => .mul (collectPowers a) (collectPowers b)
    | .div a b => .div (collectPowers a) (collectPowers b)
    | .neg a => .neg (collectPowers a)
    | .pow a n => .pow (collectPowers a) n
    | f => f

/-- `collectPowers` keeps the values at the natural numbers. -/
theorem eval_collectPowers (f : Verified.Expr (Fin 1)) (n : ℕ) :
    (collectPowers f).eval ![(n : ℝ)] = f.eval ![(n : ℝ)] := by
  fun_induction collectPowers f with
  | case1 f g hg => rw [eval_ofGeoPoly, eval_geoPoly? (Option.filter_eq_some_iff.mp hg).1]
  | _ => simp [*]

/-- If collecting the powers of `f` gives `g`, then `f` and `g` agree at the natural numbers. -/
theorem eval_eq_of_collectPowers {f g : Verified.Expr (Fin 1)} (h : collectPowers f = g) (n : ℕ) :
    f.eval ![(n : ℝ)] = g.eval ![(n : ℝ)] := by
  rw [← h, eval_collectPowers]

/-- Whether `F` is a closed form of the sums of `f` from `a`: `F (n + 1) = F n + f (n + 1)` as
functions of `n`, and the first sum is right, `F 0 = f 0` for `a = 0` and `F (a - 1) = 0`
otherwise. -/
def sumCheck (f F : Verified.Expr (Fin 1)) (a : ℕ) : Bool :=
  match f.geoPoly?, F.geoPoly? with
  | some f, some F =>
      ((F.shift.add (F.scale (-1))).add (f.shift.scale (-1))).all (coeffAllZero ·.2) &&
        match a with
        | 0 => decide (F.evalRat 0 = f.evalRat 0)
        | b + 1 => decide (F.evalRat b = 0)
  | _, _ => false

/-- If `sumCheck f F a` holds, then `∑ k ∈ Finset.Icc a n, f k = F n` for every `n ≥ a - 1`. -/
theorem sum_Icc_eq_of_sumCheck {f F : Verified.Expr (Fin 1)} {a : ℕ}
    (h : sumCheck f F a = true) (n : ℕ) (hn : a ≤ n + 1) :
    ∑ k ∈ Icc a n, f.eval ![(k : ℝ)] = F.eval ![(n : ℝ)] := by
  rw [sumCheck] at h
  split at h
  case h_2 => simp at h
  case h_1 f' F' hf hF =>
  rw [Bool.and_eq_true] at h
  obtain ⟨hstep, hbase⟩ := h
  have zero (g : GeoPoly) (hg : g.all (coeffAllZero ·.2) = true) (n : ℕ) : g.eval n = 0 := by
    induction g with
    | nil => rfl
    | cons t g ih =>
      rw [List.all_cons, Bool.and_eq_true] at hg
      rw [GeoPoly.eval_cons, ih hg.2, Polynomial.coeffEval_eq_zero_of_coeffAllZero hg.1]
      simp
  have step (n : ℕ) : F'.eval (n + 1) = F'.eval n + f'.eval (n + 1) := by
    have := zero _ hstep n
    simp only [GeoPoly.eval_add, GeoPoly.eval_scale, GeoPoly.eval_shift] at this
    push_cast at this
    linear_combination this
  simp only [eval_geoPoly? hf, eval_geoPoly? hF]
  cases a with
  | zero =>
    induction n with
    | zero =>
      rw [decide_eq_true_eq] at hbase
      simp [GeoPoly.eval_eq_evalRat, hbase]
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih (by omega), step]
  | succ b =>
    induction n, (show b ≤ n by omega) using Nat.le_induction with
    | base =>
      rw [decide_eq_true_eq] at hbase
      rw [Icc_eq_empty (by omega), sum_empty, GeoPoly.eval_eq_evalRat, hbase, Rat.cast_zero]
    | succ n hbn ih => rw [sum_Icc_succ_top (by omega), ih (by omega), step]

/-- Whether the ratios of `f` and of `F - S` are below `1` in absolute value, so that `f` is
summable and `F` tends to `S`. -/
def tailCheck (f F : Verified.Expr (Fin 1)) (S : ℚ) : Bool :=
  match f.geoPoly?, F.geoPoly? with
  | some f, some F => f.decays && (F.add [(1, [-S])]).decays
  | _, _ => false

/-- If `F` is a closed form of the sums of `f` from `a` and `tailCheck f F S` holds, then the
series of `f` from `a` converges unconditionally with the sum `S`. -/
theorem hasSum_of_sumCheck {f F : Verified.Expr (Fin 1)} {a : ℕ} {S : ℚ}
    (h : (sumCheck f F a && tailCheck f F S) = true) :
    HasSum (fun k : ℕ ↦ f.eval ![((k + a : ℕ) : ℝ)]) S := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hsum, htail⟩ := h
  rw [tailCheck] at htail
  split at htail
  case h_2 => simp at htail
  case h_1 f' F' hf hF =>
  rw [Bool.and_eq_true] at htail
  have hs : Summable fun k : ℕ ↦ f.eval ![((k + a : ℕ) : ℝ)] := by
    simp only [eval_geoPoly? hf]
    exact (summable_nat_add_iff a).mpr (GeoPoly.summable_eval htail.1)
  have hF' : Tendsto (fun n ↦ F'.eval (n + a)) atTop (𝓝 (S : ℝ)) := by
    have h0 := (GeoPoly.summable_eval htail.2).tendsto_atTop_zero.comp (tendsto_add_atTop_nat a)
    have := h0.add_const (S : ℝ)
    rw [zero_add] at this
    refine this.congr fun n ↦ ?_
    simp [GeoPoly.eval_add]
  have partialSum (n : ℕ) :
      ∑ k ∈ range (n + 1), f.eval ![((k + a : ℕ) : ℝ)] = F'.eval (n + a) := by
    rw [← eval_geoPoly? hF, ← sum_Icc_eq_of_sumCheck hsum (n + a) (by omega),
      ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    exact sum_congr (by congr 1; omega) fun k _ ↦ by rw [add_comm]
  have hlim := (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr partialSum
  rw [← tendsto_nhds_unique hlim hF']
  exact hs.hasSum

/-! ### Numeral bounds -/

/-- The value of `f a` at the rational point `ρ` as a literal, when `a` has a rational value there
(`evalRat?`) and the elementary function `f` an exact one at it (`exactValue?`), such as `√4 = 2`
and `log 1 = 0`; otherwise `f a`. -/
def exactFunction {ι : Type*} (ρ : ι → ℚ) (f : Verified.Expr ι → Verified.Expr ι)
    (a : Verified.Expr ι) : Verified.Expr ι :=
  match (evalRat? ρ a).bind fun q ↦ exactValue? ρ (f (.rat q.num q.den)) with
  | some v => .rat v.num v.den
  | none => f a

/-- `exactFunction ρ f a` keeps the value of `f a` at the point `ρ`, when the value of `f a`
depends only on that of `a`. -/
theorem eval_exactFunction {ι : Type*} (ρ : ι → ℚ) {f : Verified.Expr ι → Verified.Expr ι}
    (hf : ∀ a b, a.eval (fun i ↦ (ρ i : ℝ)) = b.eval (fun i ↦ (ρ i : ℝ)) →
      (f a).eval (fun i ↦ (ρ i : ℝ)) = (f b).eval fun i ↦ (ρ i : ℝ)) (a : Verified.Expr ι) :
    (exactFunction ρ f a).eval (fun i ↦ (ρ i : ℝ)) = (f a).eval fun i ↦ (ρ i : ℝ) := by
  rw [exactFunction]
  split
  case h_2 => rfl
  case h_1 v h =>
  obtain ⟨q, hq, hv⟩ := Option.bind_eq_some_iff.mp h
  have hlit (r : ℚ) : (Verified.Expr.rat r.num r.den : Verified.Expr ι).eval (fun i ↦ (ρ i : ℝ)) =
      r := by simp [Rat.cast_def]
  rw [hlit, ← exactValue?_sound ρ _ _ hv]
  exact hf _ _ ((hlit q).trans (evalRat?_sound ρ hq).symm)

/-- `f` in the form that `evalRat?` evaluates at the rational point `ρ`: real powers whose exponent
has an integer value there as natural powers and their reciprocals, and elementary functions with an
exact value as literals (`exactFunction`). -/
def exactForm {ι : Type*} (ρ : ι → ℚ) : Verified.Expr ι → Verified.Expr ι
  | .add a b => .add (exactForm ρ a) (exactForm ρ b)
  | .sub a b => .sub (exactForm ρ a) (exactForm ρ b)
  | .mul a b => .mul (exactForm ρ a) (exactForm ρ b)
  | .div a b => .div (exactForm ρ a) (exactForm ρ b)
  | .neg a => .neg (exactForm ρ a)
  | .pow a n => .pow (exactForm ρ a) n
  | .rpow a b =>
      match evalRat? ρ (exactForm ρ b) with
      | some q =>
          if q.den = 1 then
            match q.num with
            | .ofNat n => .pow (exactForm ρ a) n
            | .negSucc n => .div (.nat 1) (.pow (exactForm ρ a) (n + 1))
          else .rpow a b
      | none => .rpow a b
  | .sin a => exactFunction ρ .sin (exactForm ρ a)
  | .cos a => exactFunction ρ .cos (exactForm ρ a)
  | .atan a => exactFunction ρ .atan (exactForm ρ a)
  | .asin a => exactFunction ρ .asin (exactForm ρ a)
  | .acos a => exactFunction ρ .acos (exactForm ρ a)
  | .exp a => exactFunction ρ .exp (exactForm ρ a)
  | .log a => exactFunction ρ .log (exactForm ρ a)
  | .sqrt a => exactFunction ρ .sqrt (exactForm ρ a)
  | expr => expr

/-- `exactForm ρ` keeps the value at the point `ρ`. -/
theorem eval_exactForm {ι : Type*} (ρ : ι → ℚ) (f : Verified.Expr ι) :
    (exactForm ρ f).eval (fun i ↦ (ρ i : ℝ)) = f.eval fun i ↦ (ρ i : ℝ) := by
  induction f with
  | rpow a b iha ihb =>
    rw [exactForm]
    split
    case h_2 => rfl
    case h_1 q hq =>
    split_ifs with hd
    · have hb := evalRat?_sound ρ hq
      rw [ihb, ← Rat.intCast_num_of_den_eq_one hd, Rat.cast_intCast] at hb
      simp only [Verified.Expr.eval, hb, Real.rpow_intCast]
      split
      case h_1 n hn => simp [hn, iha]
      case h_2 n hn => simp [hn, iha, zpow_negSucc]
    · rfl
  | sin a ih | cos a ih | atan a ih | asin a ih | acos a ih | exp a ih | log a ih | sqrt a ih =>
    rw [exactForm, eval_exactFunction ρ fun a b h ↦ by simp [h]]
    simp [ih]
  | _ => simp [exactForm, *]

/-- `f a + f (a + 1) + ⋯` with `n` terms, when each of them has an exact rational value. -/
def sumFrom? (f : Verified.Expr (Fin 1)) (a : ℕ) : ℕ → Option ℚ
  | 0 => some 0
  | n + 1 => do
      let total ← sumFrom? f a n
      let point : Fin 1 → ℚ := fun _ ↦ ((a + n : ℕ) : ℚ)
      let value ← evalRat? point (exactForm point f)
      some (total + value)

/-- If the `b + 1 - a` values of `f` from `a` add up to `v`, then
`∑ k ∈ Finset.Icc a b, f k = v`. -/
theorem sum_Icc_eq_of_sumFrom? {f : Verified.Expr (Fin 1)} {a b : ℕ} {v : ℚ}
    (h : sumFrom? f a (b + 1 - a) = some v) :
    ∑ k ∈ Icc a b, f.eval ![(k : ℝ)] = v := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  generalize b + 1 - a = m at h ⊢
  induction m generalizing v with
  | zero =>
    simp only [sumFrom?, Option.some.injEq] at h
    simp [← h]
  | succ n ih =>
    simp only [sumFrom?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨total, ht, value, hv, rfl⟩ := h
    have := evalRat?_sound _ hv
    rw [eval_exactForm] at this
    rw [sum_range_succ, ih ht, Rat.cast_add, ← this]
    congr 2
    funext i
    fin_cases i
    simp

end Verified.Expr

end CAS
