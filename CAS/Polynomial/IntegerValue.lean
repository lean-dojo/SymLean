/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.CoefficientEval
public import CAS.Polynomial.PointIdentity
public import FloatLib.Numerics.Kernel.ZProof

/-!
# Integer polynomials by one value and a bound

A polynomial `P` with integer coefficients is `0` when it is `0` at an integer `x` that is larger
than the sum of the absolute values of its coefficients. `Sized` carries the two numbers of this
test, the value `P(x)` and a bound of the sum, through sums and products. So an identity between
polynomials of a high degree, which are given by coefficients in a basis of products of linear
factors, is checked without expanding them. The operations are those of `FloatLib` for integers in
the kernel (`FloatLib.Numerics.Kernel.Z`).

`CAS.Polynomial.vanishesAt` is the same test for a polynomial in several variables that is given by
an expression.

## Main definitions

* `Sized`: the value and the bound, with `Sized.const`, `Sized.var`, `Sized.add`, `Sized.sub`,
  `Sized.mul`.
* `Sized.Represents`: the numbers belong to an integer polynomial with the given real function.
* `hornerInt`, `Sized.horner`: Horner's rule for a list of integer coefficients.
* `risingHorner`, `risingInt`, `Sized.rising`: sums of multiples of products
  `∏ (y + i d)`.

## Main results

* `Sized.Represents.eq_zero`: the test.
-/

@[expose] public section

namespace CAS.Polynomial

open FloatLib.Numerics.Kernel

/-! ## Two bases -/

/-- The value of the polynomial with the given integer coefficients, lowest degree first. -/
def hornerInt (l : List ℤ) (x : ℤ) : ℤ := l.foldr (fun c sum ↦ Z.add c (Z.mul x sum)) 0

/-- The integer `hornerInt l x` is the value at `x` of the polynomial with the coefficients `l`. -/
theorem cast_hornerInt (l : List ℤ) (x : ℤ) :
    ((hornerInt l x : ℤ) : ℝ) = coeffEval (l.map Int.cast) x := by
  induction l with
  | nil => simp [hornerInt]
  | cons c l ih =>
    rw [hornerInt, List.foldr_cons, ← hornerInt, List.map_cons, coeffEval_cons, ← ih]
    simp [Z.add_eq, Z.mul_eq]

/-- The value of `(⋯ (v y + c₀) (y + d) + c₁) ⋯` for the coefficients `cs = [c₀, c₁, …]`. -/
def risingHorner {R : Type*} [Semiring R] (d : R) : List R → R → R → R
  | [], v, _ => v
  | c :: cs, v, y => risingHorner d cs (v * y + c) (y + d)

/-- `risingHorner` for integers in the kernel. -/
def risingInt (d : ℤ) : List ℤ → ℤ → ℤ → ℤ
  | [], v, _ => v
  | c :: cs, v, y => risingInt d cs (Z.add (Z.mul v y) c) (Z.add y d)

/-- The integer `risingInt d cs v y` is the value of `risingHorner` at the same numbers. -/
theorem cast_risingInt (d : ℤ) (cs : List ℤ) (v y : ℤ) : ((risingInt d cs v y : ℤ) : ℝ) =
    risingHorner (d : ℝ) (cs.map (Int.cast : ℤ → ℝ)) (v : ℝ) (y : ℝ) := by
  induction cs generalizing v y with
  | nil => rfl
  | cons c cs ih => simp [risingHorner, risingInt, ih, Z.add_eq, Z.mul_eq]

/-- Without coefficients this is a product of the numbers `y + i d`. -/
theorem risingHorner_replicate {R : Type*} [CommSemiring R] (d : R) (M : ℕ) (v y : R) :
    risingHorner d (List.replicate M 0) v y = v * ∏ i ∈ Finset.range M, (y + i * d) := by
  induction M generalizing v y with
  | zero => simp [risingHorner]
  | succ M ih =>
    rw [List.replicate_succ, risingHorner, ih, Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ]
    rw [mul_comm (∏ _ ∈ _, _), ← mul_assoc]
    congr 2
    funext i
    ring

/-- `risingHorner` at a linear form `u x + s` as a polynomial in `x`. -/
theorem exists_polynomial_risingHorner (d u : ℝ) (cs : List ℝ) (P : Polynomial ℝ) (s : ℝ) {n : ℕ}
    (hP : P.natDegree ≤ n) : ∃ Q : Polynomial ℝ, Q.natDegree ≤ n + cs.length ∧
      ∀ x : ℝ, risingHorner d cs (P.eval x) (u * x + s) = Q.eval x := by
  induction cs generalizing P s n with
  | nil => exact ⟨P, by simpa using hP, fun x ↦ rfl⟩
  | cons c cs ih =>
    obtain ⟨Q, hQ, value⟩ := ih (P * (.C u * .X + .C s) + .C c) (s + d) (n := n + 1)
      ((Polynomial.natDegree_add_C).trans_le (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hP Polynomial.natDegree_linear_le)))
    refine ⟨Q, by rw [List.length_cons]; omega, fun x ↦ ?_⟩
    rw [risingHorner, ← value]
    simp [add_assoc]

/-! ## The test -/

/-- The value of an integer polynomial at an integer `x`, and a bound of the sum of the absolute
values of its coefficients. -/
structure Sized where
  /-- The value. -/
  value : ℤ
  /-- The bound. -/
  bound : ℤ

namespace Sized

/-- The constant `c`. -/
def const (c : ℤ) : Sized := ⟨c, .ofNat (Z.natAbs c)⟩

/-- The variable. -/
def var (x : ℤ) : Sized := ⟨x, 1⟩

/-- The sum. -/
def add (a b : Sized) : Sized := ⟨Z.add a.value b.value, Z.add a.bound b.bound⟩

/-- The difference. -/
def sub (a b : Sized) : Sized := ⟨Z.sub a.value b.value, Z.add a.bound b.bound⟩

/-- The product. -/
def mul (a b : Sized) : Sized := ⟨Z.mul a.value b.value, Z.mul a.bound b.bound⟩

/-- `hornerInt` at a polynomial. -/
def horner (l : List ℤ) (y : Sized) : Sized :=
  l.foldr (fun c sum ↦ add (const c) (mul y sum)) (const 0)

/-- `risingInt` for polynomials. -/
def rising (d : ℤ) : List ℤ → Sized → Sized → Sized
  | [], v, _ => v
  | c :: cs, v, y => rising d cs (add (mul v y) (const c)) (add y (const d))

/-- The numbers belong to an integer polynomial with the values `f`. -/
def Represents (x : ℤ) (a : Sized) (f : ℝ → ℝ) : Prop :=
  ∃ P A : MvPolynomial (Fin 1) ℤ, Majorizes A P ∧ MvPolynomial.eval (fun _ ↦ x) P = a.value ∧
    MvPolynomial.eval (fun _ ↦ 1) A = a.bound ∧ ∀ r : ℝ, MvPolynomial.aeval (fun _ ↦ r) P = f r

namespace Represents

variable {x : ℤ} {a b v y : Sized} {f g h : ℝ → ℝ}

/-- A constant represents the constant function. -/
theorem const (c : ℤ) : Represents x (.const c) fun _ ↦ c :=
  ⟨.C c, .C |c|, .C c, by simp [Sized.const], by simp [Sized.const, Z.natAbs_eq], by simp⟩

/-- The variable represents the identity function. -/
theorem var : Represents x (.var x) fun r ↦ r :=
  ⟨.X 0, .X 0, .X 0, by simp [Sized.var], by simp [Sized.var], by simp⟩

/-- The sum represents the sum of the functions. -/
theorem add (ha : Represents x a f) (hb : Represents x b g) :
    Represents x (a.add b) fun r ↦ f r + g r := by
  obtain ⟨P, A, hA, hP, hA1, hf⟩ := ha
  obtain ⟨Q, B, hB, hQ, hB1, hg⟩ := hb
  exact ⟨P + Q, A + B, hA.add hB, by simp [Sized.add, hP, hQ, Z.add_eq],
    by simp [Sized.add, hA1, hB1, Z.add_eq],
    fun r ↦ by simp [hf, hg]⟩

/-- The difference represents the difference of the functions. -/
theorem sub (ha : Represents x a f) (hb : Represents x b g) :
    Represents x (a.sub b) fun r ↦ f r - g r := by
  obtain ⟨P, A, hA, hP, hA1, hf⟩ := ha
  obtain ⟨Q, B, hB, hQ, hB1, hg⟩ := hb
  exact ⟨P + -Q, A + B, hA.add hB.neg, by simp [Sized.sub, hP, hQ, Z.sub_eq, sub_eq_add_neg],
    by simp [Sized.sub, hA1, hB1, Z.add_eq], fun r ↦ by simp [hf, hg, sub_eq_add_neg]⟩

/-- The product represents the product of the functions. -/
theorem mul (ha : Represents x a f) (hb : Represents x b g) :
    Represents x (a.mul b) fun r ↦ f r * g r := by
  obtain ⟨P, A, hA, hP, hA1, hf⟩ := ha
  obtain ⟨Q, B, hB, hQ, hB1, hg⟩ := hb
  exact ⟨P * Q, A * B, hA.mul hB, by simp [Sized.mul, hP, hQ, Z.mul_eq],
    by simp [Sized.mul, hA1, hB1, Z.mul_eq],
    fun r ↦ by simp [hf, hg]⟩

/-- The polynomial with the coefficients `l` at `y` represents that polynomial at the function of
`y`. -/
theorem horner (l : List ℤ) (hy : Represents x y g) :
    Represents x (.horner l y) fun r ↦ coeffEval (l.map Int.cast) (g r) := by
  induction l with
  | nil => simpa [Sized.horner] using const (x := x) 0
  | cons c l ih => simpa [Sized.horner] using (const c).add (hy.mul ih)

/-- `Sized.rising` represents `risingHorner` at the functions of `v` and `y`. -/
theorem rising (d : ℤ) (cs : List ℤ) (hv : Represents x v f) (hy : Represents x y g) :
    Represents x (.rising d cs v y) fun r ↦ risingHorner (d : ℝ) (cs.map Int.cast) (f r) (g r) := by
  induction cs generalizing v y f g with
  | nil => exact hv
  | cons c cs ih =>
    simpa [risingHorner, Sized.rising] using ih ((hv.mul hy).add (const c)) (hy.add (const d))

/-- A polynomial is `0` when it is `0` at an integer above the bound of its coefficients. -/
theorem eq_zero (h : Represents x a f) (zero : a.value = 0) (large : a.bound < x) (r : ℝ) :
    f r = 0 := by
  obtain ⟨P, A, hA, hP, hA1, hf⟩ := h
  have := eq_zero_of_eval_eq_zero hA (fun _ ↦ x) (fun j ↦ by
    simpa [Subsingleton.elim _ j, hA1] using large) (hP.trans zero)
  rw [← hf, this, map_zero]

end Represents

end Sized

end CAS.Polynomial
