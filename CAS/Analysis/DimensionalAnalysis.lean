/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Expr.RationalEvaluation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fin.VecNotation

/-!
# Dimensional analysis

The value of a physical quantity depends on the units. When the units of the base dimensions (mass,
length, time, …) change, so that the numbers for the base quantities are multiplied by positive
factors `u`, the number for a quantity of the dimension `M * L / T ^ 2` is multiplied by the same
monomial in `u`. A law `F = f (ρ, v, d, μ)` between quantities holds in all units exactly when `f`
is equivariant under these changes. Buckingham's theorem describes all such functions: they are a
monomial of the right dimension times an arbitrary function of the independent dimensionless
monomials.

The theorems hold for any number of quantities and base dimensions, with rational exponents. The
quantities are positive, except those that are marked `free`, which may be any real number. A
quantity that is an angle, a charge or a component of a velocity is of this kind. The free
quantities occur in monomials only with natural exponents.

The dimensionless groups come with a certificate, rational matrices with a few identities, that
Lean checks by a computation. Nothing is assumed about how they were found, so the theorems also
apply to groups that the user chose.

## Main definitions

* `monomial`: `∏ qᵢ ^ eᵢ` with rational exponents.
* `exponents?`: reads an expression as a monomial.
* `Quantities`, `Quantities.rescale`: quantities with their dimensions, and their values in other
  units.
* `Groups`, `Law`: dimensionless groups, and a dependent quantity, with the certificates
  `Groups.check` and `Law.check`.

## Main results

* `Groups.invariant_iff`: a function of the quantities does not depend on the units exactly when it
  is a function of the dimensionless groups.
* `Law.equivariant_iff`: a quantity changes with the units as its dimension says exactly when it is
  the monomial `factor` times a function of the groups. `Law.eq_of_equivariant` gives this function.
* `Groups.values_representative`: the groups take all positive values together.
* `Quantities.eq_zero_of_excludes`: a quantity whose dimension is not a product of powers of those
  of the quantities it depends on is `0`.

## References

* Edgar Buckingham, "On physically similar systems; illustrations of the use of dimensional
  equations", *Physical Review* 4 (1914), no. 4, pp. 345-376,
  <https://doi.org/10.1103/PhysRev.4.345>.
-/

@[expose] public section

namespace CAS.Analysis.Dimension

open CAS.Verified

variable {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]

/-! ## Monomials with rational exponents -/

/-- The monomial `∏ qᵢ ^ eᵢ`. -/
noncomputable def monomial (e : ι → ℚ) (q : ι → ℝ) : ℝ := ∏ i, q i ^ (e i : ℝ)

/-- The variables that are not `free` are positive. -/
def Domain (free : ι → Bool) (q : ι → ℝ) : Prop := ∀ i, free i = false → 0 < q i

/-- Whether a rational number is a natural number. -/
def isNat (r : ℚ) : Bool := r.den = 1 ∧ 0 ≤ r.num

/-- The exponents of the `free` variables are natural numbers, so the rules for powers hold at
every real value of these variables. -/
def Admissible (free : ι → Bool) (e : ι → ℚ) : Prop := ∀ i, free i = true → isNat (e i) = true

omit [Fintype ι] in
/-- `isNat` finds the natural number. -/
theorem exists_of_isNat {r : ℚ} (h : isNat r = true) : ∃ n : ℕ, r = n := by
  simp only [isNat, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨r.num.toNat, ?_⟩
  conv_lhs => rw [← Rat.num_div_den r, h.1]
  have : ((r.num.toNat : ℤ) : ℚ) = r.num := by rw [Int.toNat_of_nonneg h.2]
  rw [Nat.cast_one, div_one, ← this, Int.cast_natCast]

omit [Fintype ι] in
/-- A natural number passes `isNat`. -/
theorem isNat_natCast (n : ℕ) : isNat n = true := by simp [isNat]

variable {free : ι → Bool} {q : ι → ℝ} {a b : ι → ℚ}

omit [Fintype ι] in
/-- The exponents of a product of two admissible monomials are admissible. -/
theorem Admissible.add (ha : Admissible free a) (hb : Admissible free b) :
    Admissible free (fun i ↦ a i + b i) := fun i hi ↦ by
  obtain ⟨m, hm⟩ := exists_of_isNat (ha i hi)
  obtain ⟨n, hn⟩ := exists_of_isNat (hb i hi)
  simpa [hm, hn] using isNat_natCast (m + n)

/-- A product of monomials: the exponents are added. -/
theorem monomial_add (hq : Domain free q) (ha : Admissible free a) (hb : Admissible free b) :
    monomial (fun i ↦ a i + b i) q = monomial a q * monomial b q := by
  rw [monomial, monomial, monomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hi : free i with
  | false => rw [Rat.cast_add, Real.rpow_add (hq i hi)]
  | true =>
    obtain ⟨m, hm⟩ := exists_of_isNat (ha i hi)
    obtain ⟨n, hn⟩ := exists_of_isNat (hb i hi)
    simp only [hm, hn, ← Nat.cast_add, Rat.cast_natCast, Real.rpow_natCast, pow_add]

/-- The monomial with exponents `0`. -/
theorem monomial_zero : monomial (fun _ ↦ 0) q = 1 := by simp [monomial]

/-- The variable `i`. -/
theorem monomial_single [DecidableEq ι] (i : ι) :
    monomial (fun j ↦ if j = i then 1 else 0) q = q i := by
  rw [monomial, Finset.prod_eq_single i] <;> simp +contextual

/-- A power of a monomial multiplies its exponents. Either the monomial has no free variable or the
exponent is a natural number. -/
theorem monomial_rpow (hq : Domain free q) (ha : Admissible free a) {r : ℚ}
    (hr : (∀ i, free i = true → a i = 0) ∨ isNat r = true) :
    monomial a q ^ (r : ℝ) = monomial (fun i ↦ r * a i) q := by
  rcases hr with h | h
  · rw [monomial, monomial, ← Real.finsetProd_rpow]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hi : free i with
      | false => rw [Rat.cast_mul, mul_comm, Real.rpow_mul (hq i hi).le]
      | true => simp [h i hi]
    · intro i _
      cases hi : free i with
      | false => exact Real.rpow_nonneg (hq i hi).le _
      | true => simp [h i hi]
  · obtain ⟨n, rfl⟩ := exists_of_isNat h
    rw [Rat.cast_natCast, Real.rpow_natCast, monomial, monomial, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hi : free i with
    | false => rw [Rat.cast_mul, Rat.cast_natCast, mul_comm, Real.rpow_mul (hq i hi).le,
        Real.rpow_natCast]
    | true =>
      obtain ⟨m, hm⟩ := exists_of_isNat (ha i hi)
      simp only [hm, ← Nat.cast_mul, Rat.cast_natCast, Real.rpow_natCast, mul_comm n, pow_mul]

omit [Fintype ι] in
/-- The exponents of a power are admissible in the two cases of `monomial_rpow`. -/
theorem Admissible.smul (ha : Admissible free a) {r : ℚ}
    (hr : (∀ i, free i = true → a i = 0) ∨ isNat r = true) :
    Admissible free (fun i ↦ r * a i) := fun i hi ↦ by
  rcases hr with h | h
  · simpa [h i hi] using isNat_natCast 0
  · obtain ⟨m, hm⟩ := exists_of_isNat (ha i hi)
    obtain ⟨n, rfl⟩ := exists_of_isNat h
    simpa [hm] using isNat_natCast (n * m)

omit [Fintype ι] [Fintype κ] in
/-- The exponents of a product of admissible monomials are admissible. -/
theorem Admissible.sum {v : κ → ι → ℚ} (hv : ∀ l, Admissible free (v l)) (s : Finset κ) :
    Admissible free (fun i ↦ ∑ l ∈ s, v l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun i _ ↦ by simpa using isNat_natCast 0
  | insert l s hl ih => simpa only [Finset.sum_insert hl] using (hv l).add ih

/-- The product of several monomials. -/
theorem monomial_sum (hq : Domain free q) {v : κ → ι → ℚ} (hv : ∀ l, Admissible free (v l)) :
    monomial (fun i ↦ ∑ l, v l i) q = ∏ l, monomial (v l) q := by
  classical
  suffices ∀ s : Finset κ, monomial (fun i ↦ ∑ l ∈ s, v l i) q = ∏ l ∈ s, monomial (v l) q from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl, Finset.prod_insert hl, ← ih]
    exact monomial_add hq (hv l) (.sum hv s)

/-- A monomial in monomials: its exponents are the product of the matrices of exponents. -/
theorem monomial_comp (hq : Domain free q) {p : κ → ι → ℚ} (hp : ∀ l, Admissible free (p l))
    {s : κ → ℚ} (hs : ∀ l, (∀ i, free i = true → p l i = 0) ∨ isNat (s l) = true) :
    monomial s (fun l ↦ monomial (p l) q) = monomial (fun i ↦ ∑ l, s l * p l i) q := by
  rw [monomial_sum hq fun l ↦ (hp l).smul (hs l), monomial]
  exact Finset.prod_congr rfl fun l _ ↦ monomial_rpow hq (hp l) (hs l)

/-- A monomial at a product: positive factors `s` of the variables come out, also from free
variables. -/
theorem monomial_mul (ha : Admissible free a) (hq : Domain free q) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) :
    monomial a (fun i ↦ s i * q i) = monomial a s * monomial a q := by
  rw [monomial, monomial, monomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hi : free i with
  | false => exact Real.mul_rpow (hs i).le (hq i hi).le
  | true =>
    obtain ⟨m, hm⟩ := exists_of_isNat (ha i hi)
    simp only [hm, Rat.cast_natCast, Real.rpow_natCast, mul_pow]

/-- A monomial without free variables is positive. -/
theorem monomial_pos (hq : Domain free q) (ha : ∀ i, free i = true → a i = 0) :
    0 < monomial a q := Finset.prod_pos fun i _ ↦ by
  cases hi : free i with
  | false => exact Real.rpow_pos_of_pos (hq i hi) _
  | true => simp [ha i hi]

/-! The domain of a vector literal, entry by entry. -/

/-- The empty vector. -/
theorem domain_nil {free : Fin 0 → Bool} {q : Fin 0 → ℝ} : Domain free q := fun i ↦ i.elim0

/-- A positive first entry. -/
theorem domain_cons {n : ℕ} {free : Fin n → Bool} {q : Fin n → ℝ} {x : ℝ} (hx : 0 < x)
    (hq : Domain free q) : Domain (Matrix.vecCons false free) (Matrix.vecCons x q) :=
  Fin.cases (fun _ ↦ hx) hq

/-- A first entry that is free: nothing has to be shown about it. -/
theorem domain_cons_free {n : ℕ} {free : Fin n → Bool} {q : Fin n → ℝ} {x : ℝ}
    (hq : Domain free q) : Domain (Matrix.vecCons true free) (Matrix.vecCons x q) :=
  Fin.cases nofun hq

/-- The empty vector has positive entries. -/
theorem positive_nil {u : Fin 0 → ℝ} : ∀ b, 0 < u b := fun b ↦ b.elim0

/-- A vector of positive entries, one more entry. -/
theorem positive_cons {n : ℕ} {u : Fin n → ℝ} {x : ℝ} (hx : 0 < x) (hu : ∀ b, 0 < u b) :
    ∀ b, 0 < Matrix.vecCons x u b :=
  Fin.cases hx hu

/-! ## Reading an expression as a monomial -/

/-- The exponents of the power `r` of a monomial, when `monomial_rpow` applies. -/
def power? {n : ℕ} (free : Fin n → Bool) (r : ℚ) (a : Fin n → ℚ) : Option (Fin n → ℚ) :=
  if (∀ i, free i = true → a i = 0) ∨ isNat r = true then some fun i ↦ r * a i else none

/-- The exponents of an expression that is a product of powers of its variables. A `free` variable
occurs only with natural exponents. -/
def exponents? {n : ℕ} (free : Fin n → Bool) : Expr (Fin n) → Option (Fin n → ℚ)
  | .nat k => if k = 1 then some fun _ ↦ 0 else none
  | .var i => some fun j ↦ if j = i then 1 else 0
  | .mul a b => (exponents? free a).bind fun x ↦ (exponents? free b).map fun y i ↦ x i + y i
  | .div a b => (exponents? free a).bind fun x ↦
      ((exponents? free b).bind (power? free (-1))).map fun y i ↦ x i + y i
  | .pow a k => (exponents? free a).bind (power? free k)
  | .sqrt a => (exponents? free a).bind (power? free (1 / 2))
  | .rpow a b => (exponents? free a).bind fun x ↦ b.constant?.bind fun r ↦ power? free r x
  | _ => none

/-- What `exponents?` finds: the expression is the monomial, wherever the variables that are not
free are positive. -/
theorem exponents?_sound {n : ℕ} {free : Fin n → Bool} {expr : Expr (Fin n)} {a : Fin n → ℚ}
    (h : exponents? free expr = some a) :
    Admissible free a ∧ ∀ q, Domain free q → expr.eval q = monomial a q := by
  have powered {x y : Fin n → ℚ} {r : ℚ} (hx : Admissible free x) (hy : power? free r x = some y) :
      Admissible free y ∧ ∀ q, Domain free q → monomial y q = monomial x q ^ (r : ℝ) := by
    obtain ⟨hr, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp hy
    exact ⟨hx.smul hr, fun q hq ↦ (monomial_rpow hq hx hr).symm⟩
  induction expr generalizing a with
  | nat k =>
    obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.mp h
    exact ⟨fun _ _ ↦ isNat_natCast 0, fun q _ ↦ by simp [monomial_zero]⟩
  | var i =>
    cases Option.some.inj h
    refine ⟨fun j _ ↦ ?_, fun q _ ↦ by simp [monomial_single]⟩
    dsimp only
    split_ifs
    exacts [isNat_natCast 1, isNat_natCast 0]
  | mul x y ihx ihy =>
    simp only [exponents?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, c, hc, rfl⟩ := h
    exact ⟨(ihx hb).1.add (ihy hc).1, fun q hq ↦ by
      rw [monomial_add hq (ihx hb).1 (ihy hc).1, Expr.eval, (ihx hb).2 q hq, (ihy hc).2 q hq]⟩
  | div x y ihx ihy =>
    simp only [exponents?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, c', ⟨c, hc, hcc⟩, rfl⟩ := h
    obtain ⟨hc', value⟩ := powered (ihy hc).1 hcc
    exact ⟨(ihx hb).1.add hc', fun q hq ↦ by
      rw [monomial_add hq (ihx hb).1 hc', Expr.eval, (ihx hb).2 q hq, (ihy hc).2 q hq,
        value q hq, Rat.cast_neg, Rat.cast_one, Real.rpow_neg_one, div_eq_mul_inv]⟩
  | pow x k ih =>
    obtain ⟨b, hb, hbb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha, value⟩ := powered (ih hb).1 hbb
    exact ⟨ha, fun q hq ↦ by
      rw [value q hq, Rat.cast_natCast, Real.rpow_natCast, Expr.eval, (ih hb).2 q hq]⟩
  | sqrt x ih =>
    obtain ⟨b, hb, hbb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha, value⟩ := powered (ih hb).1 hbb
    exact ⟨ha, fun q hq ↦ by
      rw [value q hq, Expr.eval, (ih hb).2 q hq, Real.sqrt_eq_rpow]
      norm_num⟩
  | rpow x y ih _ =>
    obtain ⟨b, hb, hbb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, hbb⟩ := Option.bind_eq_some_iff.mp hbb
    obtain ⟨ha, value⟩ := powered (ih hb).1 hbb
    exact ⟨ha, fun q hq ↦ by
      rw [value q hq, Expr.eval, (ih hb).2 q hq, Expr.eval_eq_of_constant? hr]⟩
  | _ => simp [exponents?] at h

/-- The exponents that `exponents?` finds, and `0` when it finds none. -/
def exponents {n : ℕ} (free : Fin n → Bool) (expr : Expr (Fin n)) : Fin n → ℚ :=
  (exponents? free expr).getD fun _ ↦ 0

/-- Whether an expression is a monomial. -/
def isMonomial {n : ℕ} (free : Fin n → Bool) (expr : Expr (Fin n)) : Bool :=
  (exponents? free expr).isSome

/-- A monomial that `isMonomial` accepts has admissible exponents. -/
theorem admissible_exponents {n : ℕ} {free : Fin n → Bool} {expr : Expr (Fin n)}
    (h : isMonomial free expr = true) : Admissible free (exponents free expr) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [exponents, ha]
  exact (exponents?_sound ha).1

/-- The value of an expression that `isMonomial` accepts, on the domain. -/
theorem eval_eq_monomial {n : ℕ} {free : Fin n → Bool} {expr : Expr (Fin n)}
    (h : isMonomial free expr = true) {q : Fin n → ℝ} (hq : Domain free q) :
    expr.eval q = monomial (exponents free expr) q := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [exponents, ha]
  exact (exponents?_sound ha).2 q hq

/-! ## Changes of units -/

/-- No variable is free: all are positive. -/
abbrev allPositive {n : ℕ} : Fin n → Bool := fun _ ↦ false

/-- The dimensions of `n` quantities in `m` base dimensions. -/
structure Quantities (n m : ℕ) where
  /-- The quantities that may be any real number. The others are positive. -/
  free : Fin n → Bool
  /-- The dimension of each quantity, a monomial in the base dimensions. -/
  dimensions : Fin n → Expr (Fin m)

namespace Quantities

variable {n m : ℕ} (Q : Quantities n m)

/-- The values of the quantities `q` in other units, when the numbers `u` are the factors by which
the values of the base quantities change. -/
noncomputable def rescale (u : Fin m → ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (Q.dimensions j).eval u * q j

/-- The exponents of the dimension of the quantity `j`. -/
def exponent (j : Fin n) : Fin m → ℚ := exponents allPositive (Q.dimensions j)

/-- Whether every dimension is a monomial. -/
def valid : Bool := ∀ j, isMonomial allPositive (Q.dimensions j) = true

variable {Q}

/-- The values in other units, with the dimensions as exponents. -/
theorem rescale_eq (h : Q.valid = true) {u : Fin m → ℝ} (hu : ∀ b, 0 < u b) (q : Fin n → ℝ) :
    Q.rescale u q = fun j ↦ monomial (Q.exponent j) u * q j := by
  funext j
  rw [rescale, eval_eq_monomial (of_decide_eq_true h j) fun b _ ↦ hu b, exponent]

/-- The factor by which a value changes is positive. -/
theorem monomial_exponent_pos {u : Fin m → ℝ} (hu : ∀ b, 0 < u b) (j : Fin n) :
    0 < monomial (Q.exponent j) u :=
  monomial_pos (free := allPositive) (fun b _ ↦ hu b) (by simp)

/-- A change of units keeps positive quantities positive. -/
theorem domain_rescale (h : Q.valid = true) {u : Fin m → ℝ} (hu : ∀ b, 0 < u b) {q : Fin n → ℝ}
    (hq : Domain Q.free q) : Domain Q.free (Q.rescale u q) := fun j hj ↦ by
  rw [rescale_eq h hu]
  exact mul_pos (monomial_exponent_pos hu j) (hq j hj)

/-- A monomial in the quantities changes by the monomial of its dimension. -/
theorem eval_rescale (h : Q.valid = true) {u : Fin m → ℝ} (hu : ∀ b, 0 < u b) {q : Fin n → ℝ}
    (hq : Domain Q.free q) {expr : Expr (Fin n)} (he : isMonomial Q.free expr = true)
    {d : Fin m → ℚ} (hd : ∀ b, ∑ j, exponents Q.free expr j * Q.exponent j b = d b) :
    expr.eval (Q.rescale u q) = monomial d u * expr.eval q := by
  rw [eval_eq_monomial he (domain_rescale h hu hq), eval_eq_monomial he hq, rescale_eq h hu,
    monomial_mul (admissible_exponents he) hq (monomial_exponent_pos hu),
    monomial_comp (free := allPositive) (fun b _ ↦ hu b) (by simp [Admissible]) (by simp)]
  simp only [hd]

end Quantities

/-! ## Buckingham's theorem -/

/-- Dimensionless groups of the quantities `Q`, with the data that prove that there are no others.
-/
structure Groups (n m k : ℕ) extends Quantities n m where
  /-- The dimensionless groups, monomials in the quantities. -/
  groups : Fin k → Expr (Fin n)
  /-- Exponents of factors for the units, monomials in the quantities without free ones, that bring
  the quantities to the values `normal`. -/
  scales : Fin m → Fin n → ℚ
  /-- The values of the quantities in these units, monomials in the groups. -/
  normal : Fin n → Expr (Fin k)

namespace Groups

variable {n m k : ℕ} (G : Groups n m k)

/-- The groups that may be any real number. -/
def freeGroup (l : Fin k) : Bool :=
  !decide (∀ i, G.free i = true → exponents G.free (G.groups l) i = 0)

/-- The values of the groups. -/
noncomputable def values (q : Fin n → ℝ) : Fin k → ℝ := fun l ↦ (G.groups l).eval q

/-- The values of the quantities in the units that belong to the values `x` of the groups. -/
noncomputable def representative (x : Fin k → ℝ) : Fin n → ℝ := fun j ↦ (G.normal j).eval x

/-- The check that the groups are dimensionless and determine the quantities up to units. -/
def check : Bool :=
  G.valid &&
  decide (∀ l, isMonomial G.free (G.groups l) = true) &&
  decide (∀ j, isMonomial G.freeGroup (G.normal j) = true) &&
  decide (∀ b i, G.free i = true → G.scales b i = 0) &&
  decide (∀ l b, ∑ i, exponents G.free (G.groups l) i * G.exponent i b = 0) &&
  decide (∀ j i, ∑ l, exponents G.freeGroup (G.normal j) l * exponents G.free (G.groups l) i =
    (if i = j then 1 else 0) + ∑ b, G.exponent j b * G.scales b i)

/-- The parts of `check`. -/
structure Correct : Prop where
  valid : G.valid = true
  groups : ∀ l, isMonomial G.free (G.groups l) = true
  normal : ∀ j, isMonomial G.freeGroup (G.normal j) = true
  scales : ∀ b i, G.free i = true → G.scales b i = 0
  dimensionless : ∀ l b, ∑ i, exponents G.free (G.groups l) i * G.exponent i b = 0
  complete : ∀ j i, ∑ l, exponents G.freeGroup (G.normal j) l * exponents G.free (G.groups l) i =
    (if i = j then 1 else 0) + ∑ b, G.exponent j b * G.scales b i

variable {G} {q : Fin n → ℝ}

/-- `check` proves its parts. -/
theorem correct (h : G.check = true) : G.Correct := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

namespace Correct

/-- The groups as monomials with their exponents. -/
theorem values_eq (h : G.Correct) (hq : Domain G.free q) :
    G.values q = fun l ↦ monomial (exponents G.free (G.groups l)) q :=
  funext fun l ↦ eval_eq_monomial (h.groups l) hq

/-- What makes the powers of the groups in `monomial_comp` legitimate. -/
theorem compatible {s : Fin k → ℚ} (hs : Admissible G.freeGroup s) (l : Fin k) :
    (∀ i, G.free i = true → exponents G.free (G.groups l) i = 0) ∨ isNat (s l) = true := by
  cases hl : G.freeGroup l with
  | true => exact .inr (hs l hl)
  | false => exact .inl (by simpa [freeGroup] using hl)

/-- A group without free quantities is positive. -/
theorem domain_values (h : G.Correct) (hq : Domain G.free q) :
    Domain G.freeGroup (G.values q) := fun l hl ↦ by
  rw [h.values_eq hq]
  exact monomial_pos hq (by simpa [freeGroup] using hl)

/-- A monomial in the groups as a monomial in the quantities. -/
theorem eval_values (h : G.Correct) (hq : Domain G.free q) {expr : Expr (Fin k)}
    (he : isMonomial G.freeGroup expr = true) :
    expr.eval (G.values q) = monomial (fun i ↦ ∑ l, exponents G.freeGroup expr l *
      exponents G.free (G.groups l) i) q := by
  rw [eval_eq_monomial he (h.domain_values hq), h.values_eq hq,
    monomial_comp hq (fun l ↦ admissible_exponents (h.groups l))
      (compatible (admissible_exponents he))]

/-- The factors of the units at `q`. -/
theorem scale_pos (h : G.Correct) (hq : Domain G.free q) (b : Fin m) :
    0 < monomial (G.scales b) q := monomial_pos hq (h.scales b)

/-- A monomial in the factors of the units as a monomial in the quantities. -/
theorem monomial_scale (h : G.Correct) (hq : Domain G.free q) (d : Fin m → ℚ) :
    monomial d (fun b ↦ monomial (G.scales b) q) = monomial (fun i ↦ ∑ b, d b * G.scales b i) q :=
  monomial_comp hq (fun b i hi ↦ by simpa [h.scales b i hi] using isNat_natCast 0)
    fun b ↦ .inl (h.scales b)

/-- In the units with these factors the quantities have values that only depend on the groups. -/
theorem rescale_scale (h : G.Correct) (hq : Domain G.free q) :
    G.rescale (fun b ↦ monomial (G.scales b) q) q = G.representative (G.values q) := by
  rw [Quantities.rescale_eq h.valid (h.scale_pos hq)]
  funext j
  have single : Admissible G.free fun i ↦ if i = j then 1 else 0 := fun i _ ↦ by
    dsimp only
    split_ifs
    exacts [isNat_natCast 1, isNat_natCast 0]
  have units : Admissible G.free fun i ↦ ∑ b, G.exponent j b * G.scales b i := fun i hi ↦ by
    simpa [h.scales _ i hi] using isNat_natCast 0
  rw [representative, h.eval_values hq (h.normal j)]
  simp only [h.complete]
  rw [h.monomial_scale hq, monomial_add hq single units, monomial_single, mul_comm]

/-- The groups do not depend on the units. -/
theorem values_rescale (h : G.Correct) (hq : Domain G.free q) {u : Fin m → ℝ}
    (hu : ∀ b, 0 < u b) : G.values (G.rescale u q) = G.values q := funext fun l ↦ by
  rw [values, Quantities.eval_rescale h.valid hu hq (h.groups l) (h.dimensionless l),
    monomial_zero, one_mul, values]

end Correct

/-- A function that does not depend on the units is determined by its values at `representative`. -/
theorem eq_of_invariant (h : G.check = true) {α : Type*} {f : (Fin n → ℝ) → α}
    (hf : ∀ u, (∀ b, 0 < u b) → ∀ q, Domain G.free q → f (G.rescale u q) = f q)
    (q : Fin n → ℝ) (hq : Domain G.free q) : f q = f (G.representative (G.values q)) := by
  have h := correct h
  rw [← h.rescale_scale hq, hf _ (h.scale_pos hq) q hq]

/-- A function of the groups does not depend on the units. -/
theorem invariant_of_eq (h : G.check = true) {α : Type*} {f : (Fin n → ℝ) → α}
    {g : (Fin k → ℝ) → α} (hg : ∀ q, Domain G.free q → f q = g (G.values q)) (u : Fin m → ℝ)
    (hu : ∀ b, 0 < u b) (q : Fin n → ℝ) (hq : Domain G.free q) : f (G.rescale u q) = f q := by
  have h := correct h
  rw [hg _ (Quantities.domain_rescale h.valid hu hq), h.values_rescale hq hu, hg q hq]

/-- **Buckingham's theorem** for a function `f` with values of any kind, for example a relation
between the quantities: it does not depend on the units exactly when it is a function of the
dimensionless groups. -/
theorem invariant_iff (h : G.check = true) {α : Type*} (f : (Fin n → ℝ) → α) :
    (∀ u, (∀ b, 0 < u b) → ∀ q, Domain G.free q → f (G.rescale u q) = f q) ↔
      ∃ g : (Fin k → ℝ) → α, ∀ q, Domain G.free q → f q = g (G.values q) :=
  ⟨fun hf ↦ ⟨fun x ↦ f (G.representative x), eq_of_invariant h hf⟩,
    fun ⟨_, hg⟩ ↦ invariant_of_eq h hg⟩

/-- The check that the groups are independent: every positive values are attained. -/
def independent : Bool :=
  decide (∀ j, isMonomial allPositive (G.normal j) = true) &&
  decide (∀ l, isMonomial allPositive (G.groups l) = true) &&
  decide (∀ l l', ∑ i, exponents allPositive (G.groups l) i *
    exponents allPositive (G.normal i) l' = if l' = l then 1 else 0)

/-- The dimensionless groups are independent: they take all positive values together, so none of
them is a function of the others. -/
theorem values_representative (h : G.independent = true) {x : Fin k → ℝ} (hx : ∀ l, 0 < x l) :
    (∀ i, 0 < G.representative x i) ∧ G.values (G.representative x) = x := by
  simp only [independent, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨normal, groups⟩, identity⟩ := h
  have hx : Domain allPositive x := fun l _ ↦ hx l
  have value : G.representative x = fun i ↦ monomial (exponents allPositive (G.normal i)) x :=
    funext fun i ↦ eval_eq_monomial (normal i) hx
  have positive (i) : 0 < G.representative x i := by
    rw [value]
    exact monomial_pos hx (by simp)
  refine ⟨positive, funext fun l ↦ ?_⟩
  rw [values, eval_eq_monomial (groups l) fun i _ ↦ positive i, value,
    monomial_comp hx (by simp [Admissible]) (by simp)]
  simp only [identity, monomial_single]

end Groups

/-- Dimensionless groups with a quantity of dimension `dimension` that depends on the quantities of
the groups. -/
structure Law (n m k : ℕ) extends Groups n m k where
  /-- The dimension of the dependent quantity. -/
  dimension : Expr (Fin m)
  /-- A monomial in the quantities with this dimension. -/
  factor : Expr (Fin n)
  /-- The value of the dependent quantity, divided by `factor`, in the units of `scales`, a monomial
  in the groups. -/
  correction : Expr (Fin k)

namespace Law

variable {n m k : ℕ} (L : Law n m k)

/-- The check of a law: that of its groups, and that `factor` has the right dimension. -/
def check : Bool :=
  L.toGroups.check &&
  isMonomial allPositive L.dimension && isMonomial L.free L.factor &&
  isMonomial L.freeGroup L.correction &&
  decide (∀ b, ∑ i, exponents L.free L.factor i * L.exponent i b =
    exponents allPositive L.dimension b) &&
  decide (∀ i, exponents L.free L.factor i + ∑ l, exponents L.freeGroup L.correction l *
    exponents L.free (L.groups l) i =
      ∑ b, -1 * exponents allPositive L.dimension b * L.scales b i)

variable {L} {E : Type*} [MulAction ℝ E] {f : (Fin n → ℝ) → E}

/-- A quantity `f` that changes with the units as its dimension says is `factor` times a function of
the dimensionless groups, and this function is `f` itself at the values `representative`. -/
theorem eq_of_equivariant (h : L.check = true)
    (hf : ∀ u, (∀ b, 0 < u b) → ∀ q, Domain L.free q →
      f (L.rescale u q) = L.dimension.eval u • f q) (q : Fin n → ℝ) (hq : Domain L.free q) :
    f q = L.factor.eval q •
      L.correction.eval (L.values q) • f (L.representative (L.values q)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h, hd⟩, hA⟩, hC⟩, -⟩, identity⟩ := h
  have h := Groups.correct h
  have scale := h.scale_pos hq
  have positive : (0 : ℝ) < monomial (exponents allPositive L.dimension)
      (fun b ↦ monomial (L.scales b) q) :=
    monomial_pos (free := allPositive) (fun b _ ↦ scale b) (by simp)
  have factors : L.factor.eval q * L.correction.eval (L.values q) =
      (monomial (exponents allPositive L.dimension) fun b ↦ monomial (L.scales b) q)⁻¹ := by
    rw [eval_eq_monomial hA hq, h.eval_values hq hC, ← monomial_add hq (admissible_exponents hA)
      (.sum (fun l ↦ (admissible_exponents (h.groups l)).smul
        (Groups.Correct.compatible (admissible_exponents hC) l)) _)]
    simp only [identity]
    rw [← Real.rpow_neg_one, h.monomial_scale hq]
    have := monomial_rpow hq (r := -1) (a := fun i ↦ ∑ b, exponents allPositive L.dimension b *
      L.scales b i) (fun i hi ↦ by simpa [h.scales _ i hi] using isNat_natCast 0)
      (.inl fun i hi ↦ by simp [h.scales _ i hi])
    rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num] at this
    rw [this]
    simp only [Finset.mul_sum, mul_assoc]
  rw [smul_smul, factors, ← h.rescale_scale hq, hf _ scale q hq,
    eval_eq_monomial hd fun b _ ↦ scale b, inv_smul_smul₀ positive.ne']

/-- A quantity that is `factor` times a function of the groups changes with the units as its
dimension says. -/
theorem equivariant_of_eq (h : L.check = true) {g : (Fin k → ℝ) → E}
    (hg : ∀ q, Domain L.free q → f q = L.factor.eval q • g (L.values q)) (u : Fin m → ℝ)
    (hu : ∀ b, 0 < u b) (q : Fin n → ℝ) (hq : Domain L.free q) :
    f (L.rescale u q) = L.dimension.eval u • f q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h, hd⟩, hA⟩, -⟩, factor⟩, -⟩ := h
  have h := Groups.correct h
  rw [hg _ (Quantities.domain_rescale h.valid hu hq), h.values_rescale hq hu, hg q hq,
    Quantities.eval_rescale h.valid hu hq hA factor, eval_eq_monomial hd fun b _ ↦ hu b, mul_smul]

/-- **Buckingham's theorem** for a quantity `f` that depends on other quantities: it changes with
the units as its dimension says exactly when it is `factor` times a function of the dimensionless
groups. -/
theorem equivariant_iff (h : L.check = true) :
    (∀ u, (∀ b, 0 < u b) → ∀ q, Domain L.free q →
      f (L.rescale u q) = L.dimension.eval u • f q) ↔
      ∃ g : (Fin k → ℝ) → E, ∀ q, Domain L.free q → f q = L.factor.eval q • g (L.values q) :=
  ⟨fun hf ↦ ⟨fun x ↦ L.correction.eval x • f (L.representative x), eq_of_equivariant h hf⟩,
    fun ⟨_, hg⟩ ↦ equivariant_of_eq h hg⟩

end Law

/-- The check that the dimension `d` is not a product of powers of the dimensions of `Q`: `w` is
orthogonal to these dimensions and not to `d`. -/
def Quantities.excludes {n m : ℕ} (Q : Quantities n m) (d : Expr (Fin m)) (w : Fin m → ℚ) :
    Bool :=
  Q.valid && isMonomial allPositive d &&
  decide (∀ j, ∑ b, Q.exponent j b * w b = 0) &&
  decide (∑ b, exponents allPositive d b * w b ≠ 0)

/-- A quantity whose dimension is not a product of powers of the dimensions of the quantities it
depends on is `0`: some change of units changes only its value. -/
theorem Quantities.eq_zero_of_excludes {n m : ℕ} {Q : Quantities n m} {d : Expr (Fin m)}
    {w : Fin m → ℚ} (h : Q.excludes d w = true) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin n → ℝ) → E} (hf : ∀ u, (∀ b, 0 < u b) → ∀ q, Domain Q.free q →
      f (Q.rescale u q) = d.eval u • f q) (q : Fin n → ℝ) (hq : Domain Q.free q) : f q = 0 := by
  simp only [excludes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨valid, hd⟩, orthogonal⟩, moved⟩ := h
  have hu (b) : (0 : ℝ) < 2 ^ (w b : ℝ) := by positivity
  have power (a : Fin m → ℚ) :
      monomial a (fun b ↦ (2 : ℝ) ^ (w b : ℝ)) = 2 ^ ((∑ b, a b * w b : ℚ) : ℝ) := by
    rw [monomial, Rat.cast_sum, Real.rpow_sum_of_pos two_pos]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← Real.rpow_mul two_pos.le, Rat.cast_mul, mul_comm]
  have same := hf _ hu q hq
  rw [Quantities.rescale_eq valid hu, eval_eq_monomial hd fun b _ ↦ hu b] at same
  simp only [power, orthogonal, Rat.cast_zero, Real.rpow_zero, one_mul] at same
  have : ((2 : ℝ) ^ ((∑ b, exponents allPositive d b * w b : ℚ) : ℝ) - 1) • f q = 0 := by
    rw [sub_smul, one_smul, ← same, sub_self]
  refine (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun h ↦ moved ?_)
  exact_mod_cast (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective
    (h.trans (Real.rpow_zero 2).symm)

end CAS.Analysis.Dimension
