/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.HypergeometricReading
public import CAS.ClosedForm.SeriesCertificate
public import CAS.Calculus.GeometricSum

/-!
# Certified enclosures of series of hypergeometric terms

A summand that is built from the variable `k`, rational numbers, factorials, binomial coefficients
and powers `b ^ (u k + v)` by sums, products and quotients is a quotient of a sum of hypergeometric
terms (`CAS.ClosedForm.Term`) and a polynomial. Terms whose ratio is a rational function are
collected into one group `h(k) p(k) / q(k)`, where `h` is a product of factors. Each group has a
certificate for its tail (`CAS.ClosedForm.TailCertificate`). The first terms are added up exactly.

## Main definitions

* `IsFraction`: a real number is a quotient of a sum of terms and a polynomial, with the rules by
  which a command reads an expression.
* `Factor.step?`, `Factor.valueAt?`: the ratio of the values of a factor at `k + 1` and `k`, and its
  value at a natural number.
* `SeriesGroup`, `SeriesCertificate`: the groups of a series with their certificates, and the
  check `SeriesCertificate.isValid`.
* `SeriesCertificate.center`, `SeriesCertificate.radius`: the enclosure of the sum.

## Main results

* `SeriesCertificate.exists_hasSum`: the series converges, and its sum is in the enclosure.
* `SeriesCertificate.summable`: the absolute convergence.
* `SeriesCertificate.tsum_bounds`, `SeriesCertificate.hasSum`: the bounds of the sum, and its exact
  value when the radius is `0`, for absolutely convergent series. The theorems `conditional_…` are
  about the limit of the partial sums.
-/

@[expose] public section

open Filter Topology

namespace CAS.ClosedForm

open CAS.Verified CAS.Polynomial FloatLib.Numerics.Kernel

/-! ## Quotients of sums of terms and polynomials -/

/-- The number `e` is the quotient of the sum of the terms `ts` and the polynomial `D` at `x`,
unless `D` is `0` there. -/
def IsFraction {N : ℕ} (x : Fin N → ℝ) (e : ℝ) (ts : List (Term N)) (D : Expr (Fin N)) : Prop :=
  D.eval x ≠ 0 → e = Term.evalSum x ts / D.eval x

namespace IsFraction

variable {N : ℕ} {x : Fin N → ℝ} {e f : ℝ} {ts us : List (Term N)} {D E p : Expr (Fin N)}

/-- A sum of terms is a quotient with the denominator `1`. -/
theorem of_value (h : e = Term.evalSum x ts) : IsFraction x e ts (.nat 1) := fun _ ↦ by
  simpa using h

/-- The reciprocal of a polynomial. -/
theorem of_inv (h : e = p.eval x) : IsFraction x e⁻¹ [⟨.nat 1, []⟩] p := fun _ ↦ by
  simp [h, Term.eval]

/-- The sum of two quotients over the product of their denominators. -/
theorem add (he : IsFraction x e ts D) (hf : IsFraction x f us E) :
    IsFraction x (e + f) (ts.map (Term.scale E) ++ us.map (Term.scale D)) (.mul D E) := by
  intro h
  rw [Expr.eval, mul_ne_zero_iff] at h
  rw [he h.1, hf h.2, div_add_div _ _ h.1 h.2, Term.evalSum_append, Term.evalSum_map_scale,
    Term.evalSum_map_scale, Expr.eval]
  ring

/-- The sum of two quotients with the same denominator. -/
theorem add_same (he : IsFraction x e ts D) (hf : IsFraction x f us D) :
    IsFraction x (e + f) (ts ++ us) D := fun h ↦ by
  rw [he h, hf h, ← add_div, Term.evalSum_append]

/-- The opposite of a quotient. -/
theorem neg (he : IsFraction x e ts D) :
    IsFraction x (-e) (ts.map (Term.scale (.int (-1)))) D := fun h ↦ by
  simp [he h, Term.evalSum_map_scale, neg_div]

/-- A difference is read as a sum. -/
theorem of_sub (h : IsFraction x (e + -f) ts D) : IsFraction x (e - f) ts D := by
  rwa [sub_eq_add_neg]

/-- A quotient is read as a product. -/
theorem of_div (h : IsFraction x (e * f⁻¹) ts D) : IsFraction x (e / f) ts D := by
  rwa [div_eq_mul_inv]

/-- The product of two quotients. -/
theorem mul (he : IsFraction x e ts D) (hf : IsFraction x f us E) :
    IsFraction x (e * f) (Term.mulSum ts us) (.mul D E) := by
  intro h
  rw [Expr.eval, mul_ne_zero_iff] at h
  rw [he h.1, hf h.2, div_mul_div_comm, Term.evalSum_mulSum, Expr.eval]

/-- The power of a quotient. -/
theorem pow (he : IsFraction x e ts D) (c : ℕ) :
    IsFraction x (e ^ c) (Term.powSum ts c) (.pow D c) := by
  intro h
  rw [Expr.eval] at h ⊢
  by_cases hc : c = 0
  · simp [hc, Term.powSum, Term.eval]
  · rw [he (ne_zero_pow hc h), div_pow, Term.evalSum_powSum]

/-- The reciprocal of a product, from quotients for the two reciprocals. -/
theorem inv_mul (he : IsFraction x e⁻¹ ts D) (hf : IsFraction x f⁻¹ us E) :
    IsFraction x (e * f)⁻¹ (Term.mulSum ts us) (.mul D E) := by
  rw [mul_inv]
  exact he.mul hf

/-- The reciprocal of `e / f`, from quotients for `e⁻¹` and `f`. -/
theorem inv_div (he : IsFraction x e⁻¹ ts D) (hf : IsFraction x f us E) :
    IsFraction x (e / f)⁻¹ (Term.mulSum us ts) (.mul E D) := by
  rw [_root_.inv_div, div_eq_mul_inv]
  exact hf.mul he

/-- The reciprocal of `e⁻¹` has the quotient of `e`. -/
theorem inv_inv (he : IsFraction x e ts D) : IsFraction x e⁻¹⁻¹ ts D := by
  rwa [_root_.inv_inv]

/-- The reciprocal of `-e`, from a quotient for `e⁻¹`. -/
theorem inv_neg (he : IsFraction x e⁻¹ ts D) :
    IsFraction x (-e)⁻¹ (ts.map (Term.scale (.int (-1)))) D := by
  rw [_root_.inv_neg]
  exact he.neg

/-- The reciprocal of a power, from a quotient for `e⁻¹`. -/
theorem inv_pow (he : IsFraction x e⁻¹ ts D) (c : ℕ) :
    IsFraction x (e ^ c)⁻¹ (Term.powSum ts c) (.pow D c) := by
  rw [← _root_.inv_pow]
  exact he.pow c

/-- The reciprocal of a quotient of polynomials, where the new denominator contains the old one. -/
theorem inv (he : IsFraction x e ts D) (h : (ts.all fun t ↦ t.factors.isEmpty) = true) :
    IsFraction x e⁻¹ [⟨.mul D D, []⟩] (.mul D (Expr.addList (ts.map Term.coeff))) := by
  have value : Term.evalSum x ts = (Expr.addList (ts.map Term.coeff)).eval x := by
    rw [Expr.eval_addList]
    clear he
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
      simp [Term.eval, h.1, ih h.2]
  intro hD
  rw [Expr.eval, mul_ne_zero_iff] at hD
  rw [he hD.1, value]
  have h1 := hD.1
  have h2 := hD.2
  simp only [Term.evalSum_cons, Term.evalSum_nil, Term.eval, Term.evalFactors_nil, Expr.eval]
  field_simp
  ring

end IsFraction

/-! ## Factors at natural numbers -/

/-- The point with the variable `k` of the series. -/
noncomputable abbrev seriesPoint (k : ℕ) : Fin (0 + 2) → ℝ := point k 0 ![]

/-- The facts for a series that starts at `a`: the variable is a natural number `k ≥ a`. -/
def seriesFacts (a : ℕ) : List (Bound (0 + 2)) :=
  [((Affine.coord 0).addConst (-a)).nonneg, (Affine.coord 0).natural]

/-- The facts for a series from `a` on hold at every natural number `k ≥ a`. -/
theorem seriesFacts_holds {a k : ℕ} (hk : a ≤ k) :
    ∀ f ∈ seriesFacts a, f.Holds (seriesPoint k) := by
  have value : (Affine.coord 0).eval (seriesPoint k) = k := by simp [point]
  rintro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [Affine.holds_nonneg, Affine.eval_addConst, value]
    have : (a : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  · rw [List.mem_singleton.mp hf]
    exact Affine.holds_natural k value

/-- The value of an affine form at the point of the series: its constant plus its first coefficient
times `k`. -/
theorem Affine.eval_seriesPoint (L : Affine (0 + 2)) (k : ℕ) :
    L.eval (seriesPoint k) = L.const + L.coeff 0 * k := by
  simp [Affine.eval, point, Fin.sum_univ_two]

namespace Factor

/-- Polynomials `u` and `v` with `f(k + 1) v(k) = u(k) f(k)`. The affine forms must grow by a
natural number, and by any integer in an exponent. -/
def step? (facts : List (Bound (0 + 2))) :
    Factor (0 + 2) → Option (Expr (Fin (0 + 2)) × Expr (Fin (0 + 2)))
  | gamma L => if (L.coeff 0).den = 1 ∧ 0 ≤ (L.coeff 0).num ∧ L.isPositive facts then
      some (L.rising (L.coeff 0).num.toNat, .nat 1) else none
  | gammaInv L => if (L.coeff 0).den = 1 ∧ 0 ≤ (L.coeff 0).num ∧ L.isPositive facts then
      some (.nat 1, L.rising (L.coeff 0).num.toNat) else none
  | power b L => (numeral? b).bind fun q ↦
      if q ≠ 0 ∧ (L.coeff 0).den = 1 then some (ratExpr (q ^ (L.coeff 0).num), .nat 1) else none

/-- The polynomials `u` and `v` that `step?` finds satisfy `f(k + 1) v(k) = u(k) f(k)` and
`v(k) ≠ 0`, when the facts hold at `k`. -/
theorem eval_of_step? {facts : List (Bound (0 + 2))} {f : Factor (0 + 2)}
    {u v : Expr (Fin (0 + 2))} (h : f.step? facts = some (u, v)) {k : ℕ}
    (hx : ∀ f ∈ facts, f.Holds (seriesPoint k)) :
    f.eval (seriesPoint (k + 1)) * v.eval (seriesPoint k) =
      u.eval (seriesPoint k) * f.eval (seriesPoint k) ∧ v.eval (seriesPoint k) ≠ 0 := by
  have next (L : Affine (0 + 2)) (hd : (L.coeff 0).den = 1) :
      L.eval (seriesPoint (k + 1)) = L.eval (seriesPoint k) + ((L.coeff 0).num : ℤ) := by
    have : (L.coeff 0 : ℝ) = ((L.coeff 0).num : ℤ) := by
      conv_lhs => rw [← Rat.intCast_num_of_den_eq_one hd]
      norm_num
    rw [Affine.eval_seriesPoint, Affine.eval_seriesPoint, Nat.cast_succ, this]
    ring
  have natural (L : Affine (0 + 2)) (hd : (L.coeff 0).den = 1) (h0 : 0 ≤ (L.coeff 0).num) :
      L.eval (seriesPoint (k + 1)) = L.eval (seriesPoint k) + ((L.coeff 0).num.toNat : ℕ) := by
    rw [next L hd]
    exact congrArg _ (by exact_mod_cast (Int.toNat_of_nonneg h0).symm)
  cases f with
  | gamma L =>
    rw [step?] at h
    split at h
    · next hL =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have pos := Affine.eval_pos_of_isPositive hL.2.2 hx
      simp [eval, natural L hL.1 hL.2.1, Affine.Gamma_add_nat pos]
    · cases h
  | gammaInv L =>
    rw [step?] at h
    split at h
    · next hL =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have pos := Affine.eval_pos_of_isPositive hL.2.2 hx
      refine ⟨?_, fun h0 ↦ ?_⟩
      · simp only [eval, natural L hL.1 hL.2.1, Expr.eval, Nat.cast_one, one_mul]
        rw [Affine.inv_Gamma_eq _ L (L.coeff 0).num.toNat, mul_comm]
      · have := Affine.Gamma_add_nat pos (L.coeff 0).num.toNat
        rw [h0, zero_mul] at this
        exact (Real.Gamma_pos_of_pos (by positivity)).ne' this
    · cases h
  | power b L =>
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hL =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hL.1
      simp only [eval, eval_of_numeral? hq, next L hL.2, Int.floor_add_intCast,
        zpow_add₀ this, eval_ratExpr, Expr.eval, Nat.cast_one, mul_one, Rat.cast_zpow]
      exact ⟨mul_comm _ _, one_ne_zero⟩
    · cases h

/-- The value of a factor at the natural number `k`. -/
def valueAt? (k : ℕ) (f : Factor (0 + 2)) : Option ℚ :=
  let value (L : Affine (0 + 2)) : ℚ := L.const + L.coeff 0 * k
  let gammaAt? (L : Affine (0 + 2)) : Option ℕ :=
    if (value L).den = 1 ∧ 0 < (value L).num then some ((value L).num.toNat - 1).factorial else none
  match f with
  | gamma L => (gammaAt? L).map fun n : ℕ ↦ (n : ℚ)
  | gammaInv L => (gammaAt? L).map fun n : ℕ ↦ (n : ℚ)⁻¹
  | power b L => (numeral? b).map fun q ↦ q ^ ⌊value L⌋

/-- The number that `valueAt?` finds is the value of the factor at `k`. -/
theorem eval_of_valueAt? {k : ℕ} {f : Factor (0 + 2)} {q : ℚ} (h : f.valueAt? k = some q) :
    f.eval (seriesPoint k) = q := by
  have value (L : Affine (0 + 2)) : L.eval (seriesPoint k) = (L.const + L.coeff 0 * k : ℚ) := by
    rw [Affine.eval_seriesPoint]
    push_cast
    rfl
  have gammaAt {L : Affine (0 + 2)} {n : ℕ} (h : (if (L.const + L.coeff 0 * k).den = 1 ∧
      0 < (L.const + L.coeff 0 * k).num then
        some ((L.const + L.coeff 0 * k).num.toNat - 1).factorial else none) = some n) :
      Real.Gamma (L.eval (seriesPoint k)) = n := by
    split at h
    · next hz =>
      rw [← Option.some.inj h, ← Real.Gamma_nat_eq_factorial, value]
      congr 1
      generalize L.const + L.coeff 0 * k = z at hz
      have : ((z.num.toNat - 1 : ℕ) : ℝ) + 1 = z.num.toNat := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ z.num.toNat)
      rw [this]
      conv_lhs => rw [← Rat.intCast_num_of_den_eq_one hz.1]
      exact_mod_cast (Int.toNat_of_nonneg hz.2.le).symm
    · cases h
  cases f with
  | gamma L =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [eval, gammaAt hn]
  | gammaInv L =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [eval, gammaAt hn]
  | power b L =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [eval, eval_of_numeral? hr, value, Rat.floor_cast, Rat.cast_zpow]

end Factor

namespace Term

/-- `Factor.step?` for a product of factors. -/
def step? (facts : List (Bound (0 + 2))) :
    List (Factor (0 + 2)) → Option (Expr (Fin (0 + 2)) × Expr (Fin (0 + 2)))
  | [] => some (.nat 1, .nat 1)
  | f :: fs => (f.step? facts).bind fun (u, v) ↦
      (step? facts fs).map fun (u', v') ↦ (.mul u u', .mul v v')

/-- The polynomials `u` and `v` that `step?` finds for a product `h` of factors satisfy
`h(k + 1) v(k) = u(k) h(k)` and `v(k) ≠ 0`, when the facts hold at `k`. -/
theorem evalFactors_of_step? {facts : List (Bound (0 + 2))} {fs : List (Factor (0 + 2))}
    {u v : Expr (Fin (0 + 2))} (h : step? facts fs = some (u, v)) {k : ℕ}
    (hx : ∀ f ∈ facts, f.Holds (seriesPoint k)) :
    evalFactors (seriesPoint (k + 1)) fs * v.eval (seriesPoint k) =
      u.eval (seriesPoint k) * evalFactors (seriesPoint k) fs ∧ v.eval (seriesPoint k) ≠ 0 := by
  induction fs generalizing u v with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | cons f fs ih =>
    obtain ⟨⟨u₁, v₁⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u₂, v₂⟩, h₂, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨e₁, n₁⟩ := Factor.eval_of_step? h₁ hx
    obtain ⟨e₂, n₂⟩ := ih h₂
    rw [evalFactors_cons, evalFactors_cons, Expr.eval, Expr.eval]
    refine ⟨?_, mul_ne_zero n₁ n₂⟩
    linear_combination evalFactors (seriesPoint (k + 1)) fs * v₂.eval (seriesPoint k) * e₁ +
      u₁.eval (seriesPoint k) * f.eval (seriesPoint k) * e₂

/-- The value of a product of factors at the natural number `k`. -/
def valueAt? (k : ℕ) : List (Factor (0 + 2)) → Option ℚ
  | [] => some 1
  | f :: fs => (f.valueAt? k).bind fun a ↦ (valueAt? k fs).map (a * ·)

/-- The number that `valueAt?` finds is the value of the product at `k`. -/
theorem evalFactors_of_valueAt? {k : ℕ} {fs : List (Factor (0 + 2))} {q : ℚ}
    (h : valueAt? k fs = some q) : evalFactors (seriesPoint k) fs = q := by
  induction fs generalizing q with
  | nil => simp [← Option.some.inj h]
  | cons f fs ih =>
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [evalFactors_cons, Factor.eval_of_valueAt? ha, ih hb, Rat.cast_mul]

end Term

/-! ## The certificate of a series -/

/-- The polynomial with the given coefficients in the variable of the series. -/
def seriesPolynomial (l : List ℤ) : Expr (Fin (0 + 2)) :=
  (Expr.ofCoeffs (rational l)).mapVars fun _ ↦ .var 0

/-- The value of `seriesPolynomial l` at `k` is that of the polynomial with the coefficients `l`. -/
theorem eval_seriesPolynomial (l : List ℤ) (k : ℕ) :
    (seriesPolynomial l).eval (seriesPoint k) = realValue l k := by
  rw [realValue, seriesPolynomial, Expr.eval_mapVars, ← Expr.eval_ofCoeffs]
  congr 1
  funext i
  fin_cases i
  simp [point]

/-- The summands `h(k) p(k) / q(k)` with a common product `h` of factors, and the certificate of
their tail. -/
structure SeriesGroup where
  /-- The factors of `h`. -/
  factors : List (Factor (0 + 2))
  /-- The certificate of the tail. -/
  tail : TailCertificate
  /-- A certificate for the absolute values of `h`, when it is not `tail`. -/
  majorant? : Option TailCertificate
deriving Inhabited

namespace SeriesGroup

variable (G : SeriesGroup) (a N : ℕ)

/-- The check of a group in a series from `a` on, with the tail from `N` on. -/
def isValid : Bool :=
  (match Term.step? (seriesFacts a) G.factors with
    | some (u, v) => (Expr.sub (.mul u (seriesPolynomial G.tail.den))
        (.mul (seriesPolynomial G.tail.num) v)).vanishes
    | none => false) &&
  G.tail.isValid N && isNonzeroFrom a N G.tail.den && isNonzeroFrom a N G.tail.bottom &&
  (Term.valueAt? a G.factors).isSome

/-- The check of absolute convergence, where the numerator keeps its sign from `K` on. -/
def isAbsolute (K : ℕ) : Bool :=
  (match G.majorant? with
    | some C => C.isValid N &&
        decide (C.num = G.tail.absNum ∧ C.den = G.tail.den ∧ C.top = G.tail.top ∧
          C.bottom = G.tail.bottom)
    | none => decide (G.tail.num = G.tail.absNum)) && G.tail.keepsSign K

/-- The summand `h(k) p(k) / q(k)`. -/
noncomputable def summand (k : ℕ) : ℝ :=
  Term.evalFactors (seriesPoint k) G.factors * G.tail.factor k

/-- The first terms, by halves down to at most 16 terms. -/
def first : Block :=
  .balanced G.tail.num G.tail.den G.tail.top G.tail.bottom (Nat.log2 (N - a) - 3) (N - a) a

/-- The linear form `y = d k + s` of the tail at `N`. -/
def node : ℤ := Z.add (Z.mul G.tail.step N) G.tail.node

/-- The denominator `Δ (N)_M` of the tail. -/
def denominator : ℤ :=
  Z.mul G.tail.scale (risingInt G.tail.step (.replicate G.tail.length 0) 1 (G.node N))

/-- The center of the enclosure of the sum, and its radius. -/
def enclosure : ℚ × ℚ :=
  let value := (Term.valueAt? a G.factors).getD 0
  let b := G.first a N
  let next := value * (b.num / b.den : ℚ)
  let numerator := risingInt G.tail.step G.tail.coeffs 0 (Z.add (G.node N) G.tail.offset)
  (value * (b.top / b.bottom : ℚ) + next * (numerator / G.denominator N : ℚ),
    |next| * (G.tail.error / G.denominator N : ℚ))

variable {G a N}

/-- The ratio of neighbouring values of the common product `h` of a valid group:
`h(k + 1) B(k) = A(k) h(k)` for `k ≥ a`, with the polynomials `A` and `B` of the tail. -/
theorem ratio (h : G.isValid a N = true) {k : ℕ} (hk : a ≤ k) :
    Term.evalFactors (seriesPoint (k + 1)) G.factors * realValue G.tail.den k =
      realValue G.tail.num k * Term.evalFactors (seriesPoint k) G.factors := by
  simp only [isValid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ := h
  split at h
  · next u v huv =>
    obtain ⟨value, hv⟩ := Term.evalFactors_of_step? huv (seriesFacts_holds hk)
    have same := Expr.eval_eq_zero_of_vanishes h (seriesPoint k)
    simp only [Expr.eval, eval_seriesPolynomial] at same
    refine mul_right_cancel₀ hv ?_
    linear_combination realValue G.tail.den k * value +
      Term.evalFactors (seriesPoint k) G.factors * same
  · cases h

/-- The partial sums of the summands of a valid group over `k ≥ a` converge, and the limit is within
the radius of the enclosure of its center. -/
theorem exists_hasSum (h : G.isValid a N = true) (ha : a ≤ N) :
    ∃ S, HasSum (fun i ↦ G.summand (a + i)) S (.conditional ℕ) ∧
      |S - (G.enclosure a N).1| ≤ (G.enclosure a N).2 := by
  have h' := h
  simp only [isValid, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨-, htail⟩, hden⟩, hbottom⟩, hvalue⟩ := h'
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvalue
  obtain ⟨S, hS, bound⟩ := TailCertificate.exists_hasSum htail
    (s := fun k ↦ Term.evalFactors (seriesPoint k) G.factors) fun k hk ↦ ratio h (ha.trans hk)
  obtain ⟨-, -, sum, last⟩ := Block.isSum_balanced (p := G.tail.top) (q := G.tail.bottom)
    (s := fun k ↦ Term.evalFactors (seriesPoint k) G.factors)
    (fun k hk ↦ coeffEval_ne_zero hden hk) (fun k hk ↦ coeffEval_ne_zero hbottom hk)
    (fun k hk ↦ ratio h hk) (Nat.log2 (N - a) - 3) (N - a) a le_rfl
  refine ⟨_, SeriesTail.hasSum_conditional_of_shift (N - a) (hS.congr_fun ?_), ?_⟩
  · intro i
    rw [← add_assoc, Nat.add_sub_cancel' ha]
    rfl
  · have hy : ((G.node N : ℤ) : ℝ) = G.tail.step * N + G.tail.node := by
      simp [node, Z.add_eq, Z.mul_eq]
    have hD : ((G.denominator N : ℤ) : ℝ) = G.tail.denominator N := by
      rw [denominator, Z.mul_eq, Int.cast_mul, cast_risingInt, List.map_replicate, Int.cast_zero,
        risingHorner_replicate, Int.cast_one, one_mul, TailCertificate.denominator, hy]
      simp
    have hw : ((risingInt G.tail.step G.tail.coeffs 0 (Z.add (G.node N) G.tail.offset) : ℤ) : ℝ) =
        G.tail.numerator N := by
      rw [cast_risingInt, TailCertificate.numerator, Z.add_eq, Int.cast_add, hy]
      simp
    rw [Nat.add_sub_cancel' ha, Term.evalFactors_of_valueAt? hv] at last
    rw [Term.evalFactors_of_valueAt? hv] at sum
    simp only [enclosure, first, hv, Option.getD_some, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
      Rat.cast_abs, Rat.cast_intCast, Rat.cast_natCast, hD, hw, ← sum, ← last]
    refine (le_of_eq (congrArg abs ?_)).trans (bound.trans (le_of_eq ?_))
    · simp only [summand, TailCertificate.factor]
      ring
    · ring

/-- The summands of a valid group are absolutely summable when it passes `isAbsolute` for some `K`.
-/
theorem summable (h : G.isValid a N = true) (ha : a ≤ N) {K : ℕ}
    (habs : G.isAbsolute N K = true) : Summable fun k ↦ G.summand k := by
  have h' := h
  simp only [isValid, Bool.and_eq_true] at h'
  rw [isAbsolute, Bool.and_eq_true] at habs
  obtain ⟨C, valid, num, den, top, bottom⟩ : ∃ C : TailCertificate, C.isValid N = true ∧
      C.num = G.tail.absNum ∧ C.den = G.tail.den ∧ C.top = G.tail.top ∧
        C.bottom = G.tail.bottom := by
    have habs := habs.1
    split at habs
    · next C _ =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at habs
      exact ⟨C, habs⟩
    · exact ⟨G.tail, h'.1.1.1.2, of_decide_eq_true habs, rfl, rfl, rfl⟩
  have sign : C.keepsSign K = true := by
    rw [TailCertificate.keepsSign, top]
    exact habs.2
  refine (TailCertificate.summable valid sign (s := fun k ↦
    Term.evalFactors (seriesPoint k) G.factors) fun k hk ↦ ?_).congr fun k ↦ ?_
  · have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have pos : 0 < realValue G.tail.den k := by
      have := h'.1.1.1.2
      simp only [TailCertificate.isValid, Bool.and_eq_true] at this
      exact coeffEval_pos this.1.1.1.1.1.1.2 hk'
    rw [num, den, TailCertificate.coeffEval_absNum h'.1.1.1.2 hk', ← abs_mul,
      ← ratio h (ha.trans hk), abs_mul, abs_of_pos pos]
  · rw [summand, TailCertificate.factor, TailCertificate.factor, top, bottom]

end SeriesGroup

/-- The certificate of the series `∑ f(k)` over `k ≥ first`. -/
structure SeriesCertificate where
  /-- The first index. -/
  first : ℕ
  /-- The index `N` at which the tail starts. -/
  cut : ℕ
  /-- A number whose product with the common denominator of the terms has integer coefficients. -/
  multiple : ℕ
  /-- The coefficients of this product. -/
  denominator : List ℤ
  /-- The groups. -/
  groups : List SeriesGroup
deriving Inhabited

namespace SeriesCertificate

/-- Whether the sum of the terms `ts`, divided by `D`, is the sum of the summands of the groups. -/
def collects (facts : List (Bound (0 + 2))) (D : Expr (Fin (0 + 2))) :
    List SeriesGroup → List (Term (0 + 2)) → Bool
  | [], ts => ts.isEmpty
  | G :: groups, ts =>
      let (multiples, rest) := Term.split facts G.factors ts
      (Expr.sub (.mul (Expr.addList multiples) (seriesPolynomial G.tail.bottom))
        (.mul (seriesPolynomial G.tail.top) D)).vanishes && collects facts D groups rest

/-- The terms with one power for each base and without quotients of similar factors. -/
def prepare (first : ℕ) (ts : List (Term (0 + 2))) : List (Term (0 + 2)) :=
  ts.map fun t ↦ (t.mergePowers (seriesFacts first)).reduce false (seriesFacts first)

/-- Preparing the terms does not change their sum at `k ≥ first`. -/
theorem evalSum_prepare {first k : ℕ} (hk : first ≤ k) (ts : List (Term (0 + 2))) :
    Term.evalSum (seriesPoint k) (prepare first ts) = Term.evalSum (seriesPoint k) ts := by
  rw [Term.evalSum, Term.evalSum, prepare, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  rw [Function.comp_apply, Term.eval_reduce false (seriesFacts_holds hk),
    Term.eval_mergePowers (seriesFacts_holds hk)]

/-- The check of the certificate for the summand `ts / D`. -/
def isValid (C : SeriesCertificate) (ts : List (Term (0 + 2))) (D : Expr (Fin (0 + 2))) : Bool :=
  decide (C.first ≤ C.cut) && isNonzeroFrom C.first C.cut C.denominator &&
    (Expr.sub (.mul (.nat C.multiple) D) (seriesPolynomial C.denominator)).vanishes &&
    C.groups.all (·.isValid C.first C.cut) &&
    collects (seriesFacts C.first) D C.groups (prepare C.first ts)

/-- The check of absolute convergence. -/
def isAbsolute (C : SeriesCertificate) (K : ℕ) : Bool := C.groups.all (·.isAbsolute C.cut K)

/-- The center of the enclosure of the sum, and its radius. -/
def enclosure (C : SeriesCertificate) : ℚ × ℚ :=
  C.groups.foldr (init := (0, 0)) fun G sum ↦
    let (c, r) := G.enclosure C.first C.cut
    (c + sum.1, r + sum.2)

/-- The check `collects` gives that the sum of the terms divided by `D` is the sum of the summands
of the groups at `k`, when the facts hold and neither `D` nor a denominator `q` is `0` there. -/
theorem evalSum_of_collects {facts : List (Bound (0 + 2))} {D : Expr (Fin (0 + 2))} {k : ℕ}
    (hx : ∀ f ∈ facts, f.Holds (seriesPoint k)) (hD : D.eval (seriesPoint k) ≠ 0)
    {groups : List SeriesGroup} (hq : ∀ G ∈ groups, realValue G.tail.bottom k ≠ 0)
    {ts : List (Term (0 + 2))} (h : collects facts D groups ts = true) :
    Term.evalSum (seriesPoint k) ts / D.eval (seriesPoint k) =
      (groups.map (·.summand k)).sum := by
  induction groups generalizing ts with
  | nil => simp [List.isEmpty_iff.mp h]
  | cons G groups ih =>
    rw [collects, Bool.and_eq_true] at h
    have same := Expr.eval_eq_zero_of_vanishes h.1 (seriesPoint k)
    simp only [Expr.eval, eval_seriesPolynomial] at same
    rw [Term.evalSum_eq_split hx G.factors ts, add_div,
      ih (fun G hG ↦ hq G (List.mem_cons_of_mem _ hG)) h.2, List.map_cons, List.sum_cons]
    congr 1
    have := hq G List.mem_cons_self
    rw [SeriesGroup.summand, TailCertificate.factor, ← mul_div_assoc, div_eq_div_iff hD this]
    linear_combination Term.evalFactors (seriesPoint k) G.factors * same

variable {C : SeriesCertificate} {ts : List (Term (0 + 2))} {D : Expr (Fin (0 + 2))} {f : ℕ → ℝ}

/-- The summand as the sum over the groups. -/
theorem eq_sum_summand (h : C.isValid ts D = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D) {k : ℕ} (hk : C.first ≤ k) :
    f k = (C.groups.map (·.summand k)).sum := by
  simp only [isValid, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, hnonzero⟩, hD⟩, hgroups⟩, hcollects⟩ := h
  have hD := Expr.eval_eq_zero_of_vanishes hD (seriesPoint k)
  simp only [Expr.eval, eval_seriesPolynomial] at hD
  have hD : D.eval (seriesPoint k) ≠ 0 := by
    refine right_ne_zero_of_mul (a := (C.multiple : ℝ)) ?_
    rw [sub_eq_zero.mp hD]
    exact coeffEval_ne_zero hnonzero hk
  rw [hf k hk hD, ← evalSum_prepare hk, evalSum_of_collects (seriesFacts_holds hk) hD
    (fun G hG ↦ ?_) hcollects]
  have := hgroups G hG
  simp only [SeriesGroup.isValid, Bool.and_eq_true] at this
  exact coeffEval_ne_zero this.1.2 hk

/-- **Certified series.** The partial sums of `∑ f(k)` over `k ≥ first` converge, and the limit is
in the enclosure of the certificate. -/
theorem exists_hasSum (h : C.isValid ts D = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D) :
    ∃ S, HasSum (fun i ↦ f (i + C.first)) S (.conditional ℕ) ∧
      |S - C.enclosure.1| ≤ C.enclosure.2 := by
  have value (i : ℕ) := eq_sum_summand h hf (Nat.le_add_left C.first i)
  simp only [value]
  simp only [isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hgroups := h.1.2
  have ha := h.1.1.1.1
  unfold enclosure
  generalize C.groups = groups at hgroups
  clear value
  induction groups with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons G groups ih =>
    obtain ⟨S, hS, bound⟩ := ih fun G hG ↦ hgroups G (List.mem_cons_of_mem _ hG)
    obtain ⟨S', hS', bound'⟩ :=
      SeriesGroup.exists_hasSum (hgroups G List.mem_cons_self) ha
    refine ⟨S' + S, ?_, ?_⟩
    · simp only [add_comm C.first] at hS'
      simpa only [List.map_cons, List.sum_cons] using hS'.add hS
    · simp only [List.foldr_cons, Rat.cast_add]
      refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans (add_le_add bound' bound))
      ring

/-- The series converges absolutely. -/
theorem summable (h : C.isValid ts D = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D) {K : ℕ}
    (habs : C.isAbsolute K = true) : Summable fun i ↦ f (i + C.first) := by
  have value (i : ℕ) := eq_sum_summand h hf (Nat.le_add_left C.first i)
  simp only [value]
  simp only [isValid, isAbsolute, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h habs
  have hgroups := h.1.2
  have ha := h.1.1.1.1
  generalize C.groups = groups at hgroups habs
  clear value
  induction groups with
  | nil => simp
  | cons G groups ih =>
    have rest := ih (fun G hG ↦ hgroups G (List.mem_cons_of_mem _ hG))
      fun G hG ↦ habs G (List.mem_cons_of_mem _ hG)
    have first := SeriesGroup.summable (hgroups G List.mem_cons_self) ha
      (habs G List.mem_cons_self)
    simpa only [List.map_cons, List.sum_cons] using
      ((summable_nat_add_iff C.first).mpr first).add rest

/-- Whether the enclosure is strictly between `lo` and `hi`. -/
def isWithin (C : SeriesCertificate) (lo hi : ℚ) : Bool :=
  decide (lo < C.enclosure.1 - C.enclosure.2 ∧ C.enclosure.1 + C.enclosure.2 < hi)

/-- A number within the radius of the center of the enclosure is strictly between `lo` and `hi`,
when the certificate passes `isWithin lo hi`. -/
theorem lt_and_lt_of_isWithin {lo hi : ℚ} (h : C.isWithin lo hi = true) {S : ℝ}
    (hS : |S - C.enclosure.1| ≤ C.enclosure.2) : lo < S ∧ S < hi := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have h1 : (lo : ℝ) < C.enclosure.1 - C.enclosure.2 := by exact_mod_cast h1
  have h2 : (C.enclosure.1 + C.enclosure.2 : ℝ) < hi := by exact_mod_cast h2
  obtain ⟨h3, h4⟩ := abs_le.mp hS
  exact ⟨by linarith, by linarith⟩

variable {g : ℕ → ℝ}

/-- **Digits of a series.** Strict bounds of the limit of the partial sums. -/
theorem conditional_tsum_bounds {lo hi : ℚ} (h : (C.isValid ts D && C.isWithin lo hi) = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D)
    (hg : ∀ i, g i = f (i + C.first)) :
    Summable g (.conditional ℕ) ∧ lo < tsum g (.conditional ℕ) ∧ tsum g (.conditional ℕ) < hi := by
  obtain rfl := funext hg
  rw [Bool.and_eq_true] at h
  obtain ⟨S, hS, bound⟩ := exists_hasSum h.1 hf
  rw [hS.tsum_eq]
  exact ⟨hS.summable, lt_and_lt_of_isWithin h.2 bound⟩

/-- **Digits of a series.** Absolute convergence and strict bounds of the sum. -/
theorem tsum_bounds {K : ℕ} {lo hi : ℚ}
    (h : (C.isValid ts D && C.isWithin lo hi && C.isAbsolute K) = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D)
    (hg : ∀ i, g i = f (i + C.first)) :
    Summable g ∧ lo < tsum g ∧ tsum g < hi := by
  obtain rfl := funext hg
  rw [Bool.and_eq_true] at h
  have absolute := summable (Bool.and_eq_true _ _ ▸ h.1).1 hf h.2
  obtain ⟨-, bounds⟩ := conditional_tsum_bounds h.1 hf hg
  rw [(SeriesTail.hasSum_conditional absolute.hasSum).tsum_eq] at bounds
  exact ⟨absolute, bounds⟩

/-- The exact limit of the partial sums, when the radius is `0`. -/
theorem conditional_hasSum {v : ℚ}
    (h : (C.isValid ts D && decide (C.enclosure = (v, 0))) = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D)
    (hg : ∀ i, g i = f (i + C.first)) :
    HasSum g v (.conditional ℕ) := by
  obtain rfl := funext hg
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨S, hS, bound⟩ := exists_hasSum h.1 hf
  rw [h.2, Rat.cast_zero, abs_nonpos_iff, sub_eq_zero] at bound
  rwa [← bound]

/-- The exact sum, when the radius is `0`. -/
theorem hasSum {K : ℕ} {v : ℚ}
    (h : (C.isValid ts D && decide (C.enclosure = (v, 0)) && C.isAbsolute K) = true)
    (hf : ∀ k ≥ C.first, IsFraction (seriesPoint k) (f k) ts D)
    (hg : ∀ i, g i = f (i + C.first)) :
    HasSum g v := by
  obtain rfl := funext hg
  rw [Bool.and_eq_true] at h
  have absolute := (summable (Bool.and_eq_true _ _ ▸ h.1).1 hf h.2).hasSum
  have value := (SeriesTail.hasSum_conditional absolute).unique (conditional_hasSum h.1 hf hg)
  rwa [value] at absolute

end SeriesCertificate

end CAS.ClosedForm
