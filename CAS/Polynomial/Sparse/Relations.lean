/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Polynomial.Sparse.WrittenTerms

/-!
# Consequences, elimination and relations from an ideal certificate

What a Gröbner basis for the lexicographic order says about polynomial equations and about rational
functions, for the certificates of `CAS.Polynomial.Sparse.IdealCertificate`. The statements use the
written form of the polynomials (`CAS.Polynomial.Sparse.WrittenTerms`).

## Main definitions

* `graph k functions factors`: the polynomials `u E - 1` and `Dⱼ xⱼ - Nⱼ` of the graph of rational
  functions `xⱼ = Nⱼ / Dⱼ` of `k` parameters, where `E` is the product of the factors.
* `functionsHold`: the check that each `Dⱼ` is one of the factors or `1`.
* `implies ps q`: the implication `p₁ → p₂ → … → q`.

## Main results

* `Certificate.written_kept_eq_zero`: the basis elements without the first `k` variables vanish at
  every solution of the inputs, in every commutative `ℚ`-algebra.
* `Certificate.comap_span_writtenSet`: they generate the elimination ideal of the inputs.
* `forall_implies_aeval_eq_zero_iff`: for the graph of rational functions of real parameters they
  generate the ideal of all polynomial relations with rational coefficients between the functions.
* `not_exists_aeval_eq`: a function is not a polynomial in other ones when no leading monomial of
  the basis divides its variable.

## Implementation notes

The parameters are real numbers and the coefficients of the relations are rational. The relations
with real coefficients are combinations of these, which the theorems do not state.
-/

@[expose] public section

namespace CAS.Polynomial.IntegerPoint

open MvPolynomial

namespace Certificate

variable {c : Certificate}

/-! ## Consequences of a system -/

/-- The elements of the basis without the first `k` variables vanish wherever the inputs do, in
every `ℚ`-algebra. -/
theorem aeval_kept_eq_zero {k m : ℕ} (h : c.isValid (k + m) = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) {R : Type*} [CommRing R] [Algebra ℚ R] {v : Fin (k + m) → R}
    (hv : ∀ p ∈ c.given, aeval v (toRat (k + m) p) = 0) :
    ∀ p ∈ c.kept k, aeval (fun j ↦ v (Fin.natAdd k j)) (toRat m p) = 0 := by
  intro p hp
  have hmem : toRat m p ∈ (c.ideal (k + m)).comap (rename (Fin.natAdd k) :
      MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + m)) ℚ) := by
    rw [comap_ideal h hs hg]
    exact Ideal.subset_span (List.mem_map_of_mem hp)
  rw [Ideal.mem_comap, ideal_eq_span_given c _ hs] at hmem
  have hle : Ideal.span {f | f ∈ c.given.map (toRat (k + m))} ≤ RingHom.ker (aeval (R := ℚ) v) :=
    Ideal.span_le.mpr fun f hf ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
      exact hv q hq
  have : aeval v (rename (Fin.natAdd k) (toRat m p)) = 0 := RingHom.mem_ker.mp (hle hmem)
  rwa [aeval_rename] at this

/-- The kept elements of the basis are in the last `m` variables. -/
theorem length_of_mem_kept {k m : ℕ} (h : c.isValid (k + m) = true) {p : Terms}
    (hp : p ∈ c.kept k) : ∀ t ∈ p, t.2.length = m := by
  simp only [kept, List.mem_map, List.mem_filter] at hp
  obtain ⟨l, -, rfl⟩ := hp
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  rw [List.length_drop, length_eq_of_mem h hs, Nat.add_sub_cancel_left]

/-- `aeval_kept_eq_zero` for the written forms: `vs` are the values of the variables that are
eliminated and `ws` those of the others. -/
theorem written_kept_eq_zero {k m : ℕ} (h : c.isValid (k + m) = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) {K : List Terms} (hK : c.kept k = K) {R : Type*} [CommRing R]
    [Algebra ℚ R] {vs ws : List R} (hvs : vs.length = k) (hws : ws.length = m)
    (hv : c.given.Forall fun p ↦ written (vs ++ ws) p = 0) :
    K.Forall fun p ↦ written ws p = 0 := by
  subst hK
  rw [List.forall_iff_forall_mem] at hv ⊢
  have hl : (vs ++ ws).length = k + m := by rw [List.length_append, hvs, hws]
  intro p hp
  rw [written_eq_aeval hws (length_of_mem_kept h hp)]
  convert aeval_kept_eq_zero h hs hg (v := fun i ↦ (vs ++ ws).getD i 0) (fun q hq ↦ ?_) p hp using 3
  · funext j
    simp [List.getD_eq_getElem?_getD, ← hvs, List.getElem?_append_right]
  · rw [← written_eq_aeval hl (length_of_mem_given h hq)]
    exact hv q hq

/-- `comap_ideal` for the written forms, where `xs` are the variables of the ideal and `ys` those
that are kept. -/
theorem comap_span_writtenSet {k m : ℕ} (h : c.isValid (k + m) = true) (hs : c.spans = true)
    (hg : c.isGroebner = true) {K : List Terms} (hK : c.kept k = K)
    {xs : List (MvPolynomial (Fin (k + m)) ℚ)} (hx : xs = List.ofFn X)
    {ys : List (MvPolynomial (Fin m) ℚ)} (hy : ys = List.ofFn X) :
    (Ideal.span (writtenSet xs c.given)).comap (rename (Fin.natAdd k) :
        MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + m)) ℚ) =
      Ideal.span (writtenSet ys K) := by
  subst hK
  rw [← span_writtenSet hx fun p hp ↦ length_of_mem_given h hp, ← ideal_eq_span_given c _ hs,
    comap_ideal h hs hg, span_writtenSet hy fun p hp ↦ length_of_mem_kept h hp]

end Certificate

/-! ## Relations between rational functions

The graph of `xⱼ = Nⱼ / Dⱼ` for polynomials `Nⱼ`, `Dⱼ` in `k` parameters, where a product `E` of
polynomials is not zero. The variables of its ideal are `u`, then the parameters, then the `xⱼ`. -/

/-- The polynomial `p` in the parameters times `u ^ a` and the monomial with exponents `b` in the
functions. -/
def lift (a : ℕ) (b : List ℕ) (p : Terms) : Terms := p.map fun t ↦ (t.1, a :: t.2 ++ b)

/-- The product of some polynomials in `k` variables. -/
def productTerms (k : ℕ) : List Terms → Terms
  | [] => [(1, List.replicate k 0)]
  | p :: ps => mulTerms p (productTerms k ps)

/-- The exponents of the `j`-th of `m` functions. -/
def unitExponents (m j : ℕ) : List ℕ := (List.range m).map fun i ↦ if Nat.beq i j then 1 else 0

/-- The polynomials `Dⱼ xⱼ - Nⱼ`, for `j`, `j + 1`, …. -/
def graphOf (m : ℕ) : ℕ → List (Terms × Terms) → List Terms
  | _, [] => []
  | j, r :: rs => (lift 0 (unitExponents m j) r.2 ++
      lift 0 (List.replicate m 0) (r.1.map fun t ↦ (-t.1, t.2))) :: graphOf m (j + 1) rs

/-- The polynomials `u E - 1` and `Dⱼ xⱼ - Nⱼ`. -/
def graph (k : ℕ) (functions : List (Terms × Terms)) (factors : List Terms) : List Terms :=
  (lift 1 (List.replicate functions.length 0) (productTerms k factors) ++
    [(-1, List.replicate (1 + k + functions.length) 0)]) :: graphOf functions.length 0 functions

private theorem toRat_append (n : ℕ) (p q : Terms) : toRat n (p ++ q) = toRat n p + toRat n q := by
  induction p with
  | nil => simp
  | cons t p ih => rw [List.cons_append, toRat_cons, toRat_cons, ih, add_assoc]

private theorem toRat_neg (n : ℕ) (p : Terms) :
    toRat n (p.map fun t ↦ (-t.1, t.2)) = -toRat n p := by
  induction p with
  | nil => simp
  | cons t p ih => rw [List.map_cons, toRat_cons, toRat_cons, ih, neg_add]; simp

private theorem toRat_productTerms (k : ℕ) : ∀ {ps : List Terms},
    (∀ p ∈ ps, ∀ t ∈ p, t.2.length = k) → toRat k (productTerms k ps) = (ps.map (toRat k)).prod ∧
      ∀ t ∈ productTerms k ps, t.2.length = k
  | [], _ => by
    refine ⟨?_, by simp [productTerms]⟩
    rw [productTerms, toRat_cons, exponents_replicate_zero]
    simp
  | p :: ps, h => by
    obtain ⟨h₁, h₂⟩ := toRat_productTerms k (ps := ps) fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
    have hp := h p List.mem_cons_self
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.map_cons, List.prod_cons, ← h₁, productTerms, toRat,
        (mulTerms_spec [] k k p _ hp h₂).2.2, map_mul]
      rfl
    · obtain ⟨q, hq, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [List.length_zipWith, hp q hq, h₂ s hs, min_self]

section Graph

variable {k m : ℕ}

/-- The variable of a parameter. -/
private def parameter (m : ℕ) (s : Fin k) : Fin (1 + k + m) := Fin.castAdd m (Fin.natAdd 1 s)

private theorem toRat_lift (a : ℕ) {b : List ℕ} {p : Terms} (hp : ∀ t ∈ p, t.2.length = k) :
    toRat (1 + k + m) (lift a b p) =
      monomial (exponents (1 + k + m) (a :: List.replicate k 0 ++ b)) 1 *
        rename (parameter m) (toRat k p) := by
  have hinj : Function.Injective (parameter (k := k) m) := fun s t h ↦ by
    have := congrArg Fin.val h
    simp only [parameter, Fin.val_castAdd, Fin.val_natAdd] at this
    exact Fin.ext (by omega)
  induction p with
  | nil => simp [lift]
  | cons t p ih =>
    have ht := hp t List.mem_cons_self
    rw [toRat_cons, map_add, mul_add, ← ih fun t ht ↦ hp t (List.mem_cons_of_mem _ ht),
      rename_monomial, monomial_mul_monomial, one_mul]
    change toRat _ ((t.1, a :: t.2 ++ b) :: lift a b p) = _
    rw [toRat_cons]
    refine congrArg (monomial · (t.1 : ℚ) + _) ?_
    ext i
    rw [add_apply, exponents_apply, exponents_apply]
    have key (j : ℕ) : (a :: t.2 ++ b).getD j 0 = (a :: List.replicate k 0 ++ b).getD j 0 +
        if 1 ≤ j then t.2.getD (j - 1) 0 else 0 := by
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hj : j < k
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simpa using hj)]
          simp [hj]
        · rw [List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simpa using hj)]
          simp [ht, List.getElem?_eq_none (show t.2.length ≤ j by omega)]
    rw [key]
    congr 1
    by_cases hi : ∃ s : Fin k, parameter m s = i
    · obtain ⟨s, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      simp [parameter]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
      split
      · refine List.getD_eq_default _ _ ?_
        by_contra hlt
        exact hi ⟨⟨(i : ℕ) - 1, by omega⟩, Fin.ext (by simp [parameter]; omega)⟩
      · rfl

private theorem monomial_first (a : ℕ) :
    monomial (exponents (1 + k + m) (a :: List.replicate k 0 ++ List.replicate m 0)) (1 : ℚ) =
      X (Fin.castAdd m (Fin.castAdd k 0)) ^ a := by
  rw [X_pow_eq_monomial]
  refine congrArg (monomial · (1 : ℚ)) ?_
  ext i
  rw [exponents_apply, Finsupp.single_apply]
  split
  · next h => subst h; simp
  · next h =>
    have h0 : (i : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext (by simp [h']))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hj]
    change (List.replicate k 0 ++ List.replicate m 0).getD j 0 = 0
    rw [List.replicate_append_replicate]
    simp

private theorem monomial_unit (j : Fin m) :
    monomial (exponents (1 + k + m) (0 :: List.replicate k 0 ++ unitExponents m j)) (1 : ℚ) =
      X (Fin.natAdd (1 + k) j) := by
  refine congrArg (monomial · (1 : ℚ)) ?_
  ext i
  rw [exponents_apply, Finsupp.single_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      ← List.replicate_succ]
    simp [List.getElem?_replicate]
    split <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_replicate, Fin.val_natAdd,
      show 1 + k + (i : ℕ) - (k + 1) = i by omega, unitExponents]
    by_cases h : i = j
    · subst h
      simp
    · have : (i : ℕ) ≠ j := fun h' ↦ h (Fin.ext h')
      simp [this, h]

/-- The polynomial `D x - N` of the graph for the `j`-th function `N / D`. -/
private theorem toRat_function (j : Fin m) {r : Terms × Terms} (h₁ : ∀ t ∈ r.1, t.2.length = k)
    (h₂ : ∀ t ∈ r.2, t.2.length = k) :
    toRat (1 + k + m) (lift 0 (unitExponents m j) r.2 ++
      lift 0 (List.replicate m 0) (r.1.map fun t ↦ (-t.1, t.2))) =
        rename (parameter m) (toRat k r.2) * X (Fin.natAdd (1 + k) j) -
          rename (parameter m) (toRat k r.1) := by
  rw [toRat_append, toRat_lift _ h₂, toRat_lift _ (fun t ht ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact h₁ s hs), toRat_neg, monomial_unit,
    monomial_first, pow_zero, one_mul, map_neg, mul_comm, sub_eq_add_neg]

private theorem mem_graphOf {m : ℕ} : ∀ {rs : List (Terms × Terms)} {i : ℕ} {p : Terms},
    p ∈ graphOf m i rs ↔ ∃ (j : ℕ) (hj : j < rs.length), p =
      lift 0 (unitExponents m (i + j)) rs[j].2 ++
        lift 0 (List.replicate m 0) (rs[j].1.map fun t ↦ (-t.1, t.2))
  | [], _, _ => by simp [graphOf]
  | r :: rs, i, p => by
    rw [graphOf, List.mem_cons, mem_graphOf]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨j + 1, by simpa using hj, by simp [add_assoc, add_comm 1 j]⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact .inl rfl
      | succ j => exact .inr ⟨j, by simpa using hj, by simp [add_assoc, add_comm 1 j]⟩

/-- The checks of the functions `N / D` and of the factors of `E`: all are in `k` variables, and
each `D` is a factor or the constant `1`. -/
def functionsHold (k : ℕ) (functions : List (Terms × Terms)) (factors : List Terms) : Bool :=
  let fits (p : Terms) : Bool := p.all fun t ↦ Nat.beq t.2.length k
  functions.all (fun r ↦ fits r.1 && fits r.2 &&
    (decide (r.2 = [(1, List.replicate k 0)]) || factors.any fun p ↦ decide (r.2 = p))) &&
      factors.all fits

/-- The relations between rational functions of real parameters. For the certificate of the graph of
`xⱼ = Nⱼ / Dⱼ` with `E ≠ 0`, a polynomial `P` vanishes at the values of the functions for all
parameters with `E ≠ 0` exactly when it lies in the ideal of the basis elements in the `xⱼ`
alone. -/
theorem forall_aeval_eq_zero_iff {c : Certificate} (h : c.isValid (1 + k + m) = true)
    (hs : c.spans = true) (hg : c.isGroebner = true) {functions : List (Terms × Terms)}
    {factors : List Terms} (hf : functionsHold k functions factors = true)
    (hm : functions.length = m) (hc : c.given = graph k functions factors)
    (P : MvPolynomial (Fin m) ℚ) :
    (∀ t : Fin k → ℝ, (∀ p ∈ factors, aeval t (toRat k p) ≠ 0) →
      aeval (fun j : Fin m ↦ aeval t (toRat k (functions.getD j ([], [])).1) /
        aeval t (toRat k (functions.getD j ([], [])).2)) P = 0) ↔
      P ∈ Ideal.span {f | f ∈ (c.kept (1 + k)).map (toRat m)} := by
  subst hm
  simp only [functionsHold, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true] at hf
  obtain ⟨hr, hF⟩ := hf
  replace hF : ∀ p ∈ factors, ∀ t ∈ p, t.2.length = k :=
    fun p hp t ht ↦ Nat.eq_of_beq_eq_true (hF p hp t ht)
  obtain ⟨hE, hEl⟩ := toRat_productTerms k hF
  have h₁ (j : Fin functions.length) : ∀ t ∈ functions[j].1, t.2.length = k :=
    fun t ht ↦ Nat.eq_of_beq_eq_true ((hr _ (List.getElem_mem j.isLt)).1.1 t ht)
  have h₂ (j : Fin functions.length) : ∀ t ∈ functions[j].2, t.2.length = k :=
    fun t ht ↦ Nat.eq_of_beq_eq_true ((hr _ (List.getElem_mem j.isLt)).1.2 t ht)
  have hD (j : Fin functions.length) :
      toRat k functions[j].2 ∣ toRat k (productTerms k factors) := by
    rw [hE]
    rcases (hr _ (List.getElem_mem j.isLt)).2 with h1 | ⟨p, hp, h1⟩
    · rw [Fin.getElem_fin, h1, toRat_cons, toRat_nil, add_zero, exponents_replicate_zero]
      simp
    · rw [Fin.getElem_fin, h1]
      exact List.dvd_prod (List.mem_map_of_mem hp)
  have hgetD (j : Fin functions.length) : functions.getD j ([], []) = functions[j] := by simp
  simp only [hgetD]
  have hmem (p : Terms) (hp : p ∈ graph k functions factors) :
      toRat (1 + k + functions.length) p ∈ c.ideal (1 + k + functions.length) := by
    rw [Certificate.ideal_eq_span_given c _ hs, hc]
    exact Ideal.subset_span (List.mem_map_of_mem hp)
  have hunit : toRat (1 + k + functions.length) (lift 1 (List.replicate functions.length 0)
      (productTerms k factors) ++ [(-1, List.replicate (1 + k + functions.length) 0)]) =
        X (Fin.castAdd _ (Fin.castAdd k 0)) *
          rename (parameter _) (toRat k (productTerms k factors)) - 1 := by
    rw [toRat_append, toRat_lift _ hEl, monomial_first, pow_one, toRat_cons, toRat_nil, add_zero,
      exponents_replicate_zero, sub_eq_add_neg]
    simp
  have hrename {ι : Type} (f : ι → Fin (1 + k + functions.length)) (p : MvPolynomial ι ℚ) :
      aeval (fun s ↦ (X (f s) : MvPolynomial (Fin (1 + k + functions.length)) ℚ)) p =
        rename f p := by
    rw [← aeval_X_left_apply (rename f p), aeval_rename]
    rfl
  rw [← Certificate.comap_ideal h hs hg, Ideal.mem_comap]
  change _ ↔ rename (Fin.natAdd (1 + k)) P ∈ _
  rw [← hrename]
  have key := Elimination.forall_aeval_div_eq_zero_iff (N := fun j ↦ toRat k functions[j].1)
    (D := fun j ↦ toRat k functions[j].2) hD (I := c.ideal (1 + k + functions.length))
    (u := X (Fin.castAdd _ (Fin.castAdd k 0))) (T := fun s ↦ X (parameter _ s))
    (x := fun j ↦ X (Fin.natAdd (1 + k) j)) ?_ ?_ ?_ P
  · refine Iff.trans (forall_congr' fun t ↦ imp_congr_left ?_) key
    rw [hE, map_list_prod, Ne, List.prod_eq_zero_iff]
    simp
  · rw [hrename, ← hunit]
    exact hmem _ List.mem_cons_self
  · intro j
    rw [hrename, hrename, ← toRat_function j (h₁ j) (h₂ j)]
    exact hmem _ (List.mem_cons_of_mem _ (mem_graphOf.mpr ⟨j, j.isLt, by simp⟩))
  · intro t ht
    let v : Fin (1 + k + functions.length) → ℝ := Fin.append
      (Fin.append (fun _ ↦ (aeval t (toRat k (productTerms k factors)))⁻¹) t)
      fun j ↦ aeval t (toRat k functions[j].1) / aeval t (toRat k functions[j].2)
    have hv (p : MvPolynomial (Fin k) ℚ) : aeval v (rename (parameter _) p) = aeval t p := by
      rw [aeval_rename]
      congr 2
      funext s
      simp [v, parameter]
    refine ⟨aeval v, fun a ha ↦ ?_, fun j ↦ by simp [v]⟩
    rw [Certificate.ideal_eq_span_given c _ hs, hc] at ha
    suffices hle : Ideal.span {f | f ∈ (graph k functions factors).map
        (toRat (1 + k + functions.length))} ≤
          RingHom.ker (aeval v : MvPolynomial _ ℚ →ₐ[ℚ] ℝ).toRingHom from
      RingHom.mem_ker.mp (hle ha)
    refine Ideal.span_le.mpr fun f hf ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    refine RingHom.mem_ker.mpr ?_
    change aeval v (toRat _ p) = 0
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hunit, map_sub, map_mul, hv, aeval_X, map_one]
      simp [v, ht]
    · obtain ⟨j, hj, rfl⟩ := mem_graphOf.mp hp
      have := toRat_function ⟨j, hj⟩ (h₁ ⟨j, hj⟩) (h₂ ⟨j, hj⟩)
      simp only [zero_add] at this ⊢
      rw [show functions[j] = functions[(⟨j, hj⟩ : Fin _)] from rfl, this, map_sub, map_mul, hv,
        hv, aeval_X]
      simp only [v, Fin.append_right]
      rw [mul_div_cancel₀ _ fun h0 ↦ ht ?_, sub_self]
      obtain ⟨F, hF⟩ := hD ⟨j, hj⟩
      rw [hF, map_mul, h0, zero_mul]

end Graph

/-! ### The written form -/

/-- `q` under the hypotheses of a list. -/
def implies : List Prop → Prop → Prop
  | [], q => q
  | p :: ps, q => p → implies ps q

/-- `implies ps q` says that `q` follows from the conjunction of `ps`. -/
theorem implies_iff : ∀ {ps : List Prop} {q : Prop}, implies ps q ↔ (ps.Forall id → q)
  | [], q => by simp [implies]
  | p :: ps, q => by rw [implies, implies_iff, List.forall_cons, and_imp]; rfl

/-- The relations between rational functions of real parameters, `forall_aeval_eq_zero_iff` for
functions and conditions as they are written: `value t` are the functions at the parameters `t` and
`conditions t` say that no denominator is zero. -/
theorem forall_implies_aeval_eq_zero_iff {c : Certificate} {k m : ℕ}
    (h : c.isValid (1 + k + m) = true) (hs : c.spans = true) (hg : c.isGroebner = true)
    {functions : List (Terms × Terms)} {factors : List Terms}
    (hf : functionsHold k functions factors = true) (hm : functions.length = m)
    (hc : c.given = graph k functions factors) {K : List Terms} (hK : c.kept (1 + k) = K)
    {ys : List (MvPolynomial (Fin m) ℚ)} (hy : ys = List.ofFn X)
    {conditions : (Fin k → ℝ) → List Prop} {value : (Fin k → ℝ) → Fin m → ℝ}
    (h₁ : ∀ t, implies (conditions t) (factors.Forall fun p ↦ written (List.ofFn t) p ≠ 0))
    (h₂ : ∀ t, (factors.Forall fun p ↦ written (List.ofFn t) p ≠ 0) → (conditions t).Forall id)
    (h₃ : ∀ t, implies (conditions t) (List.ofFn (value t) =
      functions.map fun r ↦ written (List.ofFn t) r.1 / written (List.ofFn t) r.2))
    (P : MvPolynomial (Fin m) ℚ) :
    (∀ t, implies (conditions t) (aeval (value t) P = 0)) ↔
      P ∈ Ideal.span (writtenSet ys K) := by
  subst hK
  rw [← span_writtenSet hy fun p hp ↦ Certificate.length_of_mem_kept h hp,
    ← forall_aeval_eq_zero_iff h hs hg hf hm hc]
  simp only [functionsHold, Bool.and_eq_true, List.all_eq_true] at hf
  have hw (t : Fin k → ℝ) {p : Terms} (hp : ∀ s ∈ p, s.2.length.beq k = true) :
      written (List.ofFn t) p = aeval t (toRat k p) := by
    rw [written_eq_aeval (by simp) fun s hs ↦ Nat.eq_of_beq_eq_true (hp s hs)]
    congr 2
    funext i
    simp
  refine forall_congr' fun t ↦ ?_
  have hiff : (conditions t).Forall id ↔ ∀ p ∈ factors, aeval t (toRat k p) ≠ 0 := by
    have : (factors.Forall fun p ↦ written (List.ofFn t) p ≠ 0) ↔
        ∀ p ∈ factors, aeval t (toRat k p) ≠ 0 := by
      rw [List.forall_iff_forall_mem]
      exact forall₂_congr fun p hp ↦ by rw [hw t (hf.2 p hp)]
    rw [← this]
    exact ⟨implies_iff.mp (h₁ t), h₂ t⟩
  rw [implies_iff, hiff]
  refine imp_congr_right fun hcond ↦ ?_
  have hvalue : value t = fun j : Fin m ↦ aeval t (toRat k (functions.getD j ([], [])).1) /
      aeval t (toRat k (functions.getD j ([], [])).2) := by
    funext j
    have hj : (j : ℕ) < functions.length := hm ▸ j.isLt
    have := congrArg (·[(j : ℕ)]?) (implies_iff.mp (h₃ t) (hiff.mpr hcond))
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
    rw [this, List.getD_eq_getElem _ _ hj, hw t (hf.1 _ (List.getElem_mem hj)).1.1,
      hw t (hf.1 _ (List.getElem_mem hj)).1.2]
  rw [hvalue]

/-- The exponents of the `(k + 1)`-th of `k + (n + 1)` variables. -/
def pivotExponents (k n : ℕ) : List ℕ := List.replicate k 0 ++ 1 :: List.replicate n 0

private theorem exponents_pivotExponents (k n : ℕ) :
    exponents (k + (n + 1)) (pivotExponents k n) = Finsupp.single (Fin.natAdd k 0) 1 := by
  ext i
  rw [exponents_apply, Finsupp.single_apply, List.getD_eq_getElem?_getD, pivotExponents]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [ite_eq_right fun h ↦ ?_]
    · rw [Fin.val_castAdd, List.getElem?_append_left (by simp)]
      simp
    · have := congrArg Fin.val h
      simp at this
      omega
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp
    · rw [ite_eq_right fun h ↦ ?_]
      · simp
      · have := congrArg Fin.val h
        simp at this

/-- A variable minus a polynomial in the later variables is not in the ideal when no leading
monomial of the basis divides the variable. -/
theorem Certificate.X_sub_rename_notMem {c : Certificate} {k n : ℕ}
    (h : c.isValid (k + (n + 1)) = true) (hs : c.spans = true) (hg : c.isGroebner = true)
    (hc : c.isStandard (pivotExponents k n) = true) (P : MvPolynomial (Fin n) ℚ) :
    X (Fin.natAdd k 0) - rename (fun j ↦ Fin.natAdd k (Fin.succ j)) P ∉ c.ideal (k + (n + 1)) := by
  have hlt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree
      (rename (fun j : Fin n ↦ Fin.natAdd k (Fin.succ j)) P)) < MonomialOrder.lex.toSyn
        (MonomialOrder.lex.degree (X (R := ℚ) (Fin.natAdd k (0 : Fin (n + 1))))) := by
    have hzero (i : Fin (k + (n + 1))) (hi : (i : ℕ) ≤ k) : MonomialOrder.lex.degree
        (rename (fun j : Fin n ↦ Fin.natAdd k (Fin.succ j)) P) i = 0 := by
      by_cases hP : rename (fun j : Fin n ↦ Fin.natAdd k (Fin.succ j)) P = 0
      · rw [hP, MonomialOrder.degree_zero, zero_apply]
      · by_contra hne
        have hvars := (MvPolynomial.mem_vars_iff_mem_support i).mpr
          ⟨_, MonomialOrder.lex.degree_mem_support hP, Finsupp.mem_support_iff.mpr hne⟩
        obtain ⟨j, -, hj⟩ := mem_vars_rename _ _ hvars
        have := congrArg Fin.val hj
        simp at this
        omega
    rw [MonomialOrder.lex_lt_iff, MonomialOrder.degree_X, Finsupp.Lex.lt_iff]
    refine ⟨Fin.natAdd k 0, fun j hj ↦ ?_, ?_⟩
    · have hj' : (j : ℕ) < k := by simpa using Fin.lt_def.mp hj
      change MonomialOrder.lex.degree _ j = Finsupp.single _ _ j
      rw [hzero j hj'.le, Finsupp.single_apply, ite_eq_right hj.ne]
    · change MonomialOrder.lex.degree _ _ < Finsupp.single _ _ _
      rw [hzero _ (by simp), Finsupp.single_eq_same]
      exact one_pos
  have hdeg := MonomialOrder.degree_sub_of_lt hlt
  refine notMem_ideal h hs hg (fun h0 ↦ ?_) (by simp [pivotExponents]) ?_ hc
  · rw [h0, MonomialOrder.degree_X, MonomialOrder.degree_zero] at hdeg
    simpa using congrArg (· (Fin.natAdd k 0)) hdeg
  · rw [hdeg, MonomialOrder.degree_X, exponents_pivotExponents]

/-- The first of some functions is not a polynomial in the others with rational coefficients when
`hiff` describes the relations between all of them, as `forall_implies_aeval_eq_zero_iff` does, and
no leading monomial of the basis divides the variable of the first function. -/
theorem not_exists_aeval_eq {c : Certificate} {k n : ℕ} (h : c.isValid (k + (n + 1)) = true)
    (hs : c.spans = true) (hg : c.isGroebner = true) {K : List Terms} (hK : c.kept k = K)
    {ys : List (MvPolynomial (Fin (n + 1)) ℚ)} (hy : ys = List.ofFn X)
    (hc : c.isStandard (pivotExponents k n) = true) {ι : Type*} {conditions : ι → List Prop}
    {value : ι → Fin (n + 1) → ℝ} (hiff : ∀ P : MvPolynomial (Fin (n + 1)) ℚ,
      (∀ t, implies (conditions t) (aeval (value t) P = 0)) ↔ P ∈ Ideal.span (writtenSet ys K)) :
    ¬ ∃ P : MvPolynomial (Fin n) ℚ, ∀ t, implies (conditions t)
      (value t 0 = aeval (fun j ↦ value t (Fin.succ j)) P) := by
  rintro ⟨P, hP⟩
  have hmem : X 0 - rename Fin.succ P ∈ Ideal.span (writtenSet ys K) :=
    (hiff _).mp fun t ↦ implies_iff.mpr fun ht ↦ by
      rw [map_sub, aeval_X, aeval_rename, implies_iff.mp (hP t) ht]
      exact sub_self _
  subst hK
  rw [← span_writtenSet hy fun p hp ↦ Certificate.length_of_mem_kept h hp,
    ← Certificate.comap_ideal h hs hg, Ideal.mem_comap] at hmem
  refine Certificate.X_sub_rename_notMem h hs hg hc P ?_
  simpa [rename_rename, Function.comp_def] using hmem

end CAS.Polynomial.IntegerPoint
end
