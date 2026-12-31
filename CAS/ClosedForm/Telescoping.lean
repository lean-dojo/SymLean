/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.HypergeometricTerm

/-!
# Recurrences and closed forms of hypergeometric sums

Let `F(n, k)` be a sum of hypergeometric terms and `S(n) = ∑ k < u n + v, F(n, k)`. Zeilberger's
method of creative telescoping looks for polynomials `c₀, …, c_J` in `n` and for a hypergeometric
term `G` with

`c₀(n) F(n, k) + ⋯ + c_J(n) F(n + J, k) = G(n, k + 1) - G(n, k)`.

The sum over `k` is then a recurrence for `S`, whose right side consists of the values of `G` at
the ends of the range and of the terms of the sums `S(n + j)` beyond it. We check the identity for
`k < u n + v - 1` and compute the ends of the range apart, so that no factor `Γ(L)` is evaluated
at a pole. Both checks are linear relations between hypergeometric terms (`Term.sumVanishes`).
The recurrence holds for `n ≥ s`, where `u s + v ≥ 1`, so that the range is not empty.

A closed form `C(n)` of `S(n)` is checked against the recurrence and against the first `s + J`
values.
All coefficients and affine forms may contain further real variables.

## Main definitions

* `rangeSum`: the sum `S(n)`.
* `Telescoper`: the polynomials `cⱼ` and the term `G`.
* `Telescoper.checksRecurrence`, `Telescoper.checksClosedForm`: the checks.

## Main results

* `Telescoper.recurrence`: the recurrence for `S`.
* `Telescoper.rangeSum_eq`: the closed form of `S`.

## References

* Doron Zeilberger, "The method of creative telescoping", *Journal of Symbolic Computation* 11
  (1991), no. 3, pp. 195-204, <https://doi.org/10.1016/S0747-7171(08)80044-2>.
* Marko Petkovšek, Herbert S. Wilf and Doron Zeilberger, *A = B*, A K Peters (1996), chapter 6.
-/

@[expose] public section

namespace CAS.ClosedForm

open CAS.Verified

variable {m : ℕ}

/-- The point with the coordinates `n`, `k` and `y`. -/
def point (n k : ℝ) (y : Fin m → ℝ) : Fin (m + 2) → ℝ := Matrix.vecCons n (Matrix.vecCons k y)

/-- The substitution of affine forms for the first two variables. -/
def substitution (L M : Affine (m + 2)) : Fin (m + 2) → Affine (m + 2) :=
  Fin.cons L (Fin.cons M fun i ↦ .coord i.succ.succ)

/-- At the point `(n, k, y)` the forms of `substitution L M` have the values of `L` and `M`, then
`y`. -/
theorem eval_substitution (L M : Affine (m + 2)) (n k : ℝ) (y : Fin m → ℝ) :
    (fun i ↦ (substitution L M i).eval (point n k y)) =
      point (L.eval (point n k y)) (M.eval (point n k y)) y := by
  funext i
  refine Fin.cases rfl (fun i ↦ Fin.cases rfl (fun i ↦ ?_) i) i
  exact Affine.eval_coord _ _

/-- The terms with affine forms in place of the first two variables. -/
def substSum (L M : Affine (m + 2)) (ts : List (Term (m + 2))) : List (Term (m + 2)) :=
  ts.map (Term.subst (substitution L M))

/-- The sum of the substituted terms at `(n, k, y)` is that of the terms at `(L, M, y)`, with the
values of `L` and `M` at `(n, k, y)`. -/
theorem evalSum_substSum (L M : Affine (m + 2)) (ts : List (Term (m + 2))) (n k : ℝ)
    (y : Fin m → ℝ) : Term.evalSum (point n k y) (substSum L M ts) =
      Term.evalSum (point (L.eval (point n k y)) (M.eval (point n k y)) y) ts := by
  rw [substSum, Term.evalSum_map_subst, eval_substitution]

/-- The terms with the opposite sum. -/
def negSum (ts : List (Term (m + 2))) : List (Term (m + 2)) := ts.map (Term.scale (.int (-1)))

/-- The sum of the terms of `negSum ts` is the opposite of the sum of `ts`. -/
theorem evalSum_negSum (x : Fin (m + 2) → ℝ) (ts : List (Term (m + 2))) :
    Term.evalSum x (negSum ts) = -Term.evalSum x ts := by
  simp [negSum, Term.evalSum_map_scale]

/-- The sum of the terms `F(n, k)` for `k < u n + v`, empty for `u n + v ≤ 0`. -/
noncomputable def rangeSum (u : ℕ) (v : ℤ) (F : List (Term (m + 2))) (y : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (u * n + v).toNat, Term.evalSum (point n k y) F

/-- The data of creative telescoping: `∑ j, cⱼ(n) F(n + j, k) = G(n, k + 1) - G(n, k)`. -/
structure Telescoper (m : ℕ) where
  /-- The coefficients `c₀, …, c_{J - 1}`. The variable `k` in them stands for `0`. -/
  lower : List (Expr (Fin (m + 2)))
  /-- The coefficient `c_J`. The variable `k` in it stands for `0`. -/
  leading : Expr (Fin (m + 2))
  /-- The term `G`. -/
  primitive : List (Term (m + 2))
  /-- The groups of `Term.sumVanishes` for the identity in `n` and `k`. -/
  groups : List (List (Factor (m + 2)) × List ℕ)
  /-- The groups of `Term.sumVanishes` for the ends of the range. -/
  boundary : List (List (Factor (m + 2)) × List ℕ)
  /-- Whether the checks look for factors `1 / Γ(L)` that are `0`, the option of `Term.reduce`. -/
  poles : Bool

namespace Telescoper

/-- The coefficients with their positions. -/
def coefficients (T : Telescoper m) : List (Expr (Fin (m + 2)) × ℕ) :=
  (T.lower ++ [T.leading]).zipIdx

/-- The terms of `∑ j, cⱼ(n) f(j)`, for terms `f(j)`. -/
def combination (T : Telescoper m) (f : ℕ → List (Term (m + 2))) : List (Term (m + 2)) :=
  T.coefficients.flatMap fun (c, j) ↦
    (f j).map (Term.scale (c.mapVars fun i ↦ (substitution (.coord 0) (.ofRat 0) i).toExpr))

/-- The form `n + j`. -/
def shifted (j : ℕ) : Affine (m + 2) := (Affine.coord 0).addConst j

/-- The fact that `n - s` is a natural number. -/
def start (s : ℕ) : Bound (m + 2) := ((Affine.coord 0).addConst (-s)).natural

/-- The form `u n + v - 1 + l`. -/
def last (u : ℕ) (v : ℤ) (l : ℕ) : Affine (m + 2) :=
  ((Affine.coord 0).smul u).addConst ((v - 1 + l : ℤ) : ℚ)

/-- The facts for `n ≥ s` and `0 ≤ k < u n + v - 1`. -/
def insideFacts (facts : List (Bound (m + 2))) (u : ℕ) (v : ℤ) (s : ℕ) : List (Bound (m + 2)) :=
  (((last u v 0).add ((Affine.coord 1).smul (-1))).addConst (-1)).nonneg ::
    (facts ++ [(Affine.coord 1).natural, start s])

/-- The terms of `∑ j, cⱼ(n) F(n + j, k) - G(n, k + 1) + G(n, k)`. -/
def insideTerms (T : Telescoper m) (F : List (Term (m + 2))) : List (Term (m + 2)) :=
  T.combination (fun j ↦ substSum (shifted j) (.coord 1) F) ++
    (negSum (substSum (.coord 0) ((Affine.coord 1).addConst 1) T.primitive) ++ T.primitive)

/-- The terms of the right side of the recurrence of `S(n) = ∑ k < u n + v, F(n, k)`: the values of
`G` at the ends of the range, and the terms of `S(n + j)` for `k ≥ u n + v - 1`. -/
def endTerms (T : Telescoper m) (u : ℕ) (v : ℤ) (F : List (Term (m + 2))) : List (Term (m + 2)) :=
  T.combination (fun j ↦ (List.range (1 + u * j)).flatMap fun l ↦
      substSum (shifted j) (last u v l) F) ++
    (substSum (.coord 0) (last u v 0) T.primitive ++
      negSum (substSum (.coord 0) (.ofRat 0) T.primitive))

/-- Check the recurrence `∑ j, cⱼ(n) S(n + j) = R(n)`, `n ≥ s`, for the sum
`S(n) = ∑ k < u n + v, F(n, k)`. The facts are bounds of affine forms. -/
def checksRecurrence (T : Telescoper m) (facts : List (Bound (m + 2))) (u : ℕ) (v : ℤ) (s : ℕ)
    (F R : List (Term (m + 2))) : Bool :=
  decide (1 ≤ u * s + v) &&
  Term.sumVanishes (insideFacts facts u v s)
    ((T.insideTerms F).map (Term.reduce T.poles (insideFacts facts u v s))) T.groups &&
  Term.sumVanishes (facts ++ [start s])
    ((T.endTerms u v F ++ negSum R).map (Term.reduce T.poles (facts ++ [start s]))) T.boundary

/-- The sum `∑ j, cⱼ(n) s(n + j)`. -/
noncomputable def apply (T : Telescoper m) (y : Fin m → ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (T.coefficients.map fun (c, j) ↦ c.eval (point n 0 y) * s (n + j)).sum

private theorem evalSum_combination (T : Telescoper m) (f : ℕ → List (Term (m + 2))) (n k : ℝ)
    (y : Fin m → ℝ) : Term.evalSum (point n k y) (T.combination f) =
      (T.coefficients.map fun (c, j) ↦
        c.eval (point n 0 y) * Term.evalSum (point n k y) (f j)).sum := by
  rw [combination, Term.evalSum_flatMap]
  congr 2
  funext ⟨c, j⟩
  simp only [Term.evalSum_map_scale, Expr.eval_mapVars, Affine.eval_toExpr, eval_substitution,
    Affine.eval_coord, Affine.eval_ofRat, Rat.cast_zero]
  rfl

private theorem evalSum_reduce (poles : Bool) {facts : List (Bound (m + 2))} {x : Fin (m + 2) → ℝ}
    (hx : ∀ f ∈ facts, f.Holds x) (ts : List (Term (m + 2))) :
    Term.evalSum x (ts.map (Term.reduce poles facts)) = Term.evalSum x ts := by
  rw [Term.evalSum, Term.evalSum, List.map_map]
  congr 2
  exact funext fun t ↦ Term.eval_reduce poles hx t

private theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := rfl

private theorem eval_last {u n : ℕ} {v : ℤ} (hv : 1 ≤ u * n + v) (l : ℕ) (k : ℝ) (y : Fin m → ℝ) :
    (last u v l).eval (point n k y) = (((u * n + v - 1).toNat + l : ℕ) : ℝ) := by
  have : (point n k y : Fin (m + 2) → ℝ) 0 = n := rfl
  have h : (((u * n + v - 1).toNat : ℤ) : ℝ) = ((u * n + v - 1 : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at h
  rw [last, Affine.eval_addConst, Affine.eval_smul, Affine.eval_coord, this, Nat.cast_add, h]
  push_cast
  ring

private theorem eval_shifted (j n : ℕ) (k : ℝ) (y : Fin m → ℝ) :
    (shifted j).eval (point n k y) = ((n + j : ℕ) : ℝ) := by
  have : (point n k y : Fin (m + 2) → ℝ) 0 = n := rfl
  rw [shifted, Affine.eval_addConst, Affine.eval_coord, this]
  push_cast
  ring

/-- The recurrence of the sum `S(n) = ∑ k < u n + v, F(n, k)` for `n ≥ s`, when it passes the
check. -/
theorem recurrence {T : Telescoper m} {facts : List (Bound (m + 2))} {u s : ℕ} {v : ℤ}
    {F R : List (Term (m + 2))} (h : T.checksRecurrence facts u v s F R = true) {y : Fin m → ℝ}
    (hfacts : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y)) {n : ℕ} (hn : s ≤ n) :
    T.apply y (rangeSum u v F y) n = Term.evalSum (point n 0 y) R := by
  rw [checksRecurrence, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hv, inner⟩, ends⟩ := h
  have hv : 1 ≤ u * n + v := (of_decide_eq_true hv).trans <|
    add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)) v
  set K := (u * n + v - 1).toNat with hK
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hn
  have coord0 (k : ℝ) : (Affine.coord 0 : Affine (m + 2)).eval (point n k y) = n :=
    Affine.eval_coord _ _
  have coord1 (k : ℝ) : (Affine.coord 1 : Affine (m + 2)).eval (point n k y) = k :=
    Affine.eval_coord _ _
  -- The identity inside the range.
  have inside (k : ℕ) (hk : k < K) :
      (T.coefficients.map fun (c, j) ↦
        c.eval (point n 0 y) * Term.evalSum (point (n + j : ℕ) k y) F).sum =
      Term.evalSum (point n (k + 1 : ℕ) y) T.primitive -
        Term.evalSum (point n k y) T.primitive := by
    have facts' : ∀ f ∈ insideFacts facts u v s, f.Holds (point n k y) := by
      intro f hf
      simp only [insideFacts, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | hf | rfl | rfl
      · have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
        rw [Affine.holds_nonneg, Affine.eval_addConst, Affine.eval_add, Affine.eval_smul,
          eval_last hv, coord1]
        rw [Nat.add_zero, ← hK]
        push_cast
        linarith
      · exact hfacts _ _ f hf
      · exact Affine.holds_natural k (coord1 _)
      · refine Affine.holds_natural (n - s) ?_
        rw [Affine.eval_addConst, coord0]
        push_cast [hn]
        ring
    have zero := Term.sum_eval_eq_zero_of_sumVanishes inner facts'
    simp only [evalSum_reduce _ facts', insideTerms, Term.evalSum_append, evalSum_combination,
      evalSum_negSum, evalSum_substSum, eval_shifted, coord0, coord1, Affine.eval_addConst,
      Rat.cast_one] at zero
    push_cast
    push_cast at zero
    linarith
  -- The ends of the range.
  have facts' : ∀ f ∈ facts ++ [start s], f.Holds (point n 0 y) := by
    intro f hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · exact hfacts _ _ f hf
    · refine Affine.holds_natural (n - s) ?_
      rw [Affine.eval_addConst, coord0]
      push_cast [hn]
      ring
  have outside := Term.sum_eval_eq_zero_of_sumVanishes ends facts'
  simp only [evalSum_reduce _ facts', endTerms, Term.evalSum_append, evalSum_combination,
    evalSum_negSum, evalSum_substSum, eval_shifted, coord0, Term.evalSum_flatMap, eval_last hv,
    Affine.eval_ofRat, Rat.cast_zero, add_zero] at outside
  -- The sum of `F(n + j, k)` splits at `K`.
  have splits (j : ℕ) : rangeSum u v F y (n + j) =
      ∑ k ∈ Finset.range K, Term.evalSum (point (n + j : ℕ) k y) F +
        ((List.range (1 + u * j)).map fun l ↦
          Term.evalSum (point (n + j : ℕ) (K + l : ℕ) y) F).sum := by
    have : (u * (n + j : ℕ) + v).toNat = K + (1 + u * j) := by
      rw [hK, Nat.cast_add, mul_add]
      have : (0 : ℤ) ≤ u * j := by positivity
      zify
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      ring
    rw [rangeSum, this,
      Finset.sum_range_add, sum_map_range]
  have total : T.apply y (rangeSum u v F y) n =
      ∑ k ∈ Finset.range K, (T.coefficients.map fun (c, j) ↦
        c.eval (point n 0 y) * Term.evalSum (point (n + j : ℕ) k y) F).sum +
      (T.coefficients.map fun (c, j) ↦ c.eval (point n 0 y) *
        ((List.range (1 + u * j)).map fun l ↦
          Term.evalSum (point (n + j : ℕ) (K + l : ℕ) y) F).sum).sum := by
    rw [apply]
    induction T.coefficients with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih, splits, mul_add, Finset.mul_sum]
      ring
  rw [total, Finset.sum_congr rfl fun k hk ↦ inside k (Finset.mem_range.mp hk),
    Finset.sum_range_sub fun k : ℕ ↦ Term.evalSum (point n k y) T.primitive]
  simp only [Nat.cast_zero, ← hK] at outside ⊢
  linarith

/-- The terms of `S(j) - C(j)` for a number `j`. -/
def initialTerms (u : ℕ) (v : ℤ) (F C : List (Term (m + 2))) (j : ℕ) : List (Term (m + 2)) :=
  (List.range (u * j + v).toNat).flatMap (fun k : ℕ ↦ substSum (.ofRat j) (.ofRat k) F) ++
    negSum (substSum (.ofRat j) (.ofRat 0) C)

/-- Check the closed form `S(n) = C(n)`, `n ≥ s`, of the sum `S(n) = ∑ k < u n + v, F(n, k)`: `C`
satisfies the recurrence of `S`, and has the values of `S` at `s, …, s + J - 1`, with the groups
`initial`. -/
def checksClosedForm (T : Telescoper m) (facts : List (Bound (m + 2))) (u : ℕ) (v : ℤ) (s : ℕ)
    (F C : List (Term (m + 2))) (initial : List (List (List (Factor (m + 2)) × List ℕ))) : Bool :=
  T.checksRecurrence facts u v s F
    (T.combination fun j ↦ substSum (shifted j) (.ofRat 0) C) &&
  (List.range T.lower.length).all fun j ↦
    Term.sumVanishes facts ((initialTerms u v F C (s + j)).map (Term.reduce T.poles facts))
      (initial.getD j [])

/-- The closed form of the sum `S(n) = ∑ k < u n + v, F(n, k)` for `n ≥ s`, when it passes the check
and the leading coefficient of the recurrence has no zero `n ≥ s`. -/
theorem rangeSum_eq {T : Telescoper m} {facts : List (Bound (m + 2))} {u s : ℕ} {v : ℤ}
    {F C : List (Term (m + 2))} {initial : List (List (List (Factor (m + 2)) × List ℕ))}
    (h : T.checksClosedForm facts u v s F C initial = true) {y : Fin m → ℝ}
    (hfacts : ∀ n k : ℝ, ∀ f ∈ facts, f.Holds (point n k y))
    (leading : ∀ n : ℕ, s ≤ n → T.leading.eval (point n 0 y) ≠ 0) {n : ℕ} (hs : s ≤ n) :
    rangeSum u v F y n = Term.evalSum (point n 0 y) C := by
  rw [checksClosedForm, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨step, initially⟩ := h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n (s + T.lower.length) with hn | hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
      have zero := Term.sum_eval_eq_zero_of_sumVanishes
        (initially j (List.mem_range.mpr (by omega))) (hfacts 0 0)
      rw [evalSum_reduce _ (hfacts 0 0), initialTerms, Term.evalSum_append, evalSum_negSum,
        Term.evalSum_flatMap] at zero
      simp only [evalSum_substSum, Affine.eval_ofRat, Rat.cast_natCast, Rat.cast_zero] at zero
      rw [rangeSum, ← sum_map_range]
      linarith
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hn)
      have value := recurrence step hfacts (n := l) (by omega)
      rw [evalSum_combination] at value
      simp only [evalSum_substSum, eval_shifted, Affine.eval_ofRat, Rat.cast_zero, apply,
        coefficients, List.zipIdx_append, List.map_append, List.sum_append, List.zipIdx_cons,
        List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        zero_add] at value
      have same : (T.lower.zipIdx.map fun (c, j) ↦
            c.eval (point l 0 y) * rangeSum u v F y (l + j)) =
          T.lower.zipIdx.map fun (c, j) ↦
            c.eval (point l 0 y) * Term.evalSum (point (l + j : ℕ) 0 y) C := by
        refine List.map_congr_left fun p hp ↦ ?_
        have := (List.mem_zipIdx hp).2.1
        simp only
        rw [ih (l + p.2) (by omega) (by omega)]
      rw [same] at value
      exact mul_left_cancel₀ (leading l (by omega)) (add_left_cancel value)

end Telescoper
end CAS.ClosedForm
