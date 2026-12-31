/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Canonical
public import CAS.Constant.Sign
public import CAS.Expr.RationalEvaluation
public import CAS.Polynomial.Sparse.Combination

/-!
# Certified zeros of closed real expressions

A zero certificate of a closed expression `e : Verified.Expr (Fin 0)` works over an atom table, a
list of closed expressions without repetitions. A sparse polynomial over the table is read at the
atom point `Canonical.atomPoint table Fin.elim0`, whose coordinates are the values of the atoms. The
certificate lists steps, and each step adds one fact: a polynomial that vanishes at the atom point.
The last part of the certificate shows that the numerator of `e`, compiled over the table by
`Canonical.compile`, lies in the ideal of the facts after multiplication by a multiplier that does
not vanish. The check `ZeroCert.check` is a closed Boolean that the kernel decides by evaluation,
and a check that evaluates to `true` proves `e = 0`, for every closed expression.

## Main definitions

* `CAS.Constant.Terms`: a quoted sparse polynomial, read by `CAS.Polynomial.Sparse.ofTerms`.
* `CAS.Constant.PolySign`: the sign of a polynomial over the table, from interval evaluation on a
  box of enclosures of the atoms.
* `CAS.Constant.Membership`: `h ^ power * multiplier = ∑ qₗ gₗ` over the facts `gₗ`, with a
  multiplier that is a nonzero constant or has a `PolySign`.
* `CAS.Constant.expPair`: the pair `(x, y)` with `exp x = y` of an atom `exp u`, `e`, `log a` or
  `a ^ b`.
* `CAS.Constant.Step`: the steps `sqrtSq`, `rpowRoot`, `congr`, `cancel`, `expLog`, `power`
  and `root`.
* `CAS.Constant.ZeroCert`: the table, the steps, the signs of the conditions of the compiled
  expression and the membership of its numerator.

## Main results

* `CAS.Constant.PolySign.sign_eq`, `CAS.Constant.PolySign.ne_zero`: a sign that checks is the sign
  of the polynomial at the atom point.
* `CAS.Constant.Membership.sound`: a membership that checks proves that `h` vanishes where the
  facts vanish.
* `CAS.Constant.rpow_den_pow`: `(a ^ r) ^ r.den = a ^ r.num` for `a > 0` and a rational `r`, the
  relation of the step `rpowRoot`.
* `CAS.Constant.linearSide_eq_zero_iff`: `∑ kᵢ xᵢ = 0` if and only if
  `∏_{kᵢ > 0} yᵢ ^ kᵢ = ∏_{kᵢ < 0} yᵢ ^ (-kᵢ)`, for pairs with `exp xᵢ = yᵢ`, the equivalence of
  the step `expLog`.
* `CAS.Constant.ZeroCert.eval_eq_zero`: a zero certificate that checks proves that the value of the
  expression is `0`.

## Implementation notes

Each step proves one closed relation `G = 0` from one Mathlib lemma, and its fact is the numerator
of `G` compiled over the table. The step `sqrtSq` proves `(√a) ^ 2 - a = 0` for a certified positive
`a` (`Real.sq_sqrt`). The step `rpowRoot` proves `(a ^ b) ^ q - a ^ p = 0`, or
`(a ^ b) ^ q * a ^ (-p) - 1 = 0` when `p < 0`, for a certified positive `a` and `b` a rational
`p / q` in lowest terms (`Real.rpow_mul`). The step `congr` proves that two atoms with the same head
are equal from memberships of the differences of their arguments, and the step `cancel` adds a
polynomial whose membership it checks. The step `expLog` gives the functional equations of `exp` and
`log`: for the pairs `(x, y)` with `exp x = y` of the atoms `exp u`, `e`, `log a` and `a ^ b` with a
certified positive `a` (`expPair`, from `Real.exp_log` and `Real.rpow_def_of_pos`), it adds the
linear side `∑ kᵢ xᵢ` from a membership of the product side, or the product side from a membership
of the linear side (`Real.exp_eq_one_iff`), as `log 9 - 2 log 3` from `9 - 3 ^ 2` and
`exp √12 - exp √3 ^ 2` from `√12 - 2 √3`. The step `power` raises a fact `p + r`, with first term
`p`, to a power: `p ^ t - (-r) ^ t` (`powerFact`), so that a large power of a root needs one
cofactor term. The step `root` goes back: positive `p` and `s` with `p ^ t = s ^ t` are equal, so
two roots of a large degree need no conjugate with that many terms. Every compiled relation brings
the conditions `nonzero` and `divisors` of `Canonical.compile`, and the step carries one `SignCert`
for each.

A `PolySign` evaluates the polynomial with `DigitsEval.eval` on the box whose coordinate `i` is the
enclosure of atom `i` at the precision of the sign. Atoms that do not occur in the polynomial get
the point `0`: `DigitsEval.eval_sound_of_occurrences` needs enclosures only at the occurring
variables. As in `SignCert`, the atoms are evaluated after `expLog`, with their real-power bases
certified positive.

The certificates are found by untrusted meta code (`CAS.Constant.Search.zero`), which computes the
cofactors and the multipliers from a Gröbner basis of the facts, or takes a membership from a
registered annihilator provider; the check trusts neither.
-/

@[expose] public section

namespace CAS.Constant

open CAS.Continuum CAS.Verified.Expr.Alg CAS.Verified.Expr.Alg.Canonical CAS.Polynomial.Sparse

/-- A sparse polynomial as quoted in a certificate: coefficients with exponent lists, read by
`ofTerms`. -/
abbrev Terms := List (ℚ × List ℕ)

/-- The box of a table at precision `p`: atom `i` gets its enclosure after `expLog`, or the point
`0` where `DigitsEval.eval` has none. -/
def box (p : DigitsEval.Precision) (table : List (Verified.Expr (Fin 0))) :
    Fin table.length → RationalInterval :=
  fun i ↦ (DigitsEval.eval p DigitsEval.closedEnv (expLog (table.get i))).getD (.const 0)

/-- The sign of a polynomial over an atom table: a precision and the side of `0` claimed. -/
structure PolySign where
  /-- The precision of the evaluation of the atoms and of the polynomial. -/
  precision : DigitsEval.Precision
  /-- Whether the polynomial is claimed positive; it is claimed negative otherwise. -/
  positive : Bool
  deriving DecidableEq, Repr

namespace PolySign

/-- The check of `s` on `R`: every atom that occurs in `mvPolyExpr (ofTerms R)` has an enclosure
and certified positive real-power bases at `s.precision`, and the evaluation of that expression on
the box of the table lies on the side `s.positive` of `0`. -/
def check (s : PolySign) (table : List (Verified.Expr (Fin 0))) (R : Terms) : Bool :=
  let expr : Verified.Expr (Fin table.length) := mvPolyExpr (ofTerms R)
  expr.occurrences.all (fun i ↦
    (DigitsEval.eval s.precision DigitsEval.closedEnv (expLog (table.get i))).isSome &&
      basesPositive s.precision (table.get i)) &&
    match DigitsEval.eval s.precision (box s.precision table) expr with
    | some I => if s.positive then decide (0 < I.lo) else decide (I.hi < 0)
    | none => false

variable {s : PolySign} {table : List (Verified.Expr (Fin 0))} {R : Terms}

/-- A sign that checks is the sign of the polynomial at the atom point. -/
theorem sign_eq (h : s.check table R = true) :
    SignType.sign (mvPolyVal (atomPoint table Fin.elim0) (ofTerms R)) =
      if s.positive then .pos else .neg := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hatoms, hsign⟩ := h
  split at hsign
  · rename_i I hI
    have hbox : ∀ i ∈ (mvPolyExpr (ofTerms R : MvPoly table.length)).occurrences,
        (box s.precision table i).MemReal (atomPoint table Fin.elim0 i) := by
      intro i hi
      obtain ⟨hsome, hbases⟩ := hatoms i hi
      obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.mp hsome
      have hmem := DigitsEval.eval_sound s.precision DigitsEval.closedEnv Fin.elim0
        (fun i ↦ i.elim0) _ hJ
      rw [eval_expLog hbases] at hmem
      have hi : box s.precision table i = J := by
        change (DigitsEval.eval _ _ (expLog (table.get i))).getD _ = J
        rw [hJ]
        rfl
      rw [hi]
      exact hmem
    have hmem := DigitsEval.eval_sound_of_occurrences s.precision _ _ _ hbox hI
    rw [eval_mvPolyExpr, mvPolyVal_normalize] at hmem
    split_ifs at hsign ⊢ with hpos
    · exact sign_pos (lt_of_lt_of_le (by exact_mod_cast of_decide_eq_true hsign) hmem.1)
    · exact sign_neg (lt_of_le_of_lt hmem.2 (by exact_mod_cast of_decide_eq_true hsign))
  · cases hsign

/-- A sign that checks proves that the polynomial does not vanish at the atom point. -/
theorem ne_zero (h : s.check table R = true) :
    mvPolyVal (atomPoint table Fin.elim0) (ofTerms R) ≠ 0 :=
  ne_zero_of_sign_eq (sign_eq h)

/-- A positive sign that checks proves that the polynomial is positive at the atom point. -/
theorem pos {p : DigitsEval.Precision} (h : check ⟨p, true⟩ table R = true) :
    0 < mvPolyVal (atomPoint table Fin.elim0) (ofTerms R) :=
  sign_eq_one_iff.mp (sign_eq h)

end PolySign

/-- A membership `h ^ power * multiplier = ∑ qₗ gₗ` over the facts `gₗ`, with the cofactors `qₗ`,
and a multiplier that is a nonzero constant (`multiplierSign = none`) or has a sign. -/
structure Membership where
  /-- The power of `h`. -/
  power : ℕ
  /-- The multiplier. -/
  multiplier : Terms
  /-- The sign of the multiplier, or `none` for a nonzero constant. -/
  multiplierSign : Option PolySign
  /-- The cofactors of the facts, in their order. -/
  cofactors : List Terms
  deriving DecidableEq, Repr

namespace Membership

/-- The check of `m` for `h` over the facts: the combination holds and the multiplier is a nonzero
constant or has a sign that checks. -/
def check (m : Membership) (table : List (Verified.Expr (Fin 0)))
    (facts : List (MvPoly table.length)) (h : MvPoly table.length) : Bool :=
  combinationHolds (mvMulPoly (mvPowPoly h m.power) (ofTerms m.multiplier))
      (m.cofactors.map ofTerms) facts &&
    match m.multiplierSign with
    | none => (constantValue? (ofTerms m.multiplier : MvPoly table.length)).isSome
    | some s => s.check table m.multiplier

/-- A membership that checks proves that `h` vanishes at the atom point when all the facts do. -/
theorem sound {m : Membership} {table : List (Verified.Expr (Fin 0))}
    {facts : List (MvPoly table.length)} {h : MvPoly table.length}
    (hm : m.check table facts h = true)
    (hfacts : ∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0) :
    mvPolyVal (atomPoint table Fin.elim0) h = 0 := by
  simp only [check, Bool.and_eq_true] at hm
  have hzero := mvPolyVal_eq_zero_of_combinationHolds hm.1 _ hfacts
  rw [mvPolyVal_mulPoly, mvPolyVal_powPoly] at hzero
  have hmult : mvPolyVal (atomPoint table Fin.elim0) (ofTerms m.multiplier) ≠ 0 := by
    have hsign := hm.2
    split at hsign
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsign
      exact mvPolyVal_ne_zero_of_constantValue? _ hc
    · exact PolySign.ne_zero hsign
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hzero).resolve_right hmult)

end Membership

/-! ### Conditions and compiled relations -/

/-- Whether each certificate checks on the expression at its position. -/
def allSides : List SignCert → List (Verified.Expr (Fin 0)) → Bool
  | [], [] => true
  | c :: cs, d :: ds => c.check d && allSides cs ds
  | _, _ => false

/-- Certificates that check on a list of expressions prove that none of them vanishes. -/
theorem sideHolds_of_allSides : ∀ {cs : List SignCert} {ds : List (Verified.Expr (Fin 0))},
    allSides cs ds = true → SideHolds Fin.elim0 ds
  | [], [], _ => fun _ hd ↦ by cases hd
  | c :: cs, d :: ds, h => by
    simp only [allSides, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact SignCert.ne_zero h.1
    · exact sideHolds_of_allSides h.2 x hx
  | [], _ :: _, h | _ :: _, [], h => by simp [allSides] at h

/-- Whether the atoms of the skeleton of `expr` are in the table. -/
def covers (table : List (Verified.Expr (Fin 0))) (expr : Verified.Expr (Fin 0)) : Bool :=
  (skeletonAtoms expr).all fun atom ↦ table.any (decide <| · = atom)

/-- When `covers table expr` holds, every atom of the skeleton of `expr` is in the table. -/
theorem mem_of_covers {table : List (Verified.Expr (Fin 0))} {expr : Verified.Expr (Fin 0)}
    (h : covers table expr = true) : ∀ atom ∈ skeletonAtoms expr, atom ∈ table := by
  simpa [covers] using h

/-- When the table covers `expr` and the conditions `nonzero` of its compilation hold, the value of
`expr` is `0` as soon as its compiled numerator vanishes at the atom point. -/
theorem eval_eq_zero_of_num {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {expr : Verified.Expr (Fin 0)} (hcover : covers table expr = true)
    (hside : SideHolds Fin.elim0 (compile table expr).nonzero)
    (hnum : mvPolyVal (atomPoint table Fin.elim0) (compile table expr).num = 0) :
    expr.eval Fin.elim0 = 0 := by
  rw [← eval_compile table Fin.elim0 hnodup expr (mem_of_covers hcover) hside, hnum, zero_div]

/-- When the table covers `G` and both condition lists of its compilation hold, the compiled
numerator of `G` vanishes at the atom point as soon as the value of `G` is `0`. -/
theorem num_eq_zero_of_eval_eq_zero {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {G : Verified.Expr (Fin 0)} (hcover : covers table G = true)
    (hside : SideHolds Fin.elim0 ((compile table G).nonzero ++ (compile table G).divisors))
    (hG : G.eval Fin.elim0 = 0) :
    mvPolyVal (atomPoint table Fin.elim0) (compile table G).num = 0 := by
  have hval := eval_compile table Fin.elim0 hnodup G (mem_of_covers hcover) hside.append_left
  rw [hG, div_eq_zero_iff] at hval
  exact hval.resolve_right (den_ne_zero_of_compile table Fin.elim0 G hside.append_right)

/-- The fact of a relation `G` with the certificates of its conditions: the compiled numerator of
`G`, when the table covers `G` and the certificates check. -/
def relationFact (table : List (Verified.Expr (Fin 0))) (G : Verified.Expr (Fin 0))
    (sides : List SignCert) : Option (MvPoly table.length) :=
  if covers table G && allSides sides ((compile table G).nonzero ++ (compile table G).divisors)
  then some (compile table G).num else none

/-- The fact of a relation `G` (`relationFact`) vanishes at the atom point when the value of `G` is
`0`, over a table without repetitions. -/
theorem relationFact_sound {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {G : Verified.Expr (Fin 0)} {sides : List SignCert} {g : MvPoly table.length}
    (h : relationFact table G sides = some g) (hG : G.eval Fin.elim0 = 0) :
    mvPolyVal (atomPoint table Fin.elim0) g = 0 := by
  unfold relationFact at h
  split_ifs at h with hcheck
  cases h
  simp only [Bool.and_eq_true] at hcheck
  exact num_eq_zero_of_eval_eq_zero hnodup hcheck.1 (sideHolds_of_allSides hcheck.2) hG

/-- Whether a membership proves `expr = 0` over the facts: the table covers `expr` and the
membership checks for the compiled numerator of `expr`. -/
def zeroBy (table : List (Verified.Expr (Fin 0))) (facts : List (MvPoly table.length))
    (expr : Verified.Expr (Fin 0)) (m : Membership) : Bool :=
  covers table expr && m.check table facts (compile table expr).num

/-- A membership for which `zeroBy` holds proves that the value of `expr` is `0`, over a table
without repetitions whose facts vanish at the atom point, when the conditions `nonzero` of the
compiled expression hold. -/
theorem eval_eq_zero_of_zeroBy {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {facts : List (MvPoly table.length)}
    (hfacts : ∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0)
    {expr : Verified.Expr (Fin 0)} {m : Membership} (h : zeroBy table facts expr m = true)
    (hside : SideHolds Fin.elim0 (compile table expr).nonzero) : expr.eval Fin.elim0 = 0 := by
  simp only [zeroBy, Bool.and_eq_true] at h
  exact eval_eq_zero_of_num hnodup h.1 hside (Membership.sound h.2 hfacts)

/-! ### The relations of the steps -/

/-- The relation of a real root: `(a ^ b) ^ r.den - a ^ r.num`, and
`(a ^ b) ^ r.den * a ^ (-r.num) - 1` when `r.num < 0`, for the rational value `r` of `b`. -/
def rootRelation (a b : Verified.Expr (Fin 0)) (r : ℚ) : Verified.Expr (Fin 0) :=
  if 0 ≤ r.num then .sub (.pow (.rpow a b) r.den) (.pow a r.num.toNat)
  else .sub (.mul (.pow (.rpow a b) r.den) (.pow a (-r.num).toNat)) (.nat 1)

/-- `(a ^ r) ^ r.den = a ^ r.num` for a positive real `a` and a rational `r`. -/
theorem rpow_den_pow {a : ℝ} (ha : 0 < a) (r : ℚ) : (a ^ (r : ℝ)) ^ r.den = a ^ r.num := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_intCast]
  congr 1
  exact_mod_cast Rat.mul_den_eq_num r

/-- The relation of a real root is `0` for a positive base `a` and an exponent `b` of value `r`
(`rpow_den_pow`). -/
theorem eval_rootRelation {a b : Verified.Expr (Fin 0)} {r : ℚ} (ha : 0 < a.eval Fin.elim0)
    (hb : b.eval Fin.elim0 = r) : (rootRelation a b r).eval Fin.elim0 = 0 := by
  unfold rootRelation
  have hpow := rpow_den_pow ha r
  split_ifs with hnum
  · simp only [Verified.Expr.eval, hb, hpow, sub_eq_zero]
    rw [← zpow_natCast, Int.toNat_of_nonneg hnum]
  · simp only [Verified.Expr.eval, hb, hpow, sub_eq_zero]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ha.ne', add_neg_cancel,
      zpow_zero, Nat.cast_one]

/-- The pairs of corresponding arguments of two atoms with the same head, and `none` for different
heads or atoms without arguments. -/
def congrArgs : Verified.Expr (Fin 0) → Verified.Expr (Fin 0) →
    Option (List (Verified.Expr (Fin 0) × Verified.Expr (Fin 0)))
  | .sin a, .sin b | .cos a, .cos b | .atan a, .atan b | .asin a, .asin b | .acos a, .acos b
  | .exp a, .exp b | .log a, .log b | .sqrt a, .sqrt b => some [(a, b)]
  | .rpow a b, .rpow c d => some [(a, c), (b, d)]
  | _, _ => none

/-- Two atoms with the same head have the same value when each pair of their arguments
(`congrArgs`) has equal values. -/
theorem eval_eq_of_congrArgs {x y : Verified.Expr (Fin 0)}
    {pairs : List (Verified.Expr (Fin 0) × Verified.Expr (Fin 0))}
    (h : congrArgs x y = some pairs)
    (hpairs : ∀ p ∈ pairs, p.1.eval Fin.elim0 = p.2.eval Fin.elim0) :
    x.eval Fin.elim0 = y.eval Fin.elim0 := by
  unfold congrArgs at h
  split at h <;> cases h <;> simp_all

/-- Whether the memberships prove that the arguments in each pair are equal: the membership at each
position proves that the difference of the pair is `0` (`zeroBy`). -/
def argsZero (table : List (Verified.Expr (Fin 0))) (facts : List (MvPoly table.length)) :
    List (Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) → List Membership → Bool
  | [], [] => true
  | (a, b) :: ps, m :: ms => zeroBy table facts (.sub a b) m && argsZero table facts ps ms
  | _, _ => false

/-- The conditions of the differences of the pairs, in order. -/
def argsSides (table : List (Verified.Expr (Fin 0)))
    (pairs : List (Verified.Expr (Fin 0) × Verified.Expr (Fin 0))) : List (Verified.Expr (Fin 0)) :=
  pairs.flatMap fun p ↦ (compile table (.sub p.1 p.2)).nonzero

/-- Memberships for which `argsZero` holds prove that the arguments in each pair are equal, over a
table without repetitions whose facts vanish at the atom point, when the conditions of the
differences of the pairs (`argsSides`) hold. -/
theorem eval_eq_of_argsZero {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {facts : List (MvPoly table.length)}
    (hfacts : ∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0) :
    ∀ {pairs : List (Verified.Expr (Fin 0) × Verified.Expr (Fin 0))} {ms : List Membership},
      argsZero table facts pairs ms = true → SideHolds Fin.elim0 (argsSides table pairs) →
        ∀ p ∈ pairs, p.1.eval Fin.elim0 = p.2.eval Fin.elim0
  | [], [], _, _ => fun _ hp ↦ by cases hp
  | (a, b) :: ps, m :: ms, h, hside => by
    simp only [argsZero, Bool.and_eq_true] at h
    simp only [argsSides, List.flatMap_cons] at hside
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact sub_eq_zero.mp (eval_eq_zero_of_zeroBy hnodup hfacts h.1 hside.append_left)
    · exact eval_eq_of_argsZero hnodup hfacts h.2 hside.append_right p hp
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [argsZero] at h

/-! ### The functional equations of `exp` and `log` -/

/-- The pair `(x, y)` with `exp x = y` of an atom, given a certificate that the argument `a` of
`log a` or the base `a` of `a ^ b` is positive: `(u, exp u)` for `exp u`, `(1, e)` for `e`,
`(log a, a)` for `log a` (`Real.exp_log`) and `(log a * b, a ^ b)` for `a ^ b`
(`Real.rpow_def_of_pos`), and `none` for other atoms and certificates that do not check. -/
def expPair : Verified.Expr (Fin 0) → Option SignCert →
    Option (Verified.Expr (Fin 0) × Verified.Expr (Fin 0))
  | .exp u, _ => some (u, .exp u)
  | .e, _ => some (.nat 1, .e)
  | .log a, some c => if decide (0 < c.lo) && c.check a then some (.log a, a) else none
  | .rpow a b, some c =>
    if decide (0 < c.lo) && c.check a then some (.mul (.log a) b, .rpow a b) else none
  | _, _ => none

/-- The pair of an atom satisfies `exp x = y`. -/
theorem exp_expPair {atom : Verified.Expr (Fin 0)} {c : Option SignCert}
    {p : Verified.Expr (Fin 0) × Verified.Expr (Fin 0)} (h : expPair atom c = some p) :
    Real.exp (p.1.eval Fin.elim0) = p.2.eval Fin.elim0 := by
  unfold expPair at h
  split at h
  · cases h; rfl
  · cases h; simp
  · rename_i a c
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact Real.exp_log (c.pos hc.2 hc.1)
  · rename_i a b c
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp [Real.rpow_def_of_pos (c.pos hc.2 hc.1)]
  · cases h

/-- The pairs of `expPair` of the atoms `j` of the entries `(j, k, c)`, each with its coefficient
`k`, or `none` when one has none. -/
def expPairs (table : List (Verified.Expr (Fin 0))) : List (ℕ × ℤ × Option SignCert) →
    Option (List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ))
  | [] => some []
  | (j, k, c) :: rest =>
    match table[j]?.bind (expPair · c), expPairs table rest with
    | some p, some ps => some ((p, k) :: ps)
    | _, _ => none

/-- Each pair of `expPairs` satisfies `exp x = y`. -/
theorem exp_of_expPairs {table : List (Verified.Expr (Fin 0))} :
    ∀ {entries : List (ℕ × ℤ × Option SignCert)}
      {ps : List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ)},
      expPairs table entries = some ps →
        ∀ p ∈ ps, Real.exp (p.1.1.eval Fin.elim0) = p.1.2.eval Fin.elim0
  | [], ps, h => by
    simp only [expPairs, Option.some.injEq] at h
    subst h
    intro p hp
    cases hp
  | (j, k, c) :: rest, ps, h => by
    simp only [expPairs] at h
    split at h
    · rename_i p ps' hp hps
      cases h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨atom, -, hatom⟩ := Option.bind_eq_some_iff.mp hp
        exact exp_expPair hatom
      · exact exp_of_expPairs hps q hq
    · cases h

/-- The linear side `∑ kᵢ xᵢ` of the pairs `((xᵢ, yᵢ), kᵢ)`. -/
def linearSide : List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ) → Verified.Expr (Fin 0)
  | [] => .nat 0
  | ((x, _), k) :: rest => .add (.mul (.int k) x) (linearSide rest)

/-- `∏ yᵢ ^ exponent kᵢ` for the pairs `((xᵢ, yᵢ), kᵢ)`. -/
def powers (exponent : ℤ → ℕ) :
    List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ) → Verified.Expr (Fin 0)
  | [] => .nat 1
  | ((_, y), k) :: rest => .mul (.pow y (exponent k)) (powers exponent rest)

/-- The product side `∏_{kᵢ > 0} yᵢ ^ kᵢ - ∏_{kᵢ < 0} yᵢ ^ (-kᵢ)` of the pairs `((xᵢ, yᵢ), kᵢ)`. -/
def productSide (ps : List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ)) :
    Verified.Expr (Fin 0) :=
  .sub (powers Int.toNat ps) (powers (fun k ↦ (-k).toNat) ps)

/-- `exp (∑ kᵢ xᵢ) ∏_{kᵢ < 0} yᵢ ^ (-kᵢ) = ∏_{kᵢ > 0} yᵢ ^ kᵢ` for pairs with `exp xᵢ = yᵢ`, and the
second product is positive. -/
theorem exp_linearSide_mul (ps : List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ))
    (h : ∀ p ∈ ps, Real.exp (p.1.1.eval Fin.elim0) = p.1.2.eval Fin.elim0) :
    Real.exp ((linearSide ps).eval Fin.elim0) * (powers (fun k ↦ (-k).toNat) ps).eval Fin.elim0 =
        (powers Int.toNat ps).eval Fin.elim0 ∧
      0 < (powers (fun k ↦ (-k).toNat) ps).eval Fin.elim0 := by
  induction ps with
  | nil => simp [linearSide, powers]
  | cons p ps ih =>
    obtain ⟨⟨x, y⟩, k⟩ := p
    obtain ⟨ih, hpos⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hy : Real.exp (x.eval Fin.elim0) = y.eval Fin.elim0 := h ((x, y), k) List.mem_cons_self
    have hy0 : 0 < y.eval Fin.elim0 := hy ▸ Real.exp_pos _
    have hsplit : (k : ℝ) * x.eval Fin.elim0 =
        k.toNat * x.eval Fin.elim0 - (-k).toNat * x.eval Fin.elim0 := by
      rw [← sub_mul]
      congr 1
      exact_mod_cast (Int.toNat_sub_toNat_neg k).symm
    have hk : Real.exp (k * x.eval Fin.elim0) * y.eval Fin.elim0 ^ (-k).toNat =
        y.eval Fin.elim0 ^ k.toNat := by
      rw [hsplit, Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul, hy,
        div_mul_cancel₀ _ (pow_ne_zero _ hy0.ne')]
    refine ⟨?_, ?_⟩
    · change Real.exp (k * x.eval Fin.elim0 + (linearSide ps).eval Fin.elim0) *
          (y.eval Fin.elim0 ^ (-k).toNat * (powers (fun k ↦ (-k).toNat) ps).eval Fin.elim0) =
        y.eval Fin.elim0 ^ k.toNat * (powers Int.toNat ps).eval Fin.elim0
      rw [Real.exp_add, ← ih, ← hk]
      ring
    · exact mul_pos (pow_pos hy0 _) hpos

/-- `∑ kᵢ xᵢ = 0` if and only if `∏_{kᵢ > 0} yᵢ ^ kᵢ = ∏_{kᵢ < 0} yᵢ ^ (-kᵢ)`, for pairs with
`exp xᵢ = yᵢ` (`Real.exp_eq_one_iff`, the injectivity of `exp`). -/
theorem linearSide_eq_zero_iff {ps : List ((Verified.Expr (Fin 0) × Verified.Expr (Fin 0)) × ℤ)}
    (h : ∀ p ∈ ps, Real.exp (p.1.1.eval Fin.elim0) = p.1.2.eval Fin.elim0) :
    (linearSide ps).eval Fin.elim0 = 0 ↔ (productSide ps).eval Fin.elim0 = 0 := by
  obtain ⟨hmul, hpos⟩ := exp_linearSide_mul ps h
  simp only [productSide, Verified.Expr.eval, sub_eq_zero, ← hmul]
  constructor
  · intro hL
    rw [hL, Real.exp_zero, one_mul]
  · intro hB
    exact (Real.exp_eq_one_iff _).mp (mul_right_cancel₀ hpos.ne' (hB.trans (one_mul _).symm))

/-- The fact of a relation `conclusion` that follows from the relation `premise`: the compiled
numerator of `conclusion` (`relationFact`), when `proof` proves `premise = 0` over the facts
(`zeroBy`) and the certificates `sides` check on the conditions `nonzero` of `premise`, then on both
condition lists of `conclusion`. -/
def implied (table : List (Verified.Expr (Fin 0))) (facts : List (MvPoly table.length))
    (premise conclusion : Verified.Expr (Fin 0)) (proof : Membership) (sides : List SignCert) :
    Option (MvPoly table.length) :=
  let conditions := (compile table premise).nonzero
  if zeroBy table facts premise proof && allSides (sides.take conditions.length) conditions then
    relationFact table conclusion (sides.drop conditions.length)
  else none

/-- The fact of `implied` vanishes at the atom point when the facts do and `premise = 0` implies
`conclusion = 0`. -/
theorem implied_sound {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {facts : List (MvPoly table.length)}
    (hfacts : ∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0)
    {premise conclusion : Verified.Expr (Fin 0)} {proof : Membership} {sides : List SignCert}
    {g : MvPoly table.length} (h : implied table facts premise conclusion proof sides = some g)
    (himp : premise.eval Fin.elim0 = 0 → conclusion.eval Fin.elim0 = 0) :
    mvPolyVal (atomPoint table Fin.elim0) g = 0 := by
  dsimp only [implied] at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true] at hc
  exact relationFact_sound hnodup h
    (himp (eval_eq_zero_of_zeroBy hnodup hfacts hc.1 (sideHolds_of_allSides hc.2)))

/-- The polynomial `p ^ t - (-r) ^ t` for the first term `p` and the other terms `r` of the
canonical form of `g` (`mvNormalize`), and `0` for `g = 0`. -/
def powerFact {n : ℕ} (g : MvPoly n) (t : ℕ) : MvPoly n :=
  match mvNormalize g with
  | [] => []
  | term :: rest => mvSub (mvPowPoly [term] t) (mvPowPoly (mvNeg rest) t)

/-- Where `g = p + r` vanishes, `p = -r`, so `powerFact g t` vanishes too. -/
theorem powerFact_sound {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {g : MvPoly n}
    (h : mvPolyVal x g = 0) (t : ℕ) : mvPolyVal x (powerFact g t) = 0 := by
  rw [← mvPolyVal_normalize] at h
  unfold powerFact
  split
  · rfl
  · rename_i term rest hg
    rw [hg] at h
    have hneg : mvPolyVal x (mvNeg rest) = mvPolyVal x [term] := by
      rw [mvPolyVal_neg]
      simp only [mvPolyVal, add_zero] at h ⊢
      linarith
    rw [mvPolyVal_sub, mvPolyVal_powPoly, mvPolyVal_powPoly, hneg, sub_self]

/-! ### Steps and certificates -/

/-- A step of a zero certificate. Each step adds one fact. -/
inductive Step where
  /-- `(√a) ^ 2 - a` for atom `atom = √a`, with a certificate that `a` is positive. -/
  | sqrtSq (atom : ℕ) (radicand : SignCert)
  /-- The relation `rootRelation a b r` for atom `atom = a ^ b`, `b` of rational value `r`, with a
  certificate that `a` is positive. -/
  | rpowRoot (atom : ℕ) (base : SignCert)
  /-- `X i - X j` for atoms `i` and `j` with the same head, with one membership per pair of
  arguments for their difference. -/
  | congr (i j : ℕ) (args : List Membership)
  /-- `h` itself, with a membership for it. -/
  | cancel (h : Terms) (proof : Membership)
  /-- The relation `∑ kᵢ xᵢ = 0` (`linearSide`), or `∏_{kᵢ > 0} yᵢ ^ kᵢ = ∏_{kᵢ < 0} yᵢ ^ (-kᵢ)`
  (`productSide`) when `toProduct`, between the pairs `(xᵢ, yᵢ)` with `exp xᵢ = yᵢ` (`expPair`) of
  the atoms `j` of the entries `(j, kᵢ, c)`, with a membership that proves the other side `0`. -/
  | expLog (entries : List (ℕ × ℤ × Option SignCert)) (toProduct : Bool) (proof : Membership)
  /-- `p ^ t - (-r) ^ t` for the first term `p` and the other terms `r` of the fact at position
  `index` (`powerFact`), as `(√2) ^ 1000 - 2 ^ 500` from `(√2) ^ 2 - 2` for `t = 500`. -/
  | power (index t : ℕ)
  /-- `p - s` for polynomials `p` and `s` that are positive at `precision`, with a membership that
  proves `p ^ t - s ^ t = 0` for a `t ≠ 0`, as `4 ^ (1/300) - 2 ^ (1/150)` from the powers `300`. -/
  | root (p s : Terms) (t : ℕ) (precision : DigitsEval.Precision) (proof : Membership)
  deriving DecidableEq, Repr

namespace Step

/-- The fact that a step adds over the facts so far, with the certificates of its conditions, or
`none` when it does not check. -/
def fact (table : List (Verified.Expr (Fin 0))) (facts : List (MvPoly table.length)) :
    Step → List SignCert → Option (MvPoly table.length)
  | .sqrtSq j radicand, sides =>
    match table[j]? with
    | some (.sqrt a) =>
      if decide (0 < radicand.lo) && radicand.check a then
        relationFact table (.sub (.pow (.sqrt a) 2) a) sides
      else none
    | _ => none
  | .rpowRoot j base, sides =>
    match table[j]? with
    | some (.rpow a b) =>
      match Verified.Expr.evalRat? Fin.elim0 b with
      | some r =>
        if decide (0 < base.lo) && base.check a then relationFact table (rootRelation a b r) sides
        else none
      | none => none
    | _ => none
  | .congr i j args, sides =>
    match table[i]?, table[j]? with
    | some x, some y =>
      match congrArgs x y with
      | some pairs =>
        if argsZero table facts pairs args && allSides sides (argsSides table pairs) then
          relationFact table (.sub x y) []
        else none
      | none => none
    | _, _ => none
  | .cancel h proof, _ =>
    if proof.check table facts (ofTerms h) then some (ofTerms h) else none
  | .expLog entries toProduct proof, sides =>
    match expPairs table entries with
    | some ps =>
      if toProduct then implied table facts (linearSide ps) (productSide ps) proof sides
      else implied table facts (productSide ps) (linearSide ps) proof sides
    | none => none
  | .power index t, _ => (facts[index]?).map (powerFact · t)
  | .root p s t precision proof, _ =>
    if decide (t ≠ 0) && PolySign.check ⟨precision, true⟩ table p &&
        PolySign.check ⟨precision, true⟩ table s &&
        proof.check table facts (mvSub (mvPowPoly (ofTerms p) t) (mvPowPoly (ofTerms s) t)) then
      some (mvSub (ofTerms p) (ofTerms s))
    else none

/-- The fact of a step that checks vanishes at the atom point when the facts so far do. -/
theorem fact_sound {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup)
    {facts : List (MvPoly table.length)}
    (hfacts : ∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0)
    {s : Step} {sides : List SignCert} {g : MvPoly table.length}
    (h : s.fact table facts sides = some g) : mvPolyVal (atomPoint table Fin.elim0) g = 0 := by
  cases s with
  | sqrtSq j radicand =>
    simp only [fact] at h
    split at h
    · rename_i a _
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine relationFact_sound hnodup h ?_
      have ha := radicand.pos hc.2 hc.1
      simp [Real.sq_sqrt ha.le]
    · cases h
  | rpowRoot j base =>
    simp only [fact] at h
    split at h
    · rename_i a b _
      split at h
      · rename_i r hr
        split_ifs at h with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine relationFact_sound hnodup h (eval_rootRelation (base.pos hc.2 hc.1) ?_)
        rw [← Verified.Expr.evalRat?_sound Fin.elim0 hr]
        congr 1
        exact funext fun i ↦ i.elim0
      · cases h
    · cases h
  | congr i j args =>
    simp only [fact] at h
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i pairs hpairs
        split_ifs at h with hc
        simp only [Bool.and_eq_true] at hc
        refine relationFact_sound hnodup h ?_
        have heq := eval_eq_of_congrArgs hpairs
          (eval_eq_of_argsZero hnodup hfacts hc.1 (sideHolds_of_allSides hc.2))
        simp [heq]
      · cases h
    · cases h
  | cancel h' proof =>
    simp only [fact] at h
    split_ifs at h with hc
    cases h
    exact Membership.sound hc hfacts
  | expLog entries toProduct proof =>
    simp only [fact] at h
    split at h
    · rename_i ps hps
      have hiff := linearSide_eq_zero_iff (exp_of_expPairs hps)
      split_ifs at h
      · exact implied_sound hnodup hfacts h hiff.mp
      · exact implied_sound hnodup hfacts h hiff.mpr
    · cases h
  | power index t =>
    obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact powerFact_sound (hfacts g' (List.mem_of_getElem? hg)) t
  | root p s t precision proof =>
    simp only [fact] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ht, hp⟩, hs⟩, hproof⟩ := hc
    have hpow := Membership.sound hproof hfacts
    rw [mvPolyVal_sub, mvPolyVal_powPoly, mvPolyVal_powPoly, sub_eq_zero] at hpow
    rw [mvPolyVal_sub, sub_eq_zero]
    exact (pow_left_inj₀ (PolySign.pos hp).le (PolySign.pos hs).le ht).mp hpow

end Step

/-- The facts of a list of steps, each added at the end, from the facts `facts`; `none` when a step
does not check. -/
def runSteps (table : List (Verified.Expr (Fin 0))) :
    List (Step × List SignCert) → List (MvPoly table.length) → Option (List (MvPoly table.length))
  | [], facts => some facts
  | (s, sides) :: rest, facts =>
    match s.fact table facts sides with
    | some g => runSteps table rest (facts ++ [g])
    | none => none

/-- Every fact of `runSteps` vanishes at the atom point when the starting facts do, over a table
without repetitions. -/
theorem runSteps_sound {table : List (Verified.Expr (Fin 0))} (hnodup : table.Nodup) :
    ∀ {steps : List (Step × List SignCert)} {facts result : List (MvPoly table.length)},
      (∀ g ∈ facts, mvPolyVal (atomPoint table Fin.elim0) g = 0) →
        runSteps table steps facts = some result →
        ∀ g ∈ result, mvPolyVal (atomPoint table Fin.elim0) g = 0
  | [], _, _, hfacts, h => by cases h; exact hfacts
  | (s, sides) :: rest, facts, result, hfacts, h => by
    simp only [runSteps] at h
    split at h
    · rename_i g hg
      refine runSteps_sound hnodup (facts := facts ++ [g]) (fun x hx ↦ ?_) h
      rcases List.mem_append.mp hx with hx | hx
      · exact hfacts x hx
      · rw [List.mem_singleton.mp hx]
        exact Step.fact_sound hnodup hfacts hg
    · cases h

/-- A zero certificate of a closed expression. -/
structure ZeroCert where
  /-- The atom table. -/
  table : List (Verified.Expr (Fin 0))
  /-- The steps, each with the certificates of its conditions. -/
  steps : List (Step × List SignCert)
  /-- The certificates of the conditions `nonzero` of the compiled expression. -/
  sides : List SignCert
  /-- The membership of the compiled numerator of the expression. -/
  target : Membership
  deriving DecidableEq

namespace ZeroCert

/-- The check of `c` on `expr`: the table has no repetitions, the steps check from no facts, the
conditions of the compiled expression have certificates, and the membership proves that `expr` is
`0` over the facts of the steps. -/
def check (c : ZeroCert) (expr : Verified.Expr (Fin 0)) : Bool :=
  decide c.table.Nodup && allSides c.sides (compile c.table expr).nonzero &&
    match runSteps c.table c.steps [] with
    | some facts => zeroBy c.table facts expr c.target
    | none => false

/-- A zero certificate that checks proves that the value of the expression is `0`. -/
theorem eval_eq_zero {c : ZeroCert} {expr : Verified.Expr (Fin 0)} (h : c.check expr = true) :
    expr.eval Fin.elim0 = 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnodup, hsides⟩, hrun⟩ := h
  split at hrun
  · rename_i facts hfacts
    exact eval_eq_zero_of_zeroBy hnodup
      (runSteps_sound hnodup (fun _ hg ↦ by cases hg) hfacts) hrun (sideHolds_of_allSides hsides)
  · cases hrun

end ZeroCert

end CAS.Constant
