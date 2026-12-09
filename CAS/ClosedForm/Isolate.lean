/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Canonical
public import CAS.Expr.AutomaticSign
public import CAS.Polynomial.Quadratic
public import CAS.Polynomial.Sparse.CoefficientIn

/-!
# Solving one equation for one unknown, with the other symbols as parameters

`isolate lhs rhs x` solves the equation `lhs = rhs` for the variable `x` when it is of degree 1
or 2 in `x`, every other symbol a parameter. It returns the roots, which do not mention `x`, and
the conditions they need: expressions that must be nonzero and expressions that must be
nonnegative. `isolate_sound` proves that wherever the conditions hold, the equation holds exactly
when `x` is one of the roots. So, among the values of `x` that meet the conditions that mention
`x`, the roots are all the solutions and nothing else. Division is
Mathlib's, with `1 / 0 = 0`, and the conditions are meant to be only those that this equivalence
needs: `1 / x = b` gives `x = 1 / b` with none, since that equivalence holds for all real `x` and
`b`.

Both routes below use one solver, `Isolate.solveFor`, which solves `expr = 0` for one atom of its
rational skeleton: a variable, or a subterm such as `sin a`, `sqrt u` or a real power. `expr` is
compiled over its atom table with `Canonical.compile`, into one numerator over one denominator,
polynomials with rational coefficients in the atoms, with the conditions under which the fraction
has the value of `expr` and its denominator is nonzero. Under them `expr = 0` exactly when the
numerator vanishes. The numerator, read with `coefficientIn` as a polynomial in the atom `u` with
coefficients in the other atoms, gives the roots:

* degree 1, `c₁ u + c₀`: `u = -c₀ / c₁`, which needs `c₁ ≠ 0`;
* degree 2, `c₂ u² + c₁ u + c₀`: `u = (-c₁ ± √(c₁² - 4 c₂ c₀)) / (2 c₂)`, which needs `c₂ ≠ 0` and
  a nonnegative discriminant (`CAS.Polynomial.quadratic_eq_zero_iff_sqrt`).

The inverse route, `Isolate.inverseRoute`, is tried first. It takes the first quotient of
`lhs - rhs` whose divisor `L` mentions `x`, outermost first, and replaces every quotient `n / L`
by `n * U`, where `U` stands for `L⁻¹`. When `x` then occurs only inside `U`, it solves for `U`,
and for each root `r` it solves `L = r⁻¹` for `x`, with `r⁻¹` kept whole. Since `n / L = n * L⁻¹`
and `L⁻¹ = r ↔ L = r⁻¹` for all reals, neither step records a condition on a divisor:
`1 / (x - 1) = b` gives `x = 1 / b + 1` with none. The route gives nothing when `x` occurs outside
`U`, when either step has degree 0 or more than 2, or when one of its conditions mentions `x`.

The polynomial route then solves `lhs - rhs = 0` for the atom `x` itself. Its conditions on a
divisor can mention `x`, and they are sufficient but not always necessary:

* `x + 1 / x = b` keeps `x ≠ 0`, which is not needed: where `b ^ 2 - 4 ≥ 0`, `x = 0` is neither
  a solution nor a root;
* `1 / x + 1 / (x + 1) = b` keeps `x ≠ 0` and `x + 1 ≠ 0`, which are needed here: at `b = 1`,
  `x = 0` solves the equation but is not a root;
* `1 / (1 + 1 / x) = b` keeps `x ≠ 0` and `x + 1 ≠ 0`.

On both routes a nonzero condition that `AutomaticSign.nonzero` proves, such as `a ^ 2 + 1 ≠ 0`,
and a nonnegative one that `AutomaticSign.nonnegative` proves are dropped. A condition on the
parameters can also be needed only because of how a root is written: `1 / f = 1 / o + 1 / i`
gives `i = f * o / (o - f)` under `f ≠ 0` and `o ≠ 0`, which this root needs, while the root
`1 / (1 / f - 1 / o)` would need none. And a divisor made only of parameters records its own
nonzero condition, as `compile` does for every divisor: `1 / x = 1 / a` gives `x = a / 1` under
`a ≠ 0`, which is not needed.

An `x` inside a function, as in `sin x`, is refused: inverting a function is not attempted. A
refusal says why, as an `Isolate.Refusal`: `x` absent, inside a function, of degree 3 or more, or
cancelling out.

Three limits make answers weaker, never wrong. A double root is returned twice:
`x ^ 2 - 2 * a * x + a ^ 2 = 0` gives `a + 1 / 2 * √0` and `a - 1 / 2 * √0`. And the conditions
can be such that they never hold together, so that the theorem is true and says nothing:
`x ^ 2 + a ^ 2 + 1 = 0` gives two roots under `-4 * a ^ 2 - 4 ≥ 0`, and the conditions of
`(1 / x ^ 2) ^ 2 = b` hold together only at `b = 0`. An answer of no solution, or a condition for
each root, would need a case split on the parameters, which is not attempted. And a root can
fail a condition that mentions `x`, so that the theorem says nothing about it: `x / x = b` gives
`x = 0` under `x ≠ 0` and `b - 1 ≠ 0`, which amounts to no solution, and `x ^ 2 / x = b` gives the
roots `b` and `0` under `x ≠ 0`.

## Main definitions

* `Isolated`: roots with their nonzero and nonnegative conditions.
* `Isolate.Refusal`: why `isolate` gives no answer.
* `Isolate.solveFor`: solving for one atom of the rational skeleton.
* `Isolate.inverseRoute`: solving for the inverse of the divisor that holds the unknown.
* `isolate`: the search, as a function that a program can call.

## Main results

* `isolate_sound`: where the conditions hold, `lhs = rhs` exactly when `x` is one of the roots.
* `isolate_roots`: no root mentions `x`.

## Implementation notes

`U` and each `r⁻¹` are written as the real powers `L ^ (-1 : ℝ)` and `r ^ (-1 : ℝ)`
(`Isolate.inverseAtom`), which `compile` treats as atoms, so that nothing is multiplied through;
their value is the inverse for every real base, zero included (`Real.rpow_neg_one`). `U` mentions
`x`, so it never reaches a root or a condition. Each `r ^ (-1 : ℝ)` is replaced at the end by the
reciprocal of `r` (`Isolate.unmark`), `q / p` when `r` is `p / q`, which needs no condition
(`inv_div`). A real power with exponent `-1` of the input that reaches a root or a condition of
this route is replaced in the same way, with the same value.

The roots and the discriminant are put through `canonicalForm`, and the conditions it records are
kept among the nonzero conditions, so that the theorem speaks about the expressions returned. The
presentation-only `Expr.displayNormalForm` is left to the caller's display, since no theorem
relates its output to its input.

The search proposes and a check decides where a proof would cost more than the check: the atom
table is asked for the position of the atom solved for and the entry found is compared with it,
and the roots are checked not to mention `x` before they are returned. Neither check fails on the
outputs of the search, but the theorems need no property of `List.finIdxOf?` or of
`canonicalForm` to hold.

## References

* Aaron Meurer, Christopher P. Smith, Mateusz Paprocki, Ondřej Čertík, Sergey B. Kirpichev,
  Matthew Rocklin, AMiT Kumar, Sergiu Ivanov, Jason K. Moore, Sartaj Singh, Thilina Rathnayake,
  Sean Vig, Brian E. Granger, Richard P. Muller, Francesco Bonazzi, Harsh Gupta, Shivam Vats,
  Fredrik Johansson, Fabian Pedregosa, Matthew J. Curry, Andy R. Terrel, Štěpán Roučka,
  Ashutosh Saboo, Isuru Fernando, Sumith Kulal, Robert Cimrman and Anthony Scopatz, "SymPy:
  symbolic computing in Python", *PeerJ Computer Science* 3 (2017), e103,
  <https://doi.org/10.7717/peerj-cs.103>. Solving one equation for one symbol with the others
  kept as symbols, the form of `isolate`, is that of its `solve(eq, x)`,
  <https://docs.sympy.org/latest/modules/solvers/solvers.html#sympy.solvers.solvers.solve>.
  Compared with version 1.14.0, which gives the roots without the conditions they need.
-/

@[expose] public section

namespace CAS.Verified.Expr.Alg

open Canonical
open CAS.Polynomial.Sparse.Multivariate (coefficientIn degreeIn le_degreeIn
  coefficientIn_eq_nil_of_degreeIn_lt mvPolyVal_eq_sum_coefficientIn_of_lt)

/-- The roots of an equation for one unknown, with the conditions under which they are exactly its
solutions. -/
structure Isolated (ι : Type*) where
  /-- The roots, which do not mention the unknown. -/
  roots : List (Verified.Expr ι)
  /-- Expressions that must be nonzero. -/
  nonzero : List (Verified.Expr ι)
  /-- Expressions that must be nonnegative. -/
  nonneg : List (Verified.Expr ι)
  deriving DecidableEq

namespace Isolate

/-- Why `isolate` gives no answer. -/
inductive Refusal (ι : Type*) where
  /-- The unknown does not occur in the equation. -/
  | absent
  /-- The unknown occurs inside this atom of the rational skeleton, a function or a real power. -/
  | insideFunction (atom : Verified.Expr ι)
  /-- The equation has this degree in the unknown, 3 or more. -/
  | degree (d : Nat)
  /-- The unknown cancels out of the equation. -/
  | cancels
  /-- One of the checks that never fail on the search's outputs failed. -/
  | internal
  deriving DecidableEq

/-- The refusal as a sentence about "the unknown", for a program that wants a message. -/
def Refusal.message {ι : Type*} : Refusal ι → String
  | .absent => "the unknown does not occur in the equation"
  | .insideFunction _ => "the unknown occurs inside a function, which isolate does not invert"
  | .degree d => s!"the equation has degree {d} in the unknown; isolate takes degree 1 or 2"
  | .cancels => "the unknown cancels out of the equation"
  | .internal => "a check of isolate that never fails on its own results failed"

/-- The coefficient of `x_i ^ d` in `num`, in canonical form. -/
def coefficient {k : Nat} (i : Fin k) (num : MvPoly k) (d : Nat) : MvPoly k :=
  mvNormalize (coefficientIn i d num)

/-- The canonical coefficient has the value of the coefficient. -/
theorem mvPolyVal_coefficient {k : Nat} (x : ℝ^k) (i : Fin k) (num : MvPoly k) (d : Nat) :
    mvPolyVal x (coefficient i num d) = mvPolyVal x (coefficientIn i d num) :=
  mvPolyVal_normalize x _

/-- Whether every coefficient of `num` in `x_i` of degree 3 or more is zero. -/
def atMostQuadratic {k : Nat} (i : Fin k) (num : MvPoly k) : Bool :=
  (List.range (degreeIn i num + 1)).all fun d ↦ decide (d < 3) || (coefficient i num d).isEmpty

/-- The degree of `num` in `x_i` after its coefficients are put in canonical form, for messages. -/
def degree {k : Nat} (i : Fin k) (num : MvPoly k) : Nat :=
  (List.range (degreeIn i num + 1)).foldl
    (fun deg d ↦ if (coefficient i num d).isEmpty then deg else d) 0

/-- Whether the first term of the leading coefficient of `num` in `x_i`, of degree 2 or 1, is
negative. The numerator is negated when it is, so that a condition reads `a ≠ 0` rather than
`-a ≠ 0`. -/
def leadingNegative {k : Nat} (i : Fin k) (num : MvPoly k) : Bool :=
  match coefficient i num 2, coefficient i num 1 with
  | (q, _) :: _, _ => decide (q < 0)
  | [], (q, _) :: _ => decide (q < 0)
  | [], [] => false

/-- A polynomial with no coefficient of degree 3 or more in `x_i` is `c₂ x_i² + c₁ x_i + c₀`. -/
theorem mvPolyVal_eq_of_atMostQuadratic {k : Nat} (x : ℝ^k) (i : Fin k) {num : MvPoly k}
    (h : atMostQuadratic i num = true) :
    mvPolyVal x num = mvPolyVal x (coefficient i num 2) * x.ofLp i ^ 2 +
      mvPolyVal x (coefficient i num 1) * x.ofLp i + mvPolyVal x (coefficient i num 0) := by
  rw [mvPolyVal_eq_sum_coefficientIn_of_lt x i (3 + degreeIn i num) num
    fun term hterm ↦ by have := le_degreeIn i num term hterm; omega, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (degreeIn i num),
      mvPolyVal x (coefficientIn i (3 + j) num) * x.ofLp i ^ (3 + j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : 3 + j ≤ degreeIn i num
    · have hall := List.all_eq_true.mp h (3 + j) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
      rcases hall with hlt | hempty
      · omega
      · rw [← mvPolyVal_coefficient, List.isEmpty_iff.mp hempty]
        simp [mvPolyVal]
    · rw [coefficientIn_eq_nil_of_degreeIn_lt (by omega)]
      simp [mvPolyVal]
  rw [htail, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mvPolyVal_coefficient]
  ring

/-- The root of `c₁ x + c₀ = 0`, `-c₀ / c₁` in canonical form, with its conditions: `c₁ ≠ 0`, split
into factors, and the conditions of the canonical form. -/
def linear {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (c₀ c₁ : MvPoly table.length) : Isolated ι :=
  let root := canonicalForm (.div (.neg (render table c₀)) (render table c₁))
  { roots := [root.expr]
    nonzero := nonvanishingObligations (render table c₁) ++ root.nonzero
    nonneg := [] }

/-- Where its conditions hold, `c₁ X + c₀ = 0` exactly when `X` is the root. -/
theorem linear_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (ρ : ι → ℝ) (c₀ c₁ : MvPoly table.length) (hnz : SideHolds ρ (linear table c₀ c₁).nonzero)
    (X : ℝ) :
    mvPolyVal (atomPoint table ρ) c₁ * X + mvPolyVal (atomPoint table ρ) c₀ = 0 ↔
      ∃ root ∈ (linear table c₀ c₁).roots, X = root.eval ρ := by
  dsimp only [linear] at hnz ⊢
  have hc₁ := eval_ne_zero_of_nonvanishingObligations ρ _ hnz.append_left
  rw [eval_render] at hc₁
  have hroot := eval_canonicalForm ρ _ hnz.append_right
  simp only [List.mem_singleton, exists_eq_left, hroot, eval, eval_render]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- The roots of `c₂ x² + c₁ x + c₀ = 0`, `(-c₁ ± √(c₁² - 4 c₂ c₀)) / (2 c₂)` in canonical form,
with their conditions: `c₂ ≠ 0`, split into factors, the conditions of the canonical forms, and
the discriminant nonnegative. -/
def quadratic {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (c₀ c₁ c₂ : MvPoly table.length) : Isolated ι :=
  let a := render table c₂
  let b := render table c₁
  let c := render table c₀
  let disc := canonicalForm (.sub (.pow b 2) (.mul (.mul (.nat 4) a) c))
  let plus := canonicalForm (.div (.add (.neg b) (.sqrt disc.expr)) (.mul (.nat 2) a))
  let minus := canonicalForm (.div (.sub (.neg b) (.sqrt disc.expr)) (.mul (.nat 2) a))
  { roots := [plus.expr, minus.expr]
    nonzero := nonvanishingObligations a ++ disc.nonzero ++ plus.nonzero ++ minus.nonzero
    nonneg := [disc.expr] }

/-- Where their conditions hold, `c₂ X² + c₁ X + c₀ = 0` exactly when `X` is one of the roots. -/
theorem quadratic_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (ρ : ι → ℝ) (c₀ c₁ c₂ : MvPoly table.length)
    (hnz : SideHolds ρ (quadratic table c₀ c₁ c₂).nonzero)
    (hnn : ∀ c ∈ (quadratic table c₀ c₁ c₂).nonneg, 0 ≤ c.eval ρ) (X : ℝ) :
    mvPolyVal (atomPoint table ρ) c₂ * X ^ 2 + mvPolyVal (atomPoint table ρ) c₁ * X +
        mvPolyVal (atomPoint table ρ) c₀ = 0 ↔
      ∃ root ∈ (quadratic table c₀ c₁ c₂).roots, X = root.eval ρ := by
  dsimp only [quadratic] at hnz hnn ⊢
  have hc₂ := eval_ne_zero_of_nonvanishingObligations ρ _ hnz.append_left.append_left.append_left
  rw [eval_render] at hc₂
  have hdisc := eval_canonicalForm ρ _ hnz.append_left.append_left.append_right
  have hplus := eval_canonicalForm ρ _ hnz.append_left.append_right
  have hminus := eval_canonicalForm ρ _ hnz.append_right
  simp only [eval, eval_render, Nat.cast_ofNat] at hdisc hplus hminus
  have hd := hnn _ (List.mem_singleton_self _)
  rw [hdisc] at hd hplus hminus
  have key := CAS.Polynomial.quadratic_eq_zero_iff_sqrt _ (mvPolyVal (atomPoint table ρ) c₁)
    (mvPolyVal (atomPoint table ρ) c₀) X hc₂ (by unfold discrim; linarith)
  unfold discrim at key
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    hplus, hminus]
  rw [← key, sq]

/-- Solve the polynomial equation `num = 0` for `x_i`, for degree 1 or 2. -/
def solveIn {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (i : Fin table.length) (num : MvPoly table.length) : Except (Refusal ι) (Isolated ι) :=
  if atMostQuadratic i num then
    if (coefficient i num 2).isEmpty then
      if (coefficient i num 1).isEmpty then
        .error .cancels
      else
        .ok (linear table (coefficient i num 0) (coefficient i num 1))
    else
      .ok (quadratic table (coefficient i num 0) (coefficient i num 1) (coefficient i num 2))
  else
    .error (.degree (degree i num))

/-- Where the conditions of `solveIn` hold, `num = 0` exactly when `x_i` is one of the roots. -/
theorem solveIn_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (i : Fin table.length) (num : MvPoly table.length) {r : Isolated ι}
    (h : solveIn table i num = .ok r) (ρ : ι → ℝ) (hnz : SideHolds ρ r.nonzero)
    (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    mvPolyVal (atomPoint table ρ) num = 0 ↔
      ∃ root ∈ r.roots, (atomPoint table ρ).ofLp i = root.eval ρ := by
  unfold solveIn at h
  -- `split_ifs` closes the two branches that return an error.
  split_ifs at h with hquad h₂ h₁
  · cases h
    rw [mvPolyVal_eq_of_atMostQuadratic _ i hquad, List.isEmpty_iff.mp h₂]
    simp only [mvPolyVal, zero_mul, zero_add]
    exact linear_sound table ρ _ _ hnz _
  · cases h
    rw [mvPolyVal_eq_of_atMostQuadratic _ i hquad]
    exact quadratic_sound table ρ _ _ _ hnz hnn _

/-! ### Solving for one atom -/

/-- Solve `expr = 0` for the atom `target` of its rational skeleton, when `x` occurs in no other
atom: the roots of the compiled numerator in `target`, with the conditions of the compilation and
of the roots. A refusal speaks of `target` as the unknown, as for `x` itself. -/
def solveFor {ι : Type*} [DecidableEq ι] [Ord ι] (expr target : Verified.Expr ι) (x : ι) :
    Except (Refusal ι) (Isolated ι) :=
  let table := atoms expr
  if let some atom := table.find? fun entry ↦ entry.containsVar x && decide (entry ≠ target) then
    .error (.insideFunction atom)
  else
    match table.finIdxOf? target with
    | none => .error .absent
    | some i =>
        if table.get i = target then
          let fraction := compile table expr
          let num :=
            if leadingNegative i fraction.num then mvSub [] fraction.num else fraction.num
          match solveIn table i num with
          | .error reason => .error reason
          | .ok solved =>
              .ok { solved with
                nonzero := cleanSide (fraction.nonzero ++ fraction.divisors ++ solved.nonzero) }
        else
          .error .internal

/-- Where the conditions of `solveFor` hold, `expr = 0` exactly when `target` is one of the
roots. -/
theorem solveFor_sound {ι : Type*} [DecidableEq ι] [Ord ι] {expr target : Verified.Expr ι}
    {x : ι} {r : Isolated ι} (h : solveFor expr target x = .ok r) (ρ : ι → ℝ)
    (hnz : SideHolds ρ r.nonzero) (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    expr.eval ρ = 0 ↔ ∃ root ∈ r.roots, target.eval ρ = root.eval ρ := by
  dsimp only [solveFor] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i i _
  split at h
  swap
  · cases h
  rename_i hget
  split at h
  · cases h
  rename_i solved hsolved
  cases h
  have hside := sideHolds_of_cleanSide hnz
  have hvalue := eval_compile _ ρ (nodup_atoms _) expr (fun _ h ↦ mem_atoms h)
    hside.append_left.append_left
  have hden := den_ne_zero_of_compile _ ρ expr hside.append_left.append_right
  have hcore := solveIn_sound _ i _ hsolved ρ hside.append_right hnn
  have hx : (atomPoint (atoms expr) ρ).ofLp i = target.eval ρ := by
    change ((atoms expr).get i).eval ρ = target.eval ρ
    rw [hget]
  rw [hx] at hcore
  rw [← hcore, ← hvalue, div_eq_zero_iff, or_iff_left hden]
  split
  · rw [mvPolyVal_sub]
    simp [mvPolyVal]
  · rfl

/-! ### The inverse route -/

/-- `base ^ (-1 : ℝ)`, an atom of the rational skeleton whose value is the inverse of `base`. -/
def inverseAtom {ι : Type*} (base : Verified.Expr ι) : Verified.Expr ι :=
  .rpow base (.int (-1))

/-- `inverseAtom base` has the value `base⁻¹`, for every real `base`, zero included. -/
theorem eval_inverseAtom {ι : Type*} (ρ : ι → ℝ) (base : Verified.Expr ι) :
    (inverseAtom base).eval ρ = (base.eval ρ)⁻¹ := by
  simp [inverseAtom, Real.rpow_neg_one]

/-- The divisor of the first quotient of the rational skeleton that mentions `x`, the outermost
first and then from left to right. -/
def divisorWith {ι : Type*} [DecidableEq ι] (x : ι) :
    Verified.Expr ι → Option (Verified.Expr ι)
  | .add a b | .sub a b | .mul a b => (divisorWith x a).or (divisorWith x b)
  | .div a b => if b.containsVar x then some b else divisorWith x a
  | .neg a | .pow a _ => divisorWith x a
  | _ => none

/-- Replace every quotient `a / L` of the rational skeleton by `a * U`. -/
def replaceInverse {ι : Type*} [DecidableEq ι] (L U : Verified.Expr ι) :
    Verified.Expr ι → Verified.Expr ι
  | .add a b => .add (replaceInverse L U a) (replaceInverse L U b)
  | .sub a b => .sub (replaceInverse L U a) (replaceInverse L U b)
  | .mul a b => .mul (replaceInverse L U a) (replaceInverse L U b)
  | .div a b =>
      if b = L then .mul (replaceInverse L U a) U
      else .div (replaceInverse L U a) (replaceInverse L U b)
  | .neg a => .neg (replaceInverse L U a)
  | .pow a k => .pow (replaceInverse L U a) k
  | other => other

/-- Where `U` has the value `L⁻¹`, replacing the quotients by `L` keeps the value. -/
theorem eval_replaceInverse {ι : Type*} [DecidableEq ι] (ρ : ι → ℝ) (L U : Verified.Expr ι)
    (hU : U.eval ρ = (L.eval ρ)⁻¹) (expr : Verified.Expr ι) :
    (replaceInverse L U expr).eval ρ = expr.eval ρ := by
  induction expr with
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      simp only [replaceInverse, eval, iha, ihb]
  | div a b iha ihb =>
      simp only [replaceInverse]
      split
      · subst b
        simp only [eval, iha, hU, div_eq_mul_inv]
      · simp only [eval, iha, ihb]
  | neg a ih | pow a k ih => simp only [replaceInverse, eval, ih]
  | _ => rfl

/-- The reciprocal of an expression, without condition: `b / a` for `a / b`, `0` for `0`, and
`1 / expr` otherwise. -/
def reciprocal {ι : Type*} : Verified.Expr ι → Verified.Expr ι
  | .div a b => .div b a
  | .nat 0 => .nat 0
  | other => .div (.nat 1) other

/-- `reciprocal expr` has the value `expr⁻¹`. -/
theorem eval_reciprocal {ι : Type*} (ρ : ι → ℝ) (expr : Verified.Expr ι) :
    (reciprocal expr).eval ρ = (expr.eval ρ)⁻¹ := by
  unfold reciprocal
  split <;> simp [eval, inv_div]

/-- Replace each real power with exponent `-1`, `inverseAtom a`, by `reciprocal a`. -/
def unmark {ι : Type*} [DecidableEq ι] : Verified.Expr ι → Verified.Expr ι
  | .add a b => .add (unmark a) (unmark b)
  | .sub a b => .sub (unmark a) (unmark b)
  | .mul a b => .mul (unmark a) (unmark b)
  | .div a b => .div (unmark a) (unmark b)
  | .neg a => .neg (unmark a)
  | .pow a k => .pow (unmark a) k
  | .sin a => .sin (unmark a)
  | .cos a => .cos (unmark a)
  | .atan a => .atan (unmark a)
  | .asin a => .asin (unmark a)
  | .acos a => .acos (unmark a)
  | .exp a => .exp (unmark a)
  | .log a => .log (unmark a)
  | .sqrt a => .sqrt (unmark a)
  | .rpow a b => if b = .int (-1) then reciprocal (unmark a) else .rpow (unmark a) (unmark b)
  | other => other

/-- `unmark` keeps the value. -/
theorem eval_unmark {ι : Type*} [DecidableEq ι] (ρ : ι → ℝ) (expr : Verified.Expr ι) :
    (unmark expr).eval ρ = expr.eval ρ := by
  induction expr with
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb =>
      simp only [unmark, eval, iha, ihb]
  | neg a ih | pow a k ih | sin a ih | cos a ih | atan a ih | asin a ih | acos a ih | exp a ih
  | log a ih | sqrt a ih => simp only [unmark, eval, ih]
  | rpow a b iha ihb =>
      simp only [unmark]
      split
      · subst b
        rw [eval_reciprocal, iha]
        simp [Real.rpow_neg_one]
      · simp only [eval, iha, ihb]
  | _ => rfl

/-- The second step of the inverse route: solve `L = r⁻¹` for `x`, with `r⁻¹` kept whole as an
atom, for each `r` of the list; nothing if one of them fails. -/
def stageTwo {ι : Type*} [DecidableEq ι] [Ord ι] (L : Verified.Expr ι) (x : ι) :
    List (Verified.Expr ι) → Option (Isolated ι)
  | [] => some ⟨[], [], []⟩
  | r :: rest =>
      match solveFor (.sub L (inverseAtom r)) (.var x) x, stageTwo L x rest with
      | .ok first, some others =>
          some ⟨first.roots ++ others.roots, first.nonzero ++ others.nonzero,
            first.nonneg ++ others.nonneg⟩
      | _, _ => none

/-- Where the conditions of `stageTwo` hold, `L = r⁻¹` for some `r` of the list exactly when `x`
is one of the roots. -/
theorem stageTwo_sound {ι : Type*} [DecidableEq ι] [Ord ι] {L : Verified.Expr ι} {x : ι}
    (ρ : ι → ℝ) {inverses : List (Verified.Expr ι)} {r : Isolated ι}
    (h : stageTwo L x inverses = some r) (hnz : SideHolds ρ r.nonzero)
    (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    (∃ c ∈ inverses, L.eval ρ = (c.eval ρ)⁻¹) ↔ ∃ root ∈ r.roots, ρ x = root.eval ρ := by
  induction inverses generalizing r with
  | nil =>
      simp only [stageTwo, Option.some.injEq] at h
      subst h
      simp
  | cons c rest ih =>
      simp only [stageTwo] at h
      split at h
      · rename_i first others hfirst hothers
        cases h
        have h₁ := solveFor_sound hfirst ρ hnz.append_left
          fun d hd ↦ hnn d (List.mem_append_left _ hd)
        have h₂ := ih hothers hnz.append_right fun d hd ↦ hnn d (List.mem_append_right _ hd)
        simp only [eval, eval_inverseAtom, sub_eq_zero] at h₁
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, List.mem_append, h₁,
          h₂]
      · cases h

/-- The inverse route: when every occurrence of `x` in `expr` lies in quotients by one divisor
`L`, solve for `L⁻¹`, then solve `L = r⁻¹` for `x` for each root `r`. Nothing when `x` occurs
elsewhere, when a step fails, or when a condition mentions `x`. -/
def inverseRoute {ι : Type*} [DecidableEq ι] [Ord ι] (expr : Verified.Expr ι) (x : ι) :
    Option (Isolated ι) :=
  match divisorWith x expr with
  | none => none
  | some L =>
      match solveFor (replaceInverse L (inverseAtom L) expr) (inverseAtom L) x with
      | .error _ => none
      | .ok first =>
          match stageTwo L x first.roots with
          | none => none
          | some second =>
              let result : Isolated ι :=
                { roots := second.roots.map unmark
                  nonzero := cleanSide ((first.nonzero ++ second.nonzero).map unmark)
                  nonneg := (first.nonneg ++ second.nonneg).map unmark }
              if (result.nonzero ++ result.nonneg).all fun c ↦ !c.containsVar x then
                some result
              else none

/-- Where the conditions of the inverse route hold, `expr = 0` exactly when `x` is one of the
roots. -/
theorem inverseRoute_sound {ι : Type*} [DecidableEq ι] [Ord ι] {expr : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : inverseRoute expr x = some r) (ρ : ι → ℝ)
    (hnz : SideHolds ρ r.nonzero) (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    expr.eval ρ = 0 ↔ ∃ root ∈ r.roots, ρ x = root.eval ρ := by
  dsimp only [inverseRoute] at h
  split at h
  · cases h
  rename_i L _
  split at h
  · cases h
  rename_i first hfirst
  split at h
  · cases h
  rename_i second hsecond
  split at h
  swap
  · cases h
  cases h
  have hnz' : SideHolds ρ (first.nonzero ++ second.nonzero) := fun d hd ↦ by
    have := sideHolds_of_cleanSide hnz (unmark d) (List.mem_map_of_mem hd)
    rwa [eval_unmark] at this
  have hnn' : ∀ c ∈ first.nonneg ++ second.nonneg, 0 ≤ c.eval ρ := fun c hc ↦ by
    have := hnn (unmark c) (List.mem_map_of_mem hc)
    rwa [eval_unmark] at this
  have h₁ := solveFor_sound hfirst ρ hnz'.append_left
    fun c hc ↦ hnn' c (List.mem_append_left _ hc)
  have h₂ := stageTwo_sound ρ hsecond hnz'.append_right
    fun c hc ↦ hnn' c (List.mem_append_right _ hc)
  rw [eval_replaceInverse ρ L _ (eval_inverseAtom ρ L), eval_inverseAtom] at h₁
  rw [h₁]
  simp only [inv_eq_iff_eq_inv, List.mem_map, exists_exists_and_eq_and, eval_unmark]
  exact h₂

/-! ### Conditions that hold everywhere -/

/-- Drop the nonzero conditions that `AutomaticSign.nonzero` proves and the nonnegative ones that
`AutomaticSign.nonnegative` proves, such as `a ^ 2 + 1`. -/
def dropAutomatic {ι : Type*} [DecidableEq ι] (r : Isolated ι) : Isolated ι :=
  { r with
    nonzero := r.nonzero.filter fun c ↦ !AutomaticSign.nonzero c
    nonneg := r.nonneg.filter fun c ↦ !AutomaticSign.nonnegative c }

/-- The nonzero conditions that `dropAutomatic` keeps imply all of them. -/
theorem sideHolds_of_dropAutomatic {ι : Type*} [DecidableEq ι] {r : Isolated ι} {ρ : ι → ℝ}
    (h : SideHolds ρ (dropAutomatic r).nonzero) : SideHolds ρ r.nonzero := fun c hc ↦ by
  by_cases hauto : AutomaticSign.nonzero c = true
  · exact AutomaticSign.eval_ne_zero_of_nonzero_eq_true ρ c hauto
  · exact h c (List.mem_filter.mpr ⟨hc, by simpa using hauto⟩)

/-- The nonnegative conditions that `dropAutomatic` keeps imply all of them. -/
theorem nonneg_of_dropAutomatic {ι : Type*} [DecidableEq ι] {r : Isolated ι} {ρ : ι → ℝ}
    (h : ∀ c ∈ (dropAutomatic r).nonneg, 0 ≤ c.eval ρ) : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ :=
  fun c hc ↦ by
    by_cases hauto : AutomaticSign.nonnegative c = true
    · exact AutomaticSign.eval_nonneg_of_nonnegative_eq_true ρ c hauto
    · exact h c (List.mem_filter.mpr ⟨hc, by simpa using hauto⟩)

/-! ### The search -/

/-- Solve `expr = 0` for `x`: the inverse route where it applies, and the polynomial route, for
the atom `x`, otherwise. -/
def search {ι : Type*} [DecidableEq ι] [Ord ι] (expr : Verified.Expr ι) (x : ι) :
    Except (Refusal ι) (Isolated ι) :=
  match inverseRoute expr x with
  | some r => .ok r
  | none => solveFor expr (.var x) x

/-- Where the conditions of `search` hold, `expr = 0` exactly when `x` is one of the roots. -/
theorem search_sound {ι : Type*} [DecidableEq ι] [Ord ι] {expr : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : search expr x = .ok r) (ρ : ι → ℝ) (hnz : SideHolds ρ r.nonzero)
    (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    expr.eval ρ = 0 ↔ ∃ root ∈ r.roots, ρ x = root.eval ρ := by
  dsimp only [search] at h
  split at h
  · cases h
    exact inverseRoute_sound ‹_› ρ hnz hnn
  · exact solveFor_sound h ρ hnz hnn

end Isolate

/-- Solve `lhs = rhs` for `x`, the other symbols as parameters, when the equation has degree 1
or 2 in `x`, or in the inverse of the one divisor that holds `x`: the roots, and the conditions
under which they are exactly the solutions among the values of `x` that meet the conditions that
mention `x` (`isolate_sound`). A refusal says why there are none (`Isolate.Refusal`). -/
def isolate {ι : Type*} [DecidableEq ι] [Ord ι] (lhs rhs : Verified.Expr ι) (x : ι) :
    Except (Isolate.Refusal ι) (Isolated ι) :=
  match Isolate.search (.sub lhs rhs) x with
  | .error reason => .error reason
  | .ok found =>
      let result := Isolate.dropAutomatic found
      if result.roots.all fun root ↦ !root.containsVar x then .ok result
      else .error .internal

/-- Where the nonzero and nonnegative conditions of `isolate` hold, `lhs = rhs` holds exactly when
`x` is one of the roots. -/
theorem isolate_sound {ι : Type*} [DecidableEq ι] [Ord ι] {lhs rhs : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : isolate lhs rhs x = .ok r) (ρ : ι → ℝ)
    (hnz : SideHolds ρ r.nonzero) (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    lhs.eval ρ = rhs.eval ρ ↔ ∃ root ∈ r.roots, ρ x = root.eval ρ := by
  dsimp only [isolate] at h
  split at h
  · cases h
  rename_i found hfound
  split at h
  swap
  · cases h
  cases h
  rw [← sub_eq_zero]
  exact Isolate.search_sound hfound ρ (Isolate.sideHolds_of_dropAutomatic hnz)
    (Isolate.nonneg_of_dropAutomatic hnn)

/-- The roots of `isolate` do not mention `x`. -/
theorem isolate_roots {ι : Type*} [DecidableEq ι] [Ord ι] {lhs rhs : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : isolate lhs rhs x = .ok r) :
    ∀ root ∈ r.roots, root.containsVar x = false := by
  dsimp only [isolate] at h
  split at h
  · cases h
  split at h
  swap
  · cases h
  rename_i hall
  cases h
  intro root hroot
  simpa using List.all_eq_true.mp hall root hroot

end CAS.Verified.Expr.Alg
