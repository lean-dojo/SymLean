/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Isolate
public import CAS.Command.ParamEquations

/-!
# One equation with parameters

`isolate lhs rhs x` solves one equation for `x`, the other symbols as parameters, and
`isolate_sound` proves that wherever its conditions hold, the equation holds exactly when `x` is
one of its roots. Division is Mathlib's, with `1 / 0 = 0`, and the conditions are meant to be
those the equivalence needs. For each equation below, a theorem pins what `isolate` returns, by
having the kernel compute it, and for each condition, a theorem gives a point where it is the only
condition that fails and the equivalence fails too, so that the answer needs it.

The answers are `t = 1/b`, `t = 1/b + 1` and `t = 0` for `1/t = b`, `1/(t - 1) = b` and
`1/t = 0`, with no condition; `t = b/(a^2 + 1)` and `t = ±1/2*sqrt(4*a^2 + 4)`, whose conditions
`a^2 + 1 ≠ 0` and `4*a^2 + 4 ≥ 0` can never fail and are dropped; `t = b/a`, `a/b`, `a*b` and
`(c + 1/b)/a` under `a ≠ 0`; `(a + 1)/b` under `a + 1 ≠ 0`; `±1/2*sqrt(4*(1/b))` under
`4*(1/b) ≥ 0`; the two roots of the kinematics equation `x1 = x0 + v0*t + a*t^2/2` under `a ≠ 0`
and a nonnegative discriminant; `i = f*o/(-f + o)` for the lens equation under `f ≠ 0` and
`o ≠ 0`; and `M = -m + m/f` for `m/(M + m) = f` under `m ≠ 0`.

Two answers keep a condition on the unknown, from a divisor that holds it. For `t + 1/t = b` the
condition `t ≠ 0` is not needed, and a theorem below shows it; for `1/t + 1/(t + 1) = b` the
conditions `t ≠ 0` and `t + 1 ≠ 0` are needed, since at `b = 1` the value `t = 0` solves the
equation but is not a root.

Three limits follow, each with a theorem that states it. `t^2 - 2*a*t + a^2 = 0` gives its double
root `a` twice, as `a + 1/2*sqrt(0)` and `a - 1/2*sqrt(0)`. `t^2 + a^2 + 1 = 0` gives two roots
under `-4*a^2 - 4 ≥ 0`, which holds for no `a`, so the answer is true and says nothing; the
condition is needed all the same. `(1/t^2)^2 = b` gives four roots under three conditions that hold
together exactly when `b = 0`; the first and the third are needed, and the second holds for every
`b`, which the check of `dropAutomatic` does not see. The equation `t^2 + a^2 + 1 = 0` has no real
solution, and an answer that says so, or one with a condition for each root, would need a case
split on the parameters, which `isolate` does not make. Two more limits: `t/t = b` gives the root
`t = 0` under `t ≠ 0`, a root that its own condition excludes, so the answer amounts to no solution
and says nothing at `b = 1`; and `1/t = 1/a` keeps `a ≠ 0`, the condition of the divisor `a`, which
the equivalence does not need. Two refusals end the theorems, the unknown inside a function and
degree 3, each pinned with its reason (`Isolate.Refusal`).

The executed checks at the end run `#cas [solve t]`, the command on top of `isolate`, which
reports its answer with a theorem about the terms as typed (`CAS.Command.iff_of_isolate`):
`∀ (a b : ℝ), a ≠ 0 → ∀ (t : ℝ), a * t = b ↔ t = b / a` for `a * t = b`. Each report is pinned
with its first checked step, that theorem, from the simplest up to the refusals: `a * t = b`;
`1 / t = b` and `1 / (t - 1) = b`, with no condition; `m / (M + m) = f`, solved for `M` under
`m ≠ 0` alone; `t ^ 2 = a ^ 2 + 1`, whose condition never fails and is dropped; the kinematics
equation; `t + 1 / t = b` and `1 / t + 1 / (t + 1) = b`, whose conditions on `t` are stated after
`∀ t`; and the lens equation, solved for `i`. The five limits come next, then six refusals: five
name the unknown and the reason, degree 3, `t` inside `sin`, `t` cancelling out, `t` absent, and
`t` inside `tan`, named as typed; and `1 / x = 2`, without parameters, keeps the message of the
polynomial path. The reference page of `solve` (`Site/Pages/ref/solve.md`) shows only reports
pinned here. `#print axioms` checks that `isolate_sound`, `isolate_roots` and `iff_of_isolate`
depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace CAS.Examples.ParamEquations

open CAS.Verified.Expr.Alg

/-- Expressions over named variables. -/
abbrev E := Verified.Expr String

/-- The variable named `name`. -/
def v (name : String) : E := .var name

/-- An answer of `isolate`: its roots, its nonzero conditions and its nonnegative conditions. -/
abbrev Answer := List E × List E × List E

/-- What `isolate lhs rhs x` returns, or `none` for a refusal. -/
def answer (lhs rhs : E) (x : String) : Option Answer :=
  (isolate lhs rhs x).toOption.map fun r ↦ (r.roots, r.nonzero, r.nonneg)

/-- Why `isolate lhs rhs x` refuses, or `none` for an answer. -/
def refusal (lhs rhs : E) (x : String) : Option (Isolate.Refusal String) :=
  match isolate lhs rhs x with
  | .error reason => some reason
  | .ok _ => none

/-- Values for the names: `value` for each `(name, value)` listed, and `0` for the others. -/
def assign : List (String × ℝ) → String → ℝ
  | [] => fun _ ↦ 0
  | (name, value) :: rest => fun other ↦ if other = name then value else assign rest other

/-- The answer `a` to `lhs = rhs` for `x` needs its condition `c`: at `ρ`, `c` is the only
condition of `a` that fails, and the equation and the roots disagree about `x`. -/
def Needs (lhs rhs : E) (x : String) (a : Answer) (c : E) (ρ : String → ℝ) : Prop :=
  (∀ d ∈ a.2.1, d.eval ρ ≠ 0 ↔ d ≠ c) ∧ (∀ d ∈ a.2.2, 0 ≤ d.eval ρ ↔ d ≠ c) ∧
    ¬ (lhs.eval ρ = rhs.eval ρ ↔ ∃ root ∈ a.1, ρ x = root.eval ρ)

/-! ### No condition -/

/-- `1/t = b` gives `t = 1/b` with no condition: at `b = 0` the only solution is `t = 0 = 1/0`. -/
theorem inv_answer : answer (1 / v "t") (v "b") "t" = some ([1 / v "b"], [], []) := by
  decide +kernel

/-- `1/(t - 1) = b` gives `t = 1/b + 1` with no condition. -/
theorem inv_sub_answer : answer (1 / (v "t" - 1)) (v "b") "t" = some ([1 / v "b" + 1], [], []) := by
  decide +kernel

/-- `1/t = 0` gives `t = 0`, since `1 / 0 = 0`. -/
theorem inv_eq_zero_answer : answer (1 / v "t") 0 "t" = some ([0], [], []) := by
  decide +kernel

/-- `(a^2 + 1)*t = b` gives `t = b/(a^2 + 1)`; the condition `a^2 + 1 ≠ 0` never fails, so it is
dropped. -/
theorem sq_add_one_answer :
    answer ((v "a" ^ 2 + 1) * v "t") (v "b") "t" = some ([v "b" / (v "a" ^ 2 + 1)], [], []) := by
  decide +kernel

/-- `t^2 = a^2 + 1` gives `t = ±1/2*sqrt(4*a^2 + 4)`; the condition `4*a^2 + 4 ≥ 0` never fails,
so it is dropped. -/
theorem sq_eq_answer :
    answer (v "t" ^ 2) (v "a" ^ 2 + 1) "t" =
      some ([(.rat 1 2 : E) * (.sqrt (4 * v "a" ^ 2 + 4) : E),
        (.rat (-1) 2 : E) * (.sqrt (4 * v "a" ^ 2 + 4) : E)], [], []) := by
  decide +kernel

/-! ### A condition on the parameters -/

/-- `a*t = b` gives `t = b/a` under `a ≠ 0`. -/
theorem mul_answer : answer (v "a" * v "t") (v "b") "t" = some ([v "b" / v "a"], [v "a"], []) := by
  decide +kernel

/-- `a ≠ 0` is needed for `a*t = b`: at `a = b = 0`, `t = 1` is a solution but not the root. -/
theorem mul_needs : Needs (v "a" * v "t") (v "b") "t" ([v "b" / v "a"], [v "a"], []) (v "a")
    (assign [("t", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `a/t = b` gives `t = a/b` under `a ≠ 0`. -/
theorem div_answer : answer (v "a" / v "t") (v "b") "t" = some ([v "a" / v "b"], [v "a"], []) := by
  decide +kernel

/-- `a ≠ 0` is needed for `a/t = b`: at `a = b = 0`, `t = 1` is a solution but not the root. -/
theorem div_needs : Needs (v "a" / v "t") (v "b") "t" ([v "a" / v "b"], [v "a"], []) (v "a")
    (assign [("t", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `t/a = b` gives `t = a*b` under `a ≠ 0`. -/
theorem div_param_answer :
    answer (v "t" / v "a") (v "b") "t" = some ([v "a" * v "b"], [v "a"], []) := by
  decide +kernel

/-- `a ≠ 0` is needed for `t/a = b`: at `a = b = 0`, `t = 1` is a solution but not the root. -/
theorem div_param_needs : Needs (v "t" / v "a") (v "b") "t" ([v "a" * v "b"], [v "a"], [])
    (v "a") (assign [("t", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `1/(a*t - c) = b` gives `t = (c + 1/b)/a` under `a ≠ 0`. -/
theorem inv_linear_answer :
    answer (1 / (v "a" * v "t" - v "c")) (v "b") "t" =
      some ([(v "c" + 1 / v "b") / v "a"], [v "a"], []) := by
  decide +kernel

/-- `a ≠ 0` is needed for `1/(a*t - c) = b`: at `a = 0`, `c = 1`, `b = -1`, `t = 1` is a
solution but not the root. -/
theorem inv_linear_needs : Needs (1 / (v "a" * v "t" - v "c")) (v "b") "t"
    ([(v "c" + 1 / v "b") / v "a"], [v "a"], []) (v "a")
    (assign [("c", 1), ("b", -1), ("t", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `1/t + a/t = b` gives `t = (a + 1)/b` under `a + 1 ≠ 0`. -/
theorem inv_sum_answer :
    answer (1 / v "t" + v "a" / v "t") (v "b") "t" =
      some ([(v "a" + 1) / v "b"], [v "a" + 1], []) := by
  decide +kernel

/-- `a + 1 ≠ 0` is needed for `1/t + a/t = b`: at `a = -1`, `b = 0`, `t = 1` is a solution but
not the root. -/
theorem inv_sum_needs : Needs (1 / v "t" + v "a" / v "t") (v "b") "t"
    ([(v "a" + 1) / v "b"], [v "a" + 1], []) (v "a" + 1) (assign [("a", -1), ("t", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `1/t^2 = b` gives `t = ±1/2*sqrt(4*(1/b))` under `4*(1/b) ≥ 0`. -/
theorem inv_sq_answer :
    answer (1 / v "t" ^ 2) (v "b") "t" =
      some ([(.rat 1 2 : E) * (.sqrt (4 * (1 / v "b")) : E),
        (.rat (-1) 2 : E) * (.sqrt (4 * (1 / v "b")) : E)], [], [4 * (1 / v "b")]) := by
  decide +kernel

/-- `4*(1/b) ≥ 0` is needed for `1/t^2 = b`: at `b = -1`, `t = 0` is a root but not a
solution. -/
theorem inv_sq_needs : Needs (1 / v "t" ^ 2) (v "b") "t"
    ([(.rat 1 2 : E) * (.sqrt (4 * (1 / v "b")) : E),
      (.rat (-1) 2 : E) * (.sqrt (4 * (1 / v "b")) : E)], [], [4 * (1 / v "b")])
    (4 * (1 / v "b")) (assign [("b", -1)]) := by
  refine ⟨by simp, by simp [v, assign], ?_⟩
  norm_num [v, assign, Real.sqrt_eq_zero_of_nonpos]

/-- The discriminant of the kinematics equation `x1 = x0 + v0*t + a*t^2/2`. -/
def kinematicsDiscriminant : E :=
  (.int (-8) : E) * (v "a" * v "x0") + 8 * (v "a" * v "x1") + 4 * v "v0" ^ 2

/-- The answer to the kinematics equation `x1 = x0 + v0*t + a*t^2/2` for `t`. -/
def kinematicsAnswer : Answer :=
  ([(-v "v0" + (.rat 1 2 : E) * (.sqrt kinematicsDiscriminant : E)) / v "a",
    (-v "v0" - (.rat 1 2 : E) * (.sqrt kinematicsDiscriminant : E)) / v "a"],
    [v "a"], [kinematicsDiscriminant])

/-- `x1 = x0 + v0*t + a*t^2/2` gives two roots under `a ≠ 0` and a nonnegative discriminant. -/
theorem kinematics_answer :
    answer (v "x1") (v "x0" + v "v0" * v "t" + v "a" * v "t" ^ 2 / 2) "t" =
      some kinematicsAnswer := by
  decide +kernel

/-- `a ≠ 0` is needed for the kinematics equation: at `a = v0 = x0 = x1 = 0`, `t = 1` is a
solution but not a root. -/
theorem kinematics_needs_a :
    Needs (v "x1") (v "x0" + v "v0" * v "t" + v "a" * v "t" ^ 2 / 2) "t" kinematicsAnswer (v "a")
      (assign [("t", 1)]) := by
  refine ⟨by simp [v, assign, kinematicsAnswer], by simp [v, assign, kinematicsAnswer,
    kinematicsDiscriminant], ?_⟩
  norm_num [v, assign, kinematicsAnswer, kinematicsDiscriminant]

/-- The discriminant's sign is needed for the kinematics equation: at `a = 2`, `x0 = 1` and
`v0 = x1 = 0` it is `-16`, and `t = 0` is a root but not a solution. -/
theorem kinematics_needs_discriminant :
    Needs (v "x1") (v "x0" + v "v0" * v "t" + v "a" * v "t" ^ 2 / 2) "t" kinematicsAnswer
      kinematicsDiscriminant (assign [("a", 2), ("x0", 1)]) := by
  refine ⟨by simp [v, assign, kinematicsAnswer, kinematicsDiscriminant],
    by simp [v, assign, kinematicsAnswer, kinematicsDiscriminant], ?_⟩
  norm_num [v, assign, kinematicsAnswer, kinematicsDiscriminant, Real.sqrt_eq_zero_of_nonpos]

/-- The lens equation `1/f = 1/o + 1/i` gives `i = f*o/(-f + o)` under `f ≠ 0` and `o ≠ 0`. -/
theorem lens_answer :
    answer (1 / v "f") (1 / v "o" + 1 / v "i") "i" =
      some ([v "f" * v "o" / (-v "f" + v "o")], [v "f", v "o"], []) := by
  decide +kernel

/-- `f ≠ 0` is needed for this root of the lens equation: at `f = 0`, `o = 1`, `i = -1` is a
solution but not the root. -/
theorem lens_needs_f : Needs (1 / v "f") (1 / v "o" + 1 / v "i") "i"
    ([v "f" * v "o" / (-v "f" + v "o")], [v "f", v "o"], []) (v "f")
    (assign [("o", 1), ("i", -1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `o ≠ 0` is needed for this root of the lens equation: at `o = 0`, `f = 1`, `i = 1` is a
solution but not the root. -/
theorem lens_needs_o : Needs (1 / v "f") (1 / v "o" + 1 / v "i") "i"
    ([v "f" * v "o" / (-v "f" + v "o")], [v "f", v "o"], []) (v "o")
    (assign [("f", 1), ("i", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-- `m/(M + m) = f` gives `M = -m + m/f` under `m ≠ 0`. -/
theorem mass_ratio_answer :
    answer (v "m" / (v "M" + v "m")) (v "f") "M" =
      some ([-v "m" + v "m" / v "f"], [v "m"], []) := by
  decide +kernel

/-- `m ≠ 0` is needed for `m/(M + m) = f`: at `m = f = 0`, `M = 1` is a solution but not the
root. -/
theorem mass_ratio_needs : Needs (v "m" / (v "M" + v "m")) (v "f") "M"
    ([-v "m" + v "m" / v "f"], [v "m"], []) (v "m") (assign [("M", 1)]) := by
  refine ⟨by simp [v, assign], by simp, ?_⟩
  norm_num [v, assign]

/-! ### A condition on the unknown -/

/-- The answer to `t + 1/t = b` for `t`. -/
def mixedAnswer : Answer :=
  ([(.rat 1 2 : E) * v "b" + (.rat 1 2 : E) * (.sqrt (v "b" ^ 2 - 4) : E),
    (.rat 1 2 : E) * v "b" - (.rat 1 2 : E) * (.sqrt (v "b" ^ 2 - 4) : E)],
    [v "t"], [v "b" ^ 2 - 4])

/-- `t + 1/t = b` gives two roots under `t ≠ 0` and `b^2 - 4 ≥ 0`. -/
theorem mixed_answer : answer (v "t" + 1 / v "t") (v "b") "t" = some mixedAnswer := by
  decide +kernel

/-- `b^2 - 4 ≥ 0` is needed for `t + 1/t = b`: at `b = 1`, `t = 1/2` is a root but not a
solution. -/
theorem mixed_needs_discriminant : Needs (v "t" + 1 / v "t") (v "b") "t" mixedAnswer
    (v "b" ^ 2 - 4) (assign [("b", 1), ("t", 1 / 2)]) := by
  refine ⟨by simp [v, assign, mixedAnswer], by simp [v, assign, mixedAnswer], ?_⟩
  norm_num [v, assign, mixedAnswer, Real.sqrt_eq_zero_of_nonpos]

/-- `t ≠ 0` is not needed for `t + 1/t = b`: where `b^2 - 4 ≥ 0`, the equivalence holds at
`t = 0` too, which is neither a solution nor a root. -/
theorem mixed_not_needs_t (ρ : String → ℝ) (ht : ρ "t" = 0)
    (hnn : ∀ d ∈ mixedAnswer.2.2, 0 ≤ d.eval ρ) :
    (v "t" + 1 / v "t").eval ρ = (v "b").eval ρ ↔
      ∃ root ∈ mixedAnswer.1, ρ "t" = root.eval ρ := by
  have hd : 0 ≤ ρ "b" ^ 2 - 4 := by simpa [v, mixedAnswer] using hnn
  have hs := Real.sq_sqrt hd
  have hs₀ := Real.sqrt_nonneg (ρ "b" ^ 2 - 4)
  simp only [Verified.Expr.eval, v, ht, Verified.Expr.eval_div_operator, Nat.cast_one, div_zero,
    add_zero, mixedAnswer, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    Int.cast_one, Nat.cast_ofNat, one_div, Verified.Expr.eval_sub_operator,
    Verified.Expr.eval_pow_operator, existsAndEq, true_and]
  constructor
  · intro h
    nlinarith
  · rintro (h | h) <;> nlinarith

/-- The answer to `1/t + 1/(t + 1) = b` for `t`. -/
def twoDivisorsAnswer : Answer :=
  ([((.rat (-1) 2 : E) * v "b" + (.rat 1 2 : E) * (.sqrt (v "b" ^ 2 + 4) : E) + 1) / v "b",
    ((.rat (-1) 2 : E) * v "b" - (.rat 1 2 : E) * (.sqrt (v "b" ^ 2 + 4) : E) + 1) / v "b"],
    [v "t", v "t" + 1, v "b"], [])

/-- `1/t + 1/(t + 1) = b` gives two roots under `t ≠ 0`, `t + 1 ≠ 0` and `b ≠ 0`;
`b^2 + 4 ≥ 0` never fails, so it is dropped. -/
theorem two_divisors_answer :
    answer (1 / v "t" + 1 / (v "t" + 1)) (v "b") "t" = some twoDivisorsAnswer := by
  decide +kernel

/-- `t ≠ 0` is needed for `1/t + 1/(t + 1) = b`: at `b = 1`, `t = 0` is a solution under Lean's
division, `1/0 + 1/1 = 1`, but not a root. -/
theorem two_divisors_needs_t : Needs (1 / v "t" + 1 / (v "t" + 1)) (v "b") "t" twoDivisorsAnswer
    (v "t") (assign [("b", 1)]) := by
  refine ⟨by simp [v, assign, twoDivisorsAnswer], by simp [twoDivisorsAnswer], ?_⟩
  norm_num [v, assign, twoDivisorsAnswer]
  constructor <;> intro h <;>
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- `t + 1 ≠ 0` is needed for `1/t + 1/(t + 1) = b`: at `b = -1`, `t = -1` is a solution but not
a root. -/
theorem two_divisors_needs_t_add_one : Needs (1 / v "t" + 1 / (v "t" + 1)) (v "b") "t"
    twoDivisorsAnswer (v "t" + 1) (assign [("b", -1), ("t", -1)]) := by
  refine ⟨by simp [v, assign, twoDivisorsAnswer], by simp [twoDivisorsAnswer], ?_⟩
  norm_num [v, assign, twoDivisorsAnswer]
  constructor <;> intro h <;>
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- `b ≠ 0` is needed for `1/t + 1/(t + 1) = b`: at `b = 0`, `t = -1/2` is a solution but not a
root. -/
theorem two_divisors_needs_b : Needs (1 / v "t" + 1 / (v "t" + 1)) (v "b") "t"
    twoDivisorsAnswer (v "b") (assign [("t", -1 / 2)]) := by
  refine ⟨by norm_num [v, assign, twoDivisorsAnswer], by simp [twoDivisorsAnswer], ?_⟩
  norm_num [v, assign, twoDivisorsAnswer]

/-! ### Limits -/

/-- The answer to `t^2 - 2*a*t + a^2 = 0` for `t`: the double root `a`, written twice. -/
def doubleRootAnswer : Answer :=
  ([v "a" + (.rat 1 2 : E) * (.sqrt 0 : E), v "a" - (.rat 1 2 : E) * (.sqrt 0 : E)], [], [])

/-- `t^2 - 2*a*t + a^2 = 0` gives `t = a + 1/2*sqrt(0)` and `t = a - 1/2*sqrt(0)`, with no
condition. -/
theorem double_root_answer :
    answer (v "t" ^ 2 - 2 * v "a" * v "t" + v "a" ^ 2) 0 "t" = some doubleRootAnswer := by
  decide +kernel

/-- The double root is listed twice: both roots of `t^2 - 2*a*t + a^2 = 0` are `a`, for every
value of `a`, since `√0 = 0`. -/
theorem double_root_twice (ρ : String → ℝ) :
    doubleRootAnswer.1.map (·.eval ρ) = [ρ "a", ρ "a"] := by
  simp [doubleRootAnswer, v]

/-- The condition of `t^2 + a^2 + 1 = 0`, `-4*a^2 - 4 ≥ 0`. -/
def neverCondition : E := (.int (-4) : E) * v "a" ^ 2 - 4

/-- The answer to `t^2 + a^2 + 1 = 0` for `t`. -/
def neverAnswer : Answer :=
  ([(.rat 1 2 : E) * (.sqrt neverCondition : E), (.rat (-1) 2 : E) * (.sqrt neverCondition : E)],
    [], [neverCondition])

/-- `t^2 + a^2 + 1 = 0` gives `t = ±1/2*sqrt(-4*a^2 - 4)` under `-4*a^2 - 4 ≥ 0`. -/
theorem never_answer : answer (v "t" ^ 2 + v "a" ^ 2 + 1) 0 "t" = some neverAnswer := by
  decide +kernel

/-- `-4*a^2 - 4 ≥ 0` holds for no value of `a`, so the answer to `t^2 + a^2 + 1 = 0` is true and
says nothing. The equation has no real solution, which the answer does not say. -/
theorem never_holds (ρ : String → ℝ) : ¬ 0 ≤ neverCondition.eval ρ := by
  simp [neverCondition, v]
  nlinarith [sq_nonneg (ρ "a")]

/-- `-4*a^2 - 4 ≥ 0` is needed all the same: at `a = 0` both roots are `±1/2*√(-4) = 0`, since
`√` of a negative number is `0`, and `t = 0` is a root but not a solution. -/
theorem never_needs : Needs (v "t" ^ 2 + v "a" ^ 2 + 1) 0 "t" neverAnswer neverCondition
    (assign []) := by
  refine ⟨by simp [neverAnswer], by simp [neverAnswer, neverCondition, v, assign], ?_⟩
  norm_num [v, assign, neverAnswer, neverCondition, Real.sqrt_eq_zero_of_nonpos]

/-- `√(4*b)`, inside the roots of `(1/t^2)^2 = b`. -/
def quarticSqrt : E := .sqrt (4 * v "b")

/-- `4*(1/(sign*√(4*b)))`: four times the inverse of one value of `1/t^2`, `±1/2*√(4*b)`. -/
def quarticInner (sign : E) : E := 4 * (1 / (sign * quarticSqrt))

/-- The answer to `(1/t^2)^2 = b` for `t`: step 1 of the inverse route gives `1/t^2` its two
values, and step 2 gives `t` two values for each. -/
def quarticAnswer : Answer :=
  ([(.rat 1 2 : E) * (.sqrt (quarticInner (.rat 1 2)) : E),
    (.rat (-1) 2 : E) * (.sqrt (quarticInner (.rat 1 2)) : E),
    (.rat 1 2 : E) * (.sqrt (quarticInner (.rat (-1) 2)) : E),
    (.rat (-1) 2 : E) * (.sqrt (quarticInner (.rat (-1) 2)) : E)],
    [], [4 * v "b", quarticInner (.rat 1 2), quarticInner (.rat (-1) 2)])

/-- `(1/t^2)^2 = b` gives four roots under three nonnegative conditions. -/
theorem quartic_answer : answer ((1 / v "t" ^ 2) ^ 2) (v "b") "t" = some quarticAnswer := by
  decide +kernel

/-- The three conditions of `(1/t^2)^2 = b` hold together exactly when `b = 0`, so the answer
says only that `t = 0` is the solution at `b = 0`. -/
theorem quartic_conditions (ρ : String → ℝ) :
    (∀ d ∈ quarticAnswer.2.2, 0 ≤ d.eval ρ) ↔ ρ "b" = 0 := by
  simp only [quarticAnswer, quarticInner, quarticSqrt, v, Int.reduceNeg, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, Verified.Expr.eval, Nat.cast_ofNat,
    Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, Verified.Expr.eval_div_operator, Nat.cast_one,
    Int.cast_one, one_div, Nat.ofNat_nonneg, Real.sqrt_mul, mul_inv_rev, inv_inv,
    mul_nonneg_iff_of_pos_right, inv_pos, Real.sqrt_pos, inv_nonneg, Real.sqrt_nonneg, forall_eq,
    Int.cast_neg, inv_div, true_and]
  constructor
  · rintro ⟨hb, h⟩
    by_contra hne
    have hs : 0 < (√(ρ "b"))⁻¹ * (√4)⁻¹ :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm hne))))
        (inv_pos.mpr (by norm_num))
    rw [show (2 : ℝ) / -1 = -2 by norm_num] at h
    linarith
  · intro h
    simp [h]

/-- `4*b ≥ 0` is needed for `(1/t^2)^2 = b`: at `b = -1` the other two conditions hold, as
`4*(1/0) = 0`, every root is `0`, and `t = 0` is a root but not a solution. -/
theorem quartic_needs_b : Needs ((1 / v "t" ^ 2) ^ 2) (v "b") "t" quarticAnswer (4 * v "b")
    (assign [("b", -1)]) := by
  refine ⟨by simp [quarticAnswer], ?_, ?_⟩
  · simp +decide [quarticAnswer, quarticInner, quarticSqrt, v, assign,
      Real.sqrt_eq_zero_of_nonpos]
  · norm_num [v, assign, quarticAnswer, quarticInner, quarticSqrt, Real.sqrt_eq_zero_of_nonpos]

/-- The third condition is needed for `(1/t^2)^2 = b`: at `b = 1` it is `-4`, the last two roots
are `0`, and `t = 0` is a root but not a solution. -/
theorem quartic_needs_sign : Needs ((1 / v "t" ^ 2) ^ 2) (v "b") "t" quarticAnswer
    (quarticInner (.rat (-1) 2)) (assign [("b", 1)]) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by simp [quarticAnswer], ?_, ?_⟩
  · norm_num +decide [quarticAnswer, quarticInner, quarticSqrt, v, assign, h4]
  · norm_num [v, assign, quarticAnswer, quarticInner, quarticSqrt, h4,
      Real.sqrt_eq_zero_of_nonpos]

/-- `t/t = b` gives the root `t = 0` under `t ≠ 0` and `b - 1 ≠ 0`. -/
theorem excluded_answer :
    answer (v "t" / v "t") (v "b") "t" = some ([0], [v "t", v "b" - 1], []) := by
  decide +kernel

/-- The root of `t/t = b` fails its condition `t ≠ 0`, so where the conditions hold the equation
has no solution, which is all that the answer says. At `b = 1`, where every `t ≠ 0` is a
solution, the condition `b - 1 ≠ 0` fails and the answer says nothing. -/
theorem excluded_no_solution (b t : ℝ) (ht : t ≠ 0) (hb : b - 1 ≠ 0) : t / t ≠ b := by
  rw [div_self ht]
  exact fun h ↦ hb (by rw [← h]; ring)

/-- `1/t = 1/a` gives `t = a/1` under `a ≠ 0`, the condition that the divisor `a` records. -/
theorem param_divisor_answer :
    answer (1 / v "t") (1 / v "a") "t" = some ([v "a" / 1], [v "a"], []) := by
  decide +kernel

/-- `a ≠ 0` is not needed for `1/t = 1/a`: with `1/0 = 0`, the equivalence holds for all real `t`
and `a`. -/
theorem param_divisor_not_needed (a t : ℝ) : 1 / t = 1 / a ↔ t = a / 1 := by
  simp

/-! ### Refusals -/

/-- The unknown inside a function is refused, with the atom that holds it. -/
theorem sin_refused :
    refusal (.sin (1 / v "t")) (v "b") "t" = some (.insideFunction (.sin (1 / v "t"))) := by
  decide +kernel

/-- Degree 3 is refused, with the degree. -/
theorem cube_refused : refusal (v "t" ^ 3) (v "b") "t" = some (.degree 3) := by
  decide +kernel

end CAS.Examples.ParamEquations

end

/-! ## Executed checks -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ### The command -/

/--
info: #cas [solve t]
Domain: t ∈ ℝ, (a, b) ∈ ℝ^2
Input (equation with the parameters a, b): (a * t = b)
Output (equivalent real solution predicate under the conditions): t = b/a
Conditions: a ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (a b : ℝ), a ≠ 0 → ∀ (t : ℝ), a * t = b ↔ t = b / a
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (a * t = b)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): (1 / t = b)
Output (equivalent real solution predicate): t = 1/b

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b t : ℝ), 1 / t = b ↔ t = 1 / b
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (1 / t = b)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): (1 / (t - 1) = b)
Output (equivalent real solution predicate): t = 1/b + 1

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b t : ℝ), 1 / (t - 1) = b ↔ t = 1 / b + 1
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (1 / (t - 1) = b)

/--
info: #cas [solve M]
Domain: M ∈ ℝ, (m, f) ∈ ℝ^2
Input (equation with the parameters m, f): (m / (M + m) = f)
Output (equivalent real solution predicate under the conditions): M = -m + m/f
Conditions: m ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of M and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (m f : ℝ), m ≠ 0 → ∀ (M : ℝ), m / (M + m) = f ↔ M = -m + m / f
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve M] (m / (M + m) = f)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, a ∈ ℝ
Input (equation with the parameter a): (t ^ 2 = a ^ 2 + 1)
Output (equivalent real solution predicate): t = 1/2*sqrt(4*a^2 + 4) ∨ t = -1/2*sqrt(4*a^2 + 4)

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (a t : ℝ), t ^ 2 = a ^ 2 + 1 ↔ t = 1 / 2 * √(4 * a ^ 2 + 4)
          ∨ t = -(1 / 2) * √(4 * a ^ 2 + 4)
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (t ^ 2 = a ^ 2 + 1)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, (x1, x0, v0, a) ∈ ℝ^4
Input (equation with the parameters x1, x0, v0, a): (x1 = x0 + v0*t + a*t^2/2)
Output (equivalent real solution predicate under the conditions):
t = (-v0 + 1/2*sqrt(8*x1*a - 8*x0*a + 4*v0^2))/a ∨ t = (-v0 - 1/2*sqrt(8*x1*a - 8*x0*a + 4*v0^2))/a
Conditions: a ≠ 0; 2*x1*a - 2*x0*a + v0^2 ≥ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (x1 x0 v0 a : ℝ),
          a ≠ 0 →
            0 ≤ 8 * (x1 * a) - 8 * (x0 * a) + 4 * v0 ^ 2 →
              ∀ (t : ℝ),
                x1 = x0 + v0 * t + a * t ^ 2 / 2 ↔
                  t = (-v0 + 1 / 2 * √(8 * (x1 * a) - 8 * (x0 * a) + 4 * v0 ^ 2)) / a ∨
                    t = (-v0 - 1 / 2 * √(8 * (x1 * a) - 8 * (x0 * a) + 4 * v0 ^ 2)) / a
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (x1 = x0 + v0*t + a*t^2/2)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): (t + 1 / t = b)
Output (equivalent real solution predicate under the conditions):
t = 1/2*b + 1/2*sqrt(b^2 - 4) ∨ t = 1/2*b - 1/2*sqrt(b^2 - 4)
Conditions: t ≠ 0; b^2 - 4 ≥ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b : ℝ),
          0 ≤ b ^ 2 - 4 →
            ∀ (t : ℝ),
              t ≠ 0 →
                (t + 1 / t = b ↔ t = 1 / 2 * b + 1 / 2 * √(b ^ 2 - 4) ∨
                  t = 1 / 2 * b - 1 / 2 * √(b ^ 2 - 4))
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (t + 1 / t = b)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): (1 / t + 1 / (t + 1) = b)
Output (equivalent real solution predicate under the conditions):
t = (-1/2*b + 1/2*sqrt(b^2 + 4) + 1)/b ∨ t = (-1/2*b - 1/2*sqrt(b^2 + 4) + 1)/b
Conditions: t ≠ 0; t + 1 ≠ 0; b ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b : ℝ),
          b ≠ 0 →
            ∀ (t : ℝ),
              t ≠ 0 →
                t + 1 ≠ 0 →
                  (1 / t + 1 / (t + 1) = b ↔
                    t = (-(1 / 2) * b + 1 / 2 * √(b ^ 2 + 4) + 1) / b ∨
                      t = (-(1 / 2) * b - 1 / 2 * √(b ^ 2 + 4) + 1) / b)
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (1 / t + 1 / (t + 1) = b)

/--
info: #cas [solve i]
Domain: i ∈ ℝ, (f, o) ∈ ℝ^2
Input (equation with the parameters f, o): (1 / f = 1 / o + 1 / i)
Output (equivalent real solution predicate under the conditions): i = f*o/(-f + o)
Conditions: f ≠ 0; o ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of i and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (f o : ℝ), f ≠ 0 → o ≠ 0 → ∀ (i : ℝ), 1 / f = 1 / o + 1 / i
          ↔ i = f * o / (-f + o)
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve i] (1 / f = 1 / o + 1 / i)

/-! ### The command: known limits -/

/--
info: #cas [solve t]
Domain: t ∈ ℝ, a ∈ ℝ
Input (equation with the parameter a): (t^2 - 2*a*t + a^2 = 0)
Output (equivalent real solution predicate): t = a + 1/2*sqrt(0) ∨ t = a - 1/2*sqrt(0)

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (a t : ℝ), t ^ 2 - 2 * a * t + a ^ 2 = 0 ↔ t = a + 1 / 2 * √0
          ∨ t = a - 1 / 2 * √0
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (t^2 - 2*a*t + a^2 = 0)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, a ∈ ℝ
Input (equation with the parameter a): (t^2 + a^2 + 1 = 0)
Output (equivalent real solution predicate under the conditions):
t = 1/2*sqrt(-4*a^2 - 4) ∨ t = -1/2*sqrt(-4*a^2 - 4)
Conditions: -4 ≥ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (a : ℝ),
          0 ≤ -4 * a ^ 2 - 4 →
            ∀ (t : ℝ), t ^ 2 + a ^ 2 + 1 = 0 ↔ t = 1 / 2 * √(-4 * a ^ 2 - 4)
              ∨ t = -(1 / 2) * √(-4 * a ^ 2 - 4)
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (t^2 + a^2 + 1 = 0)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): (t / t = b)
Output (equivalent real solution predicate under the conditions): t = 0
Conditions: t ≠ 0; b - 1 ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b : ℝ), b - 1 ≠ 0 → ∀ (t : ℝ), t ≠ 0 → (t / t = b ↔ t = 0)
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (t / t = b)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, a ∈ ℝ
Input (equation with the parameter a): (1 / t = 1 / a)
Output (equivalent real solution predicate under the conditions): t = a/1
Conditions: a ≠ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (a : ℝ), a ≠ 0 → ∀ (t : ℝ), 1 / t = 1 / a ↔ t = a / 1
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] (1 / t = 1 / a)

/--
info: #cas [solve t]
Domain: t ∈ ℝ, b ∈ ℝ
Input (equation with the parameter b): ((1 / t^2)^2 = b)
Output (equivalent real solution predicate under the conditions):
t = 1/2*sqrt(4*1/(1/2*sqrt(4*b))) ∨ t = -1/2*sqrt(4*1/(1/2*sqrt(4*b)))
∨ t = 1/2*sqrt(4*1/(-1/2*sqrt(4*b))) ∨ t = -1/2*sqrt(4*1/(-1/2*sqrt(4*b)))
Conditions: b ≥ 0; 4*1/(1/2*sqrt(4*b)) ≥ 0; 4*1/(-1/2*sqrt(4*b)) ≥ 0

[CAS.Command.details] More details
  Guarantee: the input and output are equivalent for every real value of t and of the parameters
  where the conditions hold
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Solutions for every value of the parameters
        Proposition: ∀ (b : ℝ),
          0 ≤ 4 * b →
            0 ≤ 4 * (1 / (1 / 2 * √(4 * b))) →
              0 ≤ 4 * (1 / (-(1 / 2) * √(4 * b))) →
                ∀ (t : ℝ),
                  (1 / t ^ 2) ^ 2 = b ↔
                    t = 1 / 2 * √(4 * (1 / (1 / 2 * √(4 * b)))) ∨
                      t = -(1 / 2) * √(4 * (1 / (1 / 2 * √(4 * b)))) ∨
                        t = 1 / 2 * √(4 * (1 / (-(1 / 2) * √(4 * b)))) ∨
                          t = -(1 / 2) * √(4 * (1 / (-(1 / 2) * √(4 * b))))
        Validation: proof term checked by the kernel against this proposition
        Theorem: CAS.Command.iff_of_isolate
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [solve t] ((1 / t^2)^2 = b)

/-! ### The command: refusals -/

/-- error: solve: the equation has degree 3 in t; with parameters, solve takes degree 1 or 2 -/
#guard_msgs (error, whitespace := lax) in
#cas [solve t] (t ^ 3 = b)

/--
error: solve: t occurs inside sin, which solve does not invert; with numbers for the parameters,
#cas [findRoot t in [lo, hi]] (f = g) finds a certified root in an interval
-/
#guard_msgs (error, whitespace := lax) in
#cas [solve t] (sin (a * t) = b)

/--
error: solve: t cancels out of the equation once its fractions are cleared, so there is no
equation in t left to solve
-/
#guard_msgs (error, whitespace := lax) in
#cas [solve t] (a * (t + 1) = a * t + b)

/-- error: solve: t does not occur in the equation -/
#guard_msgs (error, whitespace := lax) in
#cas [solve t] (a = b)

/--
error: solve: t occurs inside tan, which solve does not invert; with numbers for the parameters,
#cas [findRoot t in [lo, hi]] (f = g) finds a certified root in an interval
-/
#guard_msgs (error, whitespace := lax) in
#cas [solve t] (tan t = a)

/--
error: supported fragment: polynomials with rational coefficients in one real variable; for other
equations, #cas [findRoot x in [a, b]] (f = g) finds a certified root in an interval
-/
#guard_msgs (error, whitespace := lax) in
#cas [solve x] (1 / x = 2)

/--
info: 'CAS.Verified.Expr.Alg.isolate_sound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CAS.Verified.Expr.Alg.isolate_sound

/--
info: 'CAS.Verified.Expr.Alg.isolate_roots' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CAS.Verified.Expr.Alg.isolate_roots

/--
info: 'CAS.Command.iff_of_isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CAS.Command.iff_of_isolate
