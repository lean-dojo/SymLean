/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Laguerre, Jacobi and Gegenbauer polynomials

Each command below runs in the build inside `#guard_msgs`, which checks its report; each report's
theorem is kernel-checked when the command runs. A call in a variable proves the expansion of
SymLean's polynomial in every field of characteristic zero:

* `#cas (LaguerreL n x)`, `#cas (LaguerreL n a x)` (Mathematica's `LaguerreL[n, x]` and
  `LaguerreL[n, a, x]`): `CAS.Analysis.SpecialFunctions.laguerre n a`, with `a = 0` in the
  first form;
* `#cas (JacobiP n a b x)`: `CAS.Analysis.SpecialFunctions.jacobi n a b`;
* `#cas (GegenbauerC n a x)`: `CAS.Analysis.SpecialFunctions.gegenbauer n a`.

At a rational number in place of the variable the call proves the exact value, and
`#cas [N d]` adds its first `d` significant digits. `cas` proves the same expansions in a proof,
and the last section checks the special cases that connect the new families to Legendre,
Chebyshev and to each other.
-/

@[expose] public section

/-! ## Executed checks -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ### Laguerre polynomials -/

set_option linter.style.longLine false in
/--
info: #cas (LaguerreL 3 x)
Domain: CAS.Analysis.SpecialFunctions.laguerre 3 0, x ∈ K, every field K of characteristic zero
Input (polynomial in x): LaguerreL 3 x
Output (polynomial with exact rational coefficients): -1/6*x^3 + 3/2*x^2 - 3*x + 1

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Monomial expansion of LaguerreL 3 0
        [CAS] Proposition: ∀ (K : Type) [inst : Field K] [CharZero K] (x : K),
              Polynomial.eval x (CAS.Analysis.SpecialFunctions.laguerre 3 0) =
                -(1 / 6 * x ^ 3) + 3 / 2 * x ^ 2 - 3 * x + 1
        [CAS] Validation: proof term checked by the kernel against this proposition
        [CAS] Theorem: CAS.Analysis.SpecialFunctions.laguerre_eval_of_ratCast
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas (LaguerreL 3 x)

set_option linter.style.longLine false in
/--
info: #cas (LaguerreL 2 (1/2) x)
Domain: CAS.Analysis.SpecialFunctions.laguerre 2 (1/2), x ∈ K, every field K of characteristic zero
Input (polynomial in x): LaguerreL 2 (1/2) x
Output (polynomial with exact rational coefficients): 1/2*x^2 - 5/2*x + 15/8

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Monomial expansion of LaguerreL 2 (1/2)
        [CAS] Proposition: ∀ (K : Type) [inst : Field K] [CharZero K] (x : K),
              Polynomial.eval x (CAS.Analysis.SpecialFunctions.laguerre 2 (1 / 2)) = 1 / 2 * x ^ 2 - 5 / 2 * x + 15 / 8
        [CAS] Validation: proof term checked by the kernel against this proposition
        [CAS] Theorem: CAS.Analysis.SpecialFunctions.laguerre_eval_of_ratCast
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas (LaguerreL 2 (1/2) x)

-- The degree and the parameter may be closed expressions, and the variable any name.
/--
Output (polynomial with exact rational coefficients): -t + 1/2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expand] (LaguerreL (2 - 1) (-1/2) t)

/--
Output (exact rational value): -7/48
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (LaguerreL 3 (1/2))

/--
Output (exact rational value and its first 10 significant digits, truncated): 13/81 ≈ 0.1604938271
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [N 10] (LaguerreL 3 (1/3))

/-! ### Jacobi polynomials -/

set_option linter.style.longLine false in
/--
info: #cas (JacobiP 2 1 0 x)
Domain: CAS.Analysis.SpecialFunctions.jacobi 2 1 0, x ∈ K, every field K of characteristic zero
Input (polynomial in x): JacobiP 2 1 0 x
Output (polynomial with exact rational coefficients): 5/2*x^2 + x - 1/2

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Monomial expansion of JacobiP 2 1 0
        [CAS] Proposition: ∀ (K : Type) [inst : Field K] [CharZero K] (x : K),
              Polynomial.eval x (CAS.Analysis.SpecialFunctions.jacobi 2 1 0) = 5 / 2 * x ^ 2 + x - 1 / 2
        [CAS] Validation: proof term checked by the kernel against this proposition
        [CAS] Theorem: CAS.Analysis.SpecialFunctions.jacobi_eval_of_ratCast
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas (JacobiP 2 1 0 x)

-- `P_3^(-1/2,-1/2) = (5/16) T_3`, the Chebyshev case.
/--
Output (polynomial with exact rational coefficients): 5/4*x^3 - 15/16*x
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expand] (JacobiP 3 (-1/2) (-1/2) x)

-- `P_3^(0,0)` is the Legendre polynomial `P_3`, as `#cas (LegendreP 3 x)` prints it.
/--
Output (polynomial with exact rational coefficients): 5/2*x^3 - 3/2*x
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (JacobiP 3 0 0 x)

/--
Output (exact rational value): 1/9
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (JacobiP 2 1 0 (1/3))

/-! ### Gegenbauer polynomials -/

/--
Output (polynomial with exact rational coefficients): 35/2*x^3 - 15/2*x
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (GegenbauerC 3 (3/2) x)

-- `C_4^(1) = U_4`, as `#cas (ChebyshevU 4 x)` prints it.
/--
Output (polynomial with integer coefficients): 16*x^4 - 12*x^2 + 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [expand] (GegenbauerC 4 1 x)

-- The recurrence gives `C_n^(0) = 0` for `n ≥ 1`.
/--
Output (polynomial with integer coefficients): 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (GegenbauerC 3 0 x)

/--
Output (exact rational value): -25/16
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas (GegenbauerC 3 (3/2) (1/2))

/-! ### Refusals -/

/-- error: LaguerreL accepts degrees up to 30 -/
#guard_msgs in
#cas (LaguerreL 31 x)

/-- error: JacobiP accepts degrees up to 20 -/
#guard_msgs in
#cas (JacobiP 21 0 0 x)

/-- error: GegenbauerC accepts degrees up to 30 -/
#guard_msgs in
#cas (GegenbauerC 31 1 x)

/-- error: LaguerreL needs a closed expression; free symbols: a -/
#guard_msgs in
#cas (LaguerreL 2 a x)

/-- error: JacobiP takes 4 arguments, as in `JacobiP n a b x`; the call has 3 -/
#guard_msgs in
#cas (JacobiP 2 1 x)

/--
error: the last argument of `LaguerreL n a x` is a variable, for the polynomial, or a rational
number, for its value
-/
#guard_msgs (whitespace := lax) in
#cas (LaguerreL 2 (1/2) (x + 1))

/--
error: `[N d]` evaluates `JacobiP n a b x` at a number; `#cas (JacobiP 2 1 0 x)` gives the
polynomial
-/
#guard_msgs (whitespace := lax) in
#cas [N 5] (JacobiP 2 1 0 x)

namespace CAS.Examples.ClassicalPolynomials

open CAS.Analysis.SpecialFunctions _root_.Polynomial

/-! ## In a proof

`cas` proves the expansion of a polynomial of the three families at a numeral degree and rational
parameters, in any field of characteristic zero, and compares it with the other side. -/

/-- The expansion of `L_2^(1/2)`, stated in another form than `#cas` prints it. -/
theorem laguerre_two_half (x : ℝ) :
    (laguerre 2 (1 / 2 : ℝ)).eval x = x ^ 2 / 2 - 5 / 2 * x + 15 / 8 := by
  cas

/-- The expansion of `P_1^(1/2,-1/3)` over `ℚ`. -/
theorem jacobi_one_rat :
    ∀ x : ℚ, (jacobi 1 (1 / 2 : ℚ) (-1 / 3)).eval x = 13 / 12 * x + 5 / 12 := by
  cas

/-- A value of `L_3` at a rational point. -/
theorem laguerre_three_at_half : (laguerre 3 (0 : ℝ)).eval (1 / 2) = -7 / 48 := by
  cas

/-- `C_3^(3/2)` with the other side on the left. -/
theorem gegenbauer_three (x : ℝ) :
    35 / 2 * x ^ 3 - 15 / 2 * x = (gegenbauer 3 (3 / 2 : ℝ)).eval x := by
  cas

/--
info: 'CAS.Examples.ClassicalPolynomials.laguerre_two_half' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms laguerre_two_half

/--
info: 'CAS.Examples.ClassicalPolynomials.jacobi_one_rat' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jacobi_one_rat

-- A false expansion is refused, with the computed one in the message.
/--
cas: LaguerreL 2 (1/2) x is 1/2*x^2 - 5/2*x + 15/8; the other side of the goal is not
identified with it
-/
#guard_msgs (error, substring := true, whitespace := lax) in
example (x : ℝ) : (laguerre 2 (1 / 2 : ℝ)).eval x = x ^ 2 := by
  cas

/-! ## Special cases and recurrences -/

/-- `L_n (0) = 1`, and `L_n^(α)` has degree `n` with leading coefficient `(-1)ⁿ / n!`. -/
example (n : ℕ) : (laguerre n (0 : ℝ)).eval 0 = 1 ∧ (laguerre n (0 : ℝ)).natDegree = n ∧
    (laguerre n (0 : ℝ)).leadingCoeff = (-1) ^ n / n.factorial :=
  ⟨laguerre_zero_eval_zero n, natDegree_laguerre n 0, leadingCoeff_laguerre n 0⟩

/-- The Laguerre recurrence holds in every field of characteristic zero, here `ℚ`. -/
example (n : ℕ) (α : ℚ) : C ((n : ℚ) + 2) * laguerre (n + 2) α =
    (C (2 * n + 3 + α) - X) * laguerre (n + 1) α - C (n + 1 + α) * laguerre n α :=
  laguerre_add_two n α

/-- `P_n^(α,β) (1) = (α + 1)_n / n!` and the leading coefficient for `α + β ≥ 0`. -/
example (n : ℕ) (α β : ℝ) (h : 0 ≤ α + β) :
    (jacobi n α β).eval 1 = (ascPochhammer ℝ n).eval (α + 1) / n.factorial ∧
      (jacobi n α β).leadingCoeff =
        (ascPochhammer ℝ n).eval (n + α + β + 1) / (2 ^ n * n.factorial) := by
  refine ⟨jacobi_eval_one n α β, leadingCoeff_jacobi (ascPochhammer_pos n _ ?_).ne'⟩
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- `P_n^(0,0) = P_n`, `P_n^(-1/2,-1/2) = (1/2)_n / n! · T_n`, `C_n^(1/2) = P_n` and
`C_n^(1) = U_n`. -/
example (n : ℕ) : jacobi n (0 : ℝ) 0 = legendre n ∧
    jacobi n (-1 / 2 : ℝ) (-1 / 2) =
      C ((ascPochhammer ℝ n).eval (1 / 2) / n.factorial) * Chebyshev.T ℝ n ∧
    gegenbauer n (1 / 2 : ℝ) = legendre n ∧ gegenbauer n (1 : ℝ) = Chebyshev.U ℝ n :=
  ⟨jacobi_zero_zero n, jacobi_neg_half_neg_half n, gegenbauer_half_eq_legendre n,
    gegenbauer_one_eq_U n⟩

/-- The Gegenbauer recurrence and the leading coefficient `2ⁿ (α)_n / n!` for `α > 0`. -/
example (n : ℕ) (α : ℝ) (h : 0 < α) :
    C ((n : ℝ) + 2) * gegenbauer (n + 2) α =
        C (2 * (n + 1 + α)) * X * gegenbauer (n + 1) α - C (n + 2 * α) * gegenbauer n α ∧
      (gegenbauer n α).leadingCoeff = 2 ^ n * (ascPochhammer ℝ n).eval α / n.factorial :=
  ⟨gegenbauer_add_two n α, leadingCoeff_gegenbauer (ascPochhammer_pos n α h).ne'⟩

/-- Bonnet's recurrence for the Legendre polynomials, from the Jacobi recurrence. -/
example (n : ℕ) : C ((n : ℝ) + 2) * legendre (n + 2) =
    C (2 * (n : ℝ) + 3) * X * legendre (n + 1) - C ((n : ℝ) + 1) * legendre n :=
  legendre_add_two n

end CAS.Examples.ClassicalPolynomials
