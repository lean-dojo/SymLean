/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Elimination: `#cas [eliminate t]` and `#cas [express a = g]`

The commands with their refusals, and the route of `cas` on consequences of a system and on the
relations between rational functions. Each command runs in the build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.Eliminate

set_option linter.hashCommand false

/-! ## Implicit equations of curves and surfaces -/

/--
info: #cas [eliminate t]
Domain: t, x, y ∈ ℝ
Input (x, y as functions of t): x = 3*t/(1 + t^3) ∧ y = 3*t^2/(1 + t^3)
Output (generators of all polynomial relations): x^3 - 3*x*y + y^3 = 0
Conditions: 1 + t^3 ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = 3*t/(1 + t^3) ∧ y = 3*t^2/(1 + t^3))

-- The denominator is positive, so there is no condition.
/--
Input (x, y as functions of t): x = 2*t/(1 + t^2) ∧ y = (1 - t^2)/(1 + t^2)
Output (generators of all polynomial relations): x^2 + y^2 - 1 = 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = 2*t/(1 + t^2) ∧ y = (1 - t^2)/(1 + t^2))

-- Whitney's umbrella, from two parameters.
/--
Output (generators of all polynomial relations): x^2 - y^2*z = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate u, v] (x = u*v ∧ y = u ∧ z = v^2)

-- The reduced lexicographic basis of the twisted cubic.
/--
Output (generators of all polynomial relations): x^2 - y = 0 ∧ x*y - z = 0 ∧ x*z - y^2 = 0 ∧ y^3 -
z^2 = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = t ∧ y = t^2 ∧ z = t^3)

/-! ## Relations between functions -/

-- Newton's identity for the second power sum.
/--
Output (generators of all polynomial relations): s^2 - 2*p - q = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate x, y] (x + y = s ∧ x*y = p ∧ x^2 + y^2 = q)

/--
Output (generators of all polynomial relations): x - y - 1 = 0
Conditions: p - q ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate p, q] (x = p/(p - q) ∧ y = q/(p - q))

-- The sum and the product of two numbers are independent.
/--
info: #cas [eliminate x, y]
Domain: x, y, s, p ∈ ℝ
Input (s, p as functions of x, y): s = x + y ∧ p = x*y
Output (polynomial relations with rational coefficients): none: s, p are algebraically independent

[CAS.Command.details] More details
  [CAS.Command.computation] Gröbner basis
    5 polynomials in the derivation, 3 in the lexicographic Gröbner basis, 0 of them without x, y
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] All polynomial relations
        Proposition: ∀ (P : MvPolynomial (Fin 2) ℚ), (∀ (x y : ℝ), (aeval ![x + y, x * y]) P = 0) ↔
          P = 0
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.IntegerPoint.forall_implies_aeval_eq_zero_iff
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (info, whitespace := lax) in
#cas [eliminate x, y] (s = x + y ∧ p = x*y)

-- A single function that is not constant has no relation.
/--
Output (polynomial relations with rational coefficients): none
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = t^2)

-- A constant function has one.
/--
Output (generators of all polynomial relations): x - 3 = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = 3 ∧ y = t)

-- Several forms of one denominator give one condition.
/--
Output (generators of all polynomial relations): 2*x + y - 2 = 0
Conditions: t ≠ 0, 1 + 1/t ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = 1/(1 + 1/t) ∧ y = 1/(1 + t) + 1/(t + 1))

/-! ## Other systems -/

-- The momentum, the energy and the speed of light, without the frequency and the wave number.
/--
info: #cas [eliminate ω, k]
Domain: ω, k, E, ħ, p, c ∈ ℝ
Input (system of equations): E = ħ*ω ∧ p = ħ*k ∧ ω = c*k
Output (generators of the elimination ideal without ω, k): E - p*c = 0

[CAS.Command.details] More details
  [CAS.Command.computation] Gröbner basis
    5 polynomials in the derivation, 3 in the lexicographic Gröbner basis, 1 of them without ω, k
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Elimination ideal
        Proposition: Ideal.comap (↑(rename (Fin.natAdd 2)))
            (Ideal.span {-(X 0 * X 3) + X 2, -(X 1 * X 3) + X 4, X 0 - X 1 * X 5}) =
          Ideal.span {X 0 - X 2 * X 3}
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.IntegerPoint.Certificate.comap_span_writtenSet
      [CAS.explanation.checkedStep] Every solution satisfies the output
        Proposition: ∀ (ω k E ħ p c : ℝ), E = ħ * ω → p = ħ * k → ω = c * k → E - p * c = 0
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.IntegerPoint.Certificate.written_kept_eq_zero
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (info, whitespace := lax) in
#cas [eliminate ω, k] (E = ħ*ω ∧ p = ħ*k ∧ ω = c*k)

/--
Output (generators of the elimination ideal without v, a): F*r - 2*K = 0
Conditions: r ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate v, a] (F = m*a ∧ a = v^2/r ∧ K = m*v^2/2)

/--
Output (generators of the elimination ideal without θ): x^2*b^2 + a^2*y^2 - a^2*b^2 = 0
Conditions: a ≠ 0, b ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate θ] (x = a * cos θ ∧ y = b * sin θ ∧ a ≠ 0 ∧ b ≠ 0)

-- An angle that is a function of the eliminated variables.
/--
Output (generators of the elimination ideal without ω, t): x^2 + y^2 - 1 = 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate ω, t] (x = sin (ω*t) ∧ y = cos (ω*t))

/--
Output (the ideal of the system contains 1): no solution
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (x = t ∧ x = t + 1)

-- The real solutions satisfy `x = 0`, and the elimination ideal is zero.
/--
Output (generators of the elimination ideal without t): none
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [eliminate t] (t^2 + x^2 = 0)

/-! ## Refusals of `eliminate` -/

/--
error: eliminate: exp(t) is not a rational function with rational coefficients of the variables and
of sines and cosines
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = exp t ∧ y = t)

/--
error: eliminate: pi is not a rational function with rational coefficients of the variables and of
sines and cosines
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = π * t)

/--
error: eliminate: t occurs in the arguments of two different sines or cosines. Write them in terms
of one angle, such as sin (2*t) = 2 * sin t * cos t
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = sin t ∧ y = cos (2*t))

/--
error: eliminate: x is not eliminated and occurs in x, the argument of a sine or cosine
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = sin t ∧ y = cos x)

/--
error: eliminate: y > t is not an equation. The input consists of equations a = b and conditions a ≠
b
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = t ∧ y > t)

/--
error: eliminate: z does not occur in the system
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate z] (x = t)

/--
error: eliminate: every variable of the system is eliminated
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (t = 1)

/--
error: eliminate: the system has no equation
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (t ≠ 0 ∧ x ≠ 0)

/--
error: eliminate: the condition t ≠ t fails everywhere
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = t ∧ t ≠ t)

/--
error: eliminate: the denominator t - t is zero
-/
#guard_msgs (whitespace := lax) in
#cas [eliminate t] (x = t ∧ y = 1/(t - t))

/-! ## One function in terms of others -/

/--
info: #cas [express a = x + y, b = x*y]
Domain: x, y ∈ ℝ
Input (function and given functions): 1/x + 1/y, with a = x + y, b = x*y
Output (quotient of polynomials in the given functions): 1/x + 1/y = a/b
Conditions: x ≠ 0, y ≠ 0, b ≠ 0

[CAS.Command.details] More details
  [CAS.Command.computation] Gröbner basis
    9 polynomials in the derivation, 5 in the lexicographic Gröbner basis
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] The function in terms of the given ones
        Proposition: ∀ (x y a b : ℝ), x ≠ 0 → y ≠ 0 → a = x + y → b = x * y → b ≠ 0 → 1 / x + 1 / y
          = a / b
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.IntegerPoint.Certificate.written_kept_eq_zero
      [CAS.explanation.checkedStep] Not a polynomial in the given functions
        Proposition: ¬∃ (P : MvPolynomial (Fin 2) ℚ),
            ∀ (x y : ℝ), x ≠ 0 → y ≠ 0 → 1 / x + 1 / y = (aeval ![x + y, x * y]) P
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.IntegerPoint.not_exists_aeval_eq
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs (info, whitespace := lax) in
#cas [express a = x + y, b = x*y] (1/x + 1/y)

/--
Output (polynomial in the given functions): x^3 + y^3 + z^3 = p^3 - 3*p*q + 3*r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express p = x + y + z, q = x*y + y*z + z*x, r = x*y*z] (x^3 + y^3 + z^3)

/--
Output (polynomial in the given functions): x^4 + 1/x^4 = a^4 - 4*a^2 + 2
Conditions: x ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express a = x + 1/x] (x^4 + 1/x^4)

/--
Output (quotient of polynomials in the given functions): x = b/a
Conditions: a ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express a = x^2, b = x^3] x

/--
Output (no polynomial in the given functions; an equation for the function): f^2 - a^2 + 4*b = 0 for
f = x - y
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express a = x + y, b = x*y] (x - y)

-- `a - b` vanishes, and `y` is still not a polynomial in `a` and `b`.
/--
Output (not a polynomial in the given functions): none
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express a = x, b = x] y

-- No element of the basis contains the function.
/--
Output (not a polynomial in the given functions): none
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express a = x + y] (x*y)

/--
Output (polynomial in the given functions): cos t^3 - 3*cos t*sin t^2 = 4*c^3 - 3*c
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express s = sin t, c = cos t] (cos t^3 - 3*cos t*sin t^2)

-- With a sine or cosine only the equation is claimed.
/--
Output (an equation for the function): f^2 + c^2 - 1 = 0 for f = sin t
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [express c = cos t] (sin t)

/-! ## Refusals of `express` -/

/--
error: express: p has two definitions
-/
#guard_msgs (whitespace := lax) in
#cas [express p = 2*x, p = x] x

/--
error: express: the left side of x + 1 = x is not a name
-/
#guard_msgs (whitespace := lax) in
#cas [express p = 2*x, x + 1 = x] x

/--
error: express: p is the name of a function and occurs in one
-/
#guard_msgs (whitespace := lax) in
#cas [express p = 2*x] (p*x)

/--
error: express: y is not a variable of the functions
-/
#guard_msgs (whitespace := lax) in
#cas [express p = 2*x, y ≠ 1] x

/--
error: express: no function is given, such as a = x + y
-/
#guard_msgs (whitespace := lax) in
#cas [express x ≠ 1] x

/--
error: express: exp(x) is not a rational function with rational coefficients of the variables and of
sines and cosines
-/
#guard_msgs (whitespace := lax) in
#cas [express p = 2*x, q = 1/x] (exp x)

/-! ## In a proof -/

/-- The folium of Descartes. -/
theorem folium (t x y : ℝ) (ht : 1 + t ^ 3 ≠ 0) (hx : x = 3 * t / (1 + t ^ 3))
    (hy : y = 3 * t ^ 2 / (1 + t ^ 3)) : x ^ 3 + y ^ 3 = 3 * x * y := by
  cas

/-- The condition may be a consequence of `t ≠ 1`, and the conclusion several equations. -/
theorem line_and_multiple (t x y : ℝ) (ht : t ≠ 1) (hx : x = 2 * t / (t - 1))
    (hy : y = (1 + t) / (t - 1)) : y = x - 1 ∧ 2 * y = 2 * x - 2 := by
  cas

/-- The variables may be bound in the goal. -/
theorem energy_momentum : ∀ ω k E ħ p c : ℝ, E = ħ * ω → p = ħ * k → ω = c * k → E = p * c := by
  cas

/-- An ellipse. -/
theorem ellipse (θ a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x = a * Real.cos θ)
    (hy : y = b * Real.sin θ) : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
  cas

open MvPolynomial

/-- All relations between `t ^ 2 + 1 / t ^ 2` and `t + 1 / t`. -/
theorem relations_reciprocal (P : MvPolynomial (Fin 2) ℚ) :
    (∀ t : ℝ, t ≠ 0 → aeval ![t ^ 2 + 1 / t ^ 2, t + 1 / t] P = 0) ↔
      P ∈ Ideal.span {X 0 - X 1 ^ 2 + 2} := by
  cas

/-- Three generators for the twisted cubic, where the command prints others. -/
theorem relations_twisted_cubic : ∀ P : MvPolynomial (Fin 3) ℚ,
    (∀ t : ℝ, aeval ![t, t ^ 2, t ^ 3] P = 0) ↔
      P ∈ Ideal.span {X 1 - X 0 ^ 2, X 2 - X 0 * X 1, X 0 * X 2 - X 1 ^ 2} := by
  cas

/-- The sum and the product of two variables are algebraically independent. -/
theorem independent_sum_product : ∀ P : MvPolynomial (Fin 2) ℚ,
    (∀ x y : ℝ, aeval ![x + y, x * y] P = 0) ↔ P = 0 := by
  cas

-- The polynomial `x ^ 3 + y ^ 2` does not vanish on the cusp.
/--
cas eliminate route: the relations are those of P ∈ Ideal.span {X 0 ^ 3 - X 1 ^ 2} and the statement
has P ∈ Ideal.span {X 0 ^ 3 + X 1 ^ 2}
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example : ∀ P : MvPolynomial (Fin 2) ℚ,
    (∀ t : ℝ, aeval ![t ^ 2, t ^ 3] P = 0) ↔ P ∈ Ideal.span {X 0 ^ 3 + X 1 ^ 2} := by
  cas

-- The hypotheses allow `t = 0`, where `1 / t` is zero in Lean.
/--
cas eliminate route: the hypotheses do not give t ≠ 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (t x y : ℝ) (hx : x = 1 / t) (hy : y = t) : x * y = 1 := by
  cas

-- The hypotheses give another equation.
/--
cas eliminate route: the hypotheses give x ^ 3 - y ^ 2 = 0 for the variables of the target
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (t x y : ℝ) (hx : x = t ^ 2) (hy : y = t ^ 3) : x ^ 3 = y := by
  cas

/--
info: 'CAS.Examples.Eliminate.folium' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms folium

/--
info: 'CAS.Examples.Eliminate.relations_twisted_cubic' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms relations_twisted_cubic

end CAS.Examples.Eliminate
