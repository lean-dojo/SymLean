/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Finite products and linear recurrences: `#cas [product]`, `#cas [rsolve]`

Each command runs in the build inside `#guard_msgs`, which checks its report; each report's theorem
is kernel-checked when the command runs.

`#cas [product k a n] f` proves a closed form of `∏ k ∈ Finset.Icc a n, f k` for every `n`
(`n ≥ a - 1` when `a ≥ 2`), when `f` is written as a constant times powers of linear factors
`k + s` with integer `s`. It refuses a factor not written in this form, a noninteger shift,
and a factor that vanishes in the range.

The Fibonacci recurrence gets Binet's formula with `√5` as an equivalence: a sequence satisfies
the recurrence and the initial values exactly when it is the closed form. Without initial values
the theorem is the general solution, a family with one real parameter per characteristic root,
counted with multiplicity. Both come from `LinearRecurrence.rec_general` and
`LinearRecurrence.rec_ivp`, whatever the roots: rational, quadratic surds, complex pairs in real
form, or roots known only by certified enclosures, as for the Padovan recurrence
`a (n + 3) = a (n + 1) + a n`, whose characteristic polynomial `r ^ 3 - r - 1` is irreducible.

The recurrence theorems assume the recurrence for every `n`, as stated: a sequence that satisfies
it only from some index on is not covered.
-/

/-! ## Executed checks -/

set_option linter.hashCommand false
set_option linter.privateModule false

-- Product
/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): ((k + 1) / k)
Output (closed form): (n + 1)

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Closed form for every upper bound
        Proposition: ∀ (n : ℕ), ∏ k ∈ Finset.Icc 1 n, (↑k + 1) / ↑k = ↑n + 1
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [product k 1 n] ((k + 1) / k)

/--
info: #cas [product k 2 n]
Domain: k ∈ [2, n]
Input (factor): ((k - 1)*(k + 1)/k^2)
Output (closed form): (n + 1)/(2*n) for n ≥ 1

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Closed form for every upper bound n ≥ 1
        Proposition: ∀ (n : ℕ), 1 ≤ n → ∏ k ∈ Finset.Icc 2 n, (↑k - 1) * (↑k + 1) / ↑k ^ 2 = (↑n +
1) / (2 * ↑n)
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [product k 2 n] ((k - 1)*(k + 1)/k^2)

/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): (k)
Output (closed form): n!

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] (k)

/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): (2*k)
Output (closed form): 2^n*n!

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] (2*k)

/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): (k * (k + 1))
Output (closed form): n!*(n + 1)!

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] (k * (k + 1))

/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): ((k + 2) / k)
Output (closed form): (n + 1)*(n + 2)/2

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] ((k + 2) / k)

/--
info: #cas [product k 0 n]
Domain: k ∈ [0, n]
Input (factor): (3)
Output (closed form): 3*3^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 0 n] (3)

set_option linter.style.longLine false in
/--
error: product: write the factor as a constant times powers of linear factors k + s with integer s
-/
#guard_msgs (error, drop info) in
#cas [product k 1 n] (k^2 + 1)

set_option linter.style.longLine false in
/--
error: product: write the factor as a constant times powers of linear factors k + s with integer s
-/
#guard_msgs (error, drop info) in
#cas [product k 2 n] (1 - 1/k^2)

-- The written linear factor `2*k - 1 = 2*(k - 1/2)` has a noninteger shift.
set_option linter.style.longLine false in
/--
error: product: the factor is not a constant times powers of linear factors k + s with integer s; its product needs Gamma functions or Pochhammer symbols
-/
#guard_msgs (error, drop info) in
#cas [product k 1 n] (2*k - 1)

/--
error: product: the factor k vanishes in the range of the product
-/
#guard_msgs (error, drop info) in
#cas [product k 0 n] (1 / k)

-- RSolve
set_option linter.style.longLine false in
/--
info: #cas [rsolve a n, a 0 = 0, a 1 = 1]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 2) = a (n + 1) + a n, a 0 = 0, a 1 = 1
Output (the sequence with these initial values): a n = (((1 + sqrt(5))/2)^n - ((1 -
sqrt(5))/2)^n)/sqrt(5)

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] A sequence has the recurrence and the initial values exactly when it is the closed form
        Proposition: ∀ (a : ℕ → ℝ),
          (∀ (n : ℕ), a (n + 2) = a (n + 1) + a n) ∧ a 0 = 0 ∧ a 1 = 1 ↔
            ∀ (n : ℕ), a n = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [rsolve a n, a 0 = 0, a 1 = 1] (a (n + 2) = a (n + 1) + a n)

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 2) = a (n + 1) + a n
Output (general solution): a n = c₁*((1 + sqrt(5))/2)^n + c₂*((1 - sqrt(5))/2)^n

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Closed form of every solution
        Proposition: ∀ (a : ℕ → ℝ),
          (∀ (n : ℕ), a (n + 2) = a (n + 1) + a n) ↔
            ∃ c₁ c₂, ∀ (n : ℕ), a n = c₁ * ((1 + √5) / 2) ^ n + c₂ * ((1 - √5) / 2) ^ n
        Validation: proof term checked by the kernel against this proposition
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [rsolve a n] (a (n + 2) = a (n + 1) + a n)

-- The initial values may sit at any two consecutive indices.
set_option linter.style.longLine false in
/--
info: #cas [rsolve a n, a 1 = 1, a 2 = 1]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 2) = a (n + 1) + a n, a 1 = 1, a 2 = 1
Output (the sequence with these initial values): a n = (((1 + sqrt(5))/2)^n - ((1 -
sqrt(5))/2)^n)/sqrt(5)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 1 = 1, a 2 = 1] (a (n + 2) = a (n + 1) + a n)

/--
info: #cas [rsolve a n, a 0 = 1]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 1) = 2 * a n + 1, a 0 = 1
Output (the sequence with these initial values): a n = -1 + 2*2^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 1] (a (n + 1) = 2 * a n + 1)

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 2) = 5 * a (n + 1) - 6 * a n
Output (general solution): a n = c₁*2^n + c₂*3^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 2) = 5 * a (n + 1) - 6 * a n)

/--
info: #cas [rsolve a n, a 0 = 2, a 1 = 3]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 2) = 3 * a (n + 1) - 2 * a n, a 0 = 2, a 1 = 3
Output (the sequence with these initial values): a n = 1 + 2^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 2, a 1 = 3] (a (n + 2) = 3 * a (n + 1) - 2 * a n)

-- A double root: `1` and `n`.
/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 2) = 2 * a (n + 1) - a n
Output (general solution): a n = c₁ + c₂*n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 2) = 2 * a (n + 1) - a n)

/--
info: #cas [rsolve a n, a 0 = 0, a 1 = 0]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 2) - 2 * a (n + 1) + a n = 1, a 0 = 0, a 1 = 0
Output (the sequence with these initial values): a n = 1/2*n^2 - 1/2*n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 0, a 1 = 0] (a (n + 2) - 2 * a (n + 1) + a n = 1)

/--
info: #cas [rsolve a n, a 0 = 1]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 1) = a n + n, a 0 = 1
Output (the sequence with these initial values): a n = -(1/2*n) + 1/2*n^2 + 1

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 1] (a (n + 1) = a n + n)

-- The complex characteristic roots `±i`, in real form.
/--
info: #cas [rsolve a n, a 0 = 1, a 1 = 0]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 2) = - a n, a 0 = 1, a 1 = 0
Output (the sequence with these initial values): a n = re(i^n)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 1, a 1 = 0] (a (n + 2) = - a n)

-- The Padovan numbers: `r ^ 3 - r - 1` has one real root and a pair of complex roots, known by
-- certified enclosures, which the theorem states first and names `r₁` and `z₁`.
set_option linter.style.longLine false in
/--
info: #cas [rsolve a n, a 0 = 1, a 1 = 1, a 2 = 1]
Domain: a : ℕ → ℝ
Input (recurrence with initial values): a (n + 3) = a (n + 1) + a n, a 0 = 1, a 1 = 1, a 2 = 1
Output (the sequence with these initial values): a n = (7/23*r₁^2 + 1/23*r₁ + 3/23)*r₁^n +
2*re((7/23*z₁^2 + 1/23*z₁ + 3/23)*z₁^n)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n, a 0 = 1, a 1 = 1, a 2 = 1] (a (n + 3) = a (n + 1) + a n)

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 3) = a (n + 1) + a n
Output (general solution): a n = c₁*r₁^n + c₂*re(z₁^n) + c₃*im(z₁^n)

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 3) = a (n + 1) + a n)

-- The expanded quartic `r ^ 4 - 5 r ^ 2 + 6` has no rational root. The splitter leaves it
-- whole and encloses its four real roots.
/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 4) = 5 * a (n + 2) - 6 * a n
Output (general solution): a n = c₁*r₁^n + c₂*r₂^n + c₃*r₃^n + c₄*r₄^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 4) = 5 * a (n + 2) - 6 * a n)

set_option linter.style.longLine false in
/--
error: rsolve: recurrences with coefficients that depend on n are not treated (the coefficient of a n is n)
-/
#guard_msgs (error, drop info) in
#cas [rsolve a n] (a (n + 1) = n * a n)

/--
error: rsolve: the coefficient of a n is zero; this is a recurrence of lower order for a (n + 1)
-/
#guard_msgs (error, drop info) in
#cas [rsolve a n] (a (n + 2) = a (n + 1))

/--
error: rsolve: the recurrence must be linear in a
-/
#guard_msgs (error, drop info) in
#cas [rsolve a n] (a (n + 1) = a n * a n)

/--
error: rsolve: give the 2 initial values a k, …, a (k + 1) at consecutive indices
-/
#guard_msgs (error, drop info) in
#cas [rsolve a n, a 0 = 1] (a (n + 2) = a (n + 1) + a n)

-- Bases of powers are parenthesized
/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): (-2)
Output (closed form): (-2)^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] (-2)

/--
info: #cas [product k 1 n]
Domain: k ∈ [1, n]
Input (factor): (2/3)
Output (closed form): (2/3)^n

[CAS.Command.details] More details
-/
#guard_msgs (info, substring := true) in
#cas [product k 1 n] (2/3)

/-! ## Closed forms in a proof

Bare `cas` proves the closed form of a sequence from its recurrence and its initial values among
the hypotheses, by the theorem of `#cas [rsolve a n, …]`, and identifies the printed closed form
with the one stated by `ring` or `cas`. -/

@[expose] public section

namespace CAS.Examples.Recurrences

/-- The sequence with `a (n + 1) = 2 a n + 1` and `a 0 = 1` is `2 ^ (n + 1) - 1`. -/
theorem closed_form_affine (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 2 * a n + 1) (h₀ : a 0 = 1) :
    ∀ n, a n = 2 ^ (n + 1) - 1 := by
  cas

/--
info: 'CAS.Examples.Recurrences.closed_form_affine' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_form_affine

/-- Binet's formula, from the recurrence and the values at `0` and `1`. -/
theorem binet (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (h₁ : a 1 = 1)
    (n : ℕ) : a n = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 := by
  cas

/-- The values may sit at any two consecutive indices. -/
example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₁ : a 1 = 1) (h₂ : a 2 = 1)
    (n : ℕ) : a n = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 := by
  cas

/-- A value at a numeral, through the closed form. -/
example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (h₁ : a 1 = 1) :
    a 10 = 55 := by
  cas

/-- A right side in the index, solved by undetermined coefficients; the sequence and its index may
have any names. -/
example (u : ℕ → ℝ) (h : ∀ k, u (k + 1) = u k + k) (h₀ : u 0 = 1) (m : ℕ) :
    u m = m ^ 2 / 2 - m / 2 + 1 := by
  cas

set_option linter.style.longLine false in
/--
cas rsolve route: h has order 2, and the hypotheses give no values a k, …, a (k + 1) at 2 consecutive indices
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (a : ℕ → ℝ) (h : ∀ n, a (n + 2) = a (n + 1) + a n) (h₀ : a 0 = 0) (n : ℕ) :
    a n = n := by
  cas

/--
cas rsolve route: the closed form -1 + 2 * 2 ^ n of the recurrence h is not identified with
2 ^ n
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (a : ℕ → ℝ) (h : ∀ n, a (n + 1) = 2 * a n + 1) (h₀ : a 0 = 1) (n : ℕ) :
    a n = 2 ^ n := by
  cas

set_option linter.style.longLine false in
/--
cas rsolve route: the characteristic polynomial of h has roots that `#cas [rsolve a n]` names only by enclosures
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (a : ℕ → ℝ) (h : ∀ n, a (n + 3) = a (n + 1) + a n) (h₀ : a 0 = 1) (h₁ : a 1 = 1)
    (h₂ : a 2 = 1) (n : ℕ) : a n = 1 := by
  cas

/-! The terms `c n^j r^n` may be written with quotients and products of powers and with exponents
`m n + b`. The exponents are natural numbers, so `3^(1 - n)` has a truncated subtraction and is
refused. -/

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 1) = 2 * a n + n/2^n
Output (general solution): a n = -(2/9*(1/2)^n) - 2/3*n*(1/2)^n + c₁*2^n
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 1) = 2 * a n + n/2^n)

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 1) = 2 * a n + 2^n*3^n
Output (general solution): a n = 1/4*6^n + c₁*2^n
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 1) = 2 * a n + 2^n*3^n)

/--
info: #cas [rsolve a n]
Domain: a : ℕ → ℝ
Input (recurrence): a (n + 1) = 2 * a n + 3^(2*n + 1)*n
Output (general solution): a n = -(27/49*9^n) + 3/7*n*9^n + c₁*2^n
-/
#guard_msgs (info, substring := true) in
#cas [rsolve a n] (a (n + 1) = 2 * a n + 3^(2*n + 1)*n)

/--
error: rsolve: the terms without a could not be written as sums of c n^j r^n with one power
each
-/
#guard_msgs (error, drop info, whitespace := lax) in
#cas [rsolve a n] (a (n + 1) = 2 * a n + 3^(1 - n))

end CAS.Examples.Recurrences

end
