/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Definite sums by creative telescoping

`#cas [sum k a b]` and the route of `cas` on sums with binomial coefficients, factorials,
parameters and the upper bound in the summand, with their refusals. Each command runs in the build
inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.DefiniteSum

set_option linter.hashCommand false

/-! ## Closed forms -/

/--
info: #cas [sum k 0 n]
Domain: k ∈ [0, n]
Input (hypergeometric summand): (binomial n k ^ 2)
Output (closed form): choose(2*n, n)

[CAS.Command.details] More details
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Closed form for every upper bound, from creative telescoping
        Proposition: ∀ (n : ℕ), ∑ k ∈ Finset.Icc 0 n, ↑(n.choose k) ^ 2 = ↑((2 * n).choose n)
        Validation: proof term checked by the kernel against this proposition
        Theorem: ClosedForm.Telescoper.rangeSum_eq
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [sum k 0 n] (binomial n k ^ 2)

-- Dixon's identity, with the upper bound `2 n`.
/-- Output (closed form): (-1)^n*factorial(3*n)/factorial(n)^3 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 (2*n)] ((-1)^k * binomial (2*n) k ^ 3)

-- Vandermonde's identity. The names in binomial coefficients are natural numbers.
/-- Output (closed form): choose(m + r, n) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial m k * binomial r (n - k))

-- The solution has the factorials of `2 n + m`, `n` and `n + m`.
/-- Output (closed form): choose(2*n + m, n) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k * binomial (n + m) (k + m))

-- The divisor `k + 1` is positive in the range.
/-- Output (closed form): 2^(n + 1)/(n + 1) - 1/(n + 1) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k / (k + 1))

-- A sum of terms that are not zero only for `2 k ≤ n`. The recurrence starts at `n = 1`.
/--
Domain: k ∈ [0, 2*n]
Input (hypergeometric summand): (binomial n k)
Output (closed form): 2^n
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 (2*n)] (binomial n k)

/-! ## Parameters -/

-- The condition is a hypothesis of the theorem.
/--
Output (closed form): (x^(n + 1) - 1)/(x - 1)
Conditions: x ≠ 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (x^k)

/-- Output (closed form): (x + y)^n -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k * x^k * y^(n - k))

/-- Output (closed form): n*(a*n + a + 2*b)/2 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 1 n] (a*k + b)

-- An assumption makes the divisors positive.
/--
Output (closed form): (n + 1)/((n + x + 1)*x)
Conditions: 0 < x
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n, x > 0] (1 / ((k + x) * (k + x + 1)))

-- A parameter that is a natural number: a value of the beta function.
/-- Output (closed form): 1/((n + m + 1)*choose(n + m, n)) -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n, m ∈ ℕ] (binomial n k * (-1)^k / (k + m + 1))

/-! ## Recurrences -/

-- The numbers of Franel have no closed form of this kind.
/--
Output (recurrence of the sum S(n)):
  (n + 2)^2*S(n + 2) - (7*n^2 + 21*n + 16)*S(n + 1) - 8*(n + 1)^2*S(n) = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k ^ 3)

-- The recurrence of Apéry's numbers.
/--
Output (recurrence of the sum S(n)):
  (n + 2)^3*S(n + 2) - (2*n + 3)*(17*n^2 + 51*n + 39)*S(n + 1) + (n + 1)^3*S(n) = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial n k ^ 2 * binomial (n + k) k ^ 2)

-- The Fibonacci numbers, as the sums of a diagonal of Pascal's triangle.
/-- Output (recurrence of the sum S(n)): S(n + 2) - S(n + 1) - S(n) = 0 -/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (binomial (n - k) k)

-- The report prints the assumptions of the theorem, and the sum has another name than a parameter.
/--
Output (recurrence of the sum S'(n)): S'(n + 1) - S'(n) = S^(n + 1)/((n + 1)*factorial(n))
Conditions: 0 < S
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n, S > 0] (S ^ k / factorial k)

-- The theorem is about every function that has the sums as its values.
/--
Proposition: ∀ (S : ℕ → ℝ), (∀ (n : ℕ), S n = ∑ k ∈ Finset.Icc 0 n, 1 / ↑k.factorial) →
  ∀ (n : ℕ), S (n + 1) - S n = 1 / ((↑n + 1) * ↑n.factorial)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [sum k 0 n] (1 / factorial k)

/-! ## Refusals -/

/--
sum: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [sum e 0 (2*n)] (binomial n e)

/--
sum: the conditions contradict each other: 1 < r, r < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [sum k 0 n, r > 1, r < 0] (k*r^k*binomial n k)

/--
sum: the conditions contradict each other: m < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [sum k 0 n, m ∈ ℕ, m < 0] (binomial m k)

-- The remainder of `5 ^ 0` modulo 1 is 0.
#guard CAS.Command.Sum.powMod 5 0 1 == 0
#guard CAS.Command.Sum.powMod 3 100 7 == 3 ^ 100 % 7

/--
error: sum: sin(k) is not a polynomial, a factorial, a binomial coefficient or a power, so that the
terms are not hypergeometric
-/
#guard_msgs (whitespace := lax) in
#cas [sum k 0 n] (binomial n k * sin k)

/--
error: sum: the base of the power n^k depends on the summation variable or on the upper bound, so
that the terms are not hypergeometric
-/
#guard_msgs (whitespace := lax) in
#cas [sum k 0 n] (n^k)

/--
error: sum: the upper bound is a linear form in one variable, such as 2*n + 1, and here it contains
n, m
-/
#guard_msgs (whitespace := lax) in
#cas [sum k 0 (n + m)] (2^k)

/--
error: sum: an assumption is about the parameters of the input, and y is not one of them
-/
#guard_msgs (whitespace := lax) in
#cas [sum k 0 n, y > 1] (x^k)

/-! ## Goals -/

/-- The sum of the squares of a row of Pascal's triangle, for natural numbers. -/
theorem sum_choose_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 = (2 * n).choose n := by
  cas

/--
info: 'CAS.Examples.DefiniteSum.sum_choose_sq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_sq

-- Vandermonde's identity over an antidiagonal.
example (m n r : ℕ) :
    ∑ p ∈ Finset.antidiagonal r, m.choose p.1 * n.choose p.2 = (m + n).choose r := by
  cas

example (n : ℕ) : ∑ i : Fin (n + 1), n.choose i = 2 ^ n := by
  cas

-- The variance of the binomial distribution.
example (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k - n * p) ^ 2 * (n.choose k * p ^ k * (1 - p) ^ (n - k)) =
      n * p * (1 - p) := by
  cas

-- A quotient and a difference of natural numbers, and an integer sum that is `0` only for `n ≥ 1`.
example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) / 2 := by
  cas

example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), k * k.factorial = (n + 1).factorial - 1 := by
  cas

example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), k * n.choose k = n * 2 ^ (n - 1) := by
  cas

example (n : ℕ) (hn : 0 < n) : ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ k * n.choose k = 0 := by
  cas

-- The hypothesis gives that the divisor is not zero.
example (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    ∑ k ∈ Finset.range n, (k + 1) * x ^ k =
      (1 - (n + 1) * x ^ n + n * x ^ (n + 1)) / (1 - x) ^ 2 := by
  cas

-- The recurrence of this sum has order 2, and the value from the goal solves it.
example (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ k * ((2 * n).choose k * (2 * k).choose k / 2 ^ k) =
      (2 * n).choose n / 4 ^ n := by
  cas

/--
cas definiteSum route: the equation is proved for n ≥ 1, and the hypotheses do not give this
condition
-/
#guard_msgs (whitespace := lax, substring := true) in
example (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ k * n.choose k = 0 := by
  cas

/-- cas definiteSum route: the hypotheses do not give x - 1 ≠ 0 -/
#guard_msgs (whitespace := lax, substring := true) in
example (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range n, x ^ k = (x ^ n - 1) / (x - 1) := by
  cas

/--
cas definiteSum route: the value 3 ^ n is not confirmed by the recurrence of the sum and
its first values
-/
#guard_msgs (whitespace := lax, substring := true) in
example (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 3 ^ n := by
  cas

end CAS.Examples.DefiniteSum
