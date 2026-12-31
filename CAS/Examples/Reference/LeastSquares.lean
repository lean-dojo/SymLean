/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Minima of quadratic functions and least squares

The compiled examples of the docstrings of `#cas [minimize x y]`, `#cas [maximize x y]`,
`#cas [fit a b, …]` and `#cas [leastSquares]`. Each section pins the report lines that a docstring
shows and proves its theorem, and checks the axioms of that proof.
-/

@[expose] public section

namespace CAS.Examples.Reference.LeastSquares

set_option linter.hashCommand false

/-! ## minimize -/

/--
Output (exact minimum): min = -3 at x = 2, y = -1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y] (x^2 + x*y + y^2 - 3*x)

/--
Output (exact minimum): min = s^2/2 at x = s/2, y = s/2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x + y = s] (x^2 + y^2)

/--
Output (exact minimum): min = (4*a*c - b^2)/(4*a) at x = -(b/(2*a))
Conditions: 0 < a
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x] (a*x^2 + b*x + c)

/--
Output (no minimum): no minimum, unbounded below along x = t, y = -t
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y] (x*y)

/--
Output (exact minimum): min = 5/9 at x = 2/3, y = 1/3
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x + y ≥ 1, x ≥ 2/3] (x^2 + y^2)

/--
Output (exact minimum): min = (2*a - l)*l/2 at x = a - l if l ≤ a; min = a^2/2 at x = 0 if a < l
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x, x ≥ 0] ((x - a)^2/2 + l*x)

/-- The theorem of the docstring. -/
theorem minimize_line (x y : ℝ) (h : x + y = 1) :
    1 / 2 ≤ x ^ 2 + y ^ 2 ∧ (x ^ 2 + y ^ 2 = 1 / 2 ↔ x = 1 / 2 ∧ y = 1 / 2) := by
  cas

/--
info: 'CAS.Examples.Reference.LeastSquares.minimize_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minimize_line

/--
minimize: the function has the degree 4 in the unknowns, and only quadratic functions are read
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y] (x^4 + y^2)

/--
minimize: the constraint x^2 + y^2 ≤ 1 is not linear in the unknowns
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x^2 + y^2 ≤ 1] (x + y)

/--
Output (no minimum): inf = 0, not attained
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [minimize x y, x > 0, y ≥ 0] (x + y)

/-! ## maximize -/

/--
Output (exact maximum): max = s^2/4 at x = s/2, y = s/2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [maximize x y, x + y = s] (x*y)

/--
Output (exact maximum): max = 34 at x = 6, y = 4
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [maximize x y, x + 2*y ≤ 14, 3*x - y ≥ 0, x - y ≤ 2, x ≥ 0, y ≥ 0] (3*x + 4*y)

/--
Output (exact maximum): max = w^2/(4*p*q) at x = w/(2*p), y = w/(2*q)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [maximize x y, p*x + q*y ≤ w, x ≥ 0, y ≥ 0, p > 0, q > 0, w > 0] (x*y)

/-- The theorem of the docstring. -/
theorem maximize_product (x y : ℝ) (h : x + y = 1) :
    x * y ≤ 1 / 4 ∧ (x * y = 1 / 4 ↔ x = 1 / 2 ∧ y = 1 / 2) := by
  cas

/--
info: 'CAS.Examples.Reference.LeastSquares.maximize_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms maximize_product

/--
Output (no maximum): no maximum, unbounded above along x = t, y = 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [maximize x y] (x^2 - y^2)

/-! ## fit -/

/--
Output (least squares): a = 7/6, b = 3/2
Fit: y ≈ 7/6 + 3/2*x
Sum of squares: 1/6
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)

/--
Output (least squares): a = 4*e - 10, b = 18 - 6*e
Fit: exp x ≈ 4*e - 10 + (18 - 6*e)*x
Integral of the square: 20*e - 7*exp(2)/2 - 57/2
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)

/--
Output (least squares): a = m*r^2/(s^2 + r^2), b = s^2/(s^2 + r^2)
Fit: S ≈ m*r^2/(s^2 + r^2) + s^2/(s^2 + r^2)*(S + N)
Mean square: s^2*r^2/(s^2 + r^2)
Conditions: 0 < s, 0 < r
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a b, S ~ Normal m (s^2), N ~ Normal 0 (r^2), 0 < s, 0 < r] (S ≈ a + b*(S + N))

/-- The theorem of the docstring. -/
theorem fit_square (a b : ℝ) :
    1 / 180 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
      (∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 180 ↔ a = -1 / 6 ∧ b = 1) := by
  cas

/--
info: 'CAS.Examples.Reference.LeastSquares.fit_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fit_square

/--
fit: the model is not linear in the unknown a
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ exp (a*x))

/--
fit: no antiderivative of exp(x^2)^2 was found
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [fit a, x in [0, 1]] (exp (x^2) ≈ a)

/-! ## leastSquares -/

/--
Output (least squares): x = ![7/6, 3/2]
Sum of squares: 1/6
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])

/--
Output (least squares): x = ![(p + 2*q - 5*x 1)/5, x 1]
Sum of squares: (2*p - q)^2/5
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 1; 2, 2], ![p, q])

open Matrix in
/-- The theorem of the docstring. -/
theorem leastSquares_line (x : Fin 2 → ℝ) :
    1 / 6 ≤ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ∧
      ((!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ
        (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) = 1 / 6 ↔ x = ![7 / 6, 3 / 2]) := by
  cas

/--
info: 'CAS.Examples.Reference.LeastSquares.leastSquares_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leastSquares_line

/--
leastSquares: the matrix has 2 rows and the vector has 3 entries
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 0; 1, 1], ![1, 3, 4])

end CAS.Examples.Reference.LeastSquares
