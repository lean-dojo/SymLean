/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Minima of quadratic functions: `minimize x y`, `fit` and `leastSquares`

The commands with their refusals, and the routes `extremum` and `quadratic` of `cas`. Each command
runs in the build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.LeastSquares

open MeasureTheory ProbabilityTheory Matrix

set_option linter.hashCommand false

/-! ## Several unknowns -/

/--
Output (exact minimum): min = -3 at x = 2, y = -1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x^2 + x*y + y^2 - 3*x)

/--
Output (exact minimum): min = -(23/80) at x = -(23/40), y = -(3/20), z = -(1/40)

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y z] (x^2 + 2*y^2 + 3*z^2 - x*y - y*z + x)

/--
Output (exact maximum): max = 1 at x = 0, y = 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y] (1 - x^2 - y^2 + x*y)

/--
Output (exact minimum): min = -((pi^2 + 2)/4) at x = pi/2, y = -(sqrt(2)/2)

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x^2 + y^2 - pi*x + sqrt 2*y)

/-! The minimizers form a line or the whole plane. -/

/--
Output (exact minimum): min = 0 where x = 1 - y

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] ((x + y - 1)^2)

/--
Output (exact minimum): min = 0 at every point

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x - x)

/-! ## Constraints -/

/--
Output (exact minimum): min = s^2/2 at x = s/2, y = s/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y = s] (x^2 + y^2)

/--
Output (exact maximum): max = s^2/4 at x = s/2, y = s/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y, x + y = s] (x*y)

/--
Output (exact minimum): min = 7/3 at x = 4/3, y = -(2/3), z = 1/3

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y z, x + y + z = 1, x - y = 2] (x^2 + y^2 + z^2)

/--
Output (no minimum): no values of the unknowns satisfy the constraints
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y = 1, x + y = 2] (x^2 + y^2)

/-! Constraints that hold only for some values of the parameters. -/

/--
Output (minimum by cases): min = a^2 at x = a if a = b;
  no values of the unknowns satisfy the constraints if a ≠ b
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x, x = a, x = b] (x^2)

-- The theorem says that a point attains the minimum, and that there is no point for `a ≠ b`.
/--
      [CAS.explanation.checkedStep] Minimum, the case a = b
        Proposition: ∀ (a b : ℝ),
          a = b →
            (∀ (x : ℝ), x = a → x = b → a ^ 2 ≤ x ^ 2 ∧ (x ^ 2 = a ^ 2 ↔ x = a)) ∧
              ∃ x, x = a ∧ x = b ∧ x ^ 2 = a ^ 2
        Validation: proof term checked by the kernel against this proposition
        Theorem: Analysis.AttainedWhen.substitute
      [CAS.explanation.checkedStep] Minimum, the case a ≠ b
        Proposition: ∀ (a b : ℝ), a ≠ b → ∀ (x : ℝ), x = a → x = b → False
        Validation: proof term checked by the kernel against this proposition
        Theorem: Analysis.eq_of_sub_eq_mul
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x, x = a, x = b] (x^2)

-- The theorem of a report is the one that its proof uses, here for a linear function and for a sum
-- of squares without unknowns.
/--
        Theorem: Analysis.forall_exists_lt_of_ne
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x + y)

/--
        Theorem: Analysis.AttainedWhen.const
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1)]] (y ≈ a*x)

/--
Output (exact minimum): min = p*q/(p + q) at x = q/(p + q), y = p/(p + q)
Conditions: p + q = 1, 0 < p, 0 < q
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y = 1, p + q = 1, 0 < p, 0 < q] (p*x^2 + q*y^2)

/-! The weights of the portfolio of two assets with the smallest variance. -/

/--
Output (exact minimum): min = s^2*t^2*(1 - r)*(r + 1)/(s^2 + t^2 - 2*s*t*r) at u = t*(t - s*r)/(s^2
+ t^2 - 2*s*t*r), v = s*(s - t*r)/(s^2 + t^2 - 2*s*t*r)
Conditions: 0 < s, 0 < t, -1 < r, r < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize u v, u + v = 1, 0 < s, 0 < t, -1 < r, r < 1] (s^2*u^2 + 2*r*s*t*u*v + t^2*v^2)

/-! ## Parameters -/

/--
Output (exact minimum): min = (4*a*c - b^2)/(4*a) at x = -(b/(2*a))
Conditions: 0 < a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x] (a*x^2 + b*x + c)

/--
Output (exact maximum): max = (4*a^2 + 1)/(4*a^2) at x = 1/(2*a^2)
Conditions: a ≠ 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x] (1 - a^2*x^2 + x)

/--
Output (exact minimum): min = (a + c - 2*b)/(4*(b^2 - a*c)) at x = (b - c)/(2*(b^2 - a*c)), y = (b -
a)/(2*(b^2 - a*c))
Conditions: 0 < a, b^2 < c*a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (a*x^2 + 2*b*x*y + c*y^2 - x - y)

/--
Output (exact minimum): min = -(pi^2/4) at x = pi/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x] (x^2 - pi*x)

/-! ## No minimum -/

/--
Output (no minimum): no minimum, unbounded below along x = t, y = -t

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x*y)

/--
Output (no minimum): no minimum, unbounded below along x = t, y = 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y] (x + y)

/--
Output (no maximum): no maximum, unbounded above along x = t, y = 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [maximize x y] (x^2 - y^2)

/--
Output (no minimum): no minimum, unbounded below along x = 1 - t, y = t

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [minimize x y, x + y = 1] (x*y)

/-! ## Input that is refused -/

/--
minimize: the function has the degree 4 in the unknowns, and only quadratic functions are read
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y] (x^4 + y^2)

/--
minimize: the term sin(y) is not a polynomial in y
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y] (x^2 + sin y)

/--
minimize: the input divides by an unknown
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x y] (x/y)

/--
minimize: x is named twice
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x x] (x^2)

/--
minimize needs a polynomial in x with rational coefficients
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x] (sin x)

/-! ## Fits to data -/

/--
Output (least squares): a = 7/6, b = 3/2
Fit: y ≈ 7/6 + 3/2*x
Sum of squares: 1/6

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)

/--
Output (least squares): a = 3/5, b = 3/10, c = 1/2
Fit: y ≈ 3/5 + 3/10*x + 1/2*x^2
Sum of squares: 4/5

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b c, (x, y) ∈ [(-1, 1), (0, 0), (1, 2), (2, 3)]] (y ≈ a + b*x + c*x^2)

/--
Output (least squares): a = (5*p + 2*q - r)/6, b = (r - p)/2
Fit: y ≈ (5*p + 2*q - r)/6 + (r - p)/2*x
Sum of squares: (p + r - 2*q)^2/6

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(0, p), (1, q), (2, r)]] (y ≈ a + b*x)

/--
Output (least squares): a = -(5/2), b = -2
Fit: y ≈ -(5/2*sin(t)) - 2*cos(t)
Sum of squares: 117/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (t, y) ∈ [(0, 1), (pi/2, 2), (pi, 5), (3*pi/2, 7)]] (y ≈ a*sin t + b*cos t)

/--
Output (least squares): a = 2/3, b = 2
Fit: y ≈ 2/3 + 2*sqrt(x)
Sum of squares: 2/3

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 2), (4, 5)]] (y ≈ a + b*sqrt x)

/--
Output (least squares): a = 4/3, b = 7/3
Fit: z ≈ 4/3*x + 7/3*y
Sum of squares: 1/3

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (x, y, z) ∈ [(1, 0, 1), (0, 1, 2), (1, 1, 4)]] (z ≈ a*x + b*y)

/--
Output (least squares): m = (p + q + r)/3
Fit: y ≈ (p + q + r)/3
Sum of squares: 2*(p^2 + q^2 + r^2 - p*q - p*r - q*r)/3

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit m, y ∈ [p, q, r]] (y ≈ m)

/--
Output (least squares): a = 2
Fit: y ≈ 2
Sum of squares: 6

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a, (y, w) ∈ [(1, 2), (4, 1)], weight := w] (y ≈ a)

/-! Two points at one place do not determine a line. -/

/--
Output (least squares): a = (p + q - 2*b)/2
Fit: y ≈ (p + q - 2*b)/2 + b*x
Sum of squares: (p - q)^2/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, (x, y) ∈ [(1, p), (1, q)]] (y ≈ a + b*x)

/-! ## Fits on an interval -/

/--
Output (least squares): a = -(1/6), b = 1
Fit: x^2 ≈ -(1/6) + x
Integral of the square: 1/180

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [0, 1]] (x^2 ≈ a + b*x)

/--
Output (least squares): a = 4*e - 10, b = 18 - 6*e
Fit: exp x ≈ 4*e - 10 + (18 - 6*e)*x
Integral of the square: 20*e - 7*exp(2)/2 - 57/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [0, 1]] (exp x ≈ a + b*x)

/--
Output (least squares): a = 2*(14*log(2) - 9), b = 6*(2 - 3*log(2))
Fit: 1/x ≈ 2*(14*log(2) - 9) + 6*(2 - 3*log(2))*x
Integral of the square: (72*log(2) - 56*log(2)^2 - 23)/2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [1, 2]] (1/x ≈ a + b*x)

/--
Output (least squares): a = 10/3, b = -(5/2)
Fit: 1 ≈ 10/3*sqrt(x) - 5/2*x
Integral of the square: 1/36

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [0, 1]] (1 ≈ a*sqrt x + b*x)

/--
Output (least squares): a = -((s^2 + 4*s*t + t^2)/6), b = s + t
Fit: x^2 ≈ -((s^2 + 4*s*t + t^2)/6) + (s + t)*x
Integral of the square: (t - s)^5/180
Conditions: s < t
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [s, t]] (x^2 ≈ a + b*x)

/--
Output (least squares): a = 0, b = 3/7
Fit: x^3 ≈ 3/7*x
Integral of the square: 32/2205

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [-1, 1], weight := 1 - x^2] (x^3 ≈ a + b*x)

/-! Fourier coefficients. -/

/--
Output (least squares): a = pi, b = -2, c = -1
Fit: x ≈ pi - 2*sin(x) - sin(2*x)
Integral of the square: pi*(2*pi^2 - 15)/3

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b c, x in [0, 2*pi]] (x ≈ a + b*sin x + c*sin (2*x))

/--
Output (least squares): a = pi^2/3, b = -4, c = 1
Fit: x^2 ≈ pi^2/3 - 4*cos(x) + cos(2*x)
Integral of the square: pi*(8*pi^4 - 765)/45

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b c, x in [-pi, pi]] (x^2 ≈ a + b*cos x + c*cos (2*x))

/--
Output (least squares): a = 2*L/pi, b = -(L/pi)
Fit: x ≈ 2*L/pi*sin(pi*x/L) - L/pi*sin(2*pi*x/L)
Integral of the square: L^3*(2*pi^2 - 15)/(3*pi^2)
Conditions: 0 < L
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, x in [-L, L]] (x ≈ a*sin (pi*x/L) + b*sin (2*pi*x/L))

/-! ## Fits to random variables -/

/--
Output (least squares): a = 1, b = 0
Fit: X^2 ≈ 1
Mean square: 2

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, X ~ Normal 0 1] (X^2 ≈ a + b*X)

/--
Output (least squares): a = -(1/5), b = 9/10
Fit: X^3 ≈ -(1/5) + 9/10*X
Mean square: 9/700

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, X ~ Uniform 0 1] (X^3 ≈ a + b*X)

/--
Output (least squares): a = m*r^2/(s^2 + r^2), b = s^2/(s^2 + r^2)
Fit: S ≈ m*r^2/(s^2 + r^2) + s^2/(s^2 + r^2)*(S + N)
Mean square: s^2*r^2/(s^2 + r^2)
Conditions: 0 < s, 0 < r
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a b, S ~ Normal m (s^2), N ~ Normal 0 (r^2), 0 < s, 0 < r] (S ≈ a + b*(S + N))

/-! ## Fits that are refused -/

/--
fit: the model is not linear in the unknown a
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ exp (a*x))

/--
fit: the model is not linear in the unknown a
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ a^2*x)

/--
fit: the input is a model for a value, such as y ≈ a + b*x
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y = a)

/--
fit: expected a point with 2 components
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), 3]] (y ≈ a)

/--
fit: log(0) is not defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)]] (y ≈ a + log x)

/--
fit: 1/0 is not defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(1, 3), (0, 1)]] (y ≈ a*(1/x))

/--
fit: 0^(-(1/2)) is not defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1)]] (y ≈ a + x^(-1/2))

/--
fit: (-1)^(1/2) is not defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(-1, 1)]] (y ≈ a + x^(1/2))

/-! A power of a negative number is defined when its exponent is an integer. For `p` this is not
decided, also when the assumptions give `p = 2`. -/

/--
fit: could not decide whether (-2)^p is defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(-2, 1)], p ≥ 2, p ≤ 2] (y ≈ a + x^p)

/--
Output (least squares): a = -3
Fit: y ≈ -3 + x^2
Sum of squares: 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(-2, 1)]] (y ≈ a + x^2)

/--
fit: 0^p is not defined at a point of the data
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1)], p < 0] (y ≈ a + x^p)

/-! A power with a positive exponent has the value 0 at 0. -/

/--
Output (least squares): a = 1
Fit: y ≈ 1 + x^(1/2)
Sum of squares: 0
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1)]] (y ≈ a + x^(1/2))

/--
fit: the list of points is empty
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ []] (y ≈ a)

/--
fit: e is the name of a constant
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a e, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + e*x)

/--
minimize: the conditions contradict each other: 0 < a, a < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [minimize x, 0 < a, a < 0] (a*x^2 + x)

/--
fit: the weighted sum of squares is unbounded below, because a weight is negative
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, (x, y) ∈ [(0, 1), (1, 3)], weight := x - 1/2] (y ≈ a)

/--
fit: the variables come from one list of points, as in (x, y) ∈ [(0, 1), (1, 3)], from an interval,
as in x in [0, 1], or from laws, as in X ~ Normal 0 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, 0 < b] (y ≈ a)

/--
fit: no antiderivative of exp(x^2)^2 was found
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, x in [0, 1]] (exp (x^2) ≈ a)

/--
fit: the formula needs 1 < 0, which is false here
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [fit a, x in [1, 0]] (x ≈ a)

/-! ## Linear systems -/

/--
Output (least squares): x = ![7/6, 3/2]
Sum of squares: 1/6

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])

/--
Output (least squares): x = ![(p + 2*q - 5*x 1)/5, x 1]
Sum of squares: (2*p - q)^2/5

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 1; 2, 2], ![p, q])

/--
Output (least squares): x = ![(3*x 2 - 5)/3, 2*(2 - 3*x 2)/3, x 2]
Sum of squares: 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] ([[1, 2, 3], [4, 5, 6]], [1, 0])

/--
Output (least squares): x = ![(2*a + 1)/(2*a^2 + 1), (7*a^2 + 3 - a)/(2*a^2 + 1)]
Sum of squares: (a - 1)^2/(2*a^2 + 1)

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] (!![a, 0; 0, 1; 1, 1], ![1, 3, 4])

/--
Output (least squares): x = ![1/a, x 1]
Sum of squares: 9
Conditions: 0 < a
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares, 0 < a] (!![a, 0; 0, 0], ![1, 3])

/--
Output (least squares): x = ![5/(5*pi - 4*sqrt(2)), 4/(4*sqrt(2) - 5*pi)]
Sum of squares: 0

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] ([[pi, sqrt 2], [4, 5]], [1, 0])

/--
Output (least squares): every vector
Sum of squares: 1

-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [leastSquares] ([[0, 0]], [1])

/--
leastSquares: the matrix has 2 rows and the vector has 3 entries
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 0; 1, 1], ![1, 3, 4])

/--
leastSquares: expected a matrix and a vector (A, b)
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [leastSquares] (!![1, 0; 1, 1])

/-! ## Theorems about minima -/

/-- A quadratic function of two variables with its only minimizer. -/
theorem quadratic_minimum (x y : ℝ) : -3 ≤ x ^ 2 + x * y + y ^ 2 - 3 * x ∧
    (x ^ 2 + x * y + y ^ 2 - 3 * x = -3 ↔ x = 2 ∧ y = -1) := by
  cas

example (x y : ℝ) : x ^ 2 + x * y + y ^ 2 - 3 * x = -3 ↔ x = 2 ∧ y = -1 := by cas

example (x y s : ℝ) (h : x + y = s) :
    x * y ≤ s ^ 2 / 4 ∧ (x * y = s ^ 2 / 4 ↔ x = s / 2 ∧ y = s / 2) := by
  cas

example (a b c x : ℝ) (ha : 0 < a) :
    c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c ∧
      (a * x ^ 2 + b * x + c = c - b ^ 2 / (4 * a) ↔ x = -b / (2 * a)) := by
  cas

example : ∀ B, ∃ x y : ℝ, x * y < B := by cas

example (B : ℝ) : ∃ x y : ℝ, x + y = 1 ∧ x * y < B := by cas

example (a b : ℝ) :
    1 / 6 ≤ ([((0 : ℝ), (1 : ℝ)), (1, 3), (2, 4)].map fun p ↦ (p.2 - (a + b * p.1)) ^ 2).sum ∧
      (([((0 : ℝ), (1 : ℝ)), (1, 3), (2, 4)].map fun p ↦ (p.2 - (a + b * p.1)) ^ 2).sum = 1 / 6 ↔
        a = 7 / 6 ∧ b = 3 / 2) := by
  cas

example (a b : ℝ) : 1 / 180 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
    (∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 180 ↔ a = -1 / 6 ∧ b = 1) := by
  cas

example (a b : ℝ) : 2 ≤ ∫ x, (x ^ 2 - (a + b * x)) ^ 2 ∂gaussianReal 0 1 ∧
    (∫ x, (x ^ 2 - (a + b * x)) ^ 2 ∂gaussianReal 0 1 = 2 ↔ a = 1 ∧ b = 0) := by
  cas

example (p q : ℝ) (x : Fin 2 → ℝ) :
    (2 * p - q) ^ 2 / 5 ≤ (!![1, 1; 2, 2] *ᵥ x - ![p, q]) ⬝ᵥ (!![1, 1; 2, 2] *ᵥ x - ![p, q]) ∧
      ((!![1, 1; 2, 2] *ᵥ x - ![p, q]) ⬝ᵥ (!![1, 1; 2, 2] *ᵥ x - ![p, q]) = (2 * p - q) ^ 2 / 5 ↔
        x = ![(p + 2 * q - 5 * x 1) / 5, x 1]) := by
  cas

/-! ## Inequalities in several variables -/

example (a b : ℝ) : a ^ 2 + b ^ 2 ≥ 2 * a * b - 1 := by cas

example (a b : ℝ) : 5 * a ^ 2 + b ^ 2 + 4 ≥ 4 * a * b + 2 * a - 1 := by cas

example (a b c : ℝ) : a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by cas

example (a b : ℝ) : a * b - 1 < a ^ 2 + b ^ 2 := by cas

example (x y : ℝ) (h : 2 * x + 3 * y = 5) : 25 / 13 ≤ x ^ 2 + y ^ 2 := by cas

example (x a b c : ℝ) (ha : 0 < a) (h : b ^ 2 < 4 * a * c) : 0 < a * x ^ 2 + b * x + c := by cas

example (x y a : ℝ) (h : 0 < a) : 2 * x * y ≤ a * x ^ 2 + y ^ 2 / a := by cas

/-! ## Goals that are false -/

/--
error: this goal is false: cas proved
  1 / 180 ≤ ∫ (x : ℝ) in 0..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
    (∫ (x : ℝ) in 0..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 180 ↔ a = -(1 / 6) ∧ b = 1)
-/
#guard_msgs in
example (a b : ℝ) : 1 / 18 ≤ ∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 ∧
    (∫ x in (0 : ℝ)..1, (x ^ 2 - (a + b * x)) ^ 2 = 1 / 18 ↔ a = -1 / 6 ∧ b = 1) := by
  cas

/--
error: this goal is false: cas proved
  -3 ≤ x ^ 2 + x * y + y ^ 2 - 3 * x ∧ (x ^ 2 + x * y + y ^ 2 - 3 * x = -3 ↔ x = 2 ∧ y = -1)
-/
#guard_msgs in
example (x y : ℝ) : x ^ 2 + x * y + y ^ 2 - 3 * x = -3 ↔ x = 2 ∧ y = 1 := by cas

/--
error: this goal is false: cas proved
  -(1 / 4) ≤ x ^ 2 + y ^ 2 - 1 / 4 ∧ (x ^ 2 + y ^ 2 - 1 / 4 = -(1 / 4) ↔ x = 0 ∧ y = 0)
-/
#guard_msgs in
example (x y : ℝ) : 1 / 4 ≤ x ^ 2 + y ^ 2 := by cas

/--
error: this goal is false: cas proved
  ∀ (B : ℝ), ∃ a b, a ^ 2 + b ^ 2 - 3 * a * b < B
-/
#guard_msgs in
example (a b : ℝ) : 3 * a * b ≤ a ^ 2 + b ^ 2 := by cas

/-! A hypothesis that the point does not satisfy could make the goal true, so the route only says
which minimum it found. -/

/--
cas quadratic route: the smallest difference of the sides is -(1/4), where x = 0, y = 0
-/
#guard_msgs (error, substring := true) in
example (x y : ℝ) (h : Real.exp x = 3) : 1 / 4 ≤ x ^ 2 + y ^ 2 := by cas

end CAS.Examples.LeastSquares
