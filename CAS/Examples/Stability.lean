/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Stability: `#cas [stable s]` and `#cas [schurStable z]`

The commands and the route of `cas` on equations and matrices, with their refusals, and the decay
of the solutions of differential equations, recurrences and linear systems that follows from the
conditions. Each command runs in the build inside `#guard_msgs`.
-/

@[expose] public section

namespace CAS.Examples.Stability

set_option linter.hashCommand false

/-! ## Conditions on parameters -/

set_option linter.style.longLine false in
/--
info: #cas [stable s]
Domain: s ∈ ℂ, K ∈ ℝ
Input (equation of degree 3 in s): (s^3 + 2*s^2 + 3*s + K)
Output (equivalent to Re s < 0 for every root): 0 < K ∧ K < 6

[CAS.Command.details] More details
  [CAS.Command.computation] First column of Routh's table, without positive factors
    0 < 1
    K < 6
    0 < K
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Condition for every root to be in the region
        Proposition: ∀ (K : ℝ), (∀ (s : ℂ), s ^ 3 + 2 * s ^ 2 + 3 * s + ↑K = 0 → s.re < 0) ↔ 0 < K ∧ K < 6
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.forall_contains_iff_of_stabilityCertified
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [stable s] (s^3 + 2*s^2 + 3*s + K)

-- The general quartic. The conditions are those of Liénard and Chipart up to positive factors.
/--
Output (equivalent to Re s < 0 for every root): 0 < a ∧ 0 < d ∧ c < a*b ∧ a^2*d + c^2 < a*b*c
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (s^4 + a*s^3 + b*s^2 + c*s + d)

-- The sign of the leading coefficient becomes an assumption.
/--
Output (equivalent to Re s < 0 for every root): 0 < b ∧ 0 < k
Conditions: m > 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (m*s^2 + b*s + k = 0)

-- A negative leading coefficient is no obstacle.
/--
Output (stability): stable: every root has Re s < 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (-s^2 - s - pi)

-- The coefficients may contain other functions of the parameters.
/--
Output (equivalent to Re s < 0 for every root): 0 < cos(t)
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (s^2 + cos t * s + exp t)

-- A condition that always holds is dropped, and one that never holds decides the answer.
/--
Output (equivalent to Re s < 0 for every root): 0 < a
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (s^2 + a*s + b^2 + 1)

/--
Output (stability): not stable: some root has |z| ≥ 1 for all values of the parameters
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable z] (z^2 + a^2 + 1)

-- The conditions of Routh and Hurwitz for four free coefficients.
set_option linter.style.longLine false in
/--
Output (equivalent to Re s < 0 for every root): 0 < a ∧ c < a*b ∧ a^2*d + c^2 < a*b*c + a ∧ a^2*d^2 + a*b^2 + c^2*d + 1 < a*b*c*d + 2*a*d + b*c
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (s^5 + a*s^4 + b*s^3 + c*s^2 + d*s + 1)

-- Roots on the boundary, a double root there, and the root 0.
/--
Output (stability): not stable: some root has Re s ≥ 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] ((s^2 + 1)*(s + 1))

/--
Output (stability): not stable: some root has |z| ≥ 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable z] ((z - 1)^2)

/--
Output (stability): stable: every root has |z| < 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable z] (z^3)

/--
Output (equivalent to |z| < 1 for every root): -1 < a ∧ a < 1
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable z] (z = a)

/-! ## Matrices -/

-- The characteristic polynomial comes from its own certificate.
set_option linter.style.longLine false in
/--
info: #cas [stable, k > 0]
Domain: μ ∈ ℂ, (k, b, c) ∈ ℝ^3
Input (3 × 3 matrix): (!![0, 1, 0; 0, 0, 1; -k, -b, -c])
Output (equivalent to Re μ < 0 for every eigenvalue): 0 < c ∧ k < b*c
Conditions: k > 0

[CAS.Command.details] More details
  [CAS.Command.computation] Characteristic polynomial
    μ^3 + c*μ^2 + b*μ + k
  [CAS.Command.computation] First column of Routh's table, without positive factors
    0 < c
    k < b*c
    0 < 1
  [CAS.explanation] Proof evidence
    [CAS.explanation.checkedEvidence] Checked proof steps
      [CAS.explanation.checkedStep] Condition for every eigenvalue to be in the region
        Proposition: ∀ (k b c : ℝ),
          0 < k → ((∀ μ ∈ spectrum ℂ !![0, 1, 0; 0, 0, 1; -↑k, -↑b, -↑c], μ.re < 0) ↔ 0 < c ∧ k < b * c)
        Validation: proof term checked by the kernel against this proposition
        Theorem: Polynomial.forall_contains_iff_of_stabilityCertified
    [CAS.explanation.plannerMetadata] Planner metadata (not proof)
-/
#guard_msgs in
#cas [stable, k > 0] (!![0, 1, 0; 0, 0, 1; -k, -b, -c])

/--
Output (equivalent to Re μ < 0 for every eigenvalue): -1 < K ∧ K < 4
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable] (!![-1, 1, 0, 0; 0, -1, 1, 0; 0, 0, -1, 1; -K, 0, 0, -1])

/--
Output (stability): stable: every eigenvalue has |μ| < 1 for all values of the parameters
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [schurStable] [[1/2, a], [0, 1/3]]

/--
Output (stability): not stable: some eigenvalue has Re μ ≥ 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable] !![-1, 2; 3, -4]

/-! ## High degree -/

/--
Output (stability): stable: every root has Re s < 0
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] ((s + 1)^24)

/-! ## Refusals -/

/--
stable: the conditions contradict each other: 0 < a, a < 0
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [stable s, a > 0, a < 0] (s + a)

/-- error: stable: the input has degree over 32 before it is expanded -/
#guard_msgs in
#cas [stable s] ((s + 1)^33)

/--
error: stable: s does not occur in the equation once it is expanded
-/
#guard_msgs in
#cas [stable s] (s - s + 3)

/--
error: stable: an assumption is about the parameters, not about s
-/
#guard_msgs in
#cas [stable s, s > 0] (s + 1)

/--
error: stable: the assumption has a symbol that is not in the input
-/
#guard_msgs in
#cas [stable s, q > 0] (s + 1)

/--
error: an assumption on the parameters is a strict inequality, such as m > 0
-/
#guard_msgs in
#cas [stable s, a = 0] (s + a)

/--
error: stable: a matrix takes no variable; write #cas [stable]
-/
#guard_msgs in
#cas [stable s] !![0, 1; -k, -b]

/--
error: stable: name the variable of the equation, as in #cas [stable s]
-/
#guard_msgs in
#cas [stable] (s^2 + s + 1)

/--
error: stable: μ is the name of the eigenvalue; rename the parameter
-/
#guard_msgs in
#cas [stable] !![μ, 1; 0, 1]

/--
error: stable: the entries must be polynomials in the parameters: a divisor must be a number
-/
#guard_msgs in
#cas [stable] !![1/k, 1; 0, 1]

/-! ## In a proof -/

example (m b k : ℝ) (hm : 1 < m) (hb : 0 < b) (hk : b ^ 2 < k) :
    ∀ s : ℂ, m * s ^ 2 + b * s + k = 0 → s.re < 0 := by
  cas

example (K : ℝ) :
    K ∈ Set.Ioo 0 6 ↔ ∀ s : ℂ, s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0 → s.re < 0 := by
  cas

example (a : ℝ) (ha : 1 < a) : ∃ z : ℂ, z = a ∧ 1 ≤ ‖z‖ := by
  cas

example (a b : ℝ) (h : a ^ 2 + b ^ 2 < 1) (ha : 0 ≤ a) (ha' : 2 * a < 1) :
    ∀ μ ∈ spectrum ℂ (!![a, b; -b, a].map ((↑) : ℝ → ℂ)), ‖μ‖ < 1 := by
  cas

/--
cas stable route: some root is outside the region unless
    K < 6
  and the hypotheses do not give this condition
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (K : ℝ) (hK : 0 < K) : ∀ s : ℂ, s ^ 3 + 2 * s ^ 2 + 3 * s + K = 0 → s.re < 0 := by
  cas

/--
cas stable route: the hypotheses do not give the sign of the leading coefficient; the test needs
    0 < m
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example (m : ℝ) : ∀ s : ℂ, m * s ^ 2 + s + 1 = 0 → s.re < 0 := by
  cas

/-! ## Decay of the solutions -/

open Filter Topology CAS.Polynomial

/-- Every solution of `m y'' + b y' + k y = 0` with positive coefficients tends to `0`. -/
theorem oscillator_tendsto_zero {m b k : ℝ} (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y)
    (h : ∀ t, m * iteratedDeriv 2 y t + b * iteratedDeriv 1 y t + k * y t = 0) :
    Tendsto y atTop (𝓝 0) := by
  refine (hurwitzStable_iff_forall_tendsto hm.ne' [b, k]).mp (fun s hs ↦ ?_) y hy fun t ↦ ?_
  · norm_num [descEval] at hs
    cas
  · simpa [descApply, add_assoc] using h t

/-- Every solution of `x' = A x` for the companion matrix of `μ² + b μ + k`, with `k` and `b`
positive, tends to `0`. -/
theorem companion_tendsto_zero {k b : ℝ} (hk : 0 < k) (hb : 0 < b) {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, HasDerivAt x (!![0, 1; -k, -b].mulVec (x t)) t) : Tendsto x atTop (𝓝 0) :=
  (forall_spectrum_re_neg_iff_forall_tendsto _).mp (by cas) x hx

/-- Every orbit of `x (m + 1) = A x m` tends to `0` for a triangular matrix with the diagonal
`1 / 2, 1 / 3`, whatever the entry above it is. -/
theorem triangular_tendsto_zero {a : ℝ} {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ m, x (m + 1) = (!![1 / 2, a; 0, 1 / 3] : Matrix _ _ ℝ).mulVec (x m)) :
    Tendsto x atTop (𝓝 0) :=
  (forall_spectrum_norm_lt_one_iff_forall_tendsto _).mp (by cas) x hx

/-- Every solution of `y (n + 2) + a y (n + 1) + b y n = 0` tends to `0` when `|a| < 1 + b` and
`b < 1`. -/
theorem second_order_tendsto_zero {a b : ℝ} (ha : |a| < 1 + b) (hb : b < 1) {y : ℕ → ℝ}
    (h : ∀ n, y (n + 2) + a * y (n + 1) + b * y n = 0) : Tendsto y atTop (𝓝 0) := by
  refine (schurStable_iff_forall_tendsto one_ne_zero [a, b]).mp (fun z hz ↦ ?_) y fun n ↦ ?_
  · norm_num [descEval] at hz
    cas
  · simpa [descApply, add_assoc] using h n

/--
info: 'CAS.Examples.Stability.companion_tendsto_zero' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms companion_tendsto_zero

/-! ## The suggested statement -/

set_option cas.suggest true in
/--
Try this:
  [apply] example (m b k : ℝ) (h : 0 < m) :
      (∀ (s : ℂ), ↑m * s ^ 2 + ↑b * s + ↑k = 0 → s.re < 0) ↔ 0 < b ∧ 0 < k := by
    cas
-/
#guard_msgs (whitespace := lax, substring := true) in
#cas [stable s] (m*s^2 + b*s + k = 0)

end CAS.Examples.Stability
