/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS

/-!
# Finite Markov chains

`#cas [stationary] P`, `#cas [hittingProbability A] P` and `#cas [hittingTime A] P`: chains with
known answers, parameters, periods, several closed classes, rates in continuous time and entries
with denominators, and the refusals. The goals that bare `cas` proves about chains are at the end.
-/

@[expose] public section

namespace CAS.Examples.MarkovChain

open MeasureTheory Filter Topology Matrix
open CAS.Probability.Markov

set_option linter.hashCommand false

/-! ## Stationary distributions -/

/-! Two urns with four balls (Ehrenfest). The distribution is binomial, and the parity of the number
of balls in the first urn alternates. -/

/--
Output (stationary distribution): ![1/16, 1/4, 3/8, 1/4, 1/16]
Long run: P ^ n has no limit, and the average of P ^ 0, …, P ^ (n - 1) tends to the matrix with this
distribution in every row
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary]
  !![0, 1, 0, 0, 0; 1/4, 0, 3/4, 0, 0; 0, 1/2, 0, 1/2, 0; 0, 0, 3/4, 0, 1/4; 0, 0, 0, 1, 0]

/-! A queue with at most three customers: the weights are the powers of `p / q`. -/

/--
Output (stationary distribution): ![q^3/((p + q)*(p^2 + q^2)), p*q^2/((p + q)*(p^2 + q^2)),
p^2*q/((p + q)*(p^2 + q^2)), p^3/((p + q)*(p^2 + q^2))]
Long run: P ^ n tends to the matrix with this distribution in every row
Conditions: 0 < p, 0 < q, p + q < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, 0 < p, 0 < q, p + q < 1]
  !![1-p, p, 0, 0; q, 1-p-q, p, 0; 0, q, 1-p-q, p; 0, 0, q, 1-q]

/-! Every entry is a parameter. The denominator is a sum of nine products, and the elimination
proves that it isn't zero. -/

/--
Output (stationary distribution): ![(c*f + c*g + d*f)/(d*a + f*a + g*a + b*c + b*d +
b*g + c*f + c*g + d*f),
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, a + b < 1, c + d < 1, f + g < 1] !![1-a-b, a, b; c, 1-c-d, d; f, g, 1-f-g]

/-! The denominator has no factor with a visible sign, and there is no condition for it. -/

/--
Conditions: 0 < p, p < 1, 0 < q, q < 1
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, 0 < p, p < 1, 0 < q, q < 1]
  !![1-p, p/3, p/3, p/3; q/2, 1-q, q/4, q/4; p/2, q/2, 1-p/2-q/2, 0; 0, 1-q, 0, q]

/-! Entries with denominators, and real numbers. -/

/--
Output (stationary distribution): ![(x + 1)*y/(2*y*x + x + y), x*(y + 1)/(2*y*x + x + y)]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, 0 < x, 0 < y] !![1/(1+x), x/(1+x); y/(1+y), 1/(1+y)]

/--
Output (stationary distribution): ![pi/(pi + sqrt(2)), sqrt(2)/(pi + sqrt(2))]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![1 - 1/pi, 1/pi; 1/sqrt 2, 1 - 1/sqrt 2]

/-! A class of period 3, a state that stays where it is, and a state outside. -/

/--
Output (stationary distributions): ![1/3, 1/3, 1/3, 0, 0], ![0, 0, 0, 1, 0]
All stationary distributions: the convex combinations of these
Probabilities to reach {0, 1, 2}, {3}: !![1, 0; 1, 0; 1, 0; 0, 1; 1/2, 1/2]
Long run: P ^ n has no limit, and the average of P ^ 0, …, P ^ (n - 1) tends to H * Q, where H is
the matrix of these probabilities and Q has the distributions as rows
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![0,1,0,0,0; 0,0,1,0,0; 1,0,0,0,0; 0,0,0,1,0; 1/4,0,0,1/4,1/2]

/-! The theorem about random processes is about the printed column. State 1 cannot reach state 2. -/

/--
Probabilities to reach {0}, {2}: !![1, 0; 1, 0; 0, 1; p, 1 - p]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, 0 < p, p < 1] !![1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, p, 1 - p, 0]

/--
(∀ᵐ (ω : Ω) ∂μ, X 0 ω = i) → μ.real {ω | ∃ n, X n ω ∈ {2}} = ![0, 0, 1, 1 - p] i
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary, 0 < p, p < 1] !![1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, p, 1 - p, 0]

/-! Rates: a molecule with three forms, where the last one is reached only from the second. -/

/--
Output (stationary distribution): ![b*d/(c*a + d*a + b*d), a*d/(c*a + d*a + b*d),
a*c/(c*a + d*a + b*d)]
Long run: exp (t • G) tends to the matrix with this distribution in every row
Conditions: 0 < a, 0 < b, 0 < c, 0 < d
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![-a, a, 0; b, -b-c, c; 0, d, -d]

/-! Rates with two states where the chain stays. The first jump decides. -/

/--
Output (stationary distributions): ![0, 1, 0], ![0, 0, 1]
All stationary distributions: the convex combinations of these
Long run: exp (t • G) tends to H * Q, where Q has the distributions as rows and
H = !![a/(a + b), b/(a + b); 1, 0; 0, 1]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![-a - b, a, b; 0, 0, 0; 0, 0, 0]

/-! Two cycles of different lengths. The periods are computed, and no theorem states them. -/

/--
Closed classes: {0, 1}, {2, 3, 4}
    Period: 2 for {0, 1}, 3 for {2, 3, 4}
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![0,1,0,0,0; 1,0,0,0,0; 0,0,0,1,0; 0,0,0,0,1; 0,0,1,0,0]

/-! One state. -/

/-- Output (stationary distribution): ![1] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [stationary] !![1]

/-! ## Hitting a set -/

/-! A game at deuce: the states are deuce, an advantage for each side, and a win for each side. -/

/--
Output (probability, for each first state): ![p^2/(2*p^2 + 1 - 2*p),
p*(p^2 + 1 - p)/(2*p^2 + 1 - 2*p), p^3/(2*p^2 + 1 - 2*p), 1, 0]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingProbability {3}, 0 < p, p < 1]
  !![0, p, 1-p, 0, 0; 1-p, 0, 0, p, 0; p, 0, 0, 0, 1-p; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

/-! A chain without other closed classes reaches every state. -/

/-- Output (probability, for each first state): ![1, 1] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingProbability 0] !![1/2, 1/2; 1/3, 2/3]

/-! Tosses of a coin until heads, tails, heads. It takes longer than for heads, heads, tails. -/

/-- Output (expected number of steps, for each first state): ![10, 8, 6, 0] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingTime {3}] !![1/2, 1/2, 0, 0; 0, 1/2, 1/2, 0; 1/2, 0, 0, 1/2; 0, 0, 0, 1]

/-- Output (expected number of steps, for each first state): ![8, 6, 2, 0] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingTime {3}] !![1/2, 1/2, 0, 0; 1/2, 0, 1/2, 0; 0, 0, 1/2, 1/2; 0, 0, 0, 1]

/-! The length of a game with two absorbing states, and the time until one of them alone. -/

/--
Output (expected number of steps, for each first state): ![0, (p + 1)/(p^2 + 1 - p),
(2 - p)/(p^2 + 1 - p), 0]
-/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingTime {0, 3}, 0 < p, p < 1] !![1, 0, 0, 0; 1-p, 0, p, 0; 0, 1-p, 0, p; 0, 0, 0, 1]

/-- Output (expected number of steps, for each first state): ![∞, ∞, ∞, 0] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingTime {3}] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]

/-! The equation `h = P *ᵥ h` fails in the target `0`. -/

/-- Output (probability, for each first state): ![1, 0] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingProbability {0}] !![0, 1; 0, 1]

/-! The empty set is never reached. -/

/-- Output (probability, for each first state): ![0, 0] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingProbability {}] !![1/2, 1/2; 1/3, 2/3]

/-- Output (expected number of steps, for each first state): ![∞, ∞] -/
#guard_msgs (info, whitespace := lax, substring := true) in
#cas [hittingTime {}] !![1/2, 1/2; 1/3, 2/3]

/-! ## Refusals -/

/--
stationary: the conditions contradict each other
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [stationary] !![1 - a, a; 1 + a, -a]

/-- stationary: the entry 1 - a in the row 0 is negative, and it should be a probability -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [stationary, 1 < a] !![1 - a, a; 1, 0]

/-- stationary: a transition matrix is square, and this matrix is 1 × 2 -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [stationary] !![1/2, 1/2]

/-- stationary: the entry -1 in the row 0 is negative, and it should be a rate -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [stationary] !![1, -1; 0, 0]

/--
hittingTime: the rows have the sum 0, so this is a rate matrix, and here a matrix of transition
probabilities is needed, whose rows have the sum 1
-/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [hittingTime 1] !![-1, 1; 0, 0]

/-- hittingTime: expected states, such as {0, 2}, and not {x} -/
#guard_msgs (error, whitespace := lax, substring := true) in
#cas [hittingTime {x}] !![1/2, 1/2; 1, 0]

/-! ## Goals -/

section Matrices

variable {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)

include ha ha' hb hb'

/-- A stationary vector of the chain with two states. -/
theorem stationary_two {q : Fin 2 → ℝ} (h : q ᵥ* !![1 - a, a; b, 1 - b] = q)
    (sum : ∑ i, q i = 1) : q = ![b / (a + b), a / (a + b)] := by
  cas

example {q : Fin 2 → ℝ} (h : q ᵥ* !![1 - a, a; b, 1 - b] = q ∧ ∑ i, q i = 1) :
    q 0 = 1 - a / (a + b) := by
  cas

/-- The powers tend to the same limit from every state. -/
theorem tendsto_two : Tendsto (fun n ↦ !![1 - a, a; b, 1 - b] ^ n) atTop
    (𝓝 !![b / (a + b), a / (a + b); b / (a + b), a / (a + b)]) := by
  cas

end Matrices

section Rates

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

include ha hb

example {q : Fin 2 → ℝ} (h : q ᵥ* !![-a, a; b, -b] = 0) (sum : ∑ i, q i = 1) :
    q 1 = a / (a + b) := by
  cas

/-- A reaction `A ⇌ B` with the rates `a` and `b` tends to its equilibrium. -/
theorem tendsto_equilibrium {p : ℝ → Fin 2 → ℝ}
    (h : ∀ t, HasDerivAt p (p t ᵥ* !![-a, a; b, -b]) t) (h0 : p 0 = ![1, 0]) :
    Tendsto p atTop (𝓝 ![b / (a + b), a / (a + b)]) := by
  cas

open NormedSpace (exp) in
example : Tendsto (fun t : ℝ ↦ exp (t • !![-a, a; b, -b])) atTop
    (𝓝 !![b / (a + b), a / (a + b); b / (a + b), a / (a + b)]) := by
  cas

end Rates

example : ∃! q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) ∧ q ᵥ* !![1 / 2, 1 / 2; 1 / 3, 2 / 3] = q ∧
    ∑ i, q i = 1 := by
  cas

example (q : Fin 3 → ℝ) : q ᵥ* !![1 / 2, 1 / 4, 1 / 4; 0, 1, 0; 0, 0, 1] = q ↔
    ∃ b, q = b ᵥ* !![0, 1, 0; 0, 0, 1] := by
  cas

example : ¬ ∃ L, Tendsto (fun n ↦ !![(0 : ℝ), 1; 1, 0] ^ n) atTop (𝓝 L) := by
  cas

example : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, !![(0 : ℝ), 1; 1, 0] ^ k) atTop
    (𝓝 !![1 / 2, 1 / 2; 1 / 2, 1 / 2]) := by
  cas

section Processes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}

/-- The distribution of `X n` for large `n`, from any distribution of `X 0`. -/
theorem tendsto_real {X : ℕ → Ω → Fin 2} (h : IsMarkovChain !![1 / 2, 1 / 2; 1 / 3, 2 / 3] X μ) :
    Tendsto (fun n ↦ μ.real {ω | X n ω = 1}) atTop (𝓝 (3 / 5)) := by
  cas

/-- With two states where the chain stays, the limit depends on the first state. -/
example {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 6, 1 / 3; 0, 1, 0; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) : Tendsto (fun n ↦ μ.real {ω | X n ω = 1}) atTop (𝓝 (1 / 3)) := by
  cas

/-- The probability that a player with one coin of three wins the other two. -/
theorem real_exists_eq (hp : 0 < p) (hp' : p < 1) {X : ℕ → Ω → Fin 4}
    (h : IsMarkovChain !![1, 0, 0, 0; 1 - p, 0, p, 0; 0, 1 - p, 0, p; 0, 0, 0, 1] X μ)
    (h0 : ∀ ω, X 0 ω = 1) : μ.real {ω | ∃ n, X n ω = 3} = p ^ 2 / (1 - p + p ^ 2) := by
  cas

example {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 4, 1 / 4; 0, 1, 0; 0, 0, 1] X μ)
    (h0 : ∀ ω, X 0 ω = 0) : μ.real {ω | ∃ n, X n ω = 1} < 2 / 3 ∧
      μ.real {ω | ∃ n, X n ω = 1 ∨ X n ω = 2} = 1 := by
  cas

/-- The expected number of trials until the first success. -/
theorem lintegral_success (hp : 0 < p) (hp' : p < 1) {X : ℕ → Ω → Fin 2}
    (h : IsMarkovChain !![1 - p, p; 0, 1] X μ) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    (∫⁻ ω, (hittingTime {1} (X · ω) : ENNReal) ∂μ).toReal = 1 / p := by
  cas

example {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) : ∫⁻ ω, (hittingTime {2} (X · ω) : ENNReal) ∂μ = ⊤ := by
  cas

/-- the hypotheses do not give a < 1 -/
#guard_msgs (error, whitespace := lax, substring := true) in
example {a : ℝ} (ha : 0 < a) {q : Fin 2 → ℝ} (h : q ᵥ* !![1 - a, a; 1, 0] = q)
    (sum : ∑ i, q i = 1) : q 0 = 1 / (1 + a) := by
  cas

/--
the value of
    ∫⁻ (ω : Ω), ↑(hittingTime {2} fun x ↦ X x ω) ∂μ
  is
    ENNReal.ofReal 6
  and this is not identified with
    5
-/
#guard_msgs (error, whitespace := lax, substring := true) in
example {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) : ∫⁻ ω, (hittingTime {2} (X · ω) : ENNReal) ∂μ = 5 := by
  cas

/-- A chain with this matrix exists on the space of its paths, for every first state. -/
theorem exists_real_eq : ∃ μ : Measure (ℕ → Fin 3), μ.real {x | ∃ n, x n = 2} = 1 / 2 := by
  have hP : !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 0, 1] ∈ rowStochastic ℝ (Fin 3) := by
    refine mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_succ]
  obtain ⟨μ, _, h, h0⟩ := exists_isMarkovChain hP (q := ![0, 1, 0])
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_succ])
  have start : ∀ᵐ x ∂μ, x 0 = 1 := by
    refine (mem_ae_iff_prob_eq_one (measurable_pi_apply 0 (measurableSet_singleton 1))).mpr ?_
    exact (ENNReal.toReal_eq_one_iff _).mp (h0 1)
  exact ⟨μ, by cas⟩

end Processes

/-- info: 'CAS.Examples.MarkovChain.tendsto_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_two

/-- info: 'CAS.Examples.MarkovChain.lintegral_success' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_success

end CAS.Examples.MarkovChain
