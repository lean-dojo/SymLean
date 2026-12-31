+++
id = "hittingTime"
kind = "mode"
title = "hittingTime"
summary = "The expected number of steps until a finite Markov chain reaches a set of states, for each first state, with parameters, and infinite where the chain can miss the set."
forms = ["CAS.Command.casHittingTimeCommand"]
see_also = ["hittingProbability", "stationary", "expectation", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [hittingTime {‹i›, ‹j›, …}] ‹P›`
: gives the expected number of steps until the Markov chain with the transition matrix ‹P› is in one of the states ‹i›, ‹j›, …, for each first state.
`#cas [hittingTime ‹i›] ‹P›`
: takes one state.
`#cas [hittingTime {‹i›}, 0 < ‹p›, …] ‹P›`
: takes assumptions on the parameters in the entries.
:::

How long do I have to toss a coin until heads comes twice in a row? Such questions about waiting have a chain behind them, and the state is how much of the pattern is already there. `hittingTime` gives the expected time from each state, with your parameters in it.

The expected time can be infinite, and then the linear equations for it are no help: they may have a finite solution anyway. `hittingTime` looks at the graph of the chain first. When the chain can get stuck outside the set, the answer is `∞`, and that is part of the theorem.

## Details and Options

- ‹P› is a square matrix whose rows have the sum $1$, as for [[stationary]]. The states count from $0$.
- The answer is a vector with one entry for each first state. It is $0$ in the set, and `∞` in every state from which the chain misses the set with positive probability. For the empty set `{}` every time is `∞`.
- The report proves `∫⁻ ω, hittingTime A (X · ω) ∂μ = t i` for every random process `X` that is a Markov chain with this matrix, `CAS.Probability.Markov.IsMarkovChain P X μ`, and starts in the state `i` with probability $1$. The integral has values in `ℝ≥0∞`, so an infinite time is the value `⊤`.
- `CAS.Probability.Markov.hittingTime A x` is the first $n$ with $x_n \in A$, and `⊤` when there is none. It is Mathlib’s `hittingAfter` from the time $0$.
- The entries can contain parameters. The conditions that make them positive are printed under `Conditions`.
- There are no options. In a proof, [[cas]] proves equations and inequalities with these integrals, also after `ENNReal.toReal`.

## Examples

### Basic Examples

Heads twice in a row, for a coin that shows heads with probability $p$:

```lean
#cas [hittingTime {2}, 0 < p, p < 1] !![1 - p, p, 0; 1 - p, 0, p; 0, 0, 1]
```

---

The length of a fair game between two players with three coins in total:

```lean
#cas [hittingTime {0, 3}] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]
```

### Scope

The same game until the *first* player has all coins. They can also lose, so the expected time is infinite:

```lean
#cas [hittingTime {3}] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]
```

### Applications

A collector of four pictures gets a random one with each purchase. The state is the number of different pictures so far:

```lean
#cas [hittingTime {4}] !![0, 1, 0, 0, 0; 0, 1/4, 3/4, 0, 0; 0, 0, 1/2, 1/2, 0; 0, 0, 0, 3/4, 1/4; 0, 0, 0, 0, 1]
```

---

The time in a proof:

```lean
open MeasureTheory CAS.Probability.Markov in
theorem two_heads {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0) : ∫⁻ ω, (hittingTime {2} (X · ω) : ENNReal) ∂μ = 6 := by
  cas

#print axioms two_heads
```

### Properties and Relations

The number of trials until the first success is geometric. [[expectation]] counts the failures before it, so its answer is smaller by $1$:

```lean
#cas [hittingTime 1, 0 < p, p < 1] !![1 - p, p; 0, 1]
```

```lean
#cas [expectation N ~ Geometric p] N
```

---

[[hittingProbability]] says how likely it is that the chain gets there at all:

```lean
#cas [hittingProbability {3}] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]
```

### Possible Issues

A matrix of rates has no steps to count:

```lean error
#cas [hittingTime 1] !![-1, 1; 0, 0]
```

### Neat Examples

Heads, tails, heads takes 10 tosses of a fair coin on average, but heads, heads, tails only 8, although both patterns have the probability $1/8$ in any three tosses:

```lean
#cas [hittingTime {3}] !![1/2, 1/2, 0, 0; 0, 1/2, 1/2, 0; 1/2, 0, 0, 1/2; 0, 0, 0, 1]
```

```lean
#cas [hittingTime {3}] !![1/2, 1/2, 0, 0; 1/2, 0, 1/2, 0; 0, 0, 1/2, 1/2; 0, 0, 0, 1]
```
