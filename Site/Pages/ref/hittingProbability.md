+++
id = "hittingProbability"
kind = "mode"
title = "hittingProbability"
summary = "The probability that a finite Markov chain ever reaches a set of states, for each first state and with parameters."
forms = ["CAS.Command.casHittingProbabilityCommand"]
see_also = ["hittingTime", "stationary", "probability", "linearSolve", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [hittingProbability {‹i›, ‹j›, …}] ‹P›`
: gives the probability that the Markov chain with the transition matrix ‹P› is ever in one of the states ‹i›, ‹j›, …, for each first state.
`#cas [hittingProbability ‹i›] ‹P›`
: takes one state.
`#cas [hittingProbability {‹i›}, 0 < ‹p›, …] ‹P›`
: takes assumptions on the parameters in the entries.
:::

A gambler has one coin and needs three. How likely is it that they get there before they are broke? The answer solves a system of linear equations, one for each state outside the set: the probability from here is the average of the probabilities after one step.

The equations alone don’t settle it, though. In a state that can’t reach the set they often hold for any value, and the right solution is the smallest one without negative values. `hittingProbability` finds these states first, and its theorem is about the event itself, that some $X_n$ lies in the set.

## Details and Options

- ‹P› is a square matrix whose rows have the sum $1$, as for [[stationary]]. The states count from $0$.
- The answer is a vector with one entry for each first state. It is $1$ in the set, and $0$ in the states that can’t reach it. The set can be empty, `{}`.
- The report proves `μ.real {ω | ∃ n, X n ω ∈ A} = h i` for every random process `X` that is a Markov chain with this matrix, `CAS.Probability.Markov.IsMarkovChain P X μ`, and starts in the state `i` with probability $1$. Such a process exists for every transition matrix and every `i` (`exists_isMarkovChain`).
- The entries can contain parameters. The conditions that make them positive are printed under `Conditions`.
- There are no options. In a proof, [[cas]] proves equations and inequalities with these probabilities. The set can also be written as a condition, such as `X n ω = 1 ∨ X n ω = 2`.

## Examples

### Basic Examples

The gambler wins a coin with probability $p$ in each round, and stops with 0 or 3 coins:

```lean
#cas [hittingProbability {3}] !![1, 0, 0, 0; 1 - p, 0, p, 0; 0, 1 - p, 0, p; 0, 0, 0, 1]
```

### Scope

Two target states:

```lean
#cas [hittingProbability {1, 2}] !![1/4, 1/4, 1/4, 1/4; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
```

---

A chain that can go from every state to every other one reaches each of them with probability $1$:

```lean
#cas [hittingProbability 0] !![1/2, 1/2; 1/3, 2/3]
```

### Applications

A tennis game at deuce, where one side wins each point with probability $p$. The states are deuce, an advantage for this side, one for the other side, and the two ways to end the game:

```lean
#cas [hittingProbability {3}, 0 < p, p < 1] !![0, p, 1 - p, 0, 0; 1 - p, 0, 0, p, 0; p, 0, 0, 0, 1 - p; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
```

---

The same kind of statement in a proof. The probability space is arbitrary, and the chain is a hypothesis:

```lean
open MeasureTheory CAS.Probability.Markov in
theorem ruin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 3} (h : IsMarkovChain !![1, 0, 0; 1 / 3, 1 / 3, 1 / 3; 0, 0, 1] X μ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = 1) : μ.real {ω | ∃ n, X n ω = 2} = 1 / 2 := by
  cas

#print axioms ruin
```

### Properties and Relations

[[hittingTime]] tells how long it takes. For the gambler that is the time until the game is over:

```lean
#cas [hittingTime {0, 3}] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]
```

---

[[stationary]] gives the probabilities to end in each closed class, here for a fair game:

```lean
#cas [stationary] !![1, 0, 0, 0; 1/2, 0, 1/2, 0; 0, 1/2, 0, 1/2; 0, 0, 0, 1]
```

### Possible Issues

The states count from $0$:

```lean error
#cas [hittingProbability {2}] !![1/2, 1/2; 1/3, 2/3]
```
