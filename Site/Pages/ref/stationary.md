+++
id = "stationary"
kind = "mode"
title = "stationary"
summary = "Where a finite Markov chain is in the long run: its stationary distributions and the limit of its powers, with parameters, in discrete and in continuous time."
forms = ["CAS.Command.casStationaryCommand"]
see_also = ["hittingProbability", "hittingTime", "matrixPower", "eigenvectors", "stable", "cas"]
guide = "calculus"
tutorials = ["proving"]
+++

::: usage
`#cas [stationary] ‹P›`
: gives the stationary distributions of the Markov chain with the matrix ‹P› of transition probabilities, and the limit of $P^n$.
`#cas [stationary] ‹G›`
: takes a matrix of rates, whose rows have the sum $0$, for a chain in continuous time.
`#cas [stationary, 0 < ‹a›, …] ‹P›`
: takes assumptions on the parameters in the entries.
:::

A Markov chain forgets where it started. If it can go from every state to every other one, the fraction of the time that it spends in each state settles down to one distribution $\pi$, the solution of $\pi P = \pi$ with the sum $1$. That covers the weather model of every textbook, a queue, the ranking of web pages and the equilibrium of a chemical reaction.

`stationary` solves the equation with your parameters in it. It then proves the part that a solver of linear equations leaves to you: that $\pi$ is the only solution, that no entry is negative, and that $P^n$ really tends to it. For the last claim you usually look at the eigenvalues of $P$. Here the proof only uses which entries are positive, so it works for all values of the parameters at once.

## Details and Options

- ‹P› is a square matrix `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entry in the row $i$ and the column $j$ is the probability to go from $i$ to $j$, so every row has the sum $1$. The states count from $0$.
- When all rows have the sum $0$, the matrix is read as a matrix $G$ of rates. The entry in the row $i$ and the column $j$ is the rate of going from $i$ to $j$, and the transition probabilities in the time $t$ are the entries of $e^{tG}$.
- The entries are rational functions of parameters and of real numbers such as `sqrt 2`. Each one has to be zero or positive. When your assumptions don’t say so, the condition is added and printed under `Conditions`. Such a condition is strict: a parameter that makes an entry zero gives another chain.
- With one closed class of states the report proves $0 \le \pi_i$ and `q ᵥ* P = q ∧ ∑ i, q i = 1 ↔ q = π` for every vector `q`.
- When this class has no period, every row of $P^n$ tends to $\pi$, and for every random process with these transition probabilities the distribution of $X_n$ tends to $\pi$, whatever the first state is.
- When it has a period, the report proves that $P^n$ has no limit, and that the average of $P^0, \dots, P^{n-1}$ tends to the same matrix.
- With several closed classes there is one distribution for each of them, and the stationary distributions are the convex combinations of these. The report also proves the probabilities to reach each class. The limit is the product of the two matrices. When no class has a period, its row $i$ is the limit of the distribution of $X_n$ for a random process that starts in the state $i$. Otherwise it is the limit of the averages.
- The list of the closed classes and the periods are computed. No theorem states them, and the report shows them in the details under “Computed, not proved”.
- For rates with one closed class the theorem is `q ᵥ* G = 0 ∧ ∑ i, q i = 1 ↔ q = π`. The rows of $e^{tG}$ tend to $\pi$, and so does every solution of $p' = pG$ with the sum $1$. With several classes the report proves the statement about convex combinations and the limit of $e^{tG}$. There are no periods in continuous time.
- A random process is a family of measurable functions `X n` on a probability space with the property `CAS.Probability.Markov.IsMarkovChain P X μ`. For every transition matrix and every first state there is one (`exists_isMarkovChain`).
- There are no options. In a proof, [[cas]] proves these statements, also for a vector `q` with `q ᵥ* P = q` among the hypotheses.

## Examples

### Basic Examples

Two states with parameters:

```lean
#cas [stationary] !![1 - a, a; b, 1 - b]
```

---

The same chain in continuous time. Now $a$ and $b$ are rates, and they can be larger than $1$:

```lean
#cas [stationary] !![-a, a; b, -b]
```

### Scope

Two states where the chain stays forever. It ends in one of them, and the first row of the matrix of probabilities says how likely each one is:

```lean
#cas [stationary] !![1/2, 1/4, 1/4; 0, 1, 0; 0, 0, 1]
```

---

A chain with a period. Two urns contain four balls, and in each step a random ball changes the urn. The number of balls in the first urn has a binomial distribution in the long run, but it is even in every second step:

```lean
#cas [stationary] !![0, 1, 0, 0, 0; 1/4, 0, 3/4, 0, 0; 0, 1/2, 0, 1/2, 0; 0, 0, 3/4, 0, 1/4; 0, 0, 0, 1, 0]
```

---

Entries with denominators:

```lean
#cas [stationary, 0 < x, 0 < y] !![1/(1+x), x/(1+x); y/(1+y), 1/(1+y)]
```

### Applications

A queue with room for two customers, who arrive at the rate $l$ and are served at the rate $m$:

```lean
#cas [stationary] !![-l, l, 0; m, -m - l, l; 0, m, -m]
```

---

The rank of three web pages. A reader follows a random link with probability $d$ and goes to a random page otherwise. Page 0 links to both others, page 1 to page 2, and page 2 to page 0:

```lean
#cas [stationary, 0 < d, d < 1] !![(1-d)/3, (1-d)/3 + d/2, (1-d)/3 + d/2; (1-d)/3, (1-d)/3, (1-d)/3 + d; (1-d)/3 + d, (1-d)/3, (1-d)/3]
```

---

The limit of the powers in a proof:

```lean
open Filter Topology in
theorem powers_tendsto : Tendsto (fun n : ℕ ↦ !![(1 / 2 : ℝ), 1 / 2; 1 / 3, 2 / 3] ^ n) atTop
    (𝓝 !![2 / 5, 3 / 5; 2 / 5, 3 / 5]) := by
  cas

#print axioms powers_tendsto
```

---

A reaction $A \rightleftharpoons B$ with the rates $a$ and $b$ tends to its equilibrium. The hypothesis is the differential equation for the two concentrations:

```lean
open Filter Topology Matrix in
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p : ℝ → Fin 2 → ℝ)
    (h : ∀ t, HasDerivAt p (p t ᵥ* !![-a, a; b, -b]) t) (h0 : p 0 = ![1, 0]) :
    Tendsto p atTop (𝓝 ![b / (a + b), a / (a + b)]) := by
  cas
```

### Properties and Relations

[[matrixPower]] gives a single power, here one that is already close to the limit $2/5, 3/5$:

```lean
#cas [matrixPower 5] !![1/2, 1/2; 1/3, 2/3]
```

---

[[hittingTime]] gives the expected time until a state is reached:

```lean
#cas [hittingTime 0] !![1/2, 1/2; 1/3, 2/3]
```

### Possible Issues

In some books the *columns* have the sum $1$:

```lean error
#cas [stationary] !![1/2, 1; 1/2, 0]
```

---

An entry that is negative under your assumptions:

```lean error
#cas [stationary, 1 < a] !![1 - a, a; 1, 0]
```
