+++
id = "linear-algebra"
kind = "guide"
title = "Linear algebra"
summary = "Determinants, inverses, ranks, linear systems, LU factorizations and eigenvalues of matrices with rational entries, and linear systems with real entries to a proved error, each with a theorem about Mathlib’s `Matrix`."
related_guides = ["numerics", "polynomials", "equations", "tactics"]
tutorials = ["first-hour", "proving"]
+++

You write matrices with rational entries in Mathlib’s own notation, such as `!![1, 2; 3, 4]` and `![5, 6]`. The arithmetic is exact, and every answer is a theorem about Mathlib’s definitions: `Matrix.det`, the inverse `A⁻¹`, `Matrix.rank` and `Matrix.charpoly`. For me that’s the point of this part, because the statement is about the same matrix I would write in a proof. A linear system, a null space or an eigenspace comes with the theorem that there are no other solutions, and an irrational eigenvalue is an algebraic number, in closed form or named by an interval.

::: commands
### Products and powers
- dot
- matrixPower
- transpose
- trace
### Determinants and inverses
- det
- inverse
### Rank, null spaces and linear systems
- matrixRank
- rowReduce
- nullSpace
- linearSolve
- leastSquares
### Factorizations
- luDecomposition
- pluDecomposition
### Eigenvalues
- characteristicPolynomial
- eigenvalues
- eigenvectors
- stable
- schurStable
### Symmetric matrices
- positiveDefinite
- eigenvalueBounds
:::

The matrix of the Fibonacci recurrence has the golden ratio and its conjugate as eigenvalues. The theorem is about Mathlib’s `spectrum ℝ`, and it also gives the roots of the characteristic polynomial with their multiplicities, so the two numbers are the whole spectrum:

```lean
#cas [eigenvalues] !![0, 1; 1, 1]
```

In a proof, the tactic [[cas]] proves statements about matrices written in Mathlib’s notation, also with variables among the entries. Here it is the Vandermonde determinant:

```lean
example (a b c : ℝ) :
    Matrix.det !![1, a, a ^ 2; 1, b, b ^ 2; 1, c, c ^ 2] = (b - a) * (c - a) * (c - b) := by
  cas
```

A linear system may also have entries such as $\sqrt 2$ or $\pi$. With `digits`, [[linearSolve]] prints a decimal solution, and the theorem says that the system has exactly one solution and that each coordinate of it is within $10^{-10}$ of the printed one:

```lean
#cas (digits := 10) [linearSolve] (!![sqrt 2, 1; 1, pi], ![1, exp 1])
```

One thing to watch is that Mathlib’s inverse is total. For a singular matrix `A⁻¹` is the zero matrix, so a theorem `A⁻¹ = 0` would be true and tell you nothing about an inverse. That’s why `inverse` proves `A.det = 0` for a singular matrix instead.

The entries may also contain parameters when the question is where the eigenvalues lie. [[stable]] gives the condition for all of them to have negative real part, from a characteristic polynomial that is proved for all values of the parameters:

```lean
#cas [stable] !![0, 1; -k, -b]
```

Apart from these stability tests, `linearSolve` with `digits`, `leastSquares` and the modes for Markov chains, the `#cas` modes take rational entries, so a determinant with variables, like the one above, goes in as a goal for `cas`. `eigenvalueBounds` takes symmetric matrices only, and `matrixPower` takes exponents up to 1000. `eigenvalues` and `eigenvectors` put no limit on the size of the matrix, but their proofs run with `maxHeartbeats`, Lean’s budget for one command, raised to at least one million, so a large matrix can take a long time or exhaust that budget. A factor of the characteristic polynomial of degree three or more comes from a squarefree decomposition and need not be irreducible.
