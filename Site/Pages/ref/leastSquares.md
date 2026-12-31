+++
id = "leastSquares"
kind = "mode"
title = "leastSquares"
summary = "All vectors $x$ for which $A x$ is closest to $b$, exactly, also for dependent columns and for entries with parameters."
forms = ["CAS.Command.casLeastSquaresCommand"]
see_also = ["linearSolve", "fit", "minimize", "matrixRank"]
guide = "linear-algebra"
tutorials = ["proving"]
+++

::: usage
`#cas [leastSquares] (‹A›, ‹b›)`
: gives the vectors $x$ for which $A x$ is as close as possible to $b$, and the square of the distance.
`#cas [leastSquares, 0 < ‹a›, …] (‹A›, ‹b›)`
: takes assumptions on the parameters in the entries.
:::

A system with more equations than unknowns usually has no solution, and [[linearSolve]] then proves that there is none. `leastSquares` gives the next best thing: the $x$ with the smallest $\lVert A x - b \rVert^2$, and a proof that no other vector is as good.

The columns of $A$ can be dependent. Then there are many minimizers, and the answer describes all of them. Other systems print one of them, usually the shortest.

## Details and Options

- ‹A› is a matrix `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`, and ‹b› is a vector `![p, q]` or `[p, q]` with one entry for each row.
- The entries are real numbers such as `1/2`, `pi` and `sqrt 2`, or rational functions of parameters. The conditions on the parameters are printed under `Conditions`.
- The report proves $m \le S \wedge (S = m \leftrightarrow x = v)$ for every real vector $x$, where $S$ is `(A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)` in Mathlib’s notation.
- For dependent columns the vector $v$ contains entries `x j` of $x$ itself. These are free, and they count from $0$.

## Examples

### Basic Examples

Three equations in two unknowns:

```lean
#cas [leastSquares] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])
```

---

Dependent columns, with a symbolic right side:

```lean
#cas [leastSquares] (!![1, 1; 2, 2], ![p, q])
```

### Scope

Fewer equations than unknowns. The sum of squares is $0$, so these are the solutions of the system:

```lean
#cas [leastSquares] ([[1, 2, 3], [4, 5, 6]], [1, 0])
```

---

A parameter in the matrix:

```lean
#cas [leastSquares] (!![a, 0; 0, 1; 1, 1], ![1, 3, 4])
```

---

Real entries:

```lean
#cas [leastSquares] ([[pi, sqrt 2], [4, 5]], [1, 0])
```

### Applications

The theorem in a proof:

```lean
open Matrix in
theorem leastSquares_line (x : Fin 2 → ℝ) :
    1 / 6 ≤ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ∧
      ((!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) ⬝ᵥ
        (!![1, 0; 1, 1; 1, 2] *ᵥ x - ![1, 3, 4]) = 1 / 6 ↔ x = ![7 / 6, 3 / 2]) := by
  cas

#print axioms leastSquares_line
```

### Properties and Relations

[[linearSolve]] proves that the first system has no solution:

```lean
#cas [linearSolve] (!![1, 0; 1, 1; 1, 2], ![1, 3, 4])
```

---

[[fit]] takes the same problem with named unknowns:

```lean
#cas [fit a b, (x, y) ∈ [(0, 1), (1, 3), (2, 4)]] (y ≈ a + b*x)
```

### Possible Issues

The vector has one entry for each row:

```lean error
#cas [leastSquares] (!![1, 0; 1, 1], ![1, 3, 4])
```
