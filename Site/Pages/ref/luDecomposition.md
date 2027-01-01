+++
id = "luDecomposition"
kind = "mode"
title = "luDecomposition"
summary = "The factorization A = L U of a square matrix with rational entries, without row exchanges, with L unit lower triangular and U upper triangular."
forms = ["CAS.Command.casLUDecompositionCommand"]
see_also = ["pluDecomposition", "rowReduce", "det", "positiveDefinite"]
tutorials = ["proving"]
+++

::: usage
`#cas [luDecomposition] ‹A›`
: factors the square matrix ‹A› with rational entries as `‹A› = L * U`, without row exchanges, and proves `‹A› = L * U ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular`.
:::

The LU factorization is Gaussian elimination written down: $U$ is the matrix that elimination leaves behind, and $L$ records the multipliers it used. The theorem states the factorization about Mathlib’s matrices, with the triangular shapes in Mathlib’s terms: `U.IsUpperTriangular`, which abbreviates `U.BlockTriangular id`, says that $u_{ij} = 0$ whenever $j < i$, and `L.IsLowerTriangular`, which abbreviates `L.BlockTriangular OrderDual.toDual`, that $l_{ij} = 0$ whenever $i < j$, as in `Matrix.det_of_isUpperTriangular` and `Matrix.det_of_isLowerTriangular`.

## Details and Options

- ‹A› is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- The factors are a certificate. Elimination proposes them, and the kernel checks the product and the three conditions on $L$ and $U$ by evaluation.
- The mode makes no row exchanges. It works row by row: it subtracts multiples of the rows of $U$ above to clear the entries left of the diagonal, and the multipliers are the row of $L$. Whether this succeeds depends on ‹A› alone, so the mode finds a factorization whenever there is one. A singular matrix can have several, and the mode gives one of them.
- When a row cannot be cleared, the mode refuses, names the row, numbered from 0, and offers `#cas [pluDecomposition]` with the same matrix in place of the command. The refusal is not a proof that no factorization exists. [[pluDecomposition]] exchanges rows and factors every square matrix.
- In a proof, `cas` proves the same statement. It finds factors quantified with `∃` as the mode does. It checks factors written out, and when a clause fails it proves the goal false, with the product of the factors when that is not ‹A›.
- `cas` takes the clauses in any order and the equation either way round (`L * U = ‹A›`). A condition may be missing, as long as one of the triangularities is there, and these may be written as the `Matrix.BlockTriangular` they abbreviate. A matrix may also be a numeral, such as `1` for the identity.
- The matrices of a goal are over `ℚ`, and either both factors are quantified or neither is. `cas` only looks for an `L` with $1$s on its diagonal, so it does not find factors with the $1$s on the diagonal of $U$ instead, as in Crout’s form.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, when that example elaborates in your file to the same statement.

## Examples

### Basic Examples

The multiplier of the second row is $2$, and it is the entry below the diagonal of $L$:

```lean
#cas [luDecomposition] !![2, 1; 4, 5]
```

---

A $3 \times 3$ matrix. The diagonal of $U$ holds the pivots, and their product is the determinant, $-3$:

```lean
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```

### Scope

A singular matrix factors too. The last pivot is $0$:

```lean
#cas [luDecomposition] !![1, 2; 2, 4]
```

---

A zero pivot is kept when the rows below it can still be cleared:

```lean
#cas [luDecomposition] !![0, 1; 0, 2]
```

---

Here the pivot of row $1$ is $0$, and row $2$ is cleared with row $0$ instead:

```lean
#cas [luDecomposition] !![0, 1, 0; 0, 0, 0; 0, 1, 1]
```

### Applications

In a proof, `cas` finds the factors of the first example:

```lean
theorem lu_two : ∃ L U : Matrix (Fin 2) (Fin 2) ℚ, !![2, 1; 4, 5] = L * U ∧
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular := by
  cas

#print axioms lu_two
```

---

With `cas.suggest`, the report ends with the theorem as an `example`, ready to paste:

```lean
set_option cas.suggest true in
#cas [luDecomposition] !![2, 1; 4, 5]
```

### Properties and Relations

The determinant is the product of the pivots, here $1 \cdot (-3) \cdot 1$:

```lean
#cas [det] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```

### Possible Issues

This matrix has no LU factorization: the corner of $L U$ is $u_{00}$, and the entry below it is $l_{10} u_{00}$, so both would be $0$. [[pluDecomposition]] factors it after a row exchange:

```lean error
#cas [luDecomposition] !![0, 1; 1, 0]
```

```lean
#cas [pluDecomposition] !![0, 1; 1, 0]
```

---

The factorization is for square matrices only:

```lean error
#cas [luDecomposition] !![1, 2, 3; 4, 5, 6]
```
