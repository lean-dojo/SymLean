+++
id = "pluDecomposition"
kind = "mode"
title = "pluDecomposition"
summary = "The factorization P A = L U of a square matrix with rational entries by partial pivoting, with P a permutation matrix, L unit lower triangular and U upper triangular."
forms = ["CAS.Command.casPLUDecompositionCommand"]
see_also = ["luDecomposition", "rowReduce", "det"]
tutorials = ["proving"]
+++

::: usage
`#cas [pluDecomposition] ‹A›`
: factors the square matrix ‹A› with rational entries as `P * ‹A› = L * U` by Gaussian elimination with partial pivoting, and proves `σ.permMatrix ℚ * ‹A› = L * U ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular` for a permutation `σ`.
:::

Every square matrix has a factorization $P A = L U$ once its rows may be exchanged. The permutation in the theorem is Mathlib’s `Equiv.Perm.permMatrix` of a permutation $\sigma$, written as a product of `Equiv.swap`s, one for each exchange the elimination made. Row $i$ of `σ.permMatrix ℚ * A` is row $\sigma(i)$ of $A$, and the report lists these rows in order, numbered from 0.

## Details and Options

- ‹A› is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- The pivot of each column is the entry of largest absolute value on or below the diagonal, the first one on a tie. This is partial pivoting, as in LAPACK and `scipy.linalg.lu`, so every entry of $L$ lies in $[-1, 1]$. Rows are exchanged whenever that entry is not on the diagonal, not only when the diagonal entry is $0$.
- The factors and the permutation are a certificate. Elimination proposes them, and the kernel checks the product and the three conditions on $L$ and $U$ by evaluation.
- Without exchanges, $\sigma$ is `1`, and the theorem still states `Equiv.Perm.permMatrix ℚ 1 * ‹A›`.
- In a proof, `cas` proves the same statement, in the forms that [[luDecomposition]] lists. It finds the permutation and the factors of `∃ σ L U` as the mode does, and checks them when all three are written out.
- `set_option cas.suggest true` adds the theorem as an `example` proved by `cas`, to paste in place of the command, as for [[luDecomposition]].

## Examples

### Basic Examples

One exchange brings the $1$ to the corner:

```lean
#cas [pluDecomposition] !![0, 1; 1, 0]
```

---

The largest entry of the first column is $7$, in the last row, so it becomes the first pivot:

```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 10]
```

### Scope

The pivot $2$ is not $0$, but $4$ is larger, so the rows are exchanged:

```lean
#cas [pluDecomposition] !![2, 1; 4, 5]
```

---

On a tie of absolute values the first row stays, and $\sigma$ is `1`:

```lean
#cas [pluDecomposition] !![1, 2; -1, 3]
```

---

A singular matrix factors, with a zero row at the bottom of $U$:

```lean
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6; 7, 8, 9]
```

### Applications

In a proof, `cas` finds the permutation and the factors:

```lean
theorem plu_swap : ∃ (σ : Equiv.Perm (Fin 2)) (L U : Matrix (Fin 2) (Fin 2) ℚ),
    σ.permMatrix ℚ * !![0, 1; 1, 0] = L * U ∧
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular := by
  cas

#print axioms plu_swap
```

### Properties and Relations

Without pivoting, [[luDecomposition]] keeps the rows in their order, and its multipliers can be larger than $1$:

```lean
#cas [luDecomposition] !![2, 1; 4, 5]
```

### Possible Issues

The factorization is for square matrices only:

```lean error
#cas [pluDecomposition] !![1, 2, 3; 4, 5, 6]
```
