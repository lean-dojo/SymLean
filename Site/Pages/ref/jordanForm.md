+++
id = "jordanForm"
kind = "mode"
title = "jordanForm"
summary = "The Jordan normal form A = P J P⁻¹ of a square matrix with rational entries and rational eigenvalues."
forms = ["CAS.Command.casJordanFormCommand"]
see_also = ["eigenvalues", "eigenvectors", "characteristicPolynomial", "inverse"]
tutorials = ["proving"]
+++

::: usage
`#cas [jordanForm] ‹A›`
: computes an invertible matrix `P` and a Jordan normal form `J` for a square rational matrix ‹A› whose eigenvalues are all rational, and proves `‹A› = P * J * P⁻¹ ∧ IsUnit P ∧ J.BlockTriangular id ∧ (∀ i j, (i : ℕ) + 1 < (j : ℕ) → J i j = 0) ∧ (∀ i j, (i : ℕ) + 1 = (j : ℕ) → J i j = 0 ∨ J i j = 1 ∧ J i i = J j j)`.
:::

The Jordan normal form writes a square matrix as $A = P J P^{-1}$ with $J$ block-diagonal in Jordan blocks: each block has an eigenvalue $\lambda$ on its diagonal and $1$s immediately above the diagonal. When $A$ is diagonalizable, every block has size $1$ and $J$ is diagonal.

## Details and Options

- ‹A› is a square matrix literal `!![a, b; c, d]` or a list of rows `[[a, b], [c, d]]`. The entries are closed rational expressions such as `-3/2`, `0.25` or `1/10^15`.
- The factors are a certificate. The generalized eigenspace chain search proposes $P$, $P^{-1}$ and $J$, and the kernel checks `P * P⁻¹ = 1`, `P⁻¹ * P = 1`, `A = P * J * P⁻¹`, and the Jordan-block shape of $J$ by evaluation.
- All eigenvalues of ‹A› must be rational (its characteristic polynomial must split completely over $\mathbb{Q}$). For matrices with irrational or complex eigenvalues, the mode refuses and refers to [[eigenvalues]].
- In a proof, `cas` proves the same statement, with `P` and `J` written out or with `∃ P J`, and then finds them as the mode does.
- There are no options.

## Examples

### Basic Examples

A non-diagonalizable $2 \times 2$ matrix with eigenvalue $2$ of multiplicity $2$ gives a single $2 \times 2$ Jordan block:

```lean
#cas [jordanForm] !![3, 1; -1, 1]
```

---

A diagonalizable $2 \times 2$ matrix with eigenvalues $2$ and $5$ produces a diagonal $J$:

```lean
#cas [jordanForm] !![4, 1; 2, 3]
```

### Scope

A $3 \times 3$ matrix with eigenvalue $2$ splitting into a $2 \times 2$ block and a $1 \times 1$ block:

```lean
#cas [jordanForm] !![2, 1, 0; 0, 2, 0; 0, 0, 2]
```

### Applications

In a proof, `cas` finds `P` and `J` automatically:

```lean
theorem jordan_two : ∃ P J : Matrix (Fin 2) (Fin 2) ℚ, !![3, 1; -1, 1] = P * J * P⁻¹ ∧
    IsUnit P ∧ J.BlockTriangular id ∧
    (∀ i j : Fin 2, (i : ℕ) + 1 < (j : ℕ) → J i j = 0) ∧
    (∀ i j : Fin 2, (i : ℕ) + 1 = (j : ℕ) → J i j = 0 ∨ J i j = 1 ∧ J i i = J j j) := by
  cas

#print axioms jordan_two
```

### Properties and Relations

The diagonal entries of $J$ are the eigenvalues of $A$ with their algebraic multiplicities:

```lean
#cas [eigenvalues] !![3, 1; -1, 1]
```

### Possible Issues

A rotation matrix has eigenvalues $\pm i$, which do not lie in $\mathbb{Q}$:

```lean error
#cas [jordanForm] !![0, -1; 1, 0]
```

---

The Jordan normal form is defined for square matrices only:

```lean error
#cas [jordanForm] !![1, 2, 3; 4, 5, 6]
```
