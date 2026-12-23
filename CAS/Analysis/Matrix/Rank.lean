/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a matrix from a factorization with one-sided inverses

`rank_eq_of_factorization` proves `A.rank = r` over any nontrivial commutative ring from three
equations between matrices: `A = C F` through `r` columns, a left inverse `L` of `C` and a right
inverse `G` of `F`. For a matrix over a field, the pivot columns `C` of `A`, the nonzero rows `F`
of its reduced row echelon form, the first `r` rows `L` of the row operations and the matrix `G`
that selects the pivot columns satisfy them, so one elimination gives the whole certificate
(`CAS.Command.LinearAlgebra.rankProof`).
-/

public section

namespace CAS.Analysis.Matrix

open _root_.Matrix

/-- `A.rank = r` when `A = C F` factors through `r` columns, `C` has a left inverse and `F` has a
right inverse. -/
theorem rank_eq_of_factorization {m n r : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {A : Matrix (Fin m) (Fin n) K} (C : Matrix (Fin m) (Fin r) K) (F : Matrix (Fin r) (Fin n) K)
    (L : Matrix (Fin r) (Fin m) K) (G : Matrix (Fin n) (Fin r) K)
    (hA : C * F = A) (hL : L * C = 1) (hG : F * G = 1) : A.rank = r := by
  subst hA
  refine le_antisymm ((rank_mul_le_right C F).trans (rank_le_height F)) ?_
  have h : L * (C * F * G) = 1 := by rw [Matrix.mul_assoc, hG, Matrix.mul_one, hL]
  calc r = (L * (C * F * G)).rank := by rw [h, rank_one, Fintype.card_fin]
    _ ≤ (C * F * G).rank := rank_mul_le_right _ _
    _ ≤ (C * F).rank := rank_mul_le_left _ _

end CAS.Analysis.Matrix
