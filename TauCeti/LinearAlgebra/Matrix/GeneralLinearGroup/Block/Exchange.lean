/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import TauCeti.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation by the Siegel block exchange

Index the rows and columns of a matrix by {forward_lean}`Fin (n + n)`, cut into two blocks of $`n`
indices. For $`\operatorname{GL}_{n + n}`, the permutation matrix of the block exchange
{name}`finAddFlip` is the element of the Weyl group exchanging the two Levi factors of the Siegel
parabolic: conjugation by it sends the block sum $`\operatorname{diag}(a, d)` to
$`\operatorname{diag}(d, a)`. Relabelling the rows and the columns of any block matrix
$`\begin{pmatrix} A & B \\ C & D \end{pmatrix}` by {name}`finAddFlip` gives
$`\begin{pmatrix} D & C \\ B & A \end{pmatrix}`, with no transpose or inversion of the blocks
({name (scope := "TauCeti.Data.Matrix.Block")}`Matrix.reindex_fromBlocks_submatrix_finAddFlip_finAddFlip`),
so conjugation also exchanges the unipotent radical of the Siegel parabolic, the matrices
$`\begin{pmatrix} 1 & B \\ 0 & 1 \end{pmatrix}`, with the opposite one, the matrices
$`\begin{pmatrix} 1 & 0 \\ C & 1 \end{pmatrix}`. The permutation matrix of {name}`finAddFlip` is an
involution, so conjugating by it on either side gives the same result.

As a permutation, {name}`finAddFlip` is the product of the longest element of $`S_{n + n}` and the
longest element of $`S_n \times S_n`
({name (scope := "TauCeti.GroupTheory.Perm.Parabolic.BlockExchange")}`TauCeti.finSumPerm_revPerm_revPerm_mul_revPerm`).
It is the unique longest $`(n, n)`-shuffle
({name (scope := "TauCeti.GroupTheory.Perm.Parabolic.BlockExchange")}`TauCeti.permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet`),
and its inverse is a shuffle too
({name (scope := "TauCeti.GroupTheory.Perm.Parabolic.BlockExchange")}`TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_inv`),
so it is the longest minimal double coset representative for $`S_n \times S_n`.

## Main results

* {forward}`TauCeti.permutationGL_finAddFlip_inv`: the permutation matrix of {name}`finAddFlip` is
  an involution.
* {forward}`TauCeti.permutationGL_finAddFlip_mul_blockSumGL_mul`: conjugating by it sends
  $`\operatorname{diag}(a, d)` to $`\operatorname{diag}(d, a)`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.11 (the element $`w_0^P` exchanging the two Levi blocks of the Siegel parabolic).
-/

public section

open Equiv Matrix

namespace TauCeti

variable {n : ℕ}

/-- The permutation matrix of the Siegel block exchange is its own inverse. -/
@[simp]
theorem permutationGL_finAddFlip_inv {R : Type*} [Semiring R] :
    (permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))))⁻¹ = permutationGL finAddFlip := by
  rw [← map_inv, finAddFlip_inv]

/-- *The Siegel block exchange exchanges the two Levi factors.* Conjugating the block sum
$`\operatorname{diag}(a, d)` by the permutation matrix of {name}`finAddFlip`, which is its own
inverse, gives $`\operatorname{diag}(d, a)`. This is the case of equal blocks of
{name}`TauCeti.permutationGL_mul_blockSumGL_mul_inv`. -/
theorem permutationGL_finAddFlip_mul_blockSumGL_mul {R : Type*} [Ring R] (a d : GL (Fin n) R) :
    permutationGL (k := R) (finAddFlip : Perm (Fin (n + n))) * blockSumGL R (a, d) *
        permutationGL finAddFlip =
      blockSumGL R (d, a) := by
  simpa [Equiv.reindexGL_refl] using permutationGL_mul_blockSumGL_mul_inv (a, d)

end TauCeti
