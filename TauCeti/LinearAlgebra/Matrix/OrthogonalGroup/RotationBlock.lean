/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.RealRotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Block matrices of signs and plane rotations

The real normal form of an orthogonal matrix is block diagonal, with $`1 \times 1` blocks $`\pm1`
and $`2 \times 2` rotation blocks
$`\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}`. This file
defines that block matrix, with arbitrary real diagonal entries, and computes its Gram matrix and
determinant.

## Main definitions

* {forward}`TauCeti.diagonalRotationBlockMatrix` applied to ε and θ: the block matrix with diagonal
  entries $`\varepsilon j` and $`2 \times 2` rotation blocks
  {name}`Matrix.SpecialOrthogonalGroup.planeRotation` applied to θ k.

## Main results

* {forward}`TauCeti.diagonalRotationBlockMatrix_mem_orthogonalGroup_iff`: the block matrix is
  orthogonal exactly when every $`\varepsilon j` is $`\pm1`.
* {forward}`TauCeti.det_diagonalRotationBlockMatrix`: its determinant is $`\prod_j \varepsilon(j)`.
-/

public section

open Matrix Matrix.SpecialOrthogonalGroup

namespace TauCeti

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The block matrix with the diagonal entries $`\varepsilon j` on the first summand of the index,
and, for each $`k`, the rotation block
{lean}`∀ k, (planeRotation (θ k) : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.cos (θ k), -Real.sin (θ k); Real.sin (θ k), Real.cos (θ k)]`
on the coordinates $`(0, k)` and $`(1, k)`. It is orthogonal exactly when every $`\varepsilon j` is
$`\pm1` ({forward}`TauCeti.diagonalRotationBlockMatrix_mem_orthogonalGroup_iff`). With every
$`\varepsilon j = \pm1` and every angle $`\theta k \in (0, \pi)`, it has the shape of the real
normal form of an orthogonal matrix. -/
noncomputable def diagonalRotationBlockMatrix (ε : ι → ℝ) (θ : κ → ℝ) :
    Matrix (ι ⊕ Fin 2 × κ) (ι ⊕ Fin 2 × κ) ℝ :=
  fromBlocks (diagonal ε) 0 0
    (blockDiagonal fun k ↦ (planeRotation (θ k) : Matrix (Fin 2) (Fin 2) ℝ))

variable (ε : ι → ℝ) (θ : κ → ℝ)

/-- The block form of {lean}`diagonalRotationBlockMatrix ε θ`: the diagonal matrix of the
$`\varepsilon j` and the block diagonal matrix of the rotation blocks
$`\operatorname{planeRotation}(\theta(k))`. -/
theorem diagonalRotationBlockMatrix_def :
    diagonalRotationBlockMatrix ε θ =
      fromBlocks (diagonal ε) 0 0
        (blockDiagonal fun k ↦ (planeRotation (θ k) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [diagonalRotationBlockMatrix]

@[simp]
theorem diagonalRotationBlockMatrix_apply_inl_inl (i j : ι) :
    diagonalRotationBlockMatrix ε θ (.inl i) (.inl j) = diagonal ε i j := by
  simp [diagonalRotationBlockMatrix]

@[simp]
theorem diagonalRotationBlockMatrix_apply_inl_inr (i : ι) (k : Fin 2 × κ) :
    diagonalRotationBlockMatrix ε θ (.inl i) (.inr k) = 0 := by
  simp [diagonalRotationBlockMatrix]

@[simp]
theorem diagonalRotationBlockMatrix_apply_inr_inl (k : Fin 2 × κ) (j : ι) :
    diagonalRotationBlockMatrix ε θ (.inr k) (.inl j) = 0 := by
  simp [diagonalRotationBlockMatrix]

@[simp]
theorem diagonalRotationBlockMatrix_apply_inr_inr (k l : Fin 2 × κ) :
    diagonalRotationBlockMatrix ε θ (.inr k) (.inr l) =
      blockDiagonal (fun k ↦ (planeRotation (θ k) : Matrix (Fin 2) (Fin 2) ℝ)) k l := by
  simp only [diagonalRotationBlockMatrix, fromBlocks_apply₂₂]

/-- The Gram matrix of the columns of {lean}`diagonalRotationBlockMatrix ε θ`: the rotation blocks
are orthogonal, so only the squares of the diagonal entries $`\varepsilon j` remain. -/
theorem diagonalRotationBlockMatrix_transpose_mul_self [Fintype ι] [Fintype κ] :
    (diagonalRotationBlockMatrix ε θ)ᵀ * diagonalRotationBlockMatrix ε θ =
      fromBlocks (diagonal fun j ↦ ε j * ε j) 0 0 1 := by
  have hrot (t : ℝ) :
      (planeRotation t : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * planeRotation t = 1 :=
    (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 (planeRotation t).property).1
  simp only [diagonalRotationBlockMatrix, fromBlocks_transpose, fromBlocks_multiply,
    diagonal_transpose, diagonal_mul_diagonal, blockDiagonal_transpose, ← blockDiagonal_mul, hrot,
    transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  exact congrArg (fromBlocks _ 0 0) blockDiagonal_one

/-- The block matrix {lean}`diagonalRotationBlockMatrix ε θ` is orthogonal exactly when every
diagonal entry $`\varepsilon j` is $`1` or $`-1`. -/
theorem diagonalRotationBlockMatrix_mem_orthogonalGroup_iff [Fintype ι] [Fintype κ] :
    diagonalRotationBlockMatrix ε θ ∈ orthogonalGroup (ι ⊕ Fin 2 × κ) ℝ ↔
      ∀ j, ε j = 1 ∨ ε j = -1 := by
  rw [mem_orthogonalGroup_iff', diagonalRotationBlockMatrix_transpose_mul_self, ← fromBlocks_one,
    fromBlocks_inj]
  simp only [and_true, ← diagonal_one, diagonal_eq_diagonal_iff, ← mul_self_eq_one_iff]

/-- The determinant of {lean}`diagonalRotationBlockMatrix ε θ` is the product of its diagonal
entries $`\varepsilon j`: every rotation block has determinant $`1`. -/
theorem det_diagonalRotationBlockMatrix [Fintype ι] [Fintype κ] :
    (diagonalRotationBlockMatrix ε θ).det = ∏ j, ε j := by
  have hdet (t : ℝ) : (planeRotation t : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (mem_specialOrthogonalGroup_iff.1 (planeRotation t).property).2
  simp only [diagonalRotationBlockMatrix, det_fromBlocks_zero₂₁, det_blockDiagonal, hdet,
    det_diagonal, Finset.prod_const_one, mul_one]

end TauCeti
