/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit diagonal scaling

For a real matrix with positive diagonal, scaling both axes by the reciprocal square roots
of the diagonal entries gives a matrix with unit diagonal.

## Main definitions

* {forward_lean}`Matrix.unitDiagonalScaling A`: the matrix with entries
  $`A(i, j) / \sqrt{A(i, i) \cdot A(j, j)}`.

## Main results

* {forward}`Matrix.unitDiagonalScaling_apply_self`: the diagonal entry at $`i` is $`1` when
  $`0 < A(i, i)`.
* {forward}`Matrix.unitDiagonalScaling_submatrix`: scaling commutes with taking a principal
  submatrix.
* {forward}`Matrix.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal`: for a nonnegative diagonal the
  scaling is $`S \cdot A \cdot S` with $`S` the diagonal matrix of the reciprocals
  $`(\sqrt{A i i})^{-1}` (with $`0^{-1} = 0`); for a positive diagonal $`S = D^{-1}` with $`D` the
  diagonal matrix of the square roots.
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*}

/-- The matrix with entries $`A(i, j) / \sqrt{A(i, i) \cdot A(j, j)}`. For a positive diagonal it is
$`D^{-1} A D^{-1}` with $`D = \operatorname{diag}(A)^{1/2}`; a positive diagonal entry becomes $`1`.
-/
def unitDiagonalScaling (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / Real.sqrt (A i i * A j j)

/-- The entries of the unit diagonal scaling. -/
@[simp]
theorem unitDiagonalScaling_apply (A : Matrix ι ι ℝ) (i j : ι) :
    unitDiagonalScaling A i j = A i j / Real.sqrt (A i i * A j j) :=
  by rw [unitDiagonalScaling, Matrix.of_apply]

/-- The unit diagonal scaling has diagonal entry $`1` where {lean}`A` has a positive diagonal entry.
-/
@[simp high]
theorem unitDiagonalScaling_apply_self {A : Matrix ι ι ℝ} {i : ι}
    (h : 0 < A i i) : unitDiagonalScaling A i i = 1 := by
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self h.le, div_self h.ne']

/-- Scaling commutes with reindexing rows and columns by the same map, in particular with taking a
principal submatrix. -/
@[simp]
theorem unitDiagonalScaling_submatrix {κ : Type*} (A : Matrix ι ι ℝ) (e : κ → ι) :
    (A.submatrix e e).unitDiagonalScaling = A.unitDiagonalScaling.submatrix e e := by
  ext i j
  simp only [unitDiagonalScaling_apply, submatrix_apply]

/-- For a nonnegative diagonal, the scaling is multiplication on both sides by the diagonal
matrix of reciprocal square roots, with $`0^{-1} = 0` at a zero diagonal entry. -/
theorem unitDiagonalScaling_eq_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ i, 0 ≤ A i i) :
    A.unitDiagonalScaling = diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
      diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
  ext i j
  rw [unitDiagonalScaling_apply, mul_diagonal, diagonal_mul, Real.sqrt_mul (h i),
    div_eq_mul_inv, mul_inv]
  ac_rfl

end Matrix
