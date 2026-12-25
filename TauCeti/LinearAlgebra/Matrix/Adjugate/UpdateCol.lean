/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off one column with the adjugate

Let $`A` be a square matrix over a commutative ring and $`i` an index. Write $`A'` for $`A` with
column $`i` replaced by the standard basis vector $`e_i`, and $`W` for the identity matrix with
column $`i` replaced by column $`i` of $`\operatorname{adj}(A)`. Then

$`A \cdot W = A' \cdot \operatorname{diag}(1, \ldots, \det A, \ldots, 1)`,

with $`\det A` in position $`i`, and $`\det A' = \det W = \operatorname{adj}(A, i, i)` is the
principal cofactor. So wherever that cofactor is invertible, $`A` is a product of two invertible
matrices and one diagonal matrix with a single entry different from $`1`, and that entry is the
determinant: the only obstruction to inverting $`A` is concentrated in one coordinate of a diagonal
torus.

## Main results

* {forward}`Matrix.det_updateCol_single_one`: replacing column $`j` by $`e_i` has determinant
  $`\operatorname{adj}(A, j, i)`.
* {forward}`Matrix.det_eq_neg_one_pow_mul_det_submatrix_of_col_eq_single`: a matrix indexed by
  {forward_lean}`Fin (k + 1)` whose column $`j` is $`e_r` has determinant $`(-1)^{r + j}` times the
  minor without row $`r` and column $`j`.
* {forward}`Matrix.mul_updateCol_one_adjugate`: the factorisation
  $`A \cdot W = A' \cdot \operatorname{diag}(1, \ldots, \det A, \ldots, 1)`.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Replacing column {lean}`j` of {lean}`A` by the {lean}`i`-th standard basis vector has
determinant $`\operatorname{adj}(A, j, i)`. The row form is {name}`Matrix.adjugate_apply`. -/
theorem det_updateCol_single_one (A : Matrix n n R) (i j : n) :
    (A.updateCol j (Pi.single i 1)).det = A.adjugate j i := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one, col_apply]

/-- *Cofactor expansion along a standard basis column.* If column {lean}`j` of {lean}`C` is the
{lean}`r`-th standard basis vector, then {lean}`det C` is the cofactor of {lean}`C` at $`(r, j)`. -/
theorem det_eq_neg_one_pow_mul_det_submatrix_of_col_eq_single {k : ℕ}
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (r j : Fin (k + 1))
    (h : C.col j = Pi.single r 1) :
    C.det = (-1) ^ ((r : ℕ) + j) * (C.submatrix r.succAbove j.succAbove).det := by
  have hC : C.updateCol j (Pi.single r 1) = C := by
    rw [← h]
    exact updateCol_eq_self C j
  conv_lhs => rw [← hC]
  rw [det_updateCol_single_one, adjugate_fin_succ_eq_det_submatrix]

/-- *Splitting off one column.* Multiplying {lean}`A` by the identity matrix with column {lean}`i`
replaced by column {lean}`i` of $`\operatorname{adj}(A)` gives {lean}`A` with column {lean}`i`
replaced by the {lean}`i`-th standard basis vector, times the diagonal matrix with {lean}`det A` in
position {lean}`i` and $`1` elsewhere. -/
theorem mul_updateCol_one_adjugate (A : Matrix n n R) (i : n) :
    A * (1 : Matrix n n R).updateCol i (fun j ↦ A.adjugate j i) =
      A.updateCol i (Pi.single i 1) * diagonal (Function.update 1 i A.det) := by
  have hcol : A *ᵥ (fun j ↦ A.adjugate j i) = A.det • Pi.single i 1 := by
    ext k
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
      using congrFun (congrFun (mul_adjugate A) k) i
  rw [mul_updateCol, Matrix.mul_one, hcol]
  ext k l
  rw [mul_diagonal]
  rcases eq_or_ne l i with rfl | hl
  · simp [mul_comm]
  · simp [updateCol_ne hl, Function.update_of_ne hl]

end Matrix
