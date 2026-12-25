/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank-one Hermitian update of a Gram matrix determinant

Factorizes the determinant of
$`C^* C + \operatorname{vecMulVec}(\operatorname{star}(y \cdot C), y \cdot C)` for a square matrix
$`C` and row vector $`y` over $`\mathbb{R}` or $`\mathbb{C}` ({forward_lean}`[RCLike 𝕜]`) using the
matrix determinant lemma.

## Main results

* {forward}`Matrix.norm_det_star_mul_self_add_vecMulVec`:
  $`\lVert \det(C^* C + \operatorname{vecMulVec}(\operatorname{star}(y \cdot C), y \cdot C)) \rVert = \lVert \det C \rVert^2 \left(1 + \sum_j \lVert y_j \rVert^2\right)`.
-/

public section

namespace Matrix

/-- For a square matrix {lean}`C` and a row vector {lean}`y` over $`\mathbb{R}` or $`\mathbb{C}`,
$`\lVert \det(C^* C + \operatorname{vecMulVec}(\operatorname{star}(y \cdot C), y \cdot C)) \rVert = \lVert \det C \rVert^2 \left(1 + \sum_j \lVert y_j \rVert^2\right)`.
-/
theorem norm_det_star_mul_self_add_vecMulVec {κ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [RCLike 𝕜]
    (C : Matrix κ κ 𝕜) (y : κ → 𝕜) :
    ‖(star C * C + vecMulVec (star (y ᵥ* C)) (y ᵥ* C)).det‖ =
      ‖C.det‖ ^ 2 * (1 + ∑ j : κ, ‖y j‖ ^ 2) := by
  have h_factor : star C * C + vecMulVec (star (y ᵥ* C)) (y ᵥ* C) =
      star C * (1 + vecMulVec (star y) y) * C := by
    simp [mul_add, add_mul, star_vecMul, mul_vecMulVec, vecMulVec_mul, star_eq_conjTranspose]
  have h_det : (1 + vecMulVec (star y) y).det = ((1 + ∑ j, ‖y j‖ ^ 2 : ℝ) : 𝕜) := by
    simp [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct, RCLike.star_def,
      RCLike.mul_conj]
  rw [h_factor, det_mul, det_mul, h_det, star_eq_conjTranspose, det_conjTranspose, norm_mul,
    norm_mul, norm_star, RCLike.norm_of_nonneg (by positivity)]
  ring

end Matrix
