/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# The volume form of the Euclidean plane

The volume form of the standard orientation of $`\mathbb{R}^2`, in which the standard basis is
positive, is the $`2 \times 2` determinant $`dx_0 \land dx_1`:
$`\operatorname{vol}(v, w) = v_0 w_1 - w_0 v_1`
({forward}`EuclideanSpace.volumeForm_basisFun_orientation_two`).
-/

public section

/-- The volume form of the standard orientation of $`\mathbb{R}^2` is $`dx_0 \land dx_1`:
$`\operatorname{vol}(v_0, v_1) = (v_0)_0 (v_1)_1 - (v_1)_0 (v_0)_1`. -/
theorem EuclideanSpace.volumeForm_basisFun_orientation_two (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.volumeForm v =
      v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]
