/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cuntz.Projection
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit

set_option doc.verso true

/-!
# Checks for Cuntz subequivalence of projections in $`M_2(\mathbb{C})`

In $`M_2(\mathbb{C})` the matrix unit $`v = e_{21}` has
$`v^\star v = e_{11} = \operatorname{diag}(1, 0)` and
$`v v^\star = e_{22} = \operatorname{diag}(0, 1)`, so
$`\operatorname{diag}(1, 0) \precsim \operatorname{diag}(0, 1)` by the flip, and the two projections
are mutually Cuntz subequivalent.
-/

public section

open scoped ComplexOrder

open CStarMatrix

namespace TauCeti.CuntzProjectionExample

/-- $`\operatorname{diag}(1, 0) \precsim \operatorname{diag}(0, 1)` in $`M_2(\mathbb{C})`, by the
flip $`v = e_{21}`. -/
theorem cuntzLE_e₁₁_e₂₂ :
    CuntzLE ⟨matrixUnit (0 : Fin 2) 0, (isStarProjection_matrixUnit 0).nonneg⟩
      ⟨matrixUnit (1 : Fin 2) 1, (isStarProjection_matrixUnit 1).nonneg⟩ :=
  cuntzLE_of_star_mul_self_eq_of_mul_star_self_le (isStarProjection_matrixUnit 0)
    (isStarProjection_matrixUnit 1) (v := matrixUnit 1 0) (by simp) (by simp)

/-- $`\operatorname{diag}(1, 0)` and $`\operatorname{diag}(0, 1)` are mutually Cuntz subequivalent
in $`M_2(\mathbb{C})`. -/
theorem antisymmRel_cuntzLE_e₁₁_e₂₂ :
    AntisymmRel CuntzLE ⟨matrixUnit (0 : Fin 2) 0, (isStarProjection_matrixUnit 0).nonneg⟩
      ⟨matrixUnit (1 : Fin 2) 1, (isStarProjection_matrixUnit 1).nonneg⟩ := by
  convert antisymmRel_cuntzLE_star_mul_self_mul_star_self (matrixUnit (1 : Fin 2) 0) using 2 <;>
    simp

end TauCeti.CuntzProjectionExample
