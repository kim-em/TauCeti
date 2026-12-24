/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Conjugation.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.ProductRepresentation
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic

set_option doc.verso true

/-!
# Checks for the GNS representation of the normalized trace on matrices

For the normalized trace $`tr_n` on $`M_n(\mathbb{C})` and matrix units $`e_{ij}` with $`i \ne j`:

* the tensor functional is
  $`\mu(e_{ij} \otimes e_{ji}^{\mathrm{op}}) = \operatorname{tr}_n(e_{ij} e_{ji}) = 1/n`;
* the right representation acts by right multiplication,
  $`\pi^{\mathrm{op}}(e_{ij}^{\mathrm{op}})[e_{ii}] = [e_{ij}]`, and the class $`[e_{ij}]` is
  nonzero;
* the map $`b \mapsto J \pi(b) J` is conjugate linear
  ({name}`PositiveLinearMap.gnsConj_gnsNonUnitalStarAlgHom_smul_gnsConj`) and sends $`[e_{ii}]` to
  $`[e_{ii} e_{ij}^\star] = 0` at $`b = e_{ij}`. So it is not the right representation
  $`\pi^{\mathrm{op}}` of $`M_n^{mop}`; the two agree only after replacing $`b` by $`b^\star`.

For $`n = 2`, $`i = 1`, $`j = 2`:
$`\pi^{\mathrm{op}}(e_{12}^{\mathrm{op}})\hat{e}_{11} = \hat{e}_{12}` while
$`J \pi(e_{12}) J \hat{e}_{11} = 0`, so $`b \mapsto J \pi(b) J` differs from $`\pi^{\mathrm{op}}`;
being conjugate linear ({name}`PositiveLinearMap.gnsConj_gnsNonUnitalStarAlgHom_smul_gnsConj`), it
is not a representation of $`M_n^{mop}`.
-/

public section

open MulOpposite CStarMatrix PositiveLinearMap
open scoped ComplexOrder TensorProduct

namespace TauCeti.GNSMatrixTraceExample

variable (n : Type*) [Fintype n]

/-- The normalized trace $`tr_n` on $`M_n(\mathbb{C})`, as a positive linear functional. -/
noncomputable abbrev tr : CStarMatrix n n ℂ →ₚ[ℂ] ℂ :=
  (normalizedTrace (n := n)).toPositiveLinearMap

/-- The modular conjugation $`J [a] = [a^\star]` of the GNS space of the normalized trace. -/
noncomputable abbrev J : (tr n).GNS ≃ₗᵢ⋆[ℂ] (tr n).GNS :=
  gnsConj (tr n) (normalizedTrace_mul_comm (n := n))

variable {n} [DecidableEq n]

/-- *The tensor functional at a pair of matrix units.*
$`\mu(e_{ij} \otimes e_{ji}^{\mathrm{op}}) = \operatorname{tr}_n(e_{ij} e_{ji}) = 1/n`.
-/
theorem gnsTensorFunctional_matrixUnit (i j : n) :
    (tr n).gnsTensorFunctional
      (matrixUnit i j ⊗ₜ op (matrixUnit j i)) = (Fintype.card n : ℂ)⁻¹ := by
  simp [matrixUnit_mul_matrixUnit]

/-- The class of a matrix unit in the GNS space of the normalized trace is nonzero. -/
theorem toGNS_matrixUnit_ne_zero (i j : n) :
    (tr n).toGNS (matrixUnit i j) ≠ 0 := by
  have : Nonempty n := ⟨i⟩
  rw [Ne, toGNS_eq_zero_iff]
  simp [Fintype.card_ne_zero]

/-- *The right representation is right multiplication.*
$`\pi^{\mathrm{op}}(e_{ij}^{\mathrm{op}})[e_{ii}] = [e_{ij}]`. -/
theorem gnsRightNonUnitalStarAlgHom_matrixUnit (i j : n) :
    (tr n).gnsRightNonUnitalStarAlgHom normalizedTrace_mul_comm (op (matrixUnit i j))
      ((tr n).toGNS (matrixUnit i i)) = (tr n).toGNS (matrixUnit i j) := by
  rw [gnsRightNonUnitalStarAlgHom_apply_toGNS, matrixUnit_mul_matrixUnit]

/-- *$`J \pi(e_{ij}) J` kills $`[e_{ii}]`.* For $`i \ne j`,
$`J \pi(e_{ij}) J [e_{ii}] = [e_{ii} e_{ji}] = 0`. Contrast
{name}`gnsRightNonUnitalStarAlgHom_matrixUnit` and {name}`toGNS_matrixUnit_ne_zero`, which give
$`\pi^{\mathrm{op}}(e_{ij}^{\mathrm{op}})[e_{ii}] = [e_{ij}] \ne 0`. -/
theorem gnsConj_gnsNonUnitalStarAlgHom_gnsConj_toGNS_matrixUnit_eq_zero_of_ne {i j : n}
    (h : i ≠ j) :
    J n ((tr n).gnsNonUnitalStarAlgHom
      (matrixUnit i j) (J n ((tr n).toGNS (matrixUnit i i)))) = 0 := by
  rw [gnsConj_gnsNonUnitalStarAlgHom_gnsConj_toGNS, star_matrixUnit,
    matrixUnit_mul_matrixUnit_of_ne i i h, map_zero]

end TauCeti.GNSMatrixTraceExample
