/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.MeasureTheory.Function.Lp.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix unit kernels on a two-point space

On {lean}`Fin 2` with counting measure, the kernel $`1_{(i, j)}`
({forward}`TauCeti.Examples.matrixUnitKernel`) gives the matrix unit $`E_{ij}`. The Check
{forward}`TauCeti.Examples.inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel` tests the
convention of the matrix formula $`k_A(i, j) = \langle \delta_i, A \delta_j \rangle`
({name}`TauCeti.inner_countHilbertBasis_integralOperatorL2`): the kernel $`1_{(0, 1)}` has the
single nonzero matrix coefficient $`\langle \delta_0, T \delta_1 \rangle = 1`, so it gives
$`E_{01}`, with $`E_{01} \delta_1 = \delta_0`, not its transpose.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

variable (𝕜) in
/-- The matrix unit kernel $`1_{(i, j)}` on {lean}`Fin 2 × Fin 2` with counting measure, in $`L^p`
for any exponent {lean}`p`: for $`p = 2` the kernel of the matrix unit $`E_{ij}`, for $`p = \infty`
a Schur multiplier symbol. -/
def matrixUnitKernel (i j : Fin 2) :
    Lp 𝕜 p ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))) :=
  indicatorConstLp p (measurableSet_singleton (i, j)) (by simp) 1

/-- The matrix unit kernel $`1_{(i, j)}` is $`1` at $`(i, j)` and $`0` elsewhere. -/
@[simp]
theorem matrixUnitKernel_apply (i j : Fin 2) (z : Fin 2 × Fin 2) :
    (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) z = if z = (i, j) then 1 else 0 := by
  rw [matrixUnitKernel, ae_iff_of_countable.1 indicatorConstLp_coeFn z (by simp)]
  by_cases h : z = (i, j) <;> simp [h]

/-- The kernel $`c \cdot 1_{(i, j)}` is {lean}`c` at $`(i, j)` and $`0` elsewhere. -/
@[simp]
theorem smul_matrixUnitKernel_apply (c : 𝕜) (i j : Fin 2) (z : Fin 2 × Fin 2) :
    (c • (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _)) z = if z = (i, j) then c else 0 := by
  rw [ae_iff_of_countable.1 (Lp.coeFn_smul c (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _)) z (by simp),
    Pi.smul_apply, matrixUnitKernel_apply]
  split_ifs <;> simp

/-- The kernel $`1_{(i, j)}` is real: $`\operatorname{star}(1_{(i, j)}) = 1_{(i, j)}`. -/
@[simp]
theorem star_matrixUnitKernel (i j : Fin 2) :
    star (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) = matrixUnitKernel 𝕜 i j := by
  rw [matrixUnitKernel, star_indicatorConstLp, star_one]

/-- *Check: the matrix unit.* On {lean}`Fin 2` with counting measure, the kernel $`1_{(0, 1)}` has
the matrix coefficients $`\langle \delta_i, T \delta_j \rangle = 1` for $`(i, j) = (0, 1)` and $`0`
otherwise: it gives the matrix unit $`E_{01}` ($`E_{01} \delta_1 = \delta_0`), while the transposed
convention would give $`E_{10}`. -/
theorem inner_countHilbertBasis_integralOperatorL2_matrixUnitKernel (i j : Fin 2) :
    ⟪L2.countHilbertBasis 𝕜 (Fin 2) i,
        integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)
          (L2.countHilbertBasis 𝕜 (Fin 2) j)⟫_𝕜 =
      if (i, j) = (0, 1) then 1 else 0 := by
  rw [inner_countHilbertBasis_integralOperatorL2, matrixUnitKernel_apply]

end TauCeti.Examples
