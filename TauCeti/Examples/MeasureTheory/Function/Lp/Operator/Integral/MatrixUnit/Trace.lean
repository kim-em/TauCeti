/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.Integral.MatrixUnit.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace formula for matrix units on a two-point space

On {lean}`Fin 2` with counting measure, the kernel $`1_{(i, j)}` is the matrix unit $`E_{ij}`
({name}`TauCeti.Examples.matrixUnitKernel`). These Checks test the conventions of the trace formula
$`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K_1(x, y) K_2(y, x)`
({name}`TauCeti.trace_integralOperatorL2_comp`) and of the adjoint kernel
({name}`TauCeti.adjointKernel`):

* $`\operatorname{Tr}(E_{01} E_{10}) = 1 = k_{E_{01}}(0, 1) k_{E_{10}}(1, 0)`
  ({forward}`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`);
* the adjoint kernel of $`E_{ij}` is the kernel $`1_{(j, i)}` of $`E_{ji}`
  ({forward}`TauCeti.Examples.adjointKernel_matrixUnitKernel`), and the Hilbert–Schmidt pairing
  $`\operatorname{Tr}(E_{01}^\dagger E_{10})` is $`0`
  ({forward}`TauCeti.Examples.trace_adjoint_integralOperatorL2_matrixUnitKernel_comp`): the bilinear
  pairing of the trace formula and the sesquilinear Hilbert–Schmidt pairing differ;
* for $`A = i E_{01}` the adjoint kernel is $`-i 1_{(1, 0)}`
  ({forward}`TauCeti.Examples.adjointKernel_I_smul_matrixUnitKernel`), and
  $`\operatorname{Tr}(A(E_{10})) = i`
  ({forward}`TauCeti.Examples.trace_integralOperatorL2_I_smul_matrixUnitKernel_comp`). This is
  $`\operatorname{Tr}(A E_{10}) = \langle k_{A^\dagger}, k_{E_{10}} \rangle` with
  $`k_{A^\dagger} = -i 1_{(1, 0)}`; an adjoint kernel without the conjugation, $`i 1_{(1, 0)}`,
  would give $`\langle i 1_{(1, 0)}, 1_{(1, 0)} \rangle = \overline{i} = -i` instead.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti.Examples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Check: the trace formula for matrix units.* $`\operatorname{Tr}(E_{01}(E_{10})) = 1`. -/
theorem trace_integralOperatorL2_matrixUnitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 1 0)).trace = 1 := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- *Check: the adjoint kernel of a matrix unit.* The conjugate transpose of $`1_{(i, j)}` is
$`1_{(j, i)}`, in $`L^p` for every exponent {lean}`p`. -/
theorem adjointKernel_matrixUnitKernel {p : ℝ≥0∞} (i j : Fin 2) :
    adjointKernel (matrixUnitKernel 𝕜 i j : Lp 𝕜 p _) = matrixUnitKernel 𝕜 j i := by
  refine Lp.ext (ae_iff_of_countable.2 fun z _ ↦ ?_)
  rw [ae_iff_of_countable.1 (coeFn_adjointKernel _) z (by simp)]
  by_cases h : z = (j, i) <;> simp [h, Prod.swap_eq_iff_eq_swap]

/-- *Check: the Hilbert–Schmidt pairing differs from the trace pairing.*
$`\operatorname{Tr}(E_{01}^\dagger E_{10}) = \langle 1_{(0, 1)}, 1_{(1, 0)} \rangle = 0`, while
$`\operatorname{Tr}(E_{01}(E_{10})) = 1`
({name}`TauCeti.Examples.trace_integralOperatorL2_matrixUnitKernel_comp`). -/
theorem trace_adjoint_integralOperatorL2_matrixUnitKernel_comp :
    (ContinuousLinearMap.adjoint
        (integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 0 1)) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel 𝕜 1 0)).trace = 0 := by
  rw [trace_adjoint_integralOperatorL2_comp, L2.inner_def, integral_fintype .of_finite]
  simp

/-- *Check: the adjoint kernel conjugates scalars.* For $`A = i E_{01}`, the conjugate transpose
kernel is $`-i 1_{(1, 0)}`; the general statement is {name}`TauCeti.adjointKernel_smul`. -/
theorem adjointKernel_I_smul_matrixUnitKernel :
    adjointKernel (Complex.I • (matrixUnitKernel ℂ 0 1 : Lp ℂ 2 _)) =
      -Complex.I • matrixUnitKernel ℂ 1 0 := by
  rw [adjointKernel_smul, adjointKernel_matrixUnitKernel, Complex.conj_I]

/-- *Check: the trace formula with a complex coefficient.* For $`A = i E_{01}`,
$`\operatorname{Tr}(A E_{10}) = i = k_A(0, 1) k_{E_{10}}(1, 0)`. -/
theorem trace_integralOperatorL2_I_smul_matrixUnitKernel_comp :
    (integralOperatorL2 Measure.count Measure.count (Complex.I • matrixUnitKernel ℂ 0 1) ∘L
      integralOperatorL2 Measure.count Measure.count (matrixUnitKernel ℂ 1 0)).trace =
      Complex.I := by
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton, Fintype.sum_prod_type, Fin.sum_univ_two]

end TauCeti.Examples
