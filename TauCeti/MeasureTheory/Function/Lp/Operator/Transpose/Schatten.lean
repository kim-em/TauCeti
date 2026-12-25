/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Unitary
public import TauCeti.MeasureTheory.Function.Lp.Operator.Transpose.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Schatten gauges of the transpose

The transpose $`A^{\mathsf{T}} = J A^\dagger J` of a bounded operator $`A : L^2(\nu) \to L^2(\mu)`
({name}`ContinuousLinearMap.l2Transpose`) is the adjoint $`A^\dagger` sandwiched between two copies
of the conjugate-linear isometric involution {forward_lean}`J = starₗᵢ`. Conjugate-linear isometric
changes of coordinates preserve approximation numbers
({name}`ContinuousLinearMap.singularValue_comp_linearIsometryEquiv`), and so does the adjoint, so

$`a_n(A^T) = a_n(A)` for every $`n`

({forward}`ContinuousLinearMap.singularValue_l2Transpose`). Consequently $`\|A^T\|_p = \|A\|_p` for
every extended Schatten gauge, $`1 \le p \le \infty` ({forward}`TauCeti.schattenGauge_l2Transpose`),
and $`A^T` is compact exactly when $`A` is
({forward}`ContinuousLinearMap.isCompactOperator_l2Transpose_iff`). The transpose restricts to a
linear isometric equivalence of Schatten classes
$`S_p(L^2(\nu), L^2(\mu)) \simeq S_p(L^2(\mu), L^2(\nu))`
({forward}`TauCeti.SchattenClass.l2Transposeₗᵢ`). On the Hilbert–Schmidt class, for σ-finite $`\mu`
and $`\nu`, it flips kernels: $`k_{A^T} (y, x) = k_A (x, y)`
({forward}`TauCeti.SchattenClass.kernel_l2Transposeₗᵢ`).

The transpose is not a complete isometry: on $`2 \times 2` matrices it is isometric for the operator
norm, while its second amplification is not.

## References

* B. Simon, _Trace Ideals and Their Applications_, second edition, AMS, 2005, Chapter 2.
* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. *160* (2011), 71–116, for the transpose on Schatten
  classes (§1, Remark 1.3).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}

namespace ContinuousLinearMap

/-- *The transpose preserves approximation numbers*: $`a_n(A^T) = a_n(A)`. -/
@[simp]
theorem singularValue_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) (n : ℕ) :
    (l2Transpose A).singularValue n = A.singularValue n := by
  rw [l2Transpose_eq_comp_starₗᵢ, singularValue_comp_linearIsometryEquiv, singularValue_adjoint]

/-- An operator and its transpose have the same approximation-number sequence. -/
theorem sameSingularValues_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    SameSingularValues (l2Transpose A) A :=
  (sameSingularValues_iff _ _).2 (singularValue_l2Transpose A)

/-- *The transpose of a compact operator is compact*, and conversely. -/
@[simp]
theorem isCompactOperator_l2Transpose_iff {A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    IsCompactOperator (l2Transpose A) ↔ IsCompactOperator A := by
  rw [← TauCeti.schattenGauge_top_lt_top_iff, ← TauCeti.schattenGauge_top_lt_top_iff,
    TauCeti.schattenGauge_eq_of_sameSingularValues ∞ (sameSingularValues_l2Transpose A)]

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

/-- *The transpose preserves Schatten gauges*: $`\|A^T\|_p = \|A\|_p` for $`1 \le p \le \infty`. -/
@[simp]
theorem schattenGauge_l2Transpose (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    schattenGauge p (l2Transpose A) = schattenGauge p A :=
  schattenGauge_eq_of_sameSingularValues p (sameSingularValues_l2Transpose A)

/-- The transpose of an operator lies in $`S_p` exactly when the operator does. -/
theorem l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff
    (A : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :
    l2Transpose A ∈ (schattenOperatorGauge p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)).finiteSubmodule ↔
      A ∈ (schattenOperatorGauge p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)).finiteSubmodule := by
  simp only [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
    schattenGauge_l2Transpose]

namespace SchattenClass

variable {p}

variable (p μ ν) in
/-- *The transpose on a Schatten class*,
$`A \mapsto A^T : S_p(L^2(\nu), L^2(\mu)) \to S_p(L^2(\mu), L^2(\nu))`, as a linear isometric
equivalence. Its inverse is the transpose in the other direction
({forward}`TauCeti.SchattenClass.l2Transposeₗᵢ_symm_apply`). -/
def l2Transposeₗᵢ :
    SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) ≃ₗᵢ[𝕜] SchattenClass 𝕜 p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν) where
  toFun A := ⟨l2Transpose A.toContinuousLinearMap,
    (l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff p _).2 A.mem_finiteSubmodule⟩
  invFun B := ⟨l2Transpose B.toContinuousLinearMap,
    (l2Transpose_mem_finiteSubmodule_schattenOperatorGauge_iff p _).2 B.mem_finiteSubmodule⟩
  map_add' A B := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_add]
  map_smul' c A := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]
  left_inv A := OperatorGauge.Carrier.ext <| by simp
  right_inv B := OperatorGauge.Carrier.ext <| by simp
  norm_map' A := by
    simp [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply]

@[simp]
theorem toContinuousLinearMap_l2Transposeₗᵢ (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (l2Transposeₗᵢ p μ ν A).toContinuousLinearMap = l2Transpose A.toContinuousLinearMap :=
  (rfl)

/-- The transpose on Schatten classes is an involution: $`(A^T)^T = A`. -/
@[simp]
theorem l2Transposeₗᵢ_l2Transposeₗᵢ (A : SchattenClass 𝕜 p (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    l2Transposeₗᵢ p ν μ (l2Transposeₗᵢ p μ ν A) = A :=
  (l2Transposeₗᵢ p μ ν).symm_apply_apply A

/-- The inverse of the transpose on a Schatten class is the transpose in the other direction. -/
@[simp]
theorem l2Transposeₗᵢ_symm_apply (B : SchattenClass 𝕜 p (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)) :
    (l2Transposeₗᵢ p μ ν).symm B = l2Transposeₗᵢ p ν μ B :=
  (rfl)

/-- *The kernel of the transpose*: $`k_{A^T} (y, x) = k_A (x, y)` for a Hilbert–Schmidt
operator {lean}`A`. -/
@[simp]
theorem kernel_l2Transposeₗᵢ [SigmaFinite μ] [SigmaFinite ν]
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (l2Transposeₗᵢ 2 μ ν A) = swapKernel (kernel A) := by
  rw [kernel_eq_iff, ← l2Transpose_integralOperatorL2, integralOperatorL2_kernel,
    toContinuousLinearMap_l2Transposeₗᵢ]

end SchattenClass

end TauCeti
