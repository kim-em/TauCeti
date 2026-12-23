/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import TauCeti.LinearAlgebra.Trace.Coevaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimension bounds from solutions of the zigzag equation

Let $`E` and $`F` be inner product spaces, and let $`c`, a continuous $`\Bbbk`-linear map from
$`\Bbbk` to $`E \otimes F`, and $`e`, a continuous $`\Bbbk`-linear map from $`F \otimes E` to
$`\Bbbk`, satisfy the zigzag equation. Writing $`c(1) = \sum_i x_i \otimes y_i`, the zigzag equation
says that the identity of $`E` is the finite rank operator
$`x \mapsto \sum_i e(y_i \otimes x) \cdot x_i`, whose trace is $`\sum_i e(y_i \otimes x_i)`. Hence
the Hilbert dimension of $`E` is $`e` applied to the flip of $`c(1)`
({name}`LinearMap.finrank_eq_apply_comm_of_zigzag`). Since the flip is an isometry, the dimension of
$`E` is at most the product $`\|c\| \|e\|` of the operator norms.

## Main statements

* {forward}`ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag`: the dimension bound for
  continuous linear maps satisfying the zigzag equation.

## References

* R. Longo and J. E. Roberts, _A theory of dimension_, K-Theory 11 (1997), 103–159, §3.
-/

public section

open TensorProduct Module

/-- The Hilbert dimension of an inner product space {lean}`E` is at most $`\|c\| \|e\|` when
{lean}`c : 𝕜 →L[𝕜] E ⊗ F` and {lean}`e : F ⊗ E →L[𝕜] 𝕜` satisfy the zigzag equation
$`(E \triangleleft e) \circ \alpha \circ (c \triangleright E) = \rho^{-1} \circ \lambda`. -/
theorem ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (c : 𝕜 →L[𝕜] E ⊗[𝕜] F) (e : F ⊗[𝕜] E →L[𝕜] 𝕜)
    (h : ∀ x : E, TensorProduct.rid 𝕜 E
      (e.lTensor E (assocIsometry 𝕜 E F E (c.rTensor E (1 ⊗ₜ x)))) = x) :
    (finrank 𝕜 E : ℝ) ≤ ‖c‖ * ‖e‖ := by
  have hz : ∀ x : E, TensorProduct.rid 𝕜 E
      ((e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜).lTensor E (TensorProduct.assoc 𝕜 E F E (c 1 ⊗ₜ x))) = x := by
    simpa [ContinuousLinearMap.rTensor_tmul] using h
  have hdim := LinearMap.finrank_eq_apply_comm_of_zigzag (e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜) (c 1) hz
  calc (finrank 𝕜 E : ℝ) = ‖e (TensorProduct.comm 𝕜 E F (c 1))‖ := by
        rw [← RCLike.norm_natCast (K := 𝕜), hdim, coe_coe]
    _ ≤ ‖e‖ * ‖c 1‖ := by
        simpa using e.le_opNorm (TensorProduct.comm 𝕜 E F (c 1))
    _ ≤ ‖e‖ * ‖c‖ := by
        gcongr
        simpa using c.le_opNorm 1
    _ = ‖c‖ * ‖e‖ := mul_comm _ _
