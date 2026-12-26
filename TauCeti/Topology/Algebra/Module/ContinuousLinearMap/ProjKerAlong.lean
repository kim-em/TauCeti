/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection onto the kernel of a linear form along a vector

For a continuous linear form $`\mathcal{l}` on a topological vector space $`M` and a vector $`v`
with $`\mathcal{l} v \ne 0`, the space splits as $`\ker \mathcal{l} \oplus \mathbb{k} v`. The
projection onto $`\ker \mathcal{l}` along $`v` sends $`x` to
$`x - (\mathcal{l} x / \mathcal{l} v) \cdot v`. It is Mathlib's
{name}`ContinuousLinearMap.projKerOfRightInverse` for the right inverse
$`c \mapsto c \cdot (\mathcal{l} v)^{-1} \cdot v` of $`\mathcal{l}`.

## Main definitions

* {forward}`ContinuousLinearMap.projKerAlong`: the projection onto $`\ker \mathcal{l}` along $`v`.

## Main results

* {forward}`ContinuousLinearMap.rightInverse_toSpanSingleton_inv_smul`:
  $`c \mapsto c \cdot (\mathcal{l} v)^{-1} \cdot v` is a right inverse of $`\mathcal{l}`.
* {forward}`ContinuousLinearMap.coe_projKerAlong_apply`: the projection sends $`x` to
  $`x - (\mathcal{l} x / \mathcal{l} v) \cdot v`.
* {forward}`ContinuousLinearMap.projKerAlong_apply_self` and
  {forward}`ContinuousLinearMap.projKerAlong_apply_idem`: it kills $`v` and is the identity on
  $`\ker \mathcal{l}`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 M : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace M] [AddCommGroup M]
  [Module 𝕜 M] [ContinuousSMul 𝕜 M]

/-- For {lean}`ℓ v ≠ 0`, the map $`c \mapsto c \cdot (\mathcal{l} v)^{-1} \cdot v` is a right
inverse of the linear form {lean}`ℓ`. -/
theorem rightInverse_toSpanSingleton_inv_smul (ℓ : M →L[𝕜] 𝕜) {v : M} (hℓ : ℓ v ≠ 0) :
    Function.RightInverse (toSpanSingleton 𝕜 ((ℓ v)⁻¹ • v)) ℓ := fun c ↦ by
  simp [hℓ]

variable [IsTopologicalAddGroup M]

/-- The projection of {lean}`M` onto the kernel of a continuous linear form {lean}`ℓ` along a vector
{lean}`v` with {lean}`ℓ v ≠ 0`. -/
def projKerAlong (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) :
    M →L[𝕜] LinearMap.ker (ℓ : M →ₗ[𝕜] 𝕜) :=
  ℓ.projKerOfRightInverse _ (ℓ.rightInverse_toSpanSingleton_inv_smul hℓ)

@[simp]
theorem coe_projKerAlong_apply (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) (x : M) :
    (ℓ.projKerAlong v hℓ x : M) = x - (ℓ x / ℓ v) • v := by
  simp [projKerAlong, smul_smul, div_eq_mul_inv]

/-- The projection onto $`\ker \mathcal{l}` along {lean}`v` kills {lean}`v`. -/
@[simp]
theorem projKerAlong_apply_self (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0) :
    ℓ.projKerAlong v hℓ v = 0 := by
  ext1
  simp [hℓ]

/-- The projection onto $`\ker \mathcal{l}` along {lean}`v` is the identity on $`\ker \mathcal{l}`.
-/
@[simp]
theorem projKerAlong_apply_idem (ℓ : M →L[𝕜] 𝕜) (v : M) (hℓ : ℓ v ≠ 0)
    (y : LinearMap.ker (ℓ : M →ₗ[𝕜] 𝕜)) : ℓ.projKerAlong v hℓ y = y :=
  ℓ.projKerOfRightInverse_apply_idem _ _ y

end ContinuousLinearMap
