/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpectralSteepestDescent.Descent

set_option doc.verso true

/-!
# Checks for spectral steepest descent

For a linear map $`G` from $`E` to $`F` (over $`\mathbb{R}`), the linear function
$`Z \mapsto \langle G, Z\rangle`, given by {name}`LinearMap.traceInner` applied to $`G` and $`Z` on
continuous $`\mathbb{R}`-linear maps from $`E` to $`F` has gradient $`G` for the trace pairing at
every point. Its derivative is constant, so the Lipschitz hypothesis of the descent bounds holds
with $`L = 0`.

* The norm of its derivative is $`\|G\|_1`, as {name}`TauCeti.norm_fderiv_eq_nuclear` predicts.
* Along the polar factor it decreases by exactly $`\eta \|G\|_1`, so the bound of
  {name}`TauCeti.spectral_descent_polarFactor` with $`L = 0` is an equality.
-/

public section

open TauCeti TauCeti.UnitarilyInvariantSeminorm

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative of `Z ↦ ⟪G, Z⟫` has norm `‖G‖₁` at every point. -/
example (G : E →ₗ[ℝ] F) (W : E →L[ℝ] F) :
    ‖fderiv ℝ (fun Z : E →L[ℝ] F ↦ LinearMap.traceInner G (Z : E →ₗ[ℝ] F)) W‖ =
      nuclear ℝ E F G := by
  let ℓ : (E →L[ℝ] F) →ₗ[ℝ] ℝ := LinearMap.trace ℝ E ∘ₗ
    LinearMap.llcomp ℝ E F E (LinearMap.adjoint G) ∘ₗ ContinuousLinearMap.coeLM ℝ
  have h : (fun Z : E →L[ℝ] F ↦ LinearMap.traceInner G (Z : E →ₗ[ℝ] F)) =
      LinearMap.toContinuousLinearMap ℓ := by
    ext Z
    simp [ℓ, LinearMap.traceInner_def, LinearMap.llcomp_apply']
  exact norm_fderiv_eq_nuclear fun Z ↦ by rw [h, ContinuousLinearMap.fderiv, ← h]

/-- A step of size `η` along the polar factor decreases `Z ↦ ⟪G, Z⟫` by exactly `η ‖G‖₁`. -/
example (G : E →ₗ[ℝ] F) (W : E →L[ℝ] F) (η : ℝ) :
    LinearMap.traceInner G
        ((W - η • LinearMap.toContinuousLinearMap G.polarFactor : E →L[ℝ] F) : E →ₗ[ℝ] F) =
      LinearMap.traceInner G (W : E →ₗ[ℝ] F) - η * nuclear ℝ E F G := by
  simpa using G.traceInner_smul_right G.polarFactor η
