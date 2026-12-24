/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of the theta constants at the cusp $`i\infty`

As $`im \tau \to \infty`, uniformly in $`re \tau`, the theta constants $`\theta_3(0|\tau)` and
$`\theta_4(0|\tau)` tend to $`1`. The limit of $`\theta_3(0|\tau)` is that of Mathlib's
{forward_lean}`jacobiTheta τ`, and the limit of $`\theta_4(0|\tau)` follows from
$`\theta_4(0|\tau) = \theta_3(0|\tau + 1)`.

## Main results

* {forward}`TauCeti.tendsto_jacobiThetaThree_zero_comap_im_atTop`: $`\theta_3(0|\tau) \to 1` as
  $`im \tau \to \infty`.
* {forward}`TauCeti.tendsto_jacobiThetaFour_zero_comap_im_atTop`: $`\theta_4(0|\tau) \to 1` as
  $`im \tau \to \infty`.
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- $`\theta_3(0|\tau) \to 1` as $`im \tau \to \infty`. -/
theorem tendsto_jacobiThetaThree_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaThree 0 τ) (comap im atTop) (𝓝 1) :=
  tendsto_jacobiTheta_comap_im_atTop.congr fun τ ↦ (jacobiThetaThree_zero τ).symm

/-- $`\theta_4(0|\tau) \to 1` as $`im \tau \to \infty`. -/
theorem tendsto_jacobiThetaFour_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaFour 0 τ) (comap im atTop) (𝓝 1) := by
  have h : Tendsto (· + 1 : ℂ → ℂ) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_comap)
  simpa [Function.comp_def, jacobiThetaThree_add_one] using
    tendsto_jacobiThetaThree_zero_comap_im_atTop.comp h

end TauCeti
