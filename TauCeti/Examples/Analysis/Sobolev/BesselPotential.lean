/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Gaussian
import TauCeti.Analysis.SpecialFunctions.Gaussian.DerivNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`2\pi` witness for $`H^{1,2}(\mathbb{R})`

For the Gaussian $`g(x) = \exp(-\pi x^2)`, whose Fourier transform is itself, Mathlib's
Bessel-potential norm and the weak-derivative norm differ by the factor $`(2\pi)^2` on the
derivative term:

* $`\|g\|^2_{H^{1,2}} = \frac{1 + 1 / (4\pi)}{\sqrt{2}}`
  ({forward}`TauCeti.Examples.BesselPotential.norm_toBesselPotentialSpaceCLM_one_gaussian_pi_sq`);
* $`\|g\|^2_{L^2} + \|g'\|^2_{L^2} = \frac{1 + \pi}{\sqrt{2}}`
  ({forward}`TauCeti.Examples.BesselPotential.norm_toLp_gaussian_pi_sq_add_norm_toLp_lineDerivOp_sq`).

Both are the case $`b = \pi` of the computations for $`\exp(-b x^2)`, $`0 < \operatorname{Re} b`:
{name}`TauCeti.norm_toBesselPotentialSpaceCLM_one_gaussian_sq` and
{name}`TauCeti.norm_toLp_gaussian_sq_add_norm_toLp_lineDerivOp_one_gaussian_sq`.
-/

public section

open scoped SchwartzMap BesselPotentialSpace LineDeriv Real

namespace TauCeti.Examples.BesselPotential

/-- The Gaussian $`\exp(-\pi x^2)` on $`\mathbb{R}` has
$`\|g\|^2_{H^{1,2}} = \frac{1 + 1 / (4\pi)}{\sqrt{2}}`. -/
theorem norm_toBesselPotentialSpaceCLM_one_gaussian_pi_sq :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (1 : ℝ) 2
        (SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos)‖ ^ 2 =
      (1 + (4 * π)⁻¹) / √2 := by
  rw [norm_toBesselPotentialSpaceCLM_one_gaussian_sq, Complex.ofReal_re,
    div_mul_cancel_right₀ Real.pi_ne_zero, Real.sqrt_inv, Complex.norm_of_nonneg Real.pi_pos.le]
  field_simp

/-- The Gaussian $`\exp(-\pi x^2)` on $`\mathbb{R}` has
$`\|g\|^2_{L^2} + \|g'\|^2_{L^2} = \frac{1 + \pi}{\sqrt{2}}`. -/
theorem norm_toLp_gaussian_pi_sq_add_norm_toLp_lineDerivOp_sq :
    ‖(SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ)) Real.pi_pos).toLp 2‖ ^ 2 +
        ‖(∂_{(1 : ℝ)} (SchwartzMap.gaussian (V := ℝ) (b := (π : ℂ))
          Real.pi_pos : 𝓢(ℝ, ℂ))).toLp 2‖ ^ 2 =
      (1 + π) / √2 := by
  rw [norm_toLp_gaussian_sq_add_norm_toLp_lineDerivOp_one_gaussian_sq, Complex.ofReal_re,
    div_mul_cancel_right₀ Real.pi_ne_zero, Real.sqrt_inv, Complex.norm_of_nonneg Real.pi_pos.le]
  field_simp

end TauCeti.Examples.BesselPotential
