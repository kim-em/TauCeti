/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gaussian covariance function

The Gaussian covariance $`\rho \exp (-(\|x\| / \alpha)^2)` ({forward}`TauCeti.gaussianCovariance`),
with amplitude $`\rho` and scale $`\alpha`, as a function on a normed space. Its Fourier transform
is
{name (scope := "TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform")}`TauCeti.fourier_gaussianCovariance`,
in {module -checked}`TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform`.

## Main declarations

* {forward}`TauCeti.gaussianCovariance`: the Gaussian covariance $`\rho \exp (-(\|x\| / \alpha)^2)`,
  with its value $`\rho` (the amplitude) at the origin, {forward}`TauCeti.gaussianCovariance_zero`.

## References

* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, Table 2, p. 863.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2024 (hal-02460214v2), Example 5.6.11, p. 281.
-/

public section

namespace TauCeti

variable {V : Type*}

/-- The *Gaussian covariance* $`\rho \exp (-(\|x\| / \alpha)^2)` with amplitude {lean}`ρ` and scale
{lean}`α`. -/
noncomputable def gaussianCovariance [Norm V] (ρ α : ℝ) (x : V) : ℂ :=
  ρ * Real.exp (-(‖x‖ / α) ^ 2)

/-- The Gaussian covariance is $`\rho \exp (-(\|x\| / \alpha)^2)`. -/
theorem gaussianCovariance_def [Norm V] (ρ α : ℝ) (x : V) :
    gaussianCovariance ρ α x = ρ * Real.exp (-(‖x‖ / α) ^ 2) :=
  (rfl)

/-- The Gaussian covariance at the origin is the amplitude {lean}`ρ`. -/
@[simp]
theorem gaussianCovariance_zero [SeminormedAddGroup V] (ρ α : ℝ) :
    gaussianCovariance ρ α (0 : V) = ρ := by
  simp [gaussianCovariance_def]

end TauCeti
