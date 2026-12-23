/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Yudovich
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Radial
import scripts.DocRoles

set_option doc.verso true

/-!
# Radial Yudovich solutions

A radial vorticity $`\omega_0 \in L^1 \cap L^{\infty}` on an oriented Euclidean plane is a
stationary Yudovich solution of the two-dimensional Euler equations
({forward}`Orientation.isYudovichSolution_const_of_radial`): its velocity turns every circle about
the origin rigidly, so the flow preserves $`\omega_0`.
-/

public section

open MeasureTheory

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω₀ : E → ℝ} {M : ℝ}

/-- *Check: radial vorticities are stationary.* A radial vorticity {lean}`ω₀`, bounded and
integrable, is a stationary Yudovich solution on every $`[a, b)`, $`\omega t = \omega_0`. Its flow
turns the circle of radius $`r` about the origin rigidly, at the angular velocity
$`(1 / (2\pi r^2)) \int_{\|y\| \le r} \omega_0`
({name}`Orientation.isFlowOn_convolution_biotSavartKernel_rotation`). -/
theorem isYudovichSolution_const_of_radial (hω : ∀ y z : E, ‖y‖ = ‖z‖ → ω₀ y = ω₀ z)
    (hω₀ : Integrable ω₀) (hM : ∀ᵐ y, ‖ω₀ y‖ ≤ M) (a b : ℝ) :
    o.IsYudovichSolution ω₀ (fun _ ↦ ω₀) a b :=
  o.isYudovichSolution_of_isFlowOn (A := ∫ y, ‖ω₀ y‖) hω₀.aestronglyMeasurable.comp_snd
    (fun _ _ ↦ hω₀) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hM) (fun _ ↦ continuousOn_const)
    (o.isFlowOn_convolution_biotSavartKernel_rotation hω
      (o.convolutionExistsAt_biotSavartKernel hω₀ hM) a b)
    fun _ _ x ↦ hω _ _ ((o.rotation _).norm_map x)

end Orientation
