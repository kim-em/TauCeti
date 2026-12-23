/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant coefficients squaring to a complex scalar

For a constant coefficient $`A` on a complex Banach space with $`A^2 = \kappa^2` for a nonzero
complex number $`\kappa`, the propagator is
$`N(t, s) = \operatorname{cosh}((t - s)(\kappa)) + (\operatorname{sinh}((t - s)(\kappa)) / \kappa)(A)`
({forward}`TauCeti.propagator_const_eq_ccosh_add_csinh`). This is the complex form of
{name}`TauCeti.propagator_const_eq_cosh_add_sinh`, which takes $`\kappa` real; for imaginary
$`\kappa = i\lambda` it is the trigonometric form
$`\operatorname{cos}((t - s)\lambda) + (\operatorname{sin}((t - s)\lambda) / \lambda)(A)`. Both are
instances of {name}`TauCeti.propagator_const_eq_smul_one_add_smul`.
-/

public section

open Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- *Constant coefficients squaring to a complex scalar.* If $`A^2 = \kappa^2` with $`\kappa \ne 0`
complex, then
$`N(t, s) = \operatorname{cosh}((t - s)(\kappa)) + (\operatorname{sinh}((t - s)(\kappa)) / \kappa)(A)`
for the constant coefficient {lean}`A`. -/
theorem propagator_const_eq_ccosh_add_csinh {A : E →L[ℂ] E} {κ : ℂ} (hκ : κ ≠ 0)
    (hA : A * A = κ ^ 2 • 1) (t s : ℝ) :
    propagator (fun _ ↦ A) t s =
      cosh ((t - s : ℝ) * κ) • 1 + (sinh ((t - s : ℝ) * κ) / κ) • A := by
  have hlin (u : ℝ) : HasDerivAt (fun y : ℂ ↦ y * κ) κ (u : ℂ) := by
    simpa using (hasDerivAt_id (u : ℂ)).mul_const κ
  refine propagator_const_eq_smul_one_add_smul hA (f := fun u : ℝ ↦ cosh (u * κ))
    (g := fun u : ℝ ↦ sinh (u * κ) / κ) (fun u ↦ ?_) (fun u ↦ ?_) (by simp) (by simp) t s
  · -- `cosh' = κ sinh = κ² (sinh / κ)`
    convert ((hlin u).ccosh).comp_ofReal using 1
    field_simp
  · simpa [hκ] using ((hlin u).csinh.div_const κ).comp_ofReal

end TauCeti
