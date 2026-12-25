/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import scripts.DocRoles

set_option doc.verso true

/-!
# Densities that the singular part does not see

Let $`g` be a density with $`\operatorname{withDensity}(\mu, g) \ll \nu`: every $`\nu`-null set is
$`g \mu`-null. The singular part $`\operatorname{singularPart}(\mu, \nu)` lives on a $`\nu`-null
set, so it carries no $`g`-mass either
({forward}`MeasureTheory.Measure.withDensity_singularPart_eq_zero`).

The rest of this paragraph assumes that $`\mu` has a Lebesgue decomposition with respect to $`\nu`
($`\operatorname{HaveLebesgueDecomposition}(\mu, \nu)`, for instance when both are σ-finite);
without one, Mathlib's $`\operatorname{rnDeriv}(\mu, \nu)` and
$`\operatorname{singularPart}(\mu, \nu)` are both $`0`. For an almost everywhere measurable $`g` the
condition is then characterized: $`\operatorname{withDensity}(\mu, g) \ll \nu` exactly when $`g`
vanishes almost everywhere for the singular part
({forward}`MeasureTheory.Measure.withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero`), so
the condition passes from $`g` to any density vanishing wherever $`g` does. In the Lebesgue
decomposition
$`\operatorname{withDensity}(\nu, \operatorname{rnDeriv}(\mu, \nu)) + \operatorname{singularPart}(\mu, \nu) = \mu`,
only the absolutely continuous part then contributes to integrals of $`g`, and
$`\int \operatorname{rnDeriv}(\mu, \nu)(x) \, g(x) \, d\nu(x) = \int g(x) \, d\mu(x)`
({forward}`MeasureTheory.lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous`). This
generalises {name}`MeasureTheory.lintegral_rnDeriv_mul`, which asks $`\mu \ll \nu`, to the weaker
condition that every $`\nu`-null set is $`g \mu`-null.

For a function $`f` with values in a normed space, the condition on $`\lVert f \rVert_e` makes $`f`
vanish almost everywhere for the singular part
({forward}`MeasureTheory.Measure.ae_singularPart_eq_zero_of_withDensity_eNorm`), so $`f` is
integrable against it ({forward}`MeasureTheory.integrable_singularPart_of_withDensity_eNorm`) with
integral $`0` ({forward}`MeasureTheory.integral_singularPart_eq_zero`).

This is the form of the support condition of importance sampling: a proposal $`\nu` may miss part of
the target $`\mu`, as long as the integrand vanishes there.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ≥0∞}

namespace Measure

/-- If {lean}`μ.withDensity g ≪ ν`, the singular part of {lean}`μ` with respect to {lean}`ν` carries
no {lean}`g`-mass. -/
theorem withDensity_singularPart_eq_zero (h : μ.withDensity g ≪ ν) :
    (μ.singularPart ν).withDensity g = 0 := by
  refine eq_zero_of_absolutelyContinuous_of_mutuallySingular ?_
    (mutuallySingular_singularPart μ ν).withDensity
  refine AbsolutelyContinuous.trans (AbsolutelyContinuous.mk fun s hs hμs ↦ ?_) h
  rw [withDensity_apply _ hs] at hμs ⊢
  exact nonpos_iff_eq_zero.1
    ((lintegral_mono' (restrict_mono le_rfl (singularPart_le μ ν)) le_rfl).trans hμs.le)

/-- If {lean}`μ.withDensity g ≪ ν`, the integral of {lean}`g` against the singular part of {lean}`μ`
with respect to {lean}`ν` vanishes. -/
theorem lintegral_singularPart_eq_zero (h : μ.withDensity g ≪ ν) :
    ∫⁻ x, g x ∂μ.singularPart ν = 0 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_singularPart_eq_zero h, FunLike.coe_zero, Pi.zero_apply]

/-- If {lean}`μ.withDensity g ≪ ν` for an almost everywhere measurable {lean}`g`, then {lean}`g`
vanishes almost everywhere for the singular part of {lean}`μ` with respect to {lean}`ν`. -/
theorem ae_singularPart_eq_zero (hg : AEMeasurable g μ) (h : μ.withDensity g ≪ ν) :
    g =ᵐ[μ.singularPart ν] 0 :=
  (lintegral_eq_zero_iff' (hg.mono_measure (singularPart_le μ ν))).1
    (lintegral_singularPart_eq_zero h)

/-- When {lean}`μ` has a Lebesgue decomposition with respect to {lean}`ν`, for an almost everywhere
measurable {lean}`g`, the measure {lean}`μ.withDensity g` is absolutely continuous with respect to
{lean}`ν` exactly when {lean}`g` vanishes almost everywhere for the singular part of {lean}`μ` with
respect to {lean}`ν`. -/
theorem withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero
    [μ.HaveLebesgueDecomposition ν] (hg : AEMeasurable g μ) :
    μ.withDensity g ≪ ν ↔ g =ᵐ[μ.singularPart ν] 0 := by
  refine ⟨ae_singularPart_eq_zero hg, fun h ↦ ?_⟩
  have hμ : μ.withDensity g = (ν.withDensity (μ.rnDeriv ν)).withDensity g := by
    conv_lhs => rw [← rnDeriv_add_singularPart μ ν]
    rw [withDensity_add_measure, withDensity_congr_ae h, withDensity_zero, add_zero]
  rw [hμ]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

/-- If every {lean}`ν`-null set is $`\|f\| \mu`-null, then {lean}`f` vanishes almost everywhere for
the singular part of {lean}`μ` with respect to {lean}`ν`. -/
theorem ae_singularPart_eq_zero_of_withDensity_eNorm {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f (μ.singularPart ν))
    (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : f =ᵐ[μ.singularPart ν] 0 := by
  filter_upwards [(lintegral_eq_zero_iff' hf.eNorm).1 (lintegral_singularPart_eq_zero h)]
    with x hx
  simpa using hx

end Measure

open Measure

/-- If {lean}`μ` has a Lebesgue decomposition with respect to {lean}`ν` and every {lean}`ν`-null set
is $`g \mu`-null, for an almost everywhere measurable {lean}`g`, then integrating {lean}`g` against
{lean}`μ` is integrating {lean}`μ.rnDeriv ν * g` against {lean}`ν`. For $`\mu \ll \nu` this is
{name}`MeasureTheory.lintegral_rnDeriv_mul`. -/
theorem lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous [μ.HaveLebesgueDecomposition ν]
    (hg : AEMeasurable g μ) (h : μ.withDensity g ≪ ν) :
    ∫⁻ x, μ.rnDeriv ν x * g x ∂ν = ∫⁻ x, g x ∂μ := by
  conv_rhs => rw [← rnDeriv_add_singularPart μ ν]
  rw [lintegral_add_measure, lintegral_singularPart_eq_zero h, add_zero,
    lintegral_withDensity_eq_lintegral_mul₀' (μ := ν) (measurable_rnDeriv μ ν).aemeasurable
      (hg.mono_measure (withDensity_rnDeriv_le μ ν))]
  simp only [Pi.mul_apply]

/-- If every {lean}`ν`-null set is $`\|f\| \mu`-null, then {lean}`f` is integrable against the
singular part of {lean}`μ` with respect to {lean}`ν`. -/
theorem integrable_singularPart_of_withDensity_eNorm {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f (μ.singularPart ν))
    (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : Integrable f (μ.singularPart ν) :=
  (integrable_zero α E _).congr (ae_singularPart_eq_zero_of_withDensity_eNorm hf h).symm

/-- If every {lean}`ν`-null set is $`\|f\| \mu`-null, the integral of {lean}`f` against the singular
part of {lean}`μ` with respect to {lean}`ν` vanishes. -/
theorem integral_singularPart_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : ∫ x, f x ∂μ.singularPart ν = 0 := by
  by_cases hf : AEStronglyMeasurable f (μ.singularPart ν)
  · exact integral_eq_zero_of_ae (ae_singularPart_eq_zero_of_withDensity_eNorm hf h)
  · exact integral_non_aestronglyMeasurable hf

end MeasureTheory
