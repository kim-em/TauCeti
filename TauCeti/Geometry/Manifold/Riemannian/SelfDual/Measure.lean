/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-dual energies against the Riemannian measure

On an oriented Riemannian manifold of dimension $`k + k`,
{module}`TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy` states its energy identities for
integrals of top forms $`\int_M f \operatorname{vol}`. This file restates the Chern–Weil identity
$`\int |\alpha|^2 = 2 \int |\alpha^+|^2 - \int_M \alpha \land \alpha` and its consequences for exact
forms against the Riemannian volume measure, through
{name}`TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm`.

## Main results

* {forward}`TauCeti.SmoothForm.integral_inner_self_eq_two_mul_sub`: *Chern–Weil against the
  Riemannian measure*, $`\int |\alpha|^2 = 2 \int |\alpha^+|^2 - \int_M \alpha \land \alpha` for a
  compactly supported smooth $`k`-form $`\alpha`. For the curvature of a connection on a line bundle
  over a closed four-manifold, $`\int_M \alpha \land \alpha` is a characteristic number, so the
  self-dual energy controls the whole energy.
* {forward}`TauCeti.SmoothForm.integral_inner_selfDualPart_eq_inner_antiSelfDualPart`,
  {forward}`TauCeti.SmoothForm.integral_inner_self_eq_two_mul_selfDualPart_of_mem_exactForms`: on a
  boundaryless manifold, a compactly supported exact form $`\beta` has
  $`\int |\beta^+|^2 = \int |\beta^-|^2`, hence $`\int |\beta|^2 = 2 \int |\beta^+|^2`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *Chern–Weil against the Riemannian measure.* On an oriented Riemannian manifold of dimension
$`k + k`, a compactly supported smooth {lean}`k`-form {lean}`α` has
$`\int |\alpha|^2 = 2 \int |\alpha^+|^2 - \int_M \alpha \land \alpha`, with the energies integrated
against the Riemannian volume measure. This combines
{name}`TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add` and
{name}`TauCeti.SmoothForm.integralTopForm_wedge_self`. -/
theorem integral_inner_self_eq_two_mul_sub (o : Manifold.Orientation I M (Fin (k + k)))
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) ∂riemannianVolume I M =
      2 * ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o α).val x)
        ((selfDualPart o α).val x) ∂riemannianVolume I M -
      integralTopForm o (RoughForm.wedge α.val α.val) := by
  have h₁ := integralTopForm_inner_self_smul_riemannianVolumeForm_eq_add o hα
  have h₂ := integralTopForm_wedge_self o hα
  rw [integralTopForm_inner_self_smul_riemannianVolumeForm o
      (selfDualPart_mem_compactlySupportedForms o hα),
    integralTopForm_inner_self_smul_riemannianVolumeForm o
      (antiSelfDualPart_mem_compactlySupportedForms o hα)] at h₁ h₂
  rw [integralTopForm_inner_self_smul_riemannianVolumeForm o hα] at h₁
  linarith

/-! ### Exact forms on a boundaryless manifold -/

section Exact

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- *The self-dual and anti-self-dual parts of an exact form have equal energy against the
Riemannian measure*: on an oriented boundaryless Riemannian manifold of dimension $`k + k`, a
compactly supported exact {lean}`k`-form {lean}`β` satisfies $`\int |\beta^+|^2 = \int |\beta^-|^2`.
This is {name}`TauCeti.SmoothForm.integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart`
against the Riemannian volume measure. -/
theorem integral_inner_selfDualPart_eq_inner_antiSelfDualPart
    (o : Manifold.Orientation I M (Fin (k + k))) {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) (hc : β ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o β).val x)
        ((selfDualPart o β).val x) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o β).val x)
        ((antiSelfDualPart o β).val x) ∂riemannianVolume I M := by
  have h := integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart o hβ hc
  rwa [integralTopForm_inner_self_smul_riemannianVolumeForm o
      (selfDualPart_mem_compactlySupportedForms o hc),
    integralTopForm_inner_self_smul_riemannianVolumeForm o
      (antiSelfDualPart_mem_compactlySupportedForms o hc)] at h

/-- *The energy of an exact form is twice its self-dual energy*: on an oriented boundaryless
Riemannian manifold of dimension $`k + k`, a compactly supported exact {lean}`k`-form {lean}`β`
satisfies $`\int |\beta|^2 = 2 \int |\beta^+|^2` against the Riemannian volume measure, since
$`\int_M \beta \land \beta = 0`. -/
theorem integral_inner_self_eq_two_mul_selfDualPart_of_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + k))) {β : SmoothForm I M ℝ k}
    (hβ : β ∈ exactForms I M k) (hc : β ∈ compactlySupportedForms I M k) :
    ∫ x, alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) ∂riemannianVolume I M =
      2 * ∫ x, alternatingFormInner (TangentSpace I x) k ((selfDualPart o β).val x)
        ((selfDualPart o β).val x) ∂riemannianVolume I M := by
  rw [integral_inner_self_eq_two_mul_sub o hc, integralTopForm_wedge_self o hc,
    integralTopForm_inner_selfDualPart_eq_inner_antiSelfDualPart o hβ hc, sub_self, sub_zero]

end Exact

end TauCeti.SmoothForm
