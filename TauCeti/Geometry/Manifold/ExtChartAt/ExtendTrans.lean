/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts moved by a homeomorphism of the model vector space

For a boundaryless model $`I`, a chart $`c` read in the model vector space and then moved by a
homeomorphism $`\Psi` is again a chart, {forward}`OpenPartialHomeomorph.extendTrans`. When the
charts lie in the maximal atlas and $`\Psi` is smooth with smooth inverse, the transition maps
between such charts are smooth; such charts are recorded by
{forward}`OpenPartialHomeomorph.IsExtendTransChart`.

## Main results

* {forward}`OpenPartialHomeomorph.extendTrans` and
  {forward}`OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm`: charts read in the model vector
  space and moved by a homeomorphism, and their smooth transition maps.
* {forward}`OpenPartialHomeomorph.coe_extendTrans`,
  {forward}`OpenPartialHomeomorph.coe_extendTrans_symm`,
  {forward}`OpenPartialHomeomorph.extendTrans_target'` and
  {forward}`OpenPartialHomeomorph.toPartialEquiv_extendTrans_refl` relate them to
  {name}`OpenPartialHomeomorph.extend`.
* {forward}`OpenPartialHomeomorph.IsExtendTransChart`, with its characterisation
  {forward}`OpenPartialHomeomorph.isExtendTransChart_iff` and its intro lemma
  {forward}`OpenPartialHomeomorph.isExtendTransChart_extendTrans`.

The smoothness of these charts and of their inverses on the manifold is in
{module -checked}`TauCeti.Geometry.Manifold.ContMDiff.Atlas`.
-/

public section

open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

section ExtendTrans

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace F] [TopologicalSpace H]
  [TopologicalSpace M]

/-- A chart {lean}`c` of {lean}`M`, read in the vector space {lean}`E` of a boundaryless model
{lean}`I` and then moved to {lean}`F` by a homeomorphism {lean}`Ψ`. Its coordinates are
{lean}`Ψ ∘ c.extend I`. -/
noncomputable def extendTrans (c : OpenPartialHomeomorph M H) (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (Ψ : E ≃ₜ F) : OpenPartialHomeomorph M F :=
  (c.trans I.toHomeomorph.toOpenPartialHomeomorph).trans Ψ.toOpenPartialHomeomorph

variable (c : OpenPartialHomeomorph M H) (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  (Ψ : E ≃ₜ F)

/-- The source of {lean}`c.extendTrans I Ψ` is the source of {lean}`c`. -/
@[simp]
theorem extendTrans_source : (c.extendTrans I Ψ).source = c.source := by
  simp [extendTrans, mfld_simps]

/-- The target of {lean}`c.extendTrans I Ψ` is the target of {lean}`c`, read in {lean}`E` and moved
by {lean}`Ψ`. -/
@[simp]
theorem extendTrans_target :
    (c.extendTrans I Ψ).target = Ψ.symm ⁻¹' (I.symm ⁻¹' c.target) := by
  ext v
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply]

/-- The target of {lean}`c.extendTrans I Ψ` is the target of the extended chart {lean}`c.extend I`,
moved by {lean}`Ψ`. -/
theorem extendTrans_target' : (c.extendTrans I Ψ).target = Ψ.symm ⁻¹' (c.extend I).target := by
  rw [extendTrans_target, c.extend_target, I.range_eq_univ, Set.inter_univ]

/-- The chart {lean}`c.extendTrans I Ψ` reads a point through {lean}`c`, then {lean}`I`, then
{lean}`Ψ`. -/
@[simp]
theorem extendTrans_apply (w : M) : c.extendTrans I Ψ w = Ψ (I (c w)) := by
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_apply]

/-- The inverse of {lean}`c.extendTrans I Ψ` is the inverse of {lean}`Ψ`, then of {lean}`I`, then of
{lean}`c`. -/
@[simp]
theorem extendTrans_symm_apply (v : F) :
    (c.extendTrans I Ψ).symm v = c.symm (I.symm (Ψ.symm v)) := by
  simp [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply]

/-- The coordinates of {lean}`c.extendTrans I Ψ` are those of the extended chart {lean}`c.extend I`,
moved by {lean}`Ψ`. -/
theorem coe_extendTrans : ⇑(c.extendTrans I Ψ) = Ψ ∘ c.extend I := funext fun _ ↦ by simp

/-- The inverse of {lean}`c.extendTrans I Ψ` is the inverse of {lean}`Ψ`, then that of the extended
chart {lean}`c.extend I`. -/
theorem coe_extendTrans_symm : ⇑(c.extendTrans I Ψ).symm = (c.extend I).symm ∘ Ψ.symm :=
  funext fun _ ↦ by simp

/-- Moved by the identity, the chart {name}`OpenPartialHomeomorph.extendTrans` of {lean}`c` and
{lean}`I` is the extended chart {lean}`c.extend I`. -/
theorem toPartialEquiv_extendTrans_refl :
    (c.extendTrans I (Homeomorph.refl E)).toPartialEquiv = c.extend I :=
  PartialEquiv.ext (fun w ↦ by simp) (fun v ↦ by simp) (by simp)

/-- Moved by the identity, the coordinates of the chart {name}`OpenPartialHomeomorph.extendTrans` of
{lean}`c` and {lean}`I` are those of the extended chart {lean}`c.extend I`. -/
theorem coe_extendTrans_refl : ⇑(c.extendTrans I (Homeomorph.refl E)) = c.extend I :=
  congrArg (⇑) (c.toPartialEquiv_extendTrans_refl I)

/-- Moved by the identity, the inverse of the chart {name}`OpenPartialHomeomorph.extendTrans` of
{lean}`c` and {lean}`I` is that of {lean}`c.extend I`. -/
theorem coe_extendTrans_refl_symm :
    ⇑(c.extendTrans I (Homeomorph.refl E)).symm = (c.extend I).symm :=
  congrArg (fun e : PartialEquiv M E ↦ ⇑e.symm) (c.toPartialEquiv_extendTrans_refl I)

/-- A chart with values in a normed space, read in its own self model and moved by the identity,
is the chart itself. -/
@[simp]
theorem extendTrans_modelWithCornersSelf_refl (e : OpenPartialHomeomorph M E) :
    e.extendTrans 𝓘(𝕜, E) (Homeomorph.refl E) = e :=
  OpenPartialHomeomorph.ext _ _ (fun _ ↦ by simp) (fun _ ↦ by simp) (extendTrans_source _ _ _)

end ExtendTrans

section IsExtendTransChart

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The transition map between maximal-atlas charts {lean}`c₁`, {lean}`c₂` moved by {lean}`Ψ₁`,
{lean}`Ψ₂` is $`C^m` when {lean}`Ψ₁.symm` is $`C^m` on the target of {lean}`c₁.extendTrans I Ψ₁` and
{lean}`Ψ₂` on that of {lean}`c₂.extend I`. -/
theorem contDiffOn_extendTrans_comp_symm (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] {m : ℕ∞ω}
    {c₁ c₂ : OpenPartialHomeomorph M H} (hc₁ : c₁ ∈ IsManifold.maximalAtlas I m M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas I m M) {Ψ₁ Ψ₂ : E ≃ₜ F}
    (hΨ₁ : ContDiffOn 𝕜 m Ψ₁.symm (c₁.extendTrans I Ψ₁).target)
    (hΨ₂ : ContDiffOn 𝕜 m Ψ₂ (c₂.extend I).target) :
    ContDiffOn 𝕜 m (c₂.extendTrans I Ψ₂ ∘ (c₁.extendTrans I Ψ₁).symm)
      ((c₁.extendTrans I Ψ₁).symm ≫ₕ c₂.extendTrans I Ψ₂).source := by
  have hmaps : Set.MapsTo Ψ₁.symm ((c₁.extendTrans I Ψ₁).symm ≫ₕ c₂.extendTrans I Ψ₂).source
      (I.extendCoordChange c₁ c₂).source := by
    intro v hv
    simp only [extendTrans, mfld_simps, ModelWithCorners.toHomeomorph_symm_apply] at hv ⊢
    exact ⟨⟨by simp [I.range_eq_univ], hv.1⟩, hv.2⟩
  refine (hΨ₂.comp ((I.contDiffOn_extendCoordChange hc₁ hc₂).comp (hΨ₁.mono Set.inter_subset_left)
    hmaps) fun _ hv ↦ ((I.extendCoordChange c₁ c₂).map_source (hmaps hv)).1).congr fun v _ ↦ ?_
  simp [mfld_simps]

/-- {lean}`e` is a chart
{lean}`fun (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F) => c.extendTrans I Ψ`: a chart $`c` of
{lean}`M` from its maximal atlas for $`C^m`, read in the model vector space {lean}`E` and moved to
{lean}`F` by a $`C^m` homeomorphism $`\Psi` with $`C^m` inverse. The transition maps between such
charts are $`C^m` ({name}`OpenPartialHomeomorph.contDiffOn_extendTrans_comp_symm`). -/
def IsExtendTransChart (e : OpenPartialHomeomorph M F) (I : ModelWithCorners 𝕜 E H)
    [I.Boundaryless] (m : ℕ∞ω) : Prop :=
  ∃ (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F),
    c ∈ IsManifold.maximalAtlas I m M ∧ ContDiff 𝕜 m Ψ ∧ ContDiff 𝕜 m Ψ.symm ∧
      e = c.extendTrans I Ψ

variable {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {m : ℕ∞ω}

/-- Characterisation of {name}`OpenPartialHomeomorph.IsExtendTransChart`: {lean}`e` is
{lean}`fun (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F) => c.extendTrans I Ψ` for a chart $`c` from
the maximal atlas for $`C^m` and a $`C^m` homeomorphism $`\Psi` with $`C^m` inverse. -/
theorem isExtendTransChart_iff {e : OpenPartialHomeomorph M F} :
    e.IsExtendTransChart I m ↔ ∃ (c : OpenPartialHomeomorph M H) (Ψ : E ≃ₜ F),
      c ∈ IsManifold.maximalAtlas I m M ∧ ContDiff 𝕜 m Ψ ∧ ContDiff 𝕜 m Ψ.symm ∧
        e = c.extendTrans I Ψ :=
  Iff.rfl

/-- A chart {lean}`c` from the maximal atlas for $`C^m`, moved by a $`C^m` homeomorphism {lean}`Ψ`
with $`C^m` inverse, satisfies {name}`OpenPartialHomeomorph.IsExtendTransChart`. -/
theorem isExtendTransChart_extendTrans {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I m M) {Ψ : E ≃ₜ F} (hΨ : ContDiff 𝕜 m Ψ)
    (hΨ' : ContDiff 𝕜 m Ψ.symm) : (c.extendTrans I Ψ).IsExtendTransChart I m :=
  ⟨c, Ψ, hc, hΨ, hΨ', rfl⟩

end IsExtendTransChart

end OpenPartialHomeomorph
