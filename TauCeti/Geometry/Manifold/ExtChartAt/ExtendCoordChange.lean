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
# The domain and regularity of a change of extended charts

Mathlib describes the source of the change of extended charts
$`\operatorname{extendCoordChange}_I(\varphi', \varphi)` as an image under the model,
$`I\big(\operatorname{source}(\varphi \circ \varphi'^{-1})\big)`
({name}`ModelWithCorners.extendCoordChange_source`). This file describes it on the
model-vector-space side, as the part of the target of $`\operatorname{extend}(\varphi', I)` that the
inverse extended chart maps into the source of $`\varphi`
({forward}`ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage`). This is the form in
which the overlap domain of two extended charts appears in coordinate expressions
$`f \circ \operatorname{extend}(\varphi', I)^{-1}`. This identification needs no smoothness or atlas
assumption.

On this domain, the change of extended charts
$`\operatorname{extend}(\varphi, I) \circ \operatorname{extend}(\varphi', I)^{-1}` maps into the
target of $`\operatorname{extend}(\varphi, I)`
({forward}`OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm`). For two charts of the $`C^n`
maximal atlas, it is $`C^n` there ({forward}`ModelWithCorners.contDiffOn_extend_comp_extend_symm`),
and for $`n \ne 0` its derivative is invertible, hence surjective, at interior points
({forward}`ModelWithCorners.isInvertible_fderiv_extend_comp_extend_symm`,
{forward}`ModelWithCorners.surjective_fderiv_extend_comp_extend_symm`). These are the hypotheses
under which change-of-variables results transport a class of functions read in the chart $`\varphi`
to the chart $`\varphi'`.
-/

public section

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M]

/-- The domain of the change of extended charts from {lean}`φ'` to {lean}`φ` is the part of the
target of {lean}`φ'.extend I` whose preimage lies in the source of {lean}`φ`. -/
theorem ModelWithCorners.extendCoordChange_source_eq_target_inter_preimage
    (I : ModelWithCorners 𝕜 E H) (φ' φ : OpenPartialHomeomorph M H) :
    (I.extendCoordChange φ' φ).source =
      (φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source := by
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    φ.extend_source]

/-- The change of extended charts {lean}`φ.extend I ∘ (φ'.extend I).symm` maps the part of the
target of {lean}`φ'.extend I` that corresponds to the source of {lean}`φ` into the target of
{lean}`φ.extend I`. -/
theorem OpenPartialHomeomorph.mapsTo_extend_comp_extend_symm (I : ModelWithCorners 𝕜 E H)
    (φ' φ : OpenPartialHomeomorph M H) :
    Set.MapsTo (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) (φ.extend I).target :=
  fun _ hy ↦ (φ.extend I).map_source (φ.extend_source (I := I) ▸ hy.2)

/-- The change of extended charts {lean}`φ.extend I ∘ (φ'.extend I).symm` between two charts of the
$`C^n` maximal atlas is $`C^n` on the part of the target of {lean}`φ'.extend I` that corresponds to
the source of {lean}`φ`. -/
theorem ModelWithCorners.contDiffOn_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    ContDiffOn 𝕜 n (φ.extend I ∘ (φ'.extend I).symm)
      ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source) := by
  have := I.contDiffOn_extendCoordChange hφ' hφ
  rwa [I.extendCoordChange_source_eq_target_inter_preimage φ' φ,
    ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at this

/-- For two charts of the $`C^n` maximal atlas with $`n \ne 0`, the derivative of the change of
extended charts {lean}`φ.extend I ∘ (φ'.extend I).symm` is invertible at every interior point of the
part of the target of {lean}`φ'.extend I` that corresponds to the source of {lean}`φ`. -/
theorem ModelWithCorners.isInvertible_fderiv_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w).IsInvertible := by
  have hsrc := I.extendCoordChange_source_eq_target_inter_preimage φ' φ
  have h := I.isInvertible_fderivWithin_extendCoordChange hn hφ' hφ (hsrc ▸ interior_subset hw)
  rwa [fderivWithin_of_mem_nhds (hsrc ▸ Filter.mem_of_superset (isOpen_interior.mem_nhds hw)
    interior_subset), ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at h

/-- For two charts of the $`C^n` maximal atlas with $`n \ne 0`, the derivative of the change of
extended charts {lean}`φ.extend I ∘ (φ'.extend I).symm` is surjective at every interior point of the
part of the target of {lean}`φ'.extend I` that corresponds to the source of {lean}`φ`. -/
theorem ModelWithCorners.surjective_fderiv_extend_comp_extend_symm [ChartedSpace H M]
    (I : ModelWithCorners 𝕜 E H) {n : WithTop ℕ∞} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    Function.Surjective (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w) :=
  (I.isInvertible_fderiv_extend_comp_extend_symm hn hφ' hφ hw).surjective
