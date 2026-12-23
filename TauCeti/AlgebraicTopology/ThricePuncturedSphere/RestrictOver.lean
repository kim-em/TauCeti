/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting a map to the Riemann sphere over the thrice-punctured sphere

A map {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`(f : Z → OnePoint ℂ)`, such as a Belyi
map or the projection of a topological branched cover, restricts to the points of $`Z` lying over
the thrice-punctured sphere: the complement of the fibres over $`0`, $`1` and $`\infty`. Read
through the open embedding {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`toOnePoint`, this
restriction is a map to {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`ThricePuncturedSphere`.
It is a covering map whenever $`f` is one away from the marked points, and its fibres are the fibres
of $`f`.

## Main declarations

* {forward}`TauCeti.ThricePuncturedSphere.restrictOver`: the restriction of $`f` over the
  thrice-punctured sphere.
* {forward}`TauCeti.ThricePuncturedSphere.isCoveringMap_restrictOver`: it is a covering map when
  $`f` is a covering map away from the marked points.
* {forward}`TauCeti.ThricePuncturedSphere.image_val_restrictOver_preimage_singleton`,
  {forward}`TauCeti.ThricePuncturedSphere.ncard_restrictOver_preimage_singleton`: its fibres are the
  fibres of $`f`.
-/

public noncomputable section

open Set Topology

namespace TauCeti

namespace ThricePuncturedSphere

variable {Z : Type*} (f : Z → OnePoint ℂ)

/-- The map {lean}`f` restricted to the complement of the fibres over $`0`, $`1` and $`\infty`,
viewed as a map to {name}`ThricePuncturedSphere` through {name}`toOnePoint`. -/
def restrictOver : f ⁻¹' range toOnePoint → ThricePuncturedSphere :=
  isOpenEmbedding_toOnePoint.isEmbedding.toHomeomorph.symm ∘ (range toOnePoint).restrictPreimage f

/-- The restriction of {lean}`f` agrees with {lean}`f`, read in the Riemann sphere. -/
@[simp]
theorem coe_restrictOver_apply (x : f ⁻¹' range toOnePoint) :
    (((restrictOver f x : ThricePuncturedSphere) : ℂ) : OnePoint ℂ) = f x := by
  have h : isOpenEmbedding_toOnePoint.isEmbedding.toHomeomorph (restrictOver f x) =
      (range toOnePoint).restrictPreimage f x :=
    Homeomorph.apply_symm_apply _ _
  simpa using congrArg Subtype.val h

/-- If {lean}`f` is a covering map away from $`0`, $`1` and $`\infty`, its restriction over the
thrice-punctured sphere is a covering map. -/
theorem isCoveringMap_restrictOver [TopologicalSpace Z] {f : Z → OnePoint ℂ}
    (hf : IsCoveringMapOn f markedᶜ) : IsCoveringMap (restrictOver f) := by
  rw [← range_toOnePoint] at hf
  exact hf.isCoveringMap_restrictPreimage.homeomorph_comp _

/-- The points over {lean}`z` of the restriction of {lean}`f` are the points of the fibre of
{lean}`f` over {lean}`z`. -/
theorem image_val_restrictOver_preimage_singleton (z : ThricePuncturedSphere) :
    (Subtype.val : f ⁻¹' range toOnePoint → Z) '' (restrictOver f ⁻¹' {z}) =
      f ⁻¹' {toOnePoint z} := by
  simp only [restrictOver, preimage_comp, Homeomorph.preimage_symm, image_singleton,
    Set.image_val_preimage_restrictPreimage]
  rw [Topology.IsEmbedding.toHomeomorph_apply_coe]

/-- The fibre of the restriction of {lean}`f` over {lean}`z` is finite when the fibre of {lean}`f`
over {lean}`z` is. -/
theorem finite_restrictOver_preimage_singleton {z : ThricePuncturedSphere}
    (h : (f ⁻¹' {toOnePoint z}).Finite) : (restrictOver f ⁻¹' {z}).Finite :=
  (finite_image_iff Subtype.val_injective.injOn).1 <|
    image_val_restrictOver_preimage_singleton f z ▸ h

/-- The fibre of the restriction of {lean}`f` over {lean}`z` has as many points as the fibre of
{lean}`f`. -/
theorem ncard_restrictOver_preimage_singleton (z : ThricePuncturedSphere) :
    (restrictOver f ⁻¹' {z}).ncard = (f ⁻¹' {toOnePoint z}).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective,
    image_val_restrictOver_preimage_singleton]

end ThricePuncturedSphere

end TauCeti
