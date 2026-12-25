/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SpecialLinearTwo
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Algebra.Group.Cocompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measure on $`\operatorname{PSL}(2, \mathbb{R})`

The projective special linear group
$`\operatorname{PSL}(2, \mathbb{R}) = \operatorname{SL}(2, \mathbb{R}) / \{\pm 1\}` carries the
quotient σ-algebra, which is its Borel σ-algebra
({name}`Matrix.ProjectiveSpecialLinearGroup.instBorelSpace`). The centre $`\{\pm 1\}` of
$`\operatorname{SL}(2, \mathbb{R})` is finite and hence compact, so the projection
$`\operatorname{SL}(2, \mathbb{R}) \to \operatorname{PSL}(2, \mathbb{R})` is proper and carries the
Haar measure of $`\operatorname{SL}(2, \mathbb{R})`
({name}`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`) to a Haar measure on
$`\operatorname{PSL}(2, \mathbb{R})`. This file takes that push-forward as the Haar measure of
$`\operatorname{PSL}(2, \mathbb{R})`. The orbit map $`g \mapsto g \cdot i` of
$`\operatorname{SL}(2, \mathbb{R})` factors through $`\operatorname{PSL}(2, \mathbb{R})`, so this
normalization makes the orbit map of $`\operatorname{PSL}(2, \mathbb{R})` push its Haar measure
forward to the hyperbolic area $`dx dy / y^2` of $`\mathbb{H}`.

## Main definitions

* {forward}`Matrix.ProjectiveSpecialLinearGroup.instMeasureSpacePSL2R`: the Haar measure on
  $`\operatorname{PSL}(2, \mathbb{R})`, the push-forward of the Haar measure of
  $`\operatorname{SL}(2, \mathbb{R})`.

## Main results

* {forward}`Matrix.ProjectiveSpecialLinearGroup.instIsHaarMeasurePSL2R`: the measure is a left Haar
  measure.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.measurePreserving_smul_I`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.volume_preimage_smul_I`: the orbit map
  $`g \mapsto g \cdot i` pushes the Haar measure forward to the hyperbolic area of $`\mathbb{H}`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

noncomputable section

open MeasureTheory Measure Set UpperHalfPlane
open UpperHalfPlane (I)
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- *The Haar measure of $`\operatorname{PSL}(2, \mathbb{R})`*: the push-forward of the Haar measure
of $`\operatorname{SL}(2, \mathbb{R})` along the projection, normalized so that the orbit map
$`g \mapsto g \cdot i` pushes it forward to the hyperbolic area of $`\mathbb{H}`
({forward}`Matrix.ProjectiveSpecialLinearGroup.volume_preimage_smul_I`). -/
instance instMeasureSpacePSL2R : MeasureSpace PSL(2, ℝ) where
  volume := (volume : Measure SL(2, ℝ)).map QuotientGroup.mk

/-- The Haar measure of $`\operatorname{PSL}(2, \mathbb{R})` is the push-forward of the Haar measure
of $`\operatorname{SL}(2, \mathbb{R})`. -/
theorem volume_psl2r_eq :
    (volume : Measure PSL(2, ℝ)) = (volume : Measure SL(2, ℝ)).map QuotientGroup.mk :=
  rfl

/-- The measure of $`\operatorname{PSL}(2, \mathbb{R})` is a left Haar measure: the projection is
proper since the centre of $`\operatorname{SL}(2, \mathbb{R})` is compact. -/
instance instIsHaarMeasurePSL2R : (volume : Measure PSL(2, ℝ)).IsHaarMeasure :=
  isHaarMeasure_map _ (QuotientGroup.mk' _) QuotientGroup.continuous_mk QuotientGroup.mk_surjective
    (isProperMap_iff_tendsto_cocompact.mp
      (QuotientGroup.isProperMap_mk_of_isCompact SpecialLinearGroup.isCompact_center)).2

/-- An orbit map of $`\operatorname{PSL}(2, \mathbb{R})` on $`\mathbb{H}` lifts along the projection
to the orbit map of $`\operatorname{SL}(2, \mathbb{R})`. -/
private theorem smul_comp_mk (τ : ℍ) :
    (fun g : PSL(2, ℝ) ↦ g • τ) ∘ QuotientGroup.mk = fun g : SL(2, ℝ) ↦ g • τ :=
  funext fun g ↦ pslMk_smul g τ

/-- The orbit map $`g \mapsto g \cdot i` is measure preserving from the Haar measure of
$`\operatorname{PSL}(2, \mathbb{R})` to the hyperbolic area of $`\mathbb{H}`: it lifts to the orbit
map of $`\operatorname{SL}(2, \mathbb{R})`. -/
theorem measurePreserving_smul_I :
    MeasurePreserving (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) volume volume := by
  have hm : Measurable fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I := measurable_from_quotient.2 <| by
    rw [smul_comp_mk]
    exact SpecialLinearGroup.measurePreserving_smul_I.measurable
  refine ⟨hm, ?_⟩
  rw [volume_psl2r_eq, Measure.map_map hm QuotientGroup.measurable_coe, smul_comp_mk]
  exact SpecialLinearGroup.measurePreserving_smul_I.map_eq

/-- *The orbit map $`g \mapsto g \cdot i` of $`\operatorname{PSL}(2, \mathbb{R})` is measure
preserving.* The Haar measure of the preimage in $`\operatorname{PSL}(2, \mathbb{R})` of any set
$`E \subseteq \mathbb{H}` is the hyperbolic area of {lean}`E`. -/
theorem volume_preimage_smul_I (E : Set ℍ) :
    volume ((· • UpperHalfPlane.I) ⁻¹' E : Set PSL(2, ℝ)) = volume E := by
  refine le_antisymm ?_ ?_
  · have := le_map_apply (μ := volume) measurePreserving_smul_I.measurable.aemeasurable E
    rwa [measurePreserving_smul_I.map_eq] at this
  · have := le_map_apply (μ := (volume : Measure SL(2, ℝ)))
      QuotientGroup.measurable_coe.aemeasurable ((· • UpperHalfPlane.I) ⁻¹' E : Set PSL(2, ℝ))
    rwa [← preimage_comp, smul_comp_mk, SpecialLinearGroup.volume_preimage_smul_I,
      ← volume_psl2r_eq] at this

end Matrix.ProjectiveSpecialLinearGroup
