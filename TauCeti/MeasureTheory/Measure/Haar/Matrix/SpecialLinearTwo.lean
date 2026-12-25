/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.Splitting
public import TauCeti.MeasureTheory.Constructions.BorelSpace.SpecialLinearGroup
public import TauCeti.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measure on $`\operatorname{SL}(2, \mathbb{R})`

The group $`\operatorname{SL}(2, \mathbb{R})` acts transitively on the upper half-plane
$`\mathbb{H}`, and the stabilizer $`K` of $`i` is compact (it is $`\operatorname{SO}(2)`). Mathlib's
continuous section {name}`UpperHalfPlane.toSL2R` of the orbit map $`g \mapsto g \cdot i` splits
$`\operatorname{SL}(2, \mathbb{R})` as $`\mathbb{H} \times K`
({name}`UpperHalfPlane.toSL2RMulHomeomorph`): every $`g` is uniquely
$`\operatorname{toSL2R}(z) \cdot k` with $`z = g \cdot i` and $`k \in K`. This file builds a left
Haar measure on $`\operatorname{SL}(2, \mathbb{R})` from this splitting: the push-forward of the
product of the invariant measure $`dx dy / y^2` on $`\mathbb{H}` and the normalized Haar measure of
$`K`.

Left translation by $`g` acts on the coordinates $`(z, k)` as the skew product
$`(z, k) \mapsto (g \cdot z, \kappa(g, z) \cdot k)`, where
$`\kappa(g, z) = \operatorname{toSL2R}(g \cdot z)^{-1} \cdot g \cdot \operatorname{toSL2R}(z)` lies
in $`K`. The first coordinate preserves $`dx dy / y^2`, which is
$`\operatorname{SL}(2, \mathbb{R})`-invariant, and for each $`z` the second is a left translation of
$`K`, which preserves its Haar measure. So the product measure is preserved and its push-forward is
left invariant. The splitting is a homeomorphism, so the push-forward is finite on compact sets and
positive on open sets: it is a Haar measure.

The normalization makes the orbit map $`g \mapsto g \cdot i` measure preserving onto $`\mathbb{H}`:
the preimage of a set $`E \subseteq \mathbb{H}` has the hyperbolic area of $`E`
({forward}`Matrix.SpecialLinearGroup.volume_preimage_smul_I`). This is the Haar measure on
$`\operatorname{SL}(2, \mathbb{R})` used for the lattice $`\operatorname{SL}(2, \mathbb{Z})` and its
covolume.

## Main definitions

* {forward}`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`: the Haar measure on
  $`\operatorname{SL}(2, \mathbb{R})` normalized by the hyperbolic area of $`\mathbb{H}` and total
  mass one on $`K`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.instIsHaarMeasureSL2R`: the measure is a left Haar measure.
* {forward}`Matrix.SpecialLinearGroup.volume_preimage_smul_I`: the orbit map $`g \mapsto g \cdot i`
  pushes it forward to the hyperbolic area measure of $`\mathbb{H}`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

noncomputable section

open MeasureTheory Measure Set Topology UpperHalfPlane
open UpperHalfPlane (I)
open scoped MatrixGroups ENNReal

namespace Matrix.SpecialLinearGroup

/-- The normalized Haar measure on the compact stabilizer $`K` of $`i`, of total mass one. -/
abbrev stabilizerIHaar : Measure (MulAction.stabilizer SL(2, ℝ) I) :=
  haarMeasure ⊤

/-- *The Haar measure on $`\operatorname{SL}(2, \mathbb{R})`.* It is the push-forward along the
splitting $`\mathbb{H} \times K \to \operatorname{SL}(2, \mathbb{R})` (a homeomorphism) of the
product of the invariant measure $`dx dy / y^2` on $`\mathbb{H}` and the Haar measure of mass one on
the stabilizer $`K` of $`i`. It is a left Haar measure
({forward}`Matrix.SpecialLinearGroup.instIsHaarMeasureSL2R`), and the orbit map
$`g \mapsto g \cdot i` pushes it forward to the hyperbolic area
({forward}`Matrix.SpecialLinearGroup.volume_preimage_smul_I`). -/
instance instMeasureSpaceSL2R : MeasureSpace SL(2, ℝ) where
  volume := (volume.prod stabilizerIHaar).map toSL2RMulHomeomorph

/-- The Haar measure of $`\operatorname{SL}(2, \mathbb{R})` is the push-forward of the product
measure on $`\mathbb{H} \times K`. -/
theorem volume_sl2r_eq :
    (volume : Measure SL(2, ℝ)) = (volume.prod stabilizerIHaar).map toSL2RMulHomeomorph :=
  rfl

/-- The Haar measure of a set is the product measure of its preimage in $`\mathbb{H} \times K`. -/
theorem volume_sl2r_apply (s : Set SL(2, ℝ)) :
    volume s = volume.prod stabilizerIHaar (toSL2RMulHomeomorph ⁻¹' s) := by
  rw [volume_sl2r_eq, ← toSL2RMulHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]

/-- *The orbit map $`g \mapsto g \cdot i` is measure preserving.* The Haar measure of the preimage
in $`\operatorname{SL}(2, \mathbb{R})` of a set $`E \subseteq \mathbb{H}` is the hyperbolic area of
{lean}`E`. -/
theorem volume_preimage_smul_I (E : Set ℍ) :
    volume ((· • I) ⁻¹' E : Set SL(2, ℝ)) = volume E := by
  have : toSL2RMulHomeomorph ⁻¹' ((· • I) ⁻¹' E : Set SL(2, ℝ)) = E ×ˢ univ := by
    ext p
    simp only [mem_preimage, toSL2RMulHomeomorph_apply, toSL2R_mul_smul_I, mem_prod, mem_univ,
      and_true]
  rw [volume_sl2r_apply, this, prod_prod, measure_univ, mul_one]

/-- The orbit map $`g \mapsto g \cdot i` is measure preserving from the Haar measure of
$`\operatorname{SL}(2, \mathbb{R})` to the hyperbolic area of $`\mathbb{H}`. -/
theorem measurePreserving_smul_I :
    MeasurePreserving (fun g : SL(2, ℝ) ↦ g • I) volume volume := by
  have hm : Measurable fun g : SL(2, ℝ) ↦ g • I := (continuous_id.smul continuous_const).measurable
  exact ⟨hm, Measure.ext fun E hE ↦ by rw [Measure.map_apply hm hE, volume_preimage_smul_I]⟩

/-- The $`K`-coordinate of {lean}`g * toSL2R z`: the element
{lean}`(toSL2R (g • z))⁻¹ * g * toSL2R z` of the stabilizer of $`i`. -/
private def kappa (g : SL(2, ℝ)) (z : ℍ) : MulAction.stabilizer SL(2, ℝ) I :=
  ⟨(toSL2R (g • z))⁻¹ * (g * toSL2R z), by
    simpa [mul_smul] using toSL2R_inv_mul_mem_stabilizer (g * toSL2R z)⟩

/-- The $`K`-coordinate $`\kappa(g, z)` is continuous in $`z`. -/
private theorem continuous_kappa (g : SL(2, ℝ)) : Continuous (kappa g) :=
  Continuous.subtype_mk ((continuous_toSL2R.comp (continuous_const.smul continuous_id)).inv.mul
    (continuous_const.mul continuous_toSL2R)) _

/-- The Haar measure of $`\operatorname{SL}(2, \mathbb{R})` is left invariant: in the coordinates
$`\mathbb{H} \times K` left translation is a skew product of measure preserving maps. -/
instance instIsMulLeftInvariantSL2R : (volume : Measure SL(2, ℝ)).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  -- left translation by `g` is the skew product `(z, k) ↦ (g • z, κ(g, z) * k)` in coordinates
  have hskew : MeasurePreserving (fun p : ℍ × MulAction.stabilizer SL(2, ℝ) I ↦
      (g • p.1, kappa g p.1 * p.2)) (volume.prod stabilizerIHaar) (volume.prod stabilizerIHaar) :=
    (measurePreserving_smul g volume).skew_product (g := fun z k ↦ kappa g z * k)
      (((continuous_kappa g).comp continuous_fst).mul continuous_snd).measurable
      (Filter.Eventually.of_forall fun z ↦ map_mul_left_eq_self _ _)
  have hcomm : (g * ·) ∘ toSL2RMulHomeomorph = toSL2RMulHomeomorph ∘
      fun p : ℍ × MulAction.stabilizer SL(2, ℝ) I ↦ (g • p.1, kappa g p.1 * p.2) := by
    ext1 p
    simp [kappa, mul_assoc]
  rw [volume_sl2r_eq, Measure.map_map (measurable_const_mul g) toSL2RMulHomeomorph.measurable,
    hcomm, ← Measure.map_map toSL2RMulHomeomorph.measurable hskew.measurable, hskew.map_eq]

/-- The measure on $`\operatorname{SL}(2, \mathbb{R})` is a left Haar measure: it is the
push-forward along a homeomorphism of a product measure finite on compact sets and positive on open
sets. -/
instance instIsHaarMeasureSL2R : (volume : Measure SL(2, ℝ)).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := by
    rw [volume_sl2r_eq]
    exact IsFiniteMeasureOnCompacts.map _ _
  toIsOpenPosMeasure := by
    rw [volume_sl2r_eq]
    exact toSL2RMulHomeomorph.continuous.isOpenPosMeasure_map toSL2RMulHomeomorph.surjective

end Matrix.SpecialLinearGroup
