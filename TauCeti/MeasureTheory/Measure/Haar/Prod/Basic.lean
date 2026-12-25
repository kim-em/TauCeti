/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical measure on a product of groups is a Haar measure

The measure space structure on $`G \times H` takes
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` to be
{lean}`fun (G H : Type) [MeasureTheory.MeasureSpace G] [MeasureTheory.MeasureSpace H] => (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure G).prod (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure H)`.
Mathlib proves that a product of Haar measures is a Haar measure
({name}`MeasureTheory.Measure.prod.instIsHaarMeasure`), but instance search does not see through
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` to the product measure. This file records
the instance for {name (full := MeasureTheory.MeasureSpace.volume)}`volume` itself
({forward}`TauCeti.isHaarMeasure_volume_prod`, and its additive version
{forward}`TauCeti.isAddHaarMeasure_volume_prod`), so that for instance Lebesgue measure on
$`\mathbb{R} \times \mathbb{R}` is known to be translation invariant.

Invariance under inversion or negation passes to arbitrary product measures. The instances
{forward}`TauCeti.isInvInvariant_volume_prod` and {forward}`TauCeti.isNegInvariant_volume_prod`
specialize this to the canonical measure.
-/

public section

open MeasureTheory Measure

namespace MeasureTheory.Measure

/-- A product of inversion-invariant measures is inversion-invariant. -/
@[to_additive /-- A product of negation-invariant measures is negation-invariant. -/]
instance prod.instIsInvInvariant {G H : Type*} [Inv G] [MeasurableSpace G] [MeasurableInv G]
    [Inv H] [MeasurableSpace H] [MeasurableInv H] {μ : Measure G} {ν : Measure H}
    [μ.IsInvInvariant] [ν.IsInvInvariant] : (μ.prod ν).IsInvInvariant where
  inv_eq_self := by
    rw [inv_def]
    by_cases h : SFinite ν
    · exact (map_prod_map μ ν measurable_inv measurable_inv).symm.trans
        (by rw [map_inv_eq_self, map_inv_eq_self])
    · simp [prod_eq_zero_of_not_sfinite h]

end MeasureTheory.Measure

namespace TauCeti

/-- On a product of groups whose canonical measures are Haar measures, the canonical product measure
{lean}`(volume : Measure (G × H)) = (volume : Measure G).prod (volume : Measure H)` is a Haar
measure. -/
@[to_additive isAddHaarMeasure_volume_prod /-- The canonical product measure is an additive
Haar measure when both canonical measures are additive Haar measures and the second is
s-finite. -/]
instance isHaarMeasure_volume_prod {G H : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    [Group H] [TopologicalSpace H] [MeasureSpace H] [MeasurableMul G] [MeasurableMul H]
    [(volume : Measure G).IsHaarMeasure] [(volume : Measure H).IsHaarMeasure]
    [SFinite (volume : Measure H)] : (volume : Measure (G × H)).IsHaarMeasure :=
  by rw [volume_eq_prod]; infer_instance

/-- The canonical product measure is invariant under inversion if both factors are. -/
@[to_additive isNegInvariant_volume_prod /-- The canonical product measure is invariant under
negation if both factors are. -/]
instance isInvInvariant_volume_prod {G H : Type*} [Inv G] [MeasureSpace G] [MeasurableInv G]
    [Inv H] [MeasureSpace H] [MeasurableInv H] [(volume : Measure G).IsInvInvariant]
    [(volume : Measure H).IsInvInvariant] :
    (volume : Measure (G × H)).IsInvInvariant := by
  rw [volume_eq_prod]
  infer_instance

end TauCeti

end
