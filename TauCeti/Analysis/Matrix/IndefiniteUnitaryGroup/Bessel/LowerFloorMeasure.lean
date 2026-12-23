/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Heisenberg
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import scripts.DocRoles

set_option doc.verso true

/-!
# The measures of the floors below the top floor

Let $`A` be a place ({name}`TauCeti.HermitianPlace`) and $`G` the unitary group of the split form
$`\operatorname{splitGram}(\varrho, T)` on $`A^{\operatorname{BesselIndex}(\varrho, \kappa)}`, for a
hermitian $`T`. For $`a < \varrho` and a unit $`c` let $`w_a(c)` be the Weyl element of floor $`a`
({name}`TauCeti.floorWeylElement`), with $`e_a \mapsto c\, e^*_a` and
$`e^*_a \mapsto (\operatorname{star}(c))^{-1} e_a`. The measure $`\theta_a` of floor $`a`
({forward}`TauCeti.HermitianPlace.lowerFloorMeasure`) is the image of the product of $`|c|^d dc`,
$`d = \#\kappa + 1 + 2 (\varrho - (a + 1))`, and the Heisenberg measure $`\eta_a`
({name}`TauCeti.HermitianPlace.floorHeisenbergMeasure`) under $`(c, n) \mapsto w_a(c)^{-1} n`. Here
$`|c|` is the modulus {name}`MeasureTheory.distribHaarChar` of $`A` evaluated at $`c`, and the
exponent $`d` is the number of basis vectors of floor at least $`a + 1`
({name}`TauCeti.card_subtype_le_splitFloor` with middle block {forward_lean}`κ ⊕ Unit`).

Both $`|c|` and $`w_a(c)` are defined for units $`c` only, and almost every element of a place is a
unit. So $`|c|^d dc` is taken as a measure on $`A^x`
({name}`MeasureTheory.Measure.unitsModulusMeasure`), and no value has to be chosen at the non-units.

The middle block is indexed by {forward_lean}`κ ⊕ Unit`, as for the Weyl elements
{name}`TauCeti.floorWeylElement` and the fixers {name}`TauCeti.floorFixingSubgroup`.

## Main definitions

* {forward}`TauCeti.HermitianPlace.lowerFloorMeasure`: the measure $`\theta_a` of a floor
  $`a < \varrho`.

## Main results

* {forward}`TauCeti.measurableSet_floorFixingSubgroup`: the fixer $`G_l` of the basis vectors of
  floor below $`l` is measurable.
* {forward}`TauCeti.HermitianPlace.sFinite_lowerFloorMeasure`: $`\theta_a` is s-finite.
* {forward}`TauCeti.HermitianPlace.lowerFloorMeasure_eq_mconv`: $`\theta_a` is the convolution of
  the image of $`|c|^d dc` under $`c \mapsto w_a(c)^{-1}` and $`\eta_a`.
* {forward}`TauCeti.HermitianPlace.ae_lowerFloorMeasure_mem_floorFixingSubgroup`: $`\theta_a` is
  carried by the fixer {forward_lean (ns := TauCeti)}`floorFixingSubgroup ϱ T a` of the basis
  vectors of floor below $`a`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
[grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures], declaration
[New.Floors.Place.weylLaw][FloorMeasures-536], and
[grh/src/New/Spanning/Frames/Levels.lean][Levels], the case $`l < \varrho` of the source's floor
measure and of the source's lemma that the floor measure is carried by the floor fixer. There the
Weyl element is extended by $`1` to the non-units and $`|c|^d dc` is a measure on $`A`; here it
is a measure on $`A^x`.

[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
[FloorMeasures-536]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean#L536
[Levels]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Levels.lean
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory

namespace TauCeti

/-- The fixer $`G_l` of the basis vectors of floor below {lean}`l` is a measurable set. -/
theorem measurableSet_floorFixingSubgroup {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace A] [PolishSpace A] [BorelSpace A]
    {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A) (l : ℕ) :
    MeasurableSet (floorFixingSubgroup ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) :=
  (isClosed_floorFixingSubgroup T l).measurableSet

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

/-- The measure $`\theta_a` of a floor $`a < \varrho`: the image of the product of the measure
$`|c|^d dc` on the units, $`d = \#\kappa + 1 + 2 (\varrho - (a + 1))`, and the Heisenberg measure
$`\eta_a` under $`(c, n) \mapsto w_a(c)^{-1} n`, with the Weyl element $`w_a(c)` of floor {lean}`a`.
The exponent $`d` is the number of basis vectors of floor at least $`a + 1`: it is
$`\#\mu + 2 (\varrho - (a + 1))` for the middle block $`\mu` = {lean}`κ ⊕ Unit`
({name}`TauCeti.card_subtype_le_splitFloor`). -/
noncomputable def lowerFloorMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    Measure (unitaryGroupOf (splitGram ϱ T)) :=
  (((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).prod
    (P.floorHeisenbergMeasure hT a)).map fun p ↦ (floorWeylElement T a p.1)⁻¹ * p.2

/-- $`\theta_a` is the image of $`|c|^d dc \times \eta_a` under $`(c, n) \mapsto w_a(c)^{-1} n`. -/
theorem lowerFloorMeasure_def (hT : T.IsHermitian) (a : Fin ϱ) : P.lowerFloorMeasure hT a =
    (((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).prod
      (P.floorHeisenbergMeasure hT a)).map fun p ↦ (floorWeylElement T a p.1)⁻¹ * p.2 := (rfl)

/-- The measure $`\theta_a` of a floor $`a < \varrho` is s-finite. -/
instance sFinite_lowerFloorMeasure [SigmaFinite (volume : Measure A)] (hT : T.IsHermitian)
    (a : Fin ϱ) : SFinite (P.lowerFloorMeasure hT a) := by
  unfold lowerFloorMeasure
  infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A] (hT : T.IsHermitian) (a : Fin ϱ)

/-- $`\theta_a` is the convolution of the image of $`|c|^d dc` under $`c \mapsto w_a(c)^{-1}` and
the Heisenberg measure $`\eta_a`. -/
theorem lowerFloorMeasure_eq_mconv : P.lowerFloorMeasure hT a =
    ((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).map
      (fun c ↦ (floorWeylElement T a c)⁻¹) ∗ₘ P.floorHeisenbergMeasure hT a := by
  have := P.isAddHaarMeasure_volume
  have hw : Measurable fun c : Aˣ ↦ (floorWeylElement T a c)⁻¹ :=
    (continuous_floorWeylElement T a).inv.measurable
  have h := Measure.map_prod_map
    ((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))
    (P.floorHeisenbergMeasure hT a) hw measurable_id
  rw [Measure.map_id] at h
  rw [Measure.mconv, h, Measure.map_map measurable_mul (hw.prodMap measurable_id)]
  rfl

/-- The measure $`\theta_a` is carried by the fixer of the basis vectors of floor below {lean}`a`.
-/
theorem ae_lowerFloorMeasure_mem_floorFixingSubgroup :
    ∀ᵐ g ∂P.lowerFloorMeasure hT a, g ∈ floorFixingSubgroup ϱ T a := by
  have hs := measurableSet_floorFixingSubgroup (ϱ := ϱ) T a
  have hm : Measurable fun p : Aˣ × unitaryGroupOf (splitGram ϱ T) ↦
      (floorWeylElement T a p.1)⁻¹ * p.2 :=
    ((continuous_floorWeylElement T a).inv.measurable.comp measurable_fst).mul measurable_snd
  refine (ae_map_iff hm.aemeasurable hs).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (P.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a)] with p hp
  exact mul_mem (inv_mem (floorWeylElement_mem_floorFixingSubgroup a p.1))
    (mem_floorUnipotent.1 hp).1

end HermitianPlace

end TauCeti
