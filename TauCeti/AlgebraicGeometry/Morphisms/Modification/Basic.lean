/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import scripts.DocRoles

set_option doc.verso true

/-!
# Modifications

A morphism of schemes $`f : X \longrightarrow Y` is a _modification_ if it is proper and there is a
dense open $`U \subseteq Y`, with dense preimage $`f^{-1} U \subseteq X`, over which $`f` is an
isomorphism (Stacks, Definition 29.52.11 (0AAZ), where $`X` and $`Y` are integral). Blow-ups and
finite normalizations of integral schemes are typical examples. A modification changes its target
only over a nowhere dense closed subset, so it identifies dense opens of source and target: it is
birational over its target.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.partialIsoOfIsIsoMorphismRestrict f U`: the partial
  isomorphism {forward_lean}`f ∣_ U` from $`f^{-1} U` to $`U`, for $`f` an isomorphism over a dense
  open $`U` with dense preimage.
* {forward_lean}`TauCeti.AlgebraicGeometry.IsModification f`: $`f` is proper and an isomorphism over
  a dense open with dense preimage.
* {forward}`TauCeti.AlgebraicGeometry.IsModification.partialIso` of $`f`: the partial isomorphism
  given by $`f` over such a dense open, with rational map that of $`f`
  ({forward}`TauCeti.AlgebraicGeometry.IsModification.toRationalMap_partialIso`) and source the full
  preimage of its target ({forward}`TauCeti.AlgebraicGeometry.IsModification.partialIso_source`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isOver_partialIsoOfIsIsoMorphismRestrict`: the restriction
  of $`f : X \longrightarrow Y` over a dense open $`U \subseteq Y` with dense preimage, over which
  $`f` is an isomorphism, is a partial isomorphism lying over any base of $`Y`.
* {forward}`AlgebraicGeometry.Scheme.Hom.birationalOver_of_isIso_morphismRestrict`: a morphism
  $`f : X \longrightarrow Y` that is an isomorphism over a dense open with dense preimage is
  birational over any base of $`Y`, without any properness assumption.
* {forward}`TauCeti.AlgebraicGeometry.IsModification.of_isIso`: isomorphisms are modifications.
* {forward}`TauCeti.AlgebraicGeometry.IsModification.birationalOver`: a modification
  $`f : X \longrightarrow Y` is birational over $`Y`, comparing $`f` with the identity of $`Y`.
* {forward}`TauCeti.AlgebraicGeometry.IsModification.birational`: the source and target of a
  modification are birational.
* {forward}`TauCeti.AlgebraicGeometry.IsModification.isDominant`: every modification is dominant.

## References

* [Stacks Project, Definition 29.52.11](https://stacks.math.columbia.edu/tag/0AAZ).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- The partial isomorphism given by a morphism $`f : X \longrightarrow Y` that is an isomorphism
over a dense open $`U \subseteq Y` with dense preimage: the restriction {lean}`f ∣_ U`, from
$`f^{-1} U` to {lean}`U`. -/
@[expose, simps source target]
noncomputable def Scheme.Hom.partialIsoOfIsIsoMorphismRestrict {X Y : Scheme} (f : X ⟶ Y)
    (U : Y.Opens) (hU : Dense (U : Set Y)) (hfU : Dense (f ⁻¹ᵁ U : Set X)) [IsIso (f ∣_ U)] :
    X.PartialIso Y :=
  ⟨f ⁻¹ᵁ U, hfU, U, hU, asIso (f ∣_ U)⟩

/-- The partial isomorphism given by restricting {lean}`f` over {lean}`U` is {lean}`f` on its
source. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.partialIsoOfIsIsoMorphismRestrict_iso_hom_ι {X Y : Scheme} (f : X ⟶ Y)
    (U : Y.Opens) (hU : Dense (U : Set Y)) (hfU : Dense (f ⁻¹ᵁ U : Set X)) [IsIso (f ∣_ U)] :
    (f.partialIsoOfIsIsoMorphismRestrict U hU hfU).iso.hom ≫
      (f.partialIsoOfIsIsoMorphismRestrict U hU hfU).target.ι =
      (f.partialIsoOfIsIsoMorphismRestrict U hU hfU).source.ι ≫ f :=
  morphismRestrict_ι _ _

/-- The partial isomorphism given by restricting $`f : X \longrightarrow Y` over {lean}`U` lies over
every base {lean}`sY : Y ⟶ S` of {lean}`Y`, through {lean}`f ≫ sY` and {lean}`sY`. -/
theorem Scheme.Hom.isOver_partialIsoOfIsIsoMorphismRestrict {X Y S : Scheme} (f : X ⟶ Y)
    (sY : Y ⟶ S) (U : Y.Opens) (hU : Dense (U : Set Y)) (hfU : Dense (f ⁻¹ᵁ U : Set X))
    [IsIso (f ∣_ U)] : (f.partialIsoOfIsIsoMorphismRestrict U hU hfU).IsOver (f ≫ sY) sY :=
  partialIsoOfIsIsoMorphismRestrict_iso_hom_ι_assoc f U hU hfU sY

/-- A morphism $`f : X \longrightarrow Y` that is an isomorphism over a dense open $`U \subseteq Y`
with dense preimage is birational over any base {lean}`sY : Y ⟶ S`: restricting {lean}`f` over
{lean}`U` gives a partial isomorphism from {lean}`X` to {lean}`Y` lying over {lean}`S`. -/
theorem Scheme.Hom.birationalOver_of_isIso_morphismRestrict {X Y S : Scheme} (f : X ⟶ Y)
    (sY : Y ⟶ S) (U : Y.Opens) (hU : Dense (U : Set Y)) (hfU : Dense (f ⁻¹ᵁ U : Set X))
    [IsIso (f ∣_ U)] : Scheme.BirationalOver (f ≫ sY) sY :=
  ⟨_, f.isOver_partialIsoOfIsIsoMorphismRestrict sY U hU hfU⟩

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A morphism of schemes $`f : X \longrightarrow Y` is a _modification_ if it is proper and there
is a dense open $`U \subseteq Y` with dense preimage in {lean}`X` over which {lean}`f` is an
isomorphism. Stacks, Definition 29.52.11 (0AAZ), where {lean}`X` and {lean}`Y` are integral. -/
@[stacks 0AAZ]
class IsModification (f : X ⟶ Y) : Prop extends IsProper f where
  exists_isIso_morphismRestrict :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ Dense (f ⁻¹ᵁ U : Set X) ∧ IsIso (f ∣_ U)

namespace IsModification

/-- An isomorphism is a modification, over the whole target. -/
instance (priority := 100) of_isIso (f : X ⟶ Y) [IsIso f] : IsModification f where
  exists_isIso_morphismRestrict := ⟨⊤, by simp, by simp, inferInstance⟩

/-- The partial isomorphism of a modification $`f : X \longrightarrow Y`: the restriction of
{lean}`f` over a chosen dense open of {lean}`Y`, with dense preimage, over which {lean}`f` is an
isomorphism. -/
noncomputable def partialIso (f : X ⟶ Y) [hf : IsModification f] : X.PartialIso Y :=
  have h := hf.exists_isIso_morphismRestrict.choose_spec
  have := h.2.2
  f.partialIsoOfIsIsoMorphismRestrict _ h.1 h.2.1

/-- The source of the partial isomorphism of a modification {lean}`f` is the full preimage under
{lean}`f` of its target. -/
theorem partialIso_source (f : X ⟶ Y) [IsModification f] :
    (partialIso f).source = f ⁻¹ᵁ (partialIso f).target :=
  (rfl)

/-- The partial isomorphism of a modification {lean}`f` is {lean}`f` on its source. -/
@[reassoc (attr := simp)]
theorem partialIso_iso_hom_ι (f : X ⟶ Y) [IsModification f] :
    (partialIso f).iso.hom ≫ (partialIso f).target.ι = (partialIso f).source.ι ≫ f :=
  have := (exists_isIso_morphismRestrict (f := f)).choose_spec.2.2
  Scheme.Hom.partialIsoOfIsIsoMorphismRestrict_iso_hom_ι _ _ _ _

/-- The partial isomorphism of a modification $`f : X \longrightarrow Y` lies over every base
{lean}`sY : Y ⟶ S` of {lean}`Y`, through {lean}`f ≫ sY` and {lean}`sY`. -/
theorem isOver_partialIso (f : X ⟶ Y) [IsModification f] {S : Scheme.{u}} (sY : Y ⟶ S) :
    (partialIso f).IsOver (f ≫ sY) sY :=
  have := (exists_isIso_morphismRestrict (f := f)).choose_spec.2.2
  Scheme.Hom.isOver_partialIsoOfIsIsoMorphismRestrict _ _ _ _ _

/-- The rational map of the partial isomorphism of a modification {lean}`f` is the rational map of
{lean}`f`. -/
@[simp]
theorem toRationalMap_partialIso (f : X ⟶ Y) [IsModification f] :
    (partialIso f).toRationalMap = f.toRationalMap := by
  -- `f.toPartialMap` is this structure by definition; writing it out makes its domain `⊤`
  -- syntactically, so that the restriction to the source can be computed
  have e : f.toPartialMap = ⟨⊤, dense_univ, X.topIso.hom ≫ f⟩ := rfl
  rw [Scheme.PartialIso.toRationalMap, Scheme.Hom.toRationalMap, e,
    ← Scheme.PartialMap.restrict_toRationalMap
    (⟨⊤, dense_univ, X.topIso.hom ≫ f⟩ : X.PartialMap Y) _ (partialIso f).dense_source le_top]
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  simp only [Scheme.PartialIso.toPartialMap_hom, partialIso_iso_hom_ι,
    Scheme.PartialMap.restrict_hom, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  exact (X.isoOfEq_hom_ι_assoc _ f).symm

/-- A modification $`f : X \longrightarrow Y` is birational over {lean}`Y`: restricting {lean}`f`
over a dense open of {lean}`Y` gives a partial isomorphism from {lean}`X` to {lean}`Y` lying over
{lean}`Y`. -/
theorem birationalOver (f : X ⟶ Y) [IsModification f] : Scheme.BirationalOver f (𝟙 Y) :=
  ⟨partialIso f, by simpa using isOver_partialIso f (𝟙 Y)⟩

/-- The source and target of a modification are birational. -/
theorem birational (f : X ⟶ Y) [IsModification f] : X.Birational Y :=
  ⟨(birationalOver f).choose⟩

/-- Every modification $`f : X \longrightarrow Y` is dominant: it restricts to an isomorphism, hence
a dominant morphism, over a dense open of {lean}`Y`. -/
instance isDominant (f : X ⟶ Y) [IsModification f] : IsDominant f := by
  obtain ⟨U, hU, -, _⟩ := exists_isIso_morphismRestrict (f := f)
  exact (isDominant_morphismRestrict_iff f hU).mp inferInstance

end IsModification

end TauCeti.AlgebraicGeometry
