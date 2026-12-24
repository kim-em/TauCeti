/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import scripts.DocRoles

set_option doc.verso true

/-!
# Open immersions of presheafed and locally ringed spaces

Applying a functor $`F : C \to D` to the sections of a presheafed space
({name (full := CategoryTheory.Functor.mapPresheaf)}`Functor.mapPresheaf`) preserves open
immersions: the underlying continuous map is unchanged, and the components of the new map of
presheaves are the images under $`F` of the old ones. For instance, forgetting the topology on a
presheaf of topological rings turns open immersions into open immersions of presheafed spaces of
rings, whose stalk maps are isomorphisms
({name}`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.stalk_iso`).

## Main results

* {forward}`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.mapPresheaf_map`: the image of an open
  immersion under
  {name (scope := "Mathlib.Geometry.RingedSpace.PresheafedSpace")}`CategoryTheory.Functor.mapPresheaf`
  applied to $`F` is an open immersion.
* {forward}`AlgebraicGeometry.PresheafedSpace.isIso_stalkMap_of_isOpenImmersion_comp`: if $`f \gg g`
  is an open immersion and the stalk map of $`f` at $`x` is invertible, so is the stalk map of $`g`
  at $`f(x)`.
* {forward}`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isSheaf_iff_of_range_eq`: the sources
  of two open immersions with the same range satisfy the sheaf condition together.
* {forward}`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isOpenImmersion_lift`: lifting an open
  immersion through an open immersion gives an open immersion.
* {forward}`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isOpenImmersion_of_isEmpty`: every
  morphism of sheafy presheafed spaces out of an empty space is an open immersion.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.range_iso_inv_comp`: precomposing a morphism of
  locally ringed spaces with an isomorphism does not change its image.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift`: lifting an
  open immersion through an open immersion gives an open immersion.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv`: an open immersion
  of locally ringed spaces identifies the local rings of its source with those of its target.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isPullback`: a commutative square
  of locally ringed spaces whose side $`U \longrightarrow X` is an open immersion and whose side
  $`V \longrightarrow Y` is a monomorphism is a pullback square once the image of $`U` contains the
  preimage of the image of $`V`.
-/

public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.PresheafedSpace

namespace IsOpenImmersion

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- *Applying a functor to the sections preserves open immersions* of presheafed spaces: the
components of the whiskered presheaf map are the images of the components of {lean}`f.c`. -/
theorem mapPresheaf_map (F : C ⥤ D) {X Y : PresheafedSpace C} (f : X ⟶ Y)
    [H : PresheafedSpace.IsOpenImmersion f] :
    PresheafedSpace.IsOpenImmersion (F.mapPresheaf.map f) where
  base_open := H.base_open
  c_iso U :=
    have := H.c_iso U
    Functor.map_isIso F (f.c.app (Opposite.op (H.base_open.functor.obj U)))

/-- *The sheaf condition depends only on the range of an open immersion.* If two open immersions
$`f : X \longrightarrow Z` and $`g : Y \longrightarrow Z` have the same range, then the presheaf of
{lean}`X` is a sheaf exactly when that of {lean}`Y` is: {name}`isoOfRangeEq` identifies {lean}`X`
with {lean}`Y`. -/
theorem isSheaf_iff_of_range_eq {X Y Z : PresheafedSpace C} (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (e : Set.range f.base = Set.range g.base) :
    X.presheaf.IsSheaf ↔ Y.presheaf.IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_of_iso_pushforward ((forget C).mapIso (isoOfRangeEq f g e))
    (sheafIsoOfIso (isoOfRangeEq f g e))).symm

/-- The lift of an open immersion through an open immersion is an open immersion. -/
instance isOpenImmersion_lift {X Y Z : PresheafedSpace C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) : IsOpenImmersion (lift f g H) := by
  have := pullback_snd_isIso_of_range_subset f g H
  dsimp only [lift]
  infer_instance

/-- *Every morphism of sheafy presheafed spaces out of an empty space is an open immersion.* -/
theorem isOpenImmersion_of_isEmpty {X Y : PresheafedSpace C} (f : Y ⟶ X) [IsEmpty Y]
    (hY : Y.presheaf.IsSheaf) (hX : X.presheaf.IsSheaf) : IsOpenImmersion f := by
  have hopen : Topology.IsOpenEmbedding f.base := Topology.IsOpenEmbedding.of_isEmpty f.base
  refine ⟨hopen, fun U ↦ ?_⟩
  have hmapU : (TopologicalSpace.Opens.map f.base).obj (hopen.functor.obj U) = ⊥ :=
    Subsingleton.elim _ ⊥
  have himgU : hopen.functor.obj U = ⊥ := by
    ext x
    exact ⟨fun ⟨y, _, _⟩ ↦ IsEmpty.false y, False.elim⟩
  have hTY := TopCat.Sheaf.isTerminalOfEqEmpty ⟨Y.presheaf, hY⟩ hmapU
  have hTX := TopCat.Sheaf.isTerminalOfEqEmpty ⟨X.presheaf, hX⟩ himgU
  exact ⟨hTX.from _, hTX.hom_ext _ _, hTY.hom_ext _ _⟩

end IsOpenImmersion

/-- *Cancelling an invertible stalk map against an open immersion.* If $`f \gg g` is an open
immersion of presheafed spaces and the stalk map of {lean}`f` at {lean}`x` is an isomorphism, then
so is the stalk map of {lean}`g` at {lean}`f x`: the stalk map of $`f \gg g` at {lean}`x`, an
isomorphism, is that of {lean}`g` followed by that of {lean}`f`. -/
theorem isIso_stalkMap_of_isOpenImmersion_comp {C : Type u} [Category.{v} C]
    [Limits.HasColimits C] {X Y Z : PresheafedSpace.{_, _, v} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [PresheafedSpace.IsOpenImmersion (f ≫ g)] (x : X) [IsIso (f.stalkMap x)] :
    IsIso (g.stalkMap (f.base x)) := by
  have := PresheafedSpace.IsOpenImmersion.stalk_iso (f ≫ g) x
  rw [PresheafedSpace.stalkMap.comp] at this
  exact (isIso_comp_right_iff _ (f.stalkMap x)).mp this

end AlgebraicGeometry.PresheafedSpace

namespace AlgebraicGeometry.LocallyRingedSpace

/-- Precomposing a morphism of locally ringed spaces with an isomorphism preserves its image. -/
theorem range_iso_inv_comp {X Y Z : LocallyRingedSpace.{u}} (e : X ≅ Y) (g : X ⟶ Z) :
    Set.range (e.inv ≫ g).base = Set.range g.base := by
  rw [comp_base, TopCat.coe_comp,
    (Function.LeftInverse.surjective (iso_hom_base_inv_base_apply e)).range_comp]

/-- The lift of an open immersion through an open immersion is an open immersion. -/
instance IsOpenImmersion.isOpenImmersion_lift {X Y Z : LocallyRingedSpace.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) : IsOpenImmersion (IsOpenImmersion.lift f g H) := by
  have := IsOpenImmersion.pullback_snd_isIso_of_range_subset f g H
  dsimp only [IsOpenImmersion.lift]
  infer_instance

/-- An open immersion $`f : X \longrightarrow Y` of locally ringed spaces identifies the local ring
of {lean}`Y` at $`f(x)` with the local ring of {lean}`X` at {lean}`x`. -/
noncomputable def IsOpenImmersion.stalkRingEquiv {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : Y.presheaf.stalk (f.base x) ≃+* X.presheaf.stalk x :=
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

/-- The stalk ring equivalence of an open immersion is the stalk map of {lean}`f`. -/
@[simp]
theorem IsOpenImmersion.stalkRingEquiv_apply {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) (a : Y.presheaf.stalk (f.base x)) :
    IsOpenImmersion.stalkRingEquiv f x a = (f.stalkMap x).hom a := (rfl)

/-- *Open immersions with matching images form pullback squares.* In a commutative square of locally
ringed spaces whose side {lean}`iU : U ⟶ X` is an open immersion and whose side {lean}`iV : V ⟶ Y`
is a monomorphism, if the preimage under $`f : X \longrightarrow Y` of the image of {lean}`iV` lies
in the image of {lean}`iU`, then {lean}`U` is the pullback of {lean}`V` along {lean}`f`. This is the
analogue for locally ringed spaces of
{name (scope := "Mathlib.AlgebraicGeometry.OpenImmersion")}`AlgebraicGeometry.IsOpenImmersion.isPullback`.
-/
theorem IsOpenImmersion.isPullback {U V X Y : LocallyRingedSpace.{u}} (g : U ⟶ V) (iU : U ⟶ X)
    (iV : V ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion iU] [Mono iV] (H : iU ≫ f = g ≫ iV)
    (H' : f.base ⁻¹' Set.range iV.base ⊆ Set.range iU.base) : IsPullback g iU iV f := by
  -- A cone `s` factors through `iU`, since `f` sends the image of `s.snd` into that of `iV`.
  have hs (s : Limits.PullbackCone iV f) : Set.range s.snd.base ⊆ Set.range iU.base := by
    rintro _ ⟨x, rfl⟩
    refine H' ⟨s.fst.base x, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← comp_base, s.condition, comp_base,
      ConcreteCategory.comp_apply]
  refine ⟨⟨H.symm⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ lift iU s.snd (hs s))
    (fun s ↦ ?_) (fun s ↦ lift_fac _ _ _) fun s m _ hm ↦ lift_uniq _ _ _ _ hm⟩⟩
  rw [← cancel_mono iV, Category.assoc, ← H, lift_fac_assoc, s.condition]

end AlgebraicGeometry.LocallyRingedSpace
