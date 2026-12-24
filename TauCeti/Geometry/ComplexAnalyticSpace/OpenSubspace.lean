/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subspaces of complex analytic spaces

An open subset $`V` of a complex analytic space $`X`, with the restriction of the structure sheaf,
is again a complex analytic space ({forward}`TauCeti.ComplexAnalyticSpace.restrict`), and its
inclusion is an open immersion. More generally, the source of an open immersion over
{lean}`AlgebraicGeometry.Spec (.of (ULift ℂ))` into a complex analytic space is a complex analytic
space ({forward}`TauCeti.IsComplexAnalyticSpace.of_isOpenImmersion`). Open restrictions are the
first of the operations on complex analytic spaces from which open gluing, and so the
analytification of schemes, is built.

The key point is that an open subset $`O` of a local model $`V(J) \subseteq U` is a local model
({forward}`TauCeti.closedAnalyticSubspace.exists_isOpenImmersion_toOver_range_eq`): it is
$`V(J) \cap U'` for an open subset $`U' \subseteq U` of $`\mathbb{C}^n`, and the inclusion
$`U' \to U` induces an open immersion onto $`O` of the local model cut out by the restriction of
$`J` to $`U'` ({name}`TauCeti.closedAnalyticSubspace.isOpenImmersion_map`). The local-model
condition, read through open immersions
({name}`TauCeti.isComplexAnalyticSpace_iff_exists_isOpenImmersion`), then passes to the source of an
open immersion. Nilpotents are kept: the structure sheaf of the open subspace is the restriction of
that of $`X`, not its reduction.

## Main definitions

* {forward_lean}`TauCeti.ComplexAnalyticSpace.restrict X V`: the open subspace of $`X` on an open
  subset $`V`.
* {forward_lean}`TauCeti.ComplexAnalyticSpace.ofRestrict X V`: its inclusion into $`X`, an open
  immersion ({forward}`TauCeti.ComplexAnalyticSpace.isOpenImmersion_ofRestrict`) with image $`V`
  ({forward}`TauCeti.ComplexAnalyticSpace.range_ofRestrict_hom_left_base`).
* {forward}`TauCeti.ComplexAnalyticSpace.restrictLift` applied to $`g` and $`hg`: the factorisation
  through {forward_lean}`TauCeti.ComplexAnalyticSpace.restrict X V` of a morphism $`g` into $`X`
  whose image lies in $`V` ({forward}`TauCeti.ComplexAnalyticSpace.restrictLift_comp_ofRestrict`),
  unique by {forward}`TauCeti.ComplexAnalyticSpace.eq_restrictLift`. When $`g` is an open immersion
  with image exactly $`V`, the lift is an isomorphism
  ({forward}`TauCeti.ComplexAnalyticSpace.isIso_restrictLift`).

## References

* Gerd Fischer, _Complex Analytic Geometry_, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (open subspaces of complex spaces).
* Eberhard Freitag, _Complex Spaces_, lecture notes, 2017, Chapter II, Definitions 2.1–2.3 and
  Remark 2.4.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Open subsets of local models -/

namespace closedAnalyticSubspace

variable {n : ℕ} {U : Opens (Fin n → ℂ)}
  (J : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U).presheaf.obj (op ⊤)))

/-- *Open subsets of local models are local models.* Every open subset {lean}`O` of the local model
cut out by a finitely generated ideal {lean}`J` on $`U \subseteq \mathbb{C}^n` is the image of an
open immersion over {lean}`AlgebraicGeometry.Spec (.of (ULift ℂ))` of the local model cut out by
some finitely generated ideal $`K` on some open subset $`U'` of $`\mathbb{C}^n`. -/
theorem exists_isOpenImmersion_toOver_range_eq (hJ : J.FG) (O : Opens (toOver.{u} J).left) :
    ∃ (U' : Opens (Fin n → ℂ))
      (K : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U').presheaf.obj (op ⊤))), K.FG ∧
      ∃ m : toOver.{u} K ⟶ toOver.{u} J, LocallyRingedSpace.IsOpenImmersion m.left ∧
        Set.range m.left.base = (O : Set (toOver.{u} J).left) := by
  -- The trace of `O` on `V(J)` is cut out by an open subset `S` of `U`, whose image in `ℂⁿ` is
  -- the open subset `U' ⊆ U`. Then `K` is the restriction of `J` to `U'`, and `O = V(J) ∩ U'`.
  obtain ⟨S, hS, hSO⟩ := isOpen_induced_iff.mp
    (O.isOpen.preimage (continuous_uliftUp : Continuous (ULift.up.{u} : zeroLocus J → _)))
  let U' : Opens (Fin n → ℂ) := ⟨Subtype.val '' S, U.isOpen.isOpenMap_subtypeVal S hS⟩
  have hU' : U' ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hrange : Set.range (Opens.inclusion hU') = S :=
    (Set.range_inclusion hU').trans (Subtype.val_injective.preimage_image S)
  refine ⟨U', J.map (holomorphicStructureSheaf.precompTop _ _ _ (contMDiff_inclusion hU')),
    hJ.map _, mapOver (contMDiff_inclusion hU') le_rfl, ?_, ?_⟩
  · have : LocallyRingedSpace.IsOpenImmersion (map (J := J) (contMDiff_inclusion hU') le_rfl) :=
      isOpenImmersion_map rfl
    rw [mapOver_left]
    -- The local models are only definitionally the universe lifts of the closed subspaces.
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (map (J := J) (contMDiff_inclusion hU') le_rfl)))
  · rw [mapOver_left]
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨w', rfl⟩
      have hmem : ((map _ le_rfl).base w'.down).val ∈ Set.range (Opens.inclusion hU') :=
        ⟨w'.down.val, rfl⟩
      rw [hrange] at hmem
      -- On points, the universe lift is `ULift.map`.
      exact (LocallyRingedSpace.uliftMap_base_apply (map _ le_rfl) w'.down).symm ▸
        (Set.ext_iff.mp hSO ((map _ le_rfl).base w'.down)).mp hmem
    · have hw' : w.down.val ∈ Set.range (Opens.inclusion hU') := by
        rw [hrange]
        exact (Set.ext_iff.mp hSO w.down).mpr hw
      obtain ⟨z, hz⟩ := (range_map_base (hf := contMDiff_inclusion hU') rfl).ge hw'
      exact ⟨ULift.up z,
        (LocallyRingedSpace.uliftMap_base_apply (map _ le_rfl) z).trans (congrArg ULift.up hz)⟩

end closedAnalyticSubspace

/-! ### Open immersions and open subspaces -/

/-- *Open immersions into complex analytic spaces.* The source of a morphism over
{lean}`AlgebraicGeometry.Spec (.of (ULift ℂ))` which is an open immersion into a complex analytic
space is a complex analytic space. -/
theorem IsComplexAnalyticSpace.of_isOpenImmersion
    {X Y : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}
    (hX : IsComplexAnalyticSpace X) (f : Y ⟶ X) [LocallyRingedSpace.IsOpenImmersion f.left] :
    IsComplexAnalyticSpace Y := by
  refine (isComplexAnalyticSpace_iff_exists_isOpenImmersion Y).mpr fun y ↦ ?_
  obtain ⟨n, U, J, hJ, g, hg, ⟨z, hz⟩⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion X).mp hX (f.left.base y)
  -- The preimage under the chart `g` of the image of `f` is an open subset of the local model,
  -- hence itself a local model; the chart restricted to it lifts through `f`.
  let O : Opens (closedAnalyticSubspace.toOver.{u} J).left :=
    ⟨g.left.base ⁻¹' Set.range f.left.base,
      (inferInstance : LocallyRingedSpace.IsOpenImmersion f.left).base_open.isOpen_range.preimage
        g.left.base.hom.continuous⟩
  obtain ⟨U', K, hK, m, hm, hmO⟩ :=
    closedAnalyticSubspace.exists_isOpenImmersion_toOver_range_eq J hJ O
  have hsub : Set.range (m ≫ g).left.base ⊆ Set.range f.left.base := by
    rintro _ ⟨w, rfl⟩
    exact (Set.ext_iff.mp hmO (m.left.base w)).mp ⟨w, rfl⟩
  have : LocallyRingedSpace.IsOpenImmersion (m ≫ g).left :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (m.left ≫ g.left))
  let l := LocallyRingedSpace.IsOpenImmersion.lift f.left (m ≫ g).left hsub
  have hl : l ≫ f.left = (m ≫ g).left := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hlw : l ≫ Y.hom = (closedAnalyticSubspace.toOver.{u} K).hom := by
    rw [← Over.w f, ← Category.assoc, hl, Over.w (m ≫ g)]
  obtain ⟨w, hw⟩ : z ∈ Set.range m.left.base := by
    rw [hmO]
    exact ⟨y, hz.symm⟩
  -- `f` sends both `l w` and `y` to `g z`, and is injective on points.
  have hfl : f.left.base (l.base w) = f.left.base y := by
    rw [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, hl]
    exact (congrArg g.left.base hw).trans hz
  exact ⟨n, U', K, hK, Over.homMk l hlw, inferInstanceAs (LocallyRingedSpace.IsOpenImmersion l),
    w, (inferInstance : LocallyRingedSpace.IsOpenImmersion f.left).base_open.injective hfl⟩

namespace ComplexAnalyticSpace

variable (X : ComplexAnalyticSpace.{u}) (V : Opens X.obj.left)

/-- *Open subspaces of complex analytic spaces.* The restriction of a complex analytic space
{lean}`X` to an open subset {lean}`V`, with the restricted structure sheaf, over
{lean}`AlgebraicGeometry.Spec (.of (ULift ℂ))` through {lean}`X`.

The body is exposed so that the underlying locally ringed space of {lean}`X.restrict V` is
definitionally the restriction of that of {lean}`X` ({forward}`restrict_obj_left`), as the type of
its inclusion {forward}`ofRestrict` requires. -/
@[expose] def restrict : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (X.obj.left.ofRestrict V.isOpenEmbedding ≫ X.obj.hom),
    have : LocallyRingedSpace.IsOpenImmersion
        (Over.homMk (U := Over.mk (X.obj.left.ofRestrict V.isOpenEmbedding ≫ X.obj.hom))
          (X.obj.left.ofRestrict V.isOpenEmbedding) rfl).left :=
      inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (X.obj.left.ofRestrict _))
    X.property.of_isOpenImmersion (Over.homMk (X.obj.left.ofRestrict V.isOpenEmbedding) rfl)⟩

/-- The underlying locally ringed space of the open subspace {lean}`X.restrict V` is the restriction
of the underlying locally ringed space of {lean}`X` to {lean}`V`. -/
@[simp]
theorem restrict_obj_left :
    (X.restrict V).obj.left = X.obj.left.restrict V.isOpenEmbedding :=
  (rfl)

/-- The structure morphism of the open subspace {lean}`X.restrict V` is the inclusion of {lean}`V`
followed by the structure morphism of {lean}`X`. -/
@[simp]
theorem restrict_obj_hom :
    (X.restrict V).obj.hom = X.obj.left.ofRestrict V.isOpenEmbedding ≫ X.obj.hom :=
  (rfl)

/-- *The inclusion of an open subspace.* The morphism of complex analytic spaces
{lean}`X.restrict V ⟶ X` given by the inclusion of {lean}`V`. -/
def ofRestrict : X.restrict V ⟶ X :=
  ObjectProperty.homMk (Over.homMk (X.obj.left.ofRestrict V.isOpenEmbedding) rfl)

/-- The underlying morphism of locally ringed spaces of the inclusion of an open subspace is the
inclusion of the restriction. -/
@[simp]
theorem ofRestrict_hom_left :
    (X.ofRestrict V).hom.left = X.obj.left.ofRestrict V.isOpenEmbedding :=
  (rfl)

/-- The inclusion of an open subspace is an open immersion. -/
instance isOpenImmersion_ofRestrict :
    LocallyRingedSpace.IsOpenImmersion (X.ofRestrict V).hom.left :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (X.obj.left.ofRestrict V.isOpenEmbedding))

/-- The image of the inclusion of an open subspace on {lean}`V` is {lean}`V`. -/
theorem range_ofRestrict_hom_left_base :
    Set.range (X.ofRestrict V).hom.left.base = (V : Set X.obj.left) :=
  Subtype.range_coe

variable {X V} {Y : ComplexAnalyticSpace.{u}} (g : Y ⟶ X)
  (hg : Set.range g.hom.left.base ⊆ (V : Set X.obj.left))

/-- *Morphisms into an open subspace.* A morphism $`g : Y \longrightarrow X` of complex analytic
spaces whose image lies in the open subset {lean}`V` factors through the open subspace
{lean}`X.restrict V`. -/
def restrictLift : Y ⟶ X.restrict V :=
  ObjectProperty.homMk <| Over.homMk
    (LocallyRingedSpace.IsOpenImmersion.lift (X.ofRestrict V).hom.left g.hom.left
      (hg.trans (range_ofRestrict_hom_left_base X V).ge)) <| by
    rw [← Over.w (X.ofRestrict V).hom, LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc,
      Over.w g.hom]

/-- The underlying morphism of locally ringed spaces of the lift of {lean}`g` through an open
subspace is the lift of the underlying morphism of {lean}`g` through the open immersion
{lean}`X.ofRestrict V`. -/
@[simp]
theorem restrictLift_hom_left :
    (restrictLift g hg).hom.left = LocallyRingedSpace.IsOpenImmersion.lift
      (X.ofRestrict V).hom.left g.hom.left (hg.trans (range_ofRestrict_hom_left_base X V).ge) :=
  (rfl)

/-- The lift of {lean}`g` through an open subspace, followed by the inclusion, is {lean}`g`. -/
@[reassoc (attr := simp)]
theorem restrictLift_comp_ofRestrict : restrictLift g hg ≫ X.ofRestrict V = g :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <|
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _
      (hg.trans (range_ofRestrict_hom_left_base X V).ge)

/-- *Uniqueness of the lift through an open subspace.* A morphism into {lean}`X.restrict V` is
determined by its composite with the inclusion {lean}`X.ofRestrict V`. -/
theorem eq_restrictLift (l : Y ⟶ X.restrict V) (hl : l ≫ X.ofRestrict V = g) :
    l = restrictLift g hg :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <|
    LocallyRingedSpace.IsOpenImmersion.lift_uniq _ _
      (hg.trans (range_ofRestrict_hom_left_base X V).ge) _ <|
      congrArg (fun φ : Y ⟶ X ↦ φ.hom.left) hl

/-- *Open immersions onto an open subset.* If $`g : Y \longrightarrow X` is an open immersion whose
image is exactly the open subset {lean}`V`, its lift through the open subspace {lean}`X.restrict V`
is an isomorphism: {lean}`Y` is the open subspace of {lean}`X` on {lean}`V`. -/
theorem isIso_restrictLift [LocallyRingedSpace.IsOpenImmersion g.hom.left]
    (hV : Set.range g.hom.left.base = (V : Set X.obj.left)) : IsIso (restrictLift g hV.le) := by
  -- The lift is an open immersion of locally ringed spaces which is surjective on points, hence
  -- an isomorphism; isomorphisms are reflected by `Over.forget` and by the full subcategory.
  have : LocallyRingedSpace.IsOpenImmersion (restrictLift g hV.le).hom.left := by
    rw [restrictLift_hom_left]
    infer_instance
  have : Epi (restrictLift g hV.le).hom.left.base := by
    rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ, restrictLift_hom_left,
      LocallyRingedSpace.IsOpenImmersion.lift_range, hV, ← range_ofRestrict_hom_left_base X V,
      Set.preimage_range]
  have : IsIso ((Over.forget _).map (restrictLift g hV.le).hom) := by
    rw [Over.forget_map]
    exact LocallyRingedSpace.IsOpenImmersion.to_iso _
  have : IsIso (restrictLift g hV.le).hom := isIso_of_reflects_iso _ (Over.forget _)
  exact (ObjectProperty.isIso_hom_iff _).mp this

end ComplexAnalyticSpace

end TauCeti
