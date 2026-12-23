/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Deformation.InfinitesimalAut.Basic

import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.CategoryTheory.Comma.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinitesimal automorphisms are determined by their restrictions to an open cover

Let $`X` be a scheme over $`\operatorname{Spec} R` and
$`X[\varepsilon] = X \times_{\operatorname{Spec} R} \operatorname{Spec} R[\varepsilon]` its trivial
first-order deformation. This file restricts the infinitesimal automorphisms of $`X`
({name}`TauCeti.AlgebraicGeometry.infinitesimalAut`) to open subschemes of $`X` and shows that an
infinitesimal automorphism is determined by its restrictions to the members of an open cover of
$`X`. This is the uniqueness half of locality; gluing compatible local infinitesimal automorphisms
is not proved here.

The inclusion $`X \longrightarrow X[\varepsilon]` over $`\varepsilon \mapsto 0` is the base change
of $`\operatorname{Spec} R \longrightarrow \operatorname{Spec} R[\varepsilon]`, a homeomorphism
because its kernel $`\varepsilon R` is nilpotent
({name}`TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom`), so it is surjective
({forward}`TauCeti.AlgebraicGeometry.surjective_dualNumberDeformationι`). An infinitesimal
automorphism restricts to the identity of $`X` along this inclusion, so it is the identity on the
points of $`X[\varepsilon]` ({forward}`TauCeti.AlgebraicGeometry.infinitesimalAut_base_apply`). For
an open immersion $`j : U \longrightarrow X`, the deformation $`U[\varepsilon]` is the open
subscheme of $`X[\varepsilon]` over $`U`
({forward}`TauCeti.AlgebraicGeometry.isPullback_dualNumberDeformationMap`), so every infinitesimal
automorphism of $`X` restricts to one of $`U`
({forward}`TauCeti.AlgebraicGeometry.infinitesimalAutRestrict`), and an infinitesimal automorphism
is determined by its restrictions to the members of an open cover
({forward}`TauCeti.AlgebraicGeometry.infinitesimalAut_ext_of_openCover`), using the induced open
cover of $`X[\varepsilon]` ({forward}`TauCeti.AlgebraicGeometry.dualNumberDeformationOpenCover`).

Together with the affine case {name}`TauCeti.AlgebraicGeometry.derivationMulEquivInfinitesimalAut`,
this is the first step in identifying the infinitesimal automorphisms of $`X` with the global
$`R`-derivations of $`\mathcal{O}_X`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.dualNumberDeformationMap` applied to $`f` and $`j`: for
  $`j : U \longrightarrow X`, the morphism $`U[\varepsilon] \longrightarrow X[\varepsilon]` over
  $`\operatorname{Spec} R[\varepsilon]`.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAutRestrict` applied to $`f` and $`j`: for an
  open immersion $`j : U \longrightarrow X`, the restriction of infinitesimal automorphisms of $`X`
  to $`U`.
* {forward}`TauCeti.AlgebraicGeometry.dualNumberDeformationOpenCover` applied to $`f` and
  $`\mathcal{U}`: the open cover of $`X[\varepsilon]` by the deformations $`U_i[\varepsilon]`
  of the members of an open cover $`\mathcal{U}` of $`X`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isPullback_dualNumberDeformationι`: the inclusion
  $`X \longrightarrow X[\varepsilon]` is the base change of
  $`\operatorname{Spec} R \longrightarrow \operatorname{Spec} R[\varepsilon]`.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAut_base_apply`: an infinitesimal automorphism is
  the identity on points.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAutRestrict_comp_dualNumberDeformationMap`: the
  restriction satisfies
  $`e|_U \gg (U[\varepsilon] \longrightarrow X[\varepsilon]) = (U[\varepsilon] \longrightarrow X[\varepsilon]) \gg e`,
  and {forward}`TauCeti.AlgebraicGeometry.eq_infinitesimalAutRestrict_iff` says this characterizes
  it.
* {forward}`TauCeti.AlgebraicGeometry.dualNumberDeformationMap_comp`: compatibility of
  $`U[\varepsilon] \longrightarrow X[\varepsilon]` with composition of open immersions.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAutRestrict_infinitesimalAutRestrict`:
  restricting to $`U` and then to $`V` is restricting along the composite
  $`V \longrightarrow U \longrightarrow X`.
* {forward}`TauCeti.AlgebraicGeometry.infinitesimalAut_ext_of_openCover`: infinitesimal
  automorphisms with the same restrictions to the members of an open cover are equal.

## References

* R. Hartshorne, _Deformation Theory_, Graduate Texts in Mathematics 257, Springer, 2010,
  Chapter 1, for infinitesimal automorphisms as derivations.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DualNumber TrivSqZeroExt

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- The inclusion $`X \longrightarrow X[\varepsilon]` over $`\varepsilon \mapsto 0` is the base
change of the section $`\operatorname{Spec} R \longrightarrow \operatorname{Spec} R[\varepsilon]`
along the projection $`X[\varepsilon] \longrightarrow \operatorname{Spec} R[\varepsilon]`. -/
theorem isPullback_dualNumberDeformationι :
    IsPullback (dualNumberDeformationι f) f
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R : R[ε] →+* R))) := by
  refine IsPullback.of_right ?_ (dualNumberDeformationι_snd f)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
  have hfst : (TrivSqZeroExt.fstHom R R R : R[ε] →+* R).comp (algebraMap R R[ε]) =
      RingHom.id R := by
    ext r
    simp
  rw [dualNumberDeformationι_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfst,
    CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.id_horiz f

/-- The inclusion $`X \longrightarrow X[\varepsilon]` over $`\varepsilon \mapsto 0` is surjective.
-/
instance surjective_dualNumberDeformationι : Surjective (dualNumberDeformationι f) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_dualNumberDeformationι f).flip inferInstance

/-- An infinitesimal automorphism of {lean}`X` is the identity on the points of $`X[\varepsilon]`.
-/
theorem infinitesimalAut_base_apply (e : infinitesimalAut f) (x : (dualNumberDeformation f).left) :
    e.val.asIso.hom.left x = x := by
  obtain ⟨y, rfl⟩ := (dualNumberDeformationι f).surjective x
  rw [← Scheme.Hom.comp_apply, (mem_infinitesimalAut_iff f e.val).1 e.property]

/-! ### Restriction to open subschemes -/

section Restrict

variable {U : Scheme.{u}} (j : U ⟶ X)

/-- For a morphism $`j : U \longrightarrow X`, the morphism
$`U[\varepsilon] \longrightarrow X[\varepsilon]` of trivial first-order deformations, the base
change of {lean}`j` along
$`\operatorname{Spec} R[\varepsilon] \longrightarrow \operatorname{Spec} R`: the action of the
pullback functor defining {name}`dualNumberDeformation` on {lean}`j`, viewed as a morphism over
$`\operatorname{Spec} R`. -/
def dualNumberDeformationMap :
    (dualNumberDeformation (j ≫ f)).left ⟶ (dualNumberDeformation f).left :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R[ε])))).map
    (Over.homMk j rfl : Over.mk (j ≫ f) ⟶ Over.mk f)).left

@[reassoc (attr := simp)]
theorem dualNumberDeformationMap_fst :
    dualNumberDeformationMap f j ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) =
      pullback.fst (j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem dualNumberDeformationMap_snd :
    dualNumberDeformationMap f j ≫
        pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) =
      pullback.snd (j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) :=
  pullback.lift_snd _ _ _

/-- The morphism $`U[\varepsilon] \longrightarrow X[\varepsilon]` as a {name}`pullback.map`. -/
theorem dualNumberDeformationMap_eq_pullbackMap :
    dualNumberDeformationMap f j =
      pullback.map (j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) f
        (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))) j (𝟙 _) (𝟙 _) (by simp) (by simp) :=
  pullback.hom_ext (by simp) (by simp)

/-- The morphism $`U[\varepsilon] \longrightarrow X[\varepsilon]` is the base change of
$`j : U \longrightarrow X` along $`X[\varepsilon] \longrightarrow X`. -/
theorem isPullback_dualNumberDeformationMap :
    IsPullback (dualNumberDeformationMap f j)
      (pullback.fst (j ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε])))) j :=
  Over.isPullback_pullback_map_left _ _

/-- The base change $`U[\varepsilon] \longrightarrow X[\varepsilon]` of an open immersion is an open
immersion. -/
instance isOpenImmersion_dualNumberDeformationMap [IsOpenImmersion j] :
    IsOpenImmersion (dualNumberDeformationMap f j) := by
  rw [dualNumberDeformationMap_eq_pullbackMap]
  infer_instance

/-- The inclusions over $`\varepsilon \mapsto 0` commute with
$`U[\varepsilon] \longrightarrow X[\varepsilon]`. -/
@[reassoc (attr := simp)]
theorem dualNumberDeformationι_dualNumberDeformationMap :
    dualNumberDeformationι (j ≫ f) ≫ dualNumberDeformationMap f j = j ≫ dualNumberDeformationι f :=
  pullback.hom_ext (by simp) (by simp)

/-- For $`j = \mathbb{1}_X`, the morphism $`X[\varepsilon] \longrightarrow X[\varepsilon]` is the
identity, up to reindexing along $`𝟙 X \gg f = f`. -/
theorem dualNumberDeformationMap_id :
    dualNumberDeformationMap f (𝟙 X) = (pullback.congrHom (Category.id_comp f) rfl).hom :=
  pullback.hom_ext (by simp) (by simp)

/-- For $`k : V \longrightarrow U`, the composite
$`V[\varepsilon] \longrightarrow U[\varepsilon] \longrightarrow X[\varepsilon]` is the morphism
$`V[\varepsilon] \longrightarrow X[\varepsilon]` for $`k \gg j`, up to reindexing along
$`k \gg j \gg f = (k \gg j) \gg f`. -/
@[reassoc]
theorem dualNumberDeformationMap_comp {V : Scheme.{u}} (k : V ⟶ U) :
    dualNumberDeformationMap (j ≫ f) k ≫ dualNumberDeformationMap f j =
      (pullback.congrHom (Category.assoc k j f).symm rfl).hom ≫
        dualNumberDeformationMap f (k ≫ j) :=
  pullback.hom_ext (by simp) (by simp)

/-- An infinitesimal automorphism {lean}`e` of {lean}`X` maps the image of
$`U[\varepsilon] \longrightarrow X[\varepsilon]` onto itself, since it is the identity on points. -/
theorem range_dualNumberDeformationMap_comp (e : infinitesimalAut f) :
    Set.range (dualNumberDeformationMap f j ≫ e.val.asIso.hom.left) =
      Set.range (dualNumberDeformationMap f j) := by
  refine Set.ext fun x ↦ ⟨?_, ?_⟩ <;> rintro ⟨y, rfl⟩ <;> refine ⟨y, ?_⟩
  · rw [Scheme.Hom.comp_apply, infinitesimalAut_base_apply]
  · rw [Scheme.Hom.comp_apply, infinitesimalAut_base_apply]

variable [IsOpenImmersion j]

/-- The restriction of an infinitesimal automorphism {lean}`e` of {lean}`X` to the open subscheme
$`U[\varepsilon]`, as an automorphism of the scheme $`U[\varepsilon]`. -/
private def restrictIso (e : infinitesimalAut f) :
    (dualNumberDeformation (j ≫ f)).left ≅ (dualNumberDeformation (j ≫ f)).left :=
  IsOpenImmersion.isoOfRangeEq (dualNumberDeformationMap f j ≫ e.val.asIso.hom.left)
    (dualNumberDeformationMap f j) (range_dualNumberDeformationMap_comp f j e)

@[reassoc]
private theorem restrictIso_hom_comp (e : infinitesimalAut f) :
    (restrictIso f j e).hom ≫ dualNumberDeformationMap f j =
      dualNumberDeformationMap f j ≫ e.val.asIso.hom.left :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The restriction of an infinitesimal automorphism to the open subscheme $`U[\varepsilon]`, as an
automorphism over $`\operatorname{Spec} R[\varepsilon]`. -/
private def restrictAut (e : infinitesimalAut f) : Aut (dualNumberDeformation (j ≫ f)) :=
  .of <| Over.isoMk (restrictIso f j e) <| by
    simpa [← dualNumberDeformationMap_snd, restrictIso_hom_comp_assoc] using
      congrArg (dualNumberDeformationMap f j ≫ ·) (Over.w e.val.asIso.hom)

private theorem restrictAut_asIso_hom_left (e : infinitesimalAut f) :
    (restrictAut f j e).asIso.hom.left = (restrictIso f j e).hom :=
  rfl

/-- Automorphisms of $`U[\varepsilon]` over $`\operatorname{Spec} R[\varepsilon]` agree once they
agree after $`U[\varepsilon] \longrightarrow X[\varepsilon]`. -/
private theorem aut_ext {a b : Aut (dualNumberDeformation (j ≫ f))}
    (h : a.asIso.hom.left ≫ dualNumberDeformationMap f j =
      b.asIso.hom.left ≫ dualNumberDeformationMap f j) : a = b :=
  Aut.ext (Iso.ext (Over.OverMorphism.ext ((cancel_mono _).1 h)))

/-- *Restriction of infinitesimal automorphisms to an open subscheme.* For an open immersion
$`j : U \longrightarrow X`, an infinitesimal automorphism $`e` of {lean}`X` restricts to the
infinitesimal automorphism of {lean}`U` characterized by
$`e|_U \gg (U[\varepsilon] \longrightarrow X[\varepsilon]) = (U[\varepsilon] \longrightarrow X[\varepsilon]) \gg e`
({forward}`infinitesimalAutRestrict_comp_dualNumberDeformationMap`,
{forward}`eq_infinitesimalAutRestrict_iff`). -/
def infinitesimalAutRestrict : infinitesimalAut f →* infinitesimalAut (j ≫ f) where
  toFun e := ⟨restrictAut f j e, by
    rw [mem_infinitesimalAut_iff, restrictAut_asIso_hom_left,
      ← cancel_mono (dualNumberDeformationMap f j), Category.assoc, restrictIso_hom_comp,
      dualNumberDeformationι_dualNumberDeformationMap_assoc,
      (mem_infinitesimalAut_iff f e.val).1 e.property,
      dualNumberDeformationι_dualNumberDeformationMap]⟩
  map_one' := Subtype.ext <| aut_ext f j <| by
    rw [restrictAut_asIso_hom_left, restrictIso_hom_comp]
    simp
  map_mul' e e' := Subtype.ext <| aut_ext f j <| by
    simp only [Subgroup.coe_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left, Category.assoc,
      restrictAut_asIso_hom_left, restrictIso_hom_comp, restrictIso_hom_comp_assoc]

/-- The restriction $`e|_U` of an infinitesimal automorphism {lean}`e` to an open subscheme
satisfies
$`e|_U \gg (U[\varepsilon] \longrightarrow X[\varepsilon]) = (U[\varepsilon] \longrightarrow X[\varepsilon]) \gg e`.
-/
@[reassoc (attr := simp)]
theorem infinitesimalAutRestrict_comp_dualNumberDeformationMap (e : infinitesimalAut f) :
    (infinitesimalAutRestrict f j e).val.asIso.hom.left ≫ dualNumberDeformationMap f j =
      dualNumberDeformationMap f j ≫ e.val.asIso.hom.left :=
  restrictIso_hom_comp f j e

/-- The restriction $`e|_U` is the unique infinitesimal automorphism {lean}`g` of {lean}`U` with
$`g \gg (U[\varepsilon] \longrightarrow X[\varepsilon]) = (U[\varepsilon] \longrightarrow X[\varepsilon]) \gg e`,
since $`U[\varepsilon] \longrightarrow X[\varepsilon]` is a monomorphism. -/
theorem eq_infinitesimalAutRestrict_iff {e : infinitesimalAut f} {g : infinitesimalAut (j ≫ f)} :
    g = infinitesimalAutRestrict f j e ↔
      g.val.asIso.hom.left ≫ dualNumberDeformationMap f j =
        dualNumberDeformationMap f j ≫ e.val.asIso.hom.left :=
  ⟨by rintro rfl; exact infinitesimalAutRestrict_comp_dualNumberDeformationMap f j e,
    fun h ↦ Subtype.ext <| aut_ext f j <|
      h.trans (infinitesimalAutRestrict_comp_dualNumberDeformationMap f j e).symm⟩

/-- *Transitivity of restriction.* For open immersions $`k : V \longrightarrow U` and
$`j : U \longrightarrow X`, restricting an infinitesimal automorphism {lean}`e` of {lean}`X` to
{lean}`U` and then to {lean}`V` gives its restriction along $`k \gg j`, up to reindexing along
$`k \gg j \gg f = (k \gg j) \gg f`. -/
theorem infinitesimalAutRestrict_infinitesimalAutRestrict {V : Scheme.{u}} (k : V ⟶ U)
    [IsOpenImmersion k] (e : infinitesimalAut f) :
    (infinitesimalAutRestrict (j ≫ f) k (infinitesimalAutRestrict f j e)).val.asIso.hom.left =
      (pullback.congrHom (Category.assoc k j f).symm rfl).hom ≫
        (infinitesimalAutRestrict f (k ≫ j) e).val.asIso.hom.left ≫
          (pullback.congrHom (Category.assoc k j f).symm rfl).inv := by
  rw [← cancel_mono (dualNumberDeformationMap (j ≫ f) k ≫ dualNumberDeformationMap f j),
    infinitesimalAutRestrict_comp_dualNumberDeformationMap_assoc,
    infinitesimalAutRestrict_comp_dualNumberDeformationMap, dualNumberDeformationMap_comp_assoc,
    dualNumberDeformationMap_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    infinitesimalAutRestrict_comp_dualNumberDeformationMap]

end Restrict

/-- The open cover of $`X[\varepsilon]` by the deformations
$`U_i[\varepsilon] \longrightarrow X[\varepsilon]` of the members $`U_i \longrightarrow X` of an
open cover {lean}`𝒰` of {lean}`X`: the pullback of {lean}`𝒰` along
$`X[\varepsilon] \longrightarrow X`, with its members identified with the $`U_i[\varepsilon]` by
{name}`isPullback_dualNumberDeformationMap`. -/
@[expose]
def dualNumberDeformationOpenCover (𝒰 : X.OpenCover) : (dualNumberDeformation f).left.OpenCover :=
  Scheme.Cover.copy
    (𝒰.pullback₁ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))) 𝒰.I₀ _
    (fun i ↦ dualNumberDeformationMap f (𝒰.f i)) (Equiv.refl _)
    (fun i ↦ (isPullback_dualNumberDeformationMap f (𝒰.f i)).isoPullback)
    fun i ↦ ((isPullback_dualNumberDeformationMap f (𝒰.f i)).isoPullback_hom_fst).symm

@[simp]
theorem dualNumberDeformationOpenCover_f (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    (dualNumberDeformationOpenCover f 𝒰).f i = dualNumberDeformationMap f (𝒰.f i) :=
  rfl

/-- *Infinitesimal automorphisms are determined by their restrictions to an open cover.* Two
infinitesimal automorphisms of {lean}`X` whose restrictions to the members of an open cover of
{lean}`X` agree are equal. -/
theorem infinitesimalAut_ext_of_openCover (𝒰 : X.OpenCover) {e e' : infinitesimalAut f}
    (h : ∀ i, infinitesimalAutRestrict f (𝒰.f i) e = infinitesimalAutRestrict f (𝒰.f i) e') :
    e = e' := by
  refine Subtype.ext (Aut.ext (Iso.ext (Over.OverMorphism.ext
    ((dualNumberDeformationOpenCover f 𝒰).hom_ext _ _ fun (i : 𝒰.I₀) ↦ ?_))))
  have := congrArg (fun a ↦ a.val.asIso.hom.left ≫ dualNumberDeformationMap f (𝒰.f i)) (h i)
  simp only [infinitesimalAutRestrict_comp_dualNumberDeformationMap] at this
  exact this

end TauCeti.AlgebraicGeometry
