/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullbacks along open immersions in {forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace`

In Wedhorn's category {name}`TauCeti.AdicSpace` of adic spaces, pullbacks along open immersions
exist unconditionally and agree with the underlying pullbacks in
{forward_lean (ns := TauCeti.AdicSpace)}`PreAdicSpace`: for an open immersion
$`i : X \longrightarrow S` and an arbitrary morphism $`g : Y \longrightarrow S` in
{forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace`, the cone point of
{name}`TauCeti.PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft` maps to $`Y` by an open immersion
and is therefore an adic space ({name}`TauCeti.PreAdicSpace.isAdic_of_isOpenImmersion`), so the
fully faithful inclusion
{forward_lean (ns := TauCeti.AdicSpace)}`CategoryTheory.Functor AdicSpace PreAdicSpace` reflects and
preserves the limit cone. Consequently, open immersions in
{forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace` are stable under base change.

This file also records the explicit restriction pullback squares
({forward (full := TauCeti.AdicSpace.isPullback_restrictPreimage)}`isPullback_restrictPreimage` and
{forward (full := TauCeti.AdicSpace.isPullback_restrict_inf_of_isPullback)}`isPullback_restrict_inf_of_isPullback`)
used to localize global fibre-product constructions and base-change arguments to open affinoid
charts.

## Main results

* {forward}`TauCeti.AdicSpace.isPullback_restrictPreimage`: the preimage restriction
  $`Y|_{g^{-1}(V)}` is a pullback of
  {forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace.ofRestrict S V` along
  $`g : Y \longrightarrow S`.
* {forward}`TauCeti.AdicSpace.isPullback_restrict_inf_of_isPullback`: restricting a pullback square
  {name}`CategoryTheory.IsPullback` $`p, q, f, g` to $`p^{-1}(U) \cap q^{-1}(W)` gives a pullback of
  $`(f \circ \operatorname{ofRestrict}_X(U),\ g \circ \operatorname{ofRestrict}_Y(W))`.
* {forward}`TauCeti.AdicSpace.isPullback_pullbackConeOfLeft`,
  {forward}`TauCeti.AdicSpace.hasPullback_of_isOpenImmersion_left`,
  {forward}`TauCeti.AdicSpace.hasPullback_of_isOpenImmersion_right`: pullbacks along open immersions
  exist in {forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace`, and the inclusion into
  {forward_lean (ns := TauCeti.AdicSpace)}`PreAdicSpace` preserves them
  ({forward (full := TauCeti.AdicSpace.ι_preservesPullback_of_isOpenImmersion_left)}`ι_preservesPullback_of_isOpenImmersion_left`,
  {forward (full := TauCeti.AdicSpace.ι_preservesPullback_of_isOpenImmersion_right)}`ι_preservesPullback_of_isOpenImmersion_right`).
* {forward}`TauCeti.AdicSpace.isOpenImmersion_snd_of_isPullback`,
  {forward}`TauCeti.AdicSpace.isOpenImmersion_fst_of_isPullback`,
  {forward}`TauCeti.AdicSpace.isOpenImmersion_pullback_snd_of_left`,
  {forward}`TauCeti.AdicSpace.isOpenImmersion_pullback_fst_of_right`: open immersions are stable
  under base change in {forward_lean (ns := TauCeti.AdicSpace)}`AdicSpace`, with images
  {forward}`TauCeti.AdicSpace.range_pullback_snd_of_isOpenImmersion_left` and
  {forward}`TauCeti.AdicSpace.range_pullback_fst_of_isOpenImmersion_right`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.2 and §8.6.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

universe u

variable {Z X Y S : AdicSpace.{u}}

/-- *Canonical pullback square of an open subspace inclusion {lean}`S.ofRestrict V` along
$`g : Y \longrightarrow S`* in {name}`AdicSpace`: the fibre product is $`Y|_{g^{-1}(V)}` with
projections {lean}`restrictPreimage g V` and
{lean}`Y.ofRestrict ((Opens.map g.hom.base).obj V)`. -/
theorem isPullback_restrictPreimage (g : Y ⟶ S) (V : Opens S.obj) :
    IsPullback (restrictPreimage g V) (Y.ofRestrict ((Opens.map g.hom.base).obj V))
      (S.ofRestrict V) g := by
  refine isPullback_of_isOpenImmersion _ _ _ _ (restrictPreimage_ofRestrict g V) ?_
  rw [range_ofRestrict, range_ofRestrict, Opens.map_coe]

/-- *Restricting a pullback square in {name}`AdicSpace` to a product of open subspaces*: the open
subspace $`Z|_{p^{-1}(U) \cap q^{-1}(W)}` of the vertex {lean}`Z` of a pullback square
{lean}`IsPullback p q f g` is a pullback of the restricted cospan
$`(X|_U \longrightarrow S, Y|_W \longrightarrow S)`. -/
theorem isPullback_restrict_inf_of_isPullback
    {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (hs : IsPullback p q f g)
    (U : Opens X.obj) (W : Opens Y.obj) :
    let O : Opens Z.obj := (Opens.map p.hom.base).obj U ⊓ (Opens.map q.hom.base).obj W
    IsPullback
      (liftRestrict p (inf_le_left : O ≤ (Opens.map p.hom.base).obj U))
      (liftRestrict q (inf_le_right : O ≤ (Opens.map q.hom.base).obj W))
      (X.ofRestrict U ≫ f) (Y.ofRestrict W ≫ g) := by
  intro O
  have hOU : O ≤ (Opens.map p.hom.base).obj U := inf_le_left
  have hOW : O ≤ (Opens.map q.hom.base).obj W := inf_le_right
  let p_O := liftRestrict p hOU
  let q_O := liftRestrict q hOW
  have hw : p_O ≫ X.ofRestrict U ≫ f = q_O ≫ Y.ofRestrict W ≫ g := by
    rw [← Category.assoc, liftRestrict_ofRestrict, ← Category.assoc, liftRestrict_ofRestrict,
      Category.assoc, Category.assoc, hs.w]
  refine { w := hw, isLimit' := ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩ }
  have hcond : (s.fst ≫ X.ofRestrict U) ≫ f = (s.snd ≫ Y.ofRestrict W) ≫ g := by
    simpa only [Category.assoc] using s.condition
  let l : s.pt ⟶ Z := hs.lift (s.fst ≫ X.ofRestrict U) (s.snd ≫ Y.ofRestrict W) hcond
  have hl₁ : l ≫ p = s.fst ≫ X.ofRestrict U := hs.lift_fst _ _ hcond
  have hl₂ : l ≫ q = s.snd ≫ Y.ofRestrict W := hs.lift_snd _ _ hcond
  have hrange : Set.range l.hom.base ⊆ Set.range (Z.ofRestrict O).hom.base := by
    rintro _ ⟨w, rfl⟩
    have hw₁ := congrArg (fun k : s.pt ⟶ X ↦ k.hom.base w) hl₁
    have hw₂ := congrArg (fun k : s.pt ⟶ Y ↦ k.hom.base w) hl₂
    simp only [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base, ofRestrict_base,
      TopCat.coe_comp, Function.comp_apply] at hw₁ hw₂
    have hmem : l.hom.base w ∈ O :=
      ⟨Opens.mem_map.mpr (hw₁.symm ▸ (s.fst.hom.base w).property),
        Opens.mem_map.mpr (hw₂.symm ▸ (s.snd.hom.base w).property)⟩
    rw [range_ofRestrict]
    exact hmem
  let m : s.pt ⟶ Z.restrict O := liftOfIsOpenImmersion (Z.ofRestrict O) l hrange
  have hmZ : m ≫ Z.ofRestrict O = l := liftOfIsOpenImmersion_fac _ _ _
  have hm₁ : m ≫ p_O = s.fst := by
    rw [← cancel_mono (X.ofRestrict U), Category.assoc, liftRestrict_ofRestrict,
      ← Category.assoc, hmZ, hl₁]
  have hm₂ : m ≫ q_O = s.snd := by
    rw [← cancel_mono (Y.ofRestrict W), Category.assoc, liftRestrict_ofRestrict,
      ← Category.assoc, hmZ, hl₂]
  refine ⟨m, hm₁, hm₂, fun {m'} hm'₁ hm'₂ ↦ ?_⟩
  simp only [PullbackCone.mk_fst] at hm'₁
  simp only [PullbackCone.mk_snd] at hm'₂
  apply (cancel_mono (Z.ofRestrict O)).mp
  refine hs.hom_ext ?_ ?_
  · rw [Category.assoc, ← liftRestrict_ofRestrict p hOU, ← Category.assoc, hm'₁, ← hl₁, hmZ]
  · rw [Category.assoc, ← liftRestrict_ofRestrict q hOW, ← Category.assoc, hm'₂, ← hl₂, hmZ]

/-- *Pullback square in {name}`AdicSpace` along an open immersion on the left*: the pre-adic
pullback cone {lean}`PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom` has adic cone
point and therefore forms a pullback square in the full subcategory {name}`AdicSpace`. -/
theorem isPullback_pullbackConeOfLeft (i : X ⟶ S) [PreAdicSpace.IsOpenImmersion i.hom]
    (g : Y ⟶ S) :
    IsPullback
      (ObjectProperty.homMk
        (X := ⟨(PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).pt,
          PreAdicSpace.isAdic_of_isOpenImmersion Y.property
            (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).snd⟩)
        (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).fst)
      (ObjectProperty.homMk
        (X := ⟨(PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).pt,
          PreAdicSpace.isAdic_of_isOpenImmersion Y.property
            (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).snd⟩)
        (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).snd)
      i g :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι PreAdicSpace.isAdic)
    (IsPullback.of_isLimit (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit i.hom g.hom))

/-- *Adic spaces have pullbacks along open immersions on the left.* -/
instance hasPullback_of_isOpenImmersion_left (i : X ⟶ S) [PreAdicSpace.IsOpenImmersion i.hom]
    (g : Y ⟶ S) : HasPullback i g :=
  (isPullback_pullbackConeOfLeft i g).hasPullback

/-- *Adic spaces have pullbacks along open immersions on the right.* -/
instance hasPullback_of_isOpenImmersion_right (f : X ⟶ S) (i : Y ⟶ S)
    [PreAdicSpace.IsOpenImmersion i.hom] : HasPullback f i :=
  hasPullback_symmetry i f

/-- The full subcategory inclusion {lean}`AdicSpace ⥤ PreAdicSpace` preserves pullbacks along open
immersions on the left. -/
instance ι_preservesPullback_of_isOpenImmersion_left (i : X ⟶ S)
    [PreAdicSpace.IsOpenImmersion i.hom] (g : Y ⟶ S) :
    PreservesLimit (cospan i g) (ObjectProperty.ι PreAdicSpace.isAdic) :=
  preservesLimit_of_preserves_limit_cone (isPullback_pullbackConeOfLeft i g).isLimit <|
    (isLimitMapConePullbackConeEquiv (ObjectProperty.ι PreAdicSpace.isAdic)
      (isPullback_pullbackConeOfLeft i g).w).symm
      ((PreAdicSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit i.hom g.hom).ofIsoLimit
        (PullbackCone.ext (s := PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom)
          (Iso.refl _) (Category.id_comp _).symm (Category.id_comp _).symm))

/-- The full subcategory inclusion {lean}`AdicSpace ⥤ PreAdicSpace` preserves pullbacks along open
immersions on the right. -/
instance ι_preservesPullback_of_isOpenImmersion_right (f : X ⟶ S) (i : Y ⟶ S)
    [PreAdicSpace.IsOpenImmersion i.hom] :
    PreservesLimit (cospan f i) (ObjectProperty.ι PreAdicSpace.isAdic) :=
  preservesPullback_symmetry _ _ _

/-- *Base-change stability of open immersions in {name}`AdicSpace` (left leg)*: in any pullback
square {lean}`IsPullback p q i g` in {name}`AdicSpace` with {lean}`i.hom` an open immersion,
{lean}`q.hom` is an open immersion. -/
theorem isOpenImmersion_snd_of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {i : X ⟶ S} {g : Y ⟶ S}
    [PreAdicSpace.IsOpenImmersion i.hom] (hs : IsPullback p q i g) :
    PreAdicSpace.IsOpenImmersion q.hom := by
  let hpb := isPullback_pullbackConeOfLeft i g
  let e := hs.isoIsPullback _ _ hpb
  have he : (((ObjectProperty.ι PreAdicSpace.isAdic).mapIso e).hom ≫
      (PreAdicSpace.IsOpenImmersion.pullbackConeOfLeft i.hom g.hom).snd) = q.hom :=
    congrArg InducedCategory.Hom.hom (hs.isoIsPullback_hom_snd _ _ hpb)
  rw [← he]
  infer_instance

/-- *Base-change stability of open immersions in {name}`AdicSpace` (right leg)*: in any pullback
square {lean}`IsPullback p q f i` in {name}`AdicSpace` with {lean}`i.hom` an open immersion,
{lean}`p.hom` is an open immersion. -/
theorem isOpenImmersion_fst_of_isPullback {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {i : Y ⟶ S}
    [PreAdicSpace.IsOpenImmersion i.hom] (hs : IsPullback p q f i) :
    PreAdicSpace.IsOpenImmersion p.hom :=
  isOpenImmersion_snd_of_isPullback hs.flip

/-- Open immersions in {name}`AdicSpace` are stable under pullback on the left. -/
instance isOpenImmersion_pullback_snd_of_left (i : X ⟶ S) [PreAdicSpace.IsOpenImmersion i.hom]
    (g : Y ⟶ S) : PreAdicSpace.IsOpenImmersion (pullback.snd i g).hom :=
  isOpenImmersion_snd_of_isPullback (.of_hasPullback i g)

/-- Open immersions in {name}`AdicSpace` are stable under pullback on the right. -/
instance isOpenImmersion_pullback_fst_of_right (f : X ⟶ S) (i : Y ⟶ S)
    [PreAdicSpace.IsOpenImmersion i.hom] : PreAdicSpace.IsOpenImmersion (pullback.fst f i).hom :=
  isOpenImmersion_fst_of_isPullback (.of_hasPullback f i)

/-- The image of the base change of an open immersion {lean}`i` along {lean}`f` is the preimage
under {lean}`f` of the image of {lean}`i`. -/
theorem range_pullback_snd_of_isOpenImmersion_left (i : X ⟶ S) [PreAdicSpace.IsOpenImmersion i.hom]
    (f : Y ⟶ S) :
    Set.range (pullback.snd i f).hom.base = f.hom.base ⁻¹' Set.range i.hom.base := by
  have h : IsPullback (pullback.fst i f).hom (pullback.snd i f).hom i.hom f.hom :=
    (IsPullback.of_hasPullback i f).map (ObjectProperty.ι PreAdicSpace.isAdic)
  rw [← h.isoPullback_hom_snd, PreAdicSpace.comp_base, TopCat.coe_comp,
    Function.Surjective.range_comp ?_,
    PreAdicSpace.IsOpenImmersion.range_pullback_snd_of_left]
  exact (TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso _)).surjective

/-- The image of the base change of an open immersion {lean}`i` along {lean}`f` is the preimage
under {lean}`f` of the image of {lean}`i`. -/
theorem range_pullback_fst_of_isOpenImmersion_right (f : X ⟶ S) (i : Y ⟶ S)
    [PreAdicSpace.IsOpenImmersion i.hom] :
    Set.range (pullback.fst f i).hom.base = f.hom.base ⁻¹' Set.range i.hom.base := by
  rw [← pullbackSymmetry_hom_comp_snd, ObjectProperty.FullSubcategory.comp_hom,
    PreAdicSpace.comp_base, TopCat.coe_comp, Function.Surjective.range_comp ?_,
    range_pullback_snd_of_isOpenImmersion_left]
  exact (TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso
    ((ObjectProperty.ι PreAdicSpace.isAdic).mapIso (pullbackSymmetry f i)))).surjective

end TauCeti.AdicSpace
