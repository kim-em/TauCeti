/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Transport
public import TauCeti.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import TauCeti.CategoryTheory.Sites.Descent.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# Stacks transported along equivalences of their fibres

Let $`F \colon \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \operatorname{Cat}` be a
pseudofunctor and let $`e(U) \colon F(U) \simeq P(U)` be equivalences of categories, whose objects
and morphisms may live in other universes than those of the fibres of $`F`. The transported
pseudofunctor $`\operatorname{transport}(F, e)` ({name}`CategoryTheory.Pseudofunctor.transport`) is
a stack for a Grothendieck topology $`J` if and only if $`F` is
({forward}`CategoryTheory.Pseudofunctor.isStack_transport_iff`), and likewise for prestacks
({forward}`CategoryTheory.Pseudofunctor.isPrestack_transport_iff`).

Strong transformations only relate pseudofunctors with values in the same
{forward_lean (ns := CategoryTheory.Pseudofunctor.transport)}`Cat.{v, u}`, so the proof compares the
lifts $`\operatorname{ulift}(F)` and $`\operatorname{ulift}(\operatorname{transport}(F, e))`
({name}`CategoryTheory.Pseudofunctor.ulift`) to the common universes: the equivalences $`e(U)` give
a strong transformation between them whose components are equivalences, and
{name}`CategoryTheory.Pseudofunctor.isStack_iff_of_isEquivalence` and
{name}`CategoryTheory.Pseudofunctor.isStack_ulift_iff` apply.
-/

public section

universe v'' v' u'' u' v u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {P : Cᵒᵖ → Type u''} [∀ U, Category.{v''} (P U)] (e : ∀ U, F.obj (.mk U) ≌ P U)

namespace transport

/-- The equivalence between the fibres of the lifts of {lean}`F` and of {lean}`F.transport e` to
common universes, from {lean}`e`. -/
private abbrev uliftEquivalence (U : LocallyDiscrete Cᵒᵖ) :
    CategoryTheory.Equivalence ((F.ulift.{v'', u''}).obj U)
      (((F.transport e).ulift.{v', u'}).obj U) :=
  (ulift.equivalence F U).symm.trans
    ((transport.equivalence F e U).trans (ulift.equivalence (F.transport e) U))

/-- The naturality isomorphisms of
{forward}`CategoryTheory.Pseudofunctor.transport.uliftStrongTrans`: the unit of {lean}`e` inserted
between the pullback functor of {lean}`F` and the equivalence {lean}`e`. -/
private def uliftNatIso {U V : LocallyDiscrete Cᵒᵖ} (f : U ⟶ V) :
    (F.ulift.{v'', u''}.map f).toFunctor ⋙ (uliftEquivalence F e V).functor ≅
      (uliftEquivalence F e U).functor ⋙ ((F.transport e).ulift.{v', u'}.map f).toFunctor :=
  -- Up to the identities `ulift.equivalence ⋙ (ulift.equivalence).inverse = 𝟭`, which hold by
  -- definition, both sides are `F(f)` conjugated by `e`, with the unit of `e U.as` between them.
  Functor.isoWhiskerLeft (ulift.equivalence F U).inverse
    (Functor.isoWhiskerRight (transport.equivalence F e U).unitIso
      ((F.map f).toFunctor ⋙ (transport.equivalence F e V).functor ⋙
        (ulift.equivalence (F.transport e) V).functor))

/-- The unit law of {forward}`CategoryTheory.Pseudofunctor.transport.uliftStrongTrans`,
componentwise and before lifting the universes: the unit isomorphism of {lean}`F.transport e` at the
image of {lean}`y`, after the unit of {lean}`e`, is the image of the unit isomorphism of {lean}`F`
at {lean}`y`. -/
private lemma map_unit_comp_mapId'_hom (U : LocallyDiscrete Cᵒᵖ) (y : F.obj U) :
    (transport.equivalence F e U).functor.map
        ((F.map (𝟙 U)).toFunctor.map ((transport.equivalence F e U).unit.app y)) ≫
        ((F.transport e).mapId' (𝟙 U) rfl).hom.toNatTrans.app
          ((transport.equivalence F e U).functor.obj y) =
      (transport.equivalence F e U).functor.map ((F.mapId' (𝟙 U) rfl).hom.toNatTrans.app y) := by
  rw [mapId'_eq_mapId, transport_mapId_hom_toNatTrans_app, ← Functor.map_comp_assoc,
    ← F.mapId'_eq_mapId]
  -- The unit of `e` ends at `(e.functor ⋙ e.inverse).obj y`, which is `e.inverse.obj
  -- (e.functor.obj y)` only after unfolding `Functor.comp`, hence `erw`.
  erw [mapId'_hom_naturality]
  simp only [Functor.id_obj, Functor.map_comp, Category.assoc]
  exact (congrArg (_ ≫ ·) ((transport.equivalence F e U).functor_unit_comp y)).trans
    (Category.comp_id _)

/-- The composition law of {forward}`CategoryTheory.Pseudofunctor.transport.uliftStrongTrans`,
componentwise and before lifting the universes. -/
private lemma map_unit_comp_mapComp'_hom {U₀ U₁ U₂ : LocallyDiscrete Cᵒᵖ} (f : U₀ ⟶ U₁)
    (g : U₁ ⟶ U₂) (y : F.obj U₀) :
    (transport.equivalence F e U₂).functor.map
        ((F.map (f ≫ g)).toFunctor.map ((transport.equivalence F e U₀).unit.app y)) ≫
        ((F.transport e).mapComp' f g (f ≫ g) rfl).hom.toNatTrans.app
          ((transport.equivalence F e U₀).functor.obj y) =
      (transport.equivalence F e U₂).functor.map
        ((F.mapComp' f g (f ≫ g) rfl).hom.toNatTrans.app y) ≫
        (transport.equivalence F e U₂).functor.map ((F.map g).toFunctor.map
          ((transport.equivalence F e U₁).unit.app ((F.map f).toFunctor.obj y))) ≫
        (transport.equivalence F e U₂).functor.map ((F.map g).toFunctor.map
          ((transport.equivalence F e U₁).inverse.map ((transport.equivalence F e U₁).functor.map
            ((F.map f).toFunctor.map ((transport.equivalence F e U₀).unit.app y))))) := by
  rw [transport_mapComp'_hom_toNatTrans_app]
  simp only [← Functor.map_comp, Equivalence.unit_naturality]
  rw [Functor.map_comp (F.map g).toFunctor]
  -- The unit of `e` ends at `(e.functor ⋙ e.inverse).obj y`, which is `e.inverse.obj
  -- (e.functor.obj y)` only after unfolding `Functor.comp`, so the naturality of the composition
  -- isomorphism of `F` is applied as a term.
  exact (Functor.map_comp _ _ _).symm.trans
    (congrArg _ (mapComp'_hom_naturality_assoc F f g (f ≫ g) rfl _ _))

/-- The strong transformation from the lift of {lean}`F` to the lift of {lean}`F.transport e`, whose
components are the equivalences {lean}`e`. -/
private def uliftStrongTrans :
    StrongTrans (F.ulift.{v'', u''}) ((F.transport e).ulift.{v', u'}) where
  app U := (uliftEquivalence F e U).functor.toCatHom
  naturality f := Cat.Hom.isoMk (uliftNatIso F e f)
  naturality_naturality η :=
    naturality_naturality_of_locallyDiscrete (F.ulift.{v'', u''}) ((F.transport e).ulift.{v', u'})
      _ (fun f ↦ Cat.Hom.isoMk (uliftNatIso F e f)) η
  -- The morphisms of the lifted fibres are those of `F` and of `F.transport e`, wrapped by
  -- `ulift.equivalence`, so each componentwise law is the image of the corresponding law in the
  -- fibres of `F.transport e`.
  naturality_id U :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun _ ↦
      congrArg (ulift.equivalence (F.transport e) U).functor.map
        (map_unit_comp_mapId'_hom F e U _)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun _ ↦
      congrArg (ulift.equivalence.{v', u'} (F.transport e) _).functor.map
        (map_unit_comp_mapComp'_hom F e f g _)

/-- The components of {name}`uliftStrongTrans` are equivalences. -/
private lemma isEquivalence_uliftStrongTrans_app (U : LocallyDiscrete Cᵒᵖ) :
    ((uliftStrongTrans F e).app U).toFunctor.IsEquivalence :=
  (uliftEquivalence F e U).isEquivalence_functor

end transport

variable {J : GrothendieckTopology C}

/-- *Transport preserves prestacks*: {lean}`F.transport e` is a prestack for {lean}`J` if and only
if {lean}`F` is. -/
theorem isPrestack_transport_iff : (F.transport e).IsPrestack J ↔ F.IsPrestack J :=
  (isPrestack_ulift_iff.{v', u'} (F.transport e)).symm.trans
    ((isPrestack_iff_of_isEquivalence (transport.uliftStrongTrans F e)
      fun _ ↦ transport.isEquivalence_uliftStrongTrans_app F e _).symm.trans
        (isPrestack_ulift_iff.{v'', u''} F))

/-- *Transport preserves stacks*: {lean}`F.transport e` is a stack for {lean}`J` if and only if
{lean}`F` is. -/
theorem isStack_transport_iff : (F.transport e).IsStack J ↔ F.IsStack J :=
  (isStack_ulift_iff.{v', u'} (F.transport e)).symm.trans
    ((isStack_iff_of_isEquivalence (transport.uliftStrongTrans F e)
      fun _ ↦ transport.isEquivalence_uliftStrongTrans_app F e _).symm.trans
        (isStack_ulift_iff.{v'', u''} F))

end CategoryTheory.Pseudofunctor
