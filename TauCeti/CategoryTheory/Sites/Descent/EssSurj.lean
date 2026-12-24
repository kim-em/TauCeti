/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj
public import TauCeti.CategoryTheory.Sites.Descent.PresheafHomMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Presheaves of morphisms of an extension along essentially surjective functors

Let $`D`, a
{name (scope := "TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj")}`CategoryTheory.Pseudofunctor.EssSurjExtension`
of $`F`, extend a pseudofunctor
$`F \colon \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \mathrm{Cat}` along essentially
surjective functors out of its fibres. A presheaf on {name}`CategoryTheory.Over` $`U` whose sections
over $`t : T \longrightarrow U` are the new arrows between the pullbacks of two objects along $`t`,
compatibly with restriction, is the presheaf of morphisms of
{name (scope := "TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj") (full := CategoryTheory.Pseudofunctor.EssSurjExtension.pseudofunctor)}`pseudofunctor`
of $`D`. If these presheaves are sheaves for objects coming from $`F`, then
{name (scope := "TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj")}`CategoryTheory.Pseudofunctor.EssSurjExtension.pseudofunctor`
of $`D` is a prestack.

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.EssSurjExtension.pullHom_eq`: the restriction maps of the
  presheaves of morphisms of
  {name (scope := "TauCeti.CategoryTheory.Bicategory.NaturalTransformation.EssSurj") (full := CategoryTheory.Pseudofunctor.EssSurjExtension.pseudofunctor)}`pseudofunctor`
  of $`D`.
* {forward}`CategoryTheory.Pseudofunctor.EssSurjExtension.presheafHomIso`: the identification of
  these presheaves.
* {forward}`CategoryTheory.Pseudofunctor.EssSurjExtension.isPrestack`: the prestack criterion.
-/

public section

universe v' u' v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.EssSurjExtension

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (D : F.EssSurjExtension)

/-- The pullback {name}`pullHom` in {lean}`D.pseudofunctor` of an arrow along {lean}`g` is its image
under {lean}`D.map`, composed with the composition isomorphisms of {lean}`D`. -/
lemma pullHom_eq {U U' T V : C} {x : D.obj (op U)} {y : D.obj (op U')} {t : T ⟶ U} {s : T ⟶ U'}
    (ψ : (D.map t.op).obj x ⟶ (D.map s.op).obj y) (g : V ⟶ T) (gt : V ⟶ U) (gs : V ⟶ U')
    (hgt : g ≫ t = gt) (hgs : g ≫ s = gs) :
    pullHom (F := D.pseudofunctor) (M₁ := x) (M₂ := y) (f₁ := t) (f₂ := s) ψ g gt gs hgt hgs =
      (D.mapComp t.op g.op gt.op (by rw [← hgt]; rfl)).hom.app x ≫ (D.map g.op).map ψ ≫
        (D.mapComp s.op g.op gs.op (by rw [← hgs]; rfl)).inv.app y := by
  -- The fibres and pullback functors of `D.pseudofunctor` are those of `D` by definition.
  exact congrArg₂ (fun a b ↦ a ≫ (D.map g.op).map ψ ≫ b)
    (D.pseudofunctor_mapComp'_hom_toNatTrans_app t.op.toLoc g.op.toLoc gt.op.toLoc _ x)
    (D.pseudofunctor_mapComp'_inv_toNatTrans_app s.op.toLoc g.op.toLoc gs.op.toLoc _ y)

section presheafHomIso

variable {U : C} (x y : D.obj (op U)) (P : (Over U)ᵒᵖ ⥤ Type v')
  (e : ∀ T : Over U, P.obj (op T) ≃ ((D.map T.hom.op).obj x ⟶ (D.map T.hom.op).obj y))
  (he : ∀ {T T' : Over U} (p : T' ⟶ T) (t : P.obj (op T)),
    (D.mapComp T.hom.op p.left.op T'.hom.op (by rw [← Over.w p]; rfl)).hom.app x ≫
        (D.map p.left.op).map (e T t) ≫
          (D.mapComp T.hom.op p.left.op T'.hom.op (by rw [← Over.w p]; rfl)).inv.app y =
      e T' (P.map p.op t))

/-- A presheaf {lean}`P` whose sections over $`T` correspond to the arrows between the pullbacks of
{lean}`x` and {lean}`y` to $`T`, compatibly with restriction, is the presheaf of morphisms from
{lean}`x` to {lean}`y` in {lean}`D.pseudofunctor`. -/
-- The body is exposed so that its components are definitionally the bijections `e T`.
@[expose] def presheafHomIso : P ≅ D.pseudofunctor.presheafHom (S := U) x y :=
  NatIso.ofComponents (fun T ↦ (e T.unop).toIso) fun p ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ (he p.unop t).symm.trans
      (D.pullHom_eq _ _ _ _ (Over.w p.unop) (Over.w p.unop)).symm

@[simp]
lemma presheafHomIso_hom_app_apply (T : (Over U)ᵒᵖ) (t : P.obj T) :
    (D.presheafHomIso x y P e he).hom.app T t = e T.unop t := (rfl)

@[simp]
lemma presheafHomIso_inv_app_apply (T : (Over U)ᵒᵖ)
    (ψ : (D.pseudofunctor.presheafHom (S := U) x y).obj T) :
    (D.presheafHomIso x y P e he).inv.app T ψ = (e T.unop).symm ψ := (rfl)

end presheafHomIso

/-- {lean}`D.pseudofunctor` is a prestack if its presheaves of morphisms between objects coming from
{lean}`F` are sheaves. -/
lemma isPrestack (J : GrothendieckTopology C)
    (h : ∀ {U : C} (x y : F.obj (.mk (op U))), Presheaf.IsSheaf (J.over U)
      (D.pseudofunctor.presheafHom (S := U) ((D.toObj (op U)).obj x) ((D.toObj (op U)).obj y))) :
    D.pseudofunctor.IsPrestack J where
  isSheaf {U} x y := (Presheaf.isSheaf_of_iso_iff (D.pseudofunctor.presheafHomIso
    ((D.toObj (op U)).objObjPreimageIso x) ((D.toObj (op U)).objObjPreimageIso y))).1 (h _ _)

end CategoryTheory.Pseudofunctor.EssSurjExtension
