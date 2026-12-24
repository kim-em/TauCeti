/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import TauCeti.CategoryTheory.Comma.Over.CostructuredArrow

set_option doc.verso true

/-!
# Presheaves over a representable presheaf

For an object $`X` of a category $`C`, presheaves of types on $`C` lying over the representable
presheaf $`\operatorname{yoneda}(X)` are the same as presheaves of types on the slice category
$`\operatorname{Over}(X)`. This specializes Mathlib's
{name}`CategoryTheory.overEquivPresheafCostructuredArrow`, which identifies presheaves over any
presheaf $`A` with presheaves on $`\operatorname{CostructuredArrow}(\operatorname{yoneda}, A)`,
using that $`\operatorname{Over}(X)` is equivalent to $`\operatorname{CostructuredArrow}(F, F(X))`
for any fully faithful functor $`F`, in particular for {name}`CategoryTheory.yoneda`
({name}`CategoryTheory.Functor.FullyFaithful.overEquivCostructuredArrow`). Under this equivalence
the presheaf $`\operatorname{yoneda}(Y) \to \operatorname{yoneda}(X)` induced by an object $`Y` of
$`\operatorname{Over}(X)` goes to the representable presheaf $`\operatorname{yoneda}(Y)` on
$`\operatorname{Over}(X)`.

## Main definitions

* {forward}`TauCeti.overYonedaEquivPresheafOver` $`X`: the equivalence between
  $`\operatorname{Over}(\operatorname{yoneda}(X))` and presheaves of types on
  $`\operatorname{Over}(X)`.
* {forward}`TauCeti.overYonedaEquivPresheafOverYonedaIso` $`X`: the equivalence sends the object
  $`\operatorname{yoneda}(Y.\mathrm{hom})` of $`\operatorname{Over}(\operatorname{yoneda}(X))` to
  $`\operatorname{yoneda}(Y)`, naturally in $`Y \in \operatorname{Over}(X)`.
* {forward}`CategoryTheory.Over.overYonedaEquivPresheafOverHomEquiv` $`Y` $`F`: the resulting
  bijection between morphisms from the image under {name}`CategoryTheory.yoneda` of the structure
  morphism of $`Y` to $`F` over $`\operatorname{yoneda}(X)` and morphisms from the representable
  presheaf $`\operatorname{yoneda}(Y)` on $`\operatorname{Over}(X)`.

## References

* M. Kashiwara, P. Schapira, _Categories and Sheaves_, Lemma 1.4.12
-/

public section

universe v u

namespace TauCeti

open CategoryTheory Opposite OverPresheafAux

variable {C : Type u} [Category.{v} C]

/-- Presheaves of types on {lean}`C` lying over the representable presheaf {lean}`yoneda.obj X` are
equivalent to presheaves of types on the slice category {lean}`Over X`. -/
@[expose]
noncomputable def overYonedaEquivPresheafOver (X : C) :
    Over (yoneda.obj X) ≌ ((Over X)ᵒᵖ ⥤ Type v) :=
  (overEquivPresheafCostructuredArrow (yoneda.obj X)).trans
    (Yoneda.fullyFaithful.overEquivCostructuredArrow X).op.symm.congrLeft

/-- The value at {lean}`Y : Over X` of the presheaf attached to
$`p : F \to \operatorname{yoneda}(X)` consists of the sections of {lean}`F` over {lean}`Y.left` that
$`p` sends to {lean}`Y.hom`. -/
@[simp]
lemma overYonedaEquivPresheafOver_functor_obj_obj (X : C) (F : Over (yoneda.obj X)) (Y : Over X) :
    ((overYonedaEquivPresheafOver X).functor.obj F).obj (op Y) =
      OverArrows F.hom (yoneda.map Y.hom) := rfl

@[simp]
lemma overYonedaEquivPresheafOver_functor_obj_map (X : C) (F : Over (yoneda.obj X)) {Y Z : Over X}
    (f : Y ⟶ Z) :
    ((overYonedaEquivPresheafOver X).functor.obj F).map f.op =
      TypeCat.ofHom fun u ↦ u.map₂ f.left (by simp [← Functor.map_comp]) := rfl

@[simp]
lemma overYonedaEquivPresheafOver_functor_map_app (X : C) {F G : Over (yoneda.obj X)}
    (ε : F ⟶ G) (Y : Over X) :
    ((overYonedaEquivPresheafOver X).functor.map ε).app (op Y) =
      TypeCat.ofHom fun u ↦ u.map₁ ε.left (Over.w ε) := rfl

/-- The inverse of {lean}`overYonedaEquivPresheafOver X` restricts a presheaf on {lean}`Over X` to
{lean}`CostructuredArrow yoneda (yoneda.obj X)` and applies the inverse of Mathlib's
{name}`overEquivPresheafCostructuredArrow`. -/
lemma overYonedaEquivPresheafOver_inverse_obj (X : C) (P : (Over X)ᵒᵖ ⥤ Type v) :
    (overYonedaEquivPresheafOver X).inverse.obj P =
      (overEquivPresheafCostructuredArrow (yoneda.obj X)).inverse.obj
        ((Yoneda.fullyFaithful.overEquivCostructuredArrow X).inverse.op ⋙ P) := rfl

/-- The equivalence {lean}`overYonedaEquivPresheafOver X` sends the presheaf
$`\operatorname{yoneda}(Y)` lying over {lean}`yoneda.obj X` through the image under
{name}`CategoryTheory.yoneda` of the structure morphism of $`Y` to the representable presheaf
$`\operatorname{yoneda}(Y)` on {lean}`Over X`, naturally in $`Y \in \operatorname{Over}(X)`. -/
noncomputable def overYonedaEquivPresheafOverYonedaIso (X : C) :
    Over.post yoneda ⋙ (overYonedaEquivPresheafOver X).functor ≅ yoneda :=
  Functor.isoWhiskerLeft (Yoneda.fullyFaithful.overEquivCostructuredArrow X).functor
    (Functor.isoWhiskerRight
      (CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow (yoneda.obj X)) _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight uliftYonedaIsoYoneda.{v}.symm _) ≪≫
    Functor.FullyFaithful.compUliftYonedaCompWhiskeringLeft
      (Yoneda.fullyFaithful.overEquivCostructuredArrow X).fullyFaithfulFunctor ≪≫
    uliftYonedaIsoYoneda

lemma overYonedaEquivPresheafOverYonedaIso_inv_app_app_val (X : C) (Y Z : Over X) (f : Z ⟶ Y) :
    (((overYonedaEquivPresheafOverYonedaIso X).inv.app Y).app (op Z) f).val = f.left := (rfl)

lemma overYonedaEquivPresheafOverYonedaIso_hom_app_app_left (X : C) (Y Z : Over X)
    (u : ((Over.post yoneda ⋙ (overYonedaEquivPresheafOver X).functor).obj Y).obj (op Z)) :
    (((overYonedaEquivPresheafOverYonedaIso X).hom.app Y).app (op Z) u).left = u.val := by
  rw [← overYonedaEquivPresheafOverYonedaIso_inv_app_app_val, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, Iso.hom_inv_id_app]
  rfl

/-- Morphisms in {lean}`Over (yoneda.obj X)` from {lean}`yoneda.obj Y` lying over
{lean}`yoneda.obj X` through {lean}`yoneda.map Y.hom` correspond to morphisms from the representable
presheaf {lean}`yoneda.obj Y` on {lean}`Over X`, through the equivalence
{lean}`overYonedaEquivPresheafOver X`. -/
noncomputable def _root_.CategoryTheory.Over.overYonedaEquivPresheafOverHomEquiv {X : C}
    (Y : Over X) (F : Over (yoneda.obj X)) :
    (Over.mk (yoneda.map Y.hom) ⟶ F) ≃
      (yoneda.obj Y ⟶ (overYonedaEquivPresheafOver X).functor.obj F) where
  toFun g := (overYonedaEquivPresheafOverYonedaIso X).inv.app Y ≫
    (overYonedaEquivPresheafOver X).functor.map g
  invFun g := (overYonedaEquivPresheafOver X).functor.preimage
    ((overYonedaEquivPresheafOverYonedaIso X).hom.app Y ≫ g)
  left_inv g := by simp
  right_inv g := by simp

/-- {lean}`Over.overYonedaEquivPresheafOverHomEquiv Y F` applies the equivalence and precomposes
with the comparison {lean}`overYonedaEquivPresheafOverYonedaIso X`. -/
@[simp]
lemma _root_.CategoryTheory.Over.overYonedaEquivPresheafOverHomEquiv_apply {X : C} (Y : Over X)
    (F : Over (yoneda.obj X)) (g : Over.mk (yoneda.map Y.hom) ⟶ F) :
    Over.overYonedaEquivPresheafOverHomEquiv Y F g =
      (overYonedaEquivPresheafOverYonedaIso X).inv.app Y ≫
        (overYonedaEquivPresheafOver X).functor.map g :=
  (rfl)

/-- The inverse of {lean}`Over.overYonedaEquivPresheafOverHomEquiv Y F` takes the preimage under the
equivalence after composing with the comparison {lean}`overYonedaEquivPresheafOverYonedaIso X`. -/
@[simp]
lemma _root_.CategoryTheory.Over.overYonedaEquivPresheafOverHomEquiv_symm_apply {X : C}
    (Y : Over X) (F : Over (yoneda.obj X))
    (g : yoneda.obj Y ⟶ (overYonedaEquivPresheafOver X).functor.obj F) :
    (Over.overYonedaEquivPresheafOverHomEquiv Y F).symm g =
      (overYonedaEquivPresheafOver X).functor.preimage
        ((overYonedaEquivPresheafOverYonedaIso X).hom.app Y ≫ g) :=
  (rfl)

end TauCeti
