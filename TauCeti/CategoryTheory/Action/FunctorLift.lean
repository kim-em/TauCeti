/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting a functor with natural monoid actions to a functor into actions

Let $`F \colon D \to V` be a functor and let $`G` be a monoid. Suppose that each object $`F(X)`
carries an action $`\rho(X)`, a monoid homomorphism from $`G` to $`\operatorname{End}(F(X))` and
that the morphisms $`F(f)` commute with these actions. Then $`F` lifts to a functor
$`D \to \operatorname{Action}(V, G)`. Conversely, every functor $`D \to \operatorname{Action}(V, G)`
arises in this way from its composite with the forgetful functor. This is used to describe a functor
whose values carry a compatible action of a monoid as a functor into the category of actions.

## Main results

* {forward}`CategoryTheory.Functor.toAction`: the lift of $`F` to a functor
  $`D \to \operatorname{Action}(V, G)`.
* {forward}`CategoryTheory.Functor.toAction_obj_V`, {forward}`CategoryTheory.Functor.toAction_obj_ρ`
  and {forward}`CategoryTheory.Functor.toAction_map_hom`: the values of
  {forward (full := CategoryTheory.Functor.toAction)}`toAction` on objects and morphisms.
* {forward}`CategoryTheory.Functor.toAction_comp_forget`: composing
  {forward (full := CategoryTheory.Functor.toAction)}`toAction` with {name}`Action.forget` gives
  back $`F`.
* {forward}`CategoryTheory.Functor.toActionCompForgetIso`: the isomorphism form of
  {forward (full := CategoryTheory.Functor.toAction_comp_forget)}`toAction_comp_forget`, with the
  lemmas
  {forward (full := CategoryTheory.Functor.toActionCompForgetIso_hom_app)}`toActionCompForgetIso_hom_app`
  and
  {forward (full := CategoryTheory.Functor.toActionCompForgetIso_inv_app)}`toActionCompForgetIso_inv_app`.
* {forward}`CategoryTheory.Functor.comp_toAction`: precomposition commutes with
  {forward (full := CategoryTheory.Functor.toAction)}`toAction`.
* {forward}`CategoryTheory.Functor.toActionMap` and {forward}`CategoryTheory.Functor.toActionIso`: a
  natural transformation (respectively isomorphism) that commutes with the actions lifts to the
  lifted functors, with the lemmas
  {forward (full := CategoryTheory.Functor.toActionMap_app_hom)}`toActionMap_app_hom`,
  {forward (full := CategoryTheory.Functor.toActionIso_hom_app_hom)}`toActionIso_hom_app_hom` and
  {forward (full := CategoryTheory.Functor.toActionIso_inv_app_hom)}`toActionIso_inv_app_hom`.
* {forward}`CategoryTheory.Functor.toAction_additive` and
  {forward}`CategoryTheory.Functor.toAction_linear`: the lift of an additive (respectively linear)
  functor is additive (respectively linear).
* {forward}`CategoryTheory.Functor.action_ρ_naturality`: the action of a functor into
  $`\operatorname{Action}(V, G)` is natural.
* {forward}`CategoryTheory.Functor.toAction_comp_forget_self`: lifting the composite of a functor
  $`T \colon D \to \operatorname{Action}(V, G)` with {name}`Action.forget` and its actions gives
  back $`T`.
* {forward}`CategoryTheory.Functor.actionFunctorEquiv`: functors
  $`D \to \operatorname{Action}(V, G)` correspond to pairs of a functor $`D \to V` and a natural
  family of actions of $`G`, with the lemmas
  {forward (full := CategoryTheory.Functor.actionFunctorEquiv_apply)}`actionFunctorEquiv_apply` and
  {forward (full := CategoryTheory.Functor.actionFunctorEquiv_symm_apply)}`actionFunctorEquiv_symm_apply`.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {D : Type*} [Category D] {V : Type*} [Category V] {G : Type*} [Monoid G]
  (F : D ⥤ V) (ρ : ∀ X, G →* End (F.obj X))
  (naturality : ∀ (g : G) {X Y : D} (f : X ⟶ Y),
    (ρ X g).asHom ≫ F.map f = F.map f ≫ (ρ Y g).asHom)

/-- A functor {lean}`F : D ⥤ V` with an action $`\rho X` of a monoid {lean}`G` on each $`F(X)`,
such that each $`F(f)` commutes with the actions, lifts to a functor {lean}`D ⥤ Action V G`. -/
-- The objects must unfold, so that the lemmas below have the types `F.obj X`.
@[expose] def toAction : D ⥤ Action V G where
  obj X := ⟨F.obj X, ρ X⟩
  map f := ⟨F.map f, fun g => naturality g f⟩
  map_id X := by ext; simp
  map_comp f g := by ext; simp

/-- The underlying object of {lean}`F.toAction ρ naturality` at {lean}`X` is {lean}`F.obj X`. -/
@[simp]
theorem toAction_obj_V (X : D) : ((F.toAction ρ naturality).obj X).V = F.obj X :=
  (rfl)

/-- The action of {lean}`F.toAction ρ naturality` at {lean}`X` is {lean}`ρ X`. -/
@[simp]
theorem toAction_obj_ρ (X : D) : ((F.toAction ρ naturality).obj X).ρ = ρ X :=
  (rfl)

/-- The underlying morphism of {lean}`F.toAction ρ naturality` at {lean}`f` is {lean}`F.map f`. -/
@[simp]
theorem toAction_map_hom {X Y : D} (f : X ⟶ Y) :
    ((F.toAction ρ naturality).map f).hom = F.map f :=
  (rfl)

/-- Forgetting the action of {lean}`F.toAction ρ naturality` gives back {lean}`F`. -/
@[simp]
theorem toAction_comp_forget : F.toAction ρ naturality ⋙ Action.forget V G = F :=
  (rfl)

/-- Forgetting the action of {lean}`F.toAction ρ naturality` is isomorphic to {lean}`F`. -/
def toActionCompForgetIso : F.toAction ρ naturality ⋙ Action.forget V G ≅ F :=
  Iso.refl _

/-- The components of {name}`toActionCompForgetIso` are identities. -/
@[simp]
theorem toActionCompForgetIso_hom_app (X : D) :
    (F.toActionCompForgetIso ρ naturality).hom.app X = 𝟙 (F.obj X) :=
  (rfl)

/-- The components of the inverse of {name}`toActionCompForgetIso` are identities. -/
@[simp]
theorem toActionCompForgetIso_inv_app (X : D) :
    (F.toActionCompForgetIso ρ naturality).inv.app X = 𝟙 (F.obj X) :=
  (rfl)

/-- Precomposition with a functor {lean}`K` commutes with {name}`toAction`. -/
theorem comp_toAction {E : Type*} [Category E] (K : E ⥤ D) :
    K ⋙ F.toAction ρ naturality =
      (K ⋙ F).toAction (fun X => ρ (K.obj X)) (fun g _ _ f => naturality g (K.map f)) :=
  (rfl)

/-- The lift of an additive functor to {lean}`Action V G` is additive. -/
instance toAction_additive [Preadditive D] [Preadditive V] [F.Additive] :
    (F.toAction ρ naturality).Additive where
  map_add := by
    intros
    ext
    exact F.map_add

/-- The lift of an {lean}`R`-linear functor to {lean}`Action V G` is {lean}`R`-linear. -/
instance toAction_linear {R : Type*} [Semiring R] [Preadditive D] [Preadditive V]
    [CategoryTheory.Linear R D] [CategoryTheory.Linear R V] [F.Linear R] :
    (F.toAction ρ naturality).Linear R where
  map_smul _ _ := by
    ext
    exact F.map_smul _ _

/-- The actions of a functor {lean}`T : D ⥤ Action V G` on the values of
{lean}`T ⋙ Action.forget V G` commute with the images of morphisms. -/
theorem action_ρ_naturality (T : D ⥤ Action V G) (g : G) {X Y : D} (f : X ⟶ Y) :
    ((T.obj X).ρ g).asHom ≫ (T ⋙ Action.forget V G).map f =
      (T ⋙ Action.forget V G).map f ≫ ((T.obj Y).ρ g).asHom :=
  (T.map f).comm g

/-- Lifting {lean}`T ⋙ Action.forget V G` with the actions of the values of {lean}`T` gives back
{lean}`T`. -/
@[simp]
theorem toAction_comp_forget_self (T : D ⥤ Action V G) :
    (T ⋙ Action.forget V G).toAction (fun X => (T.obj X).ρ) (action_ρ_naturality T) = T :=
  (rfl)

/-- Functors {lean}`D ⥤ Action V G` correspond to functors $`F \colon D \to V` together with actions
$`\rho X` of {lean}`G` on the objects $`F(X)` such that each $`F(f)` commutes with the actions.
-/
def actionFunctorEquiv : (D ⥤ Action V G) ≃
    Σ F : D ⥤ V, {ρ : ∀ X, G →* End (F.obj X) //
      ∀ (g : G) {X Y : D} (f : X ⟶ Y), (ρ X g).asHom ≫ F.map f = F.map f ≫ (ρ Y g).asHom} where
  toFun T := ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩
  invFun p := p.1.toAction p.2.val p.2.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- {name}`actionFunctorEquiv` sends {lean}`T` to {lean}`T ⋙ Action.forget V G` with the actions of
the values of {lean}`T`. -/
@[simp]
theorem actionFunctorEquiv_apply (T : D ⥤ Action V G) :
    actionFunctorEquiv T =
      ⟨T ⋙ Action.forget V G, fun X => (T.obj X).ρ, action_ρ_naturality T⟩ :=
  (rfl)

/-- The inverse of {name}`actionFunctorEquiv` is the lift {name}`toAction`. -/
@[simp]
theorem actionFunctorEquiv_symm_apply :
    actionFunctorEquiv.symm ⟨F, ρ, naturality⟩ = F.toAction ρ naturality :=
  (rfl)

section Maps

variable {F} {ρ} {naturality} (F' : D ⥤ V) (ρ' : ∀ X, G →* End (F'.obj X))
  (naturality' : ∀ (g : G) {X Y : D} (f : X ⟶ Y),
    (ρ' X g).asHom ≫ F'.map f = F'.map f ≫ (ρ' Y g).asHom)

/-- A natural transformation $`\alpha : F \longrightarrow F'` whose components commute with the
actions lifts to a natural transformation between the lifted functors. -/
def toActionMap (α : F ⟶ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.app X = α.app X ≫ (ρ' X g).asHom) :
    F.toAction ρ naturality ⟶ F'.toAction ρ' naturality' where
  app X := ⟨α.app X, fun g => comm g X⟩
  naturality _ _ f := by
    ext
    exact α.naturality f

/-- The underlying morphism of the component of {name}`toActionMap` at {lean}`X` is {lean}`α.app X`.
-/
@[simp]
theorem toActionMap_app_hom (α : F ⟶ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.app X = α.app X ≫ (ρ' X g).asHom) (X : D) :
    ((toActionMap (naturality := naturality) F' ρ' naturality' α comm).app X).hom = α.app X :=
  (rfl)

/-- A natural isomorphism $`\alpha : F \cong F'` whose components commute with the actions lifts to
a natural isomorphism between the lifted functors. -/
def toActionIso (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom) :
    F.toAction ρ naturality ≅ F'.toAction ρ' naturality' :=
  NatIso.ofComponents (fun X => Action.mkIso (α.app X) fun g => comm g X) fun f => by
    ext
    exact α.hom.naturality f

/-- The underlying morphism of the component of {name}`toActionIso` at {lean}`X` is
{lean}`α.hom.app X`. -/
@[simp]
theorem toActionIso_hom_app_hom (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom)
    (X : D) :
    ((toActionIso (naturality := naturality) F' ρ' naturality' α comm).hom.app X).hom =
      α.hom.app X :=
  (rfl)

/-- The underlying morphism of the inverse component of {name}`toActionIso` at {lean}`X` is
{lean}`α.inv.app X`. -/
@[simp]
theorem toActionIso_inv_app_hom (α : F ≅ F')
    (comm : ∀ (g : G) (X : D), (ρ X g).asHom ≫ α.hom.app X = α.hom.app X ≫ (ρ' X g).asHom)
    (X : D) :
    ((toActionIso (naturality := naturality) F' ρ' naturality' α comm).inv.app X).hom =
      α.inv.app X :=
  (rfl)

end Maps

end CategoryTheory.Functor
