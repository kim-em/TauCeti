/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Sites.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoidal structure of sheaf pushforward and pullback

Let $`A` be a monoidal category and $`u : (C, J) \to (D, K)` a continuous functor between sites.
Equip $`\operatorname{Sheaf}(J, A)` and $`\operatorname{Sheaf}(K, A)` with the tensor product
obtained by sheafifying the sectionwise tensor product
({name}`CategoryTheory.Sheaf.monoidalCategory`). The pushforward $`u_*` =
{name}`CategoryTheory.Functor.sheafPushforwardContinuous` applied to $`u`, $`A`, $`J`, $`K` is the
sheafification of the restriction of underlying presheaves along $`u`, so it is lax monoidal: its
tensor map $`u_* F \otimes u_* G \longrightarrow u_*(F \otimes G)` is induced by
{name (full := CategoryTheory.Sheaf.toTensorObj)}`Sheaf.toTensorObj` of $`F` and $`G` restricted
along $`u`, and its unit map by
{name (full := CategoryTheory.Sheaf.toTensorUnit)}`Sheaf.toTensorUnit`. When $`u_*` has a left
adjoint, the pullback $`u^*` = {name}`CategoryTheory.Functor.sheafPullback` applied to $`u`, $`A`,
$`J`, $`K`, Mathlib's
{name (full := CategoryTheory.Adjunction.leftAdjointOplaxMonoidal)}`Adjunction.leftAdjointOplaxMonoidal`
makes $`u^*` oplax monoidal, with tensor comparison
$`u^*(F \otimes G) \longrightarrow u^* F \otimes u^* G` adjoint to the units of $`u^* \dashv u_*`
followed by the tensor map of $`u_*`.

## Main declarations

* {forward}`CategoryTheory.Functor.sheafPushforwardContinuousLaxMonoidal`: the lax monoidal
  structure on {name}`CategoryTheory.Functor.sheafPushforwardContinuous` applied to $`u`, $`A`,
  $`J`, $`K`, whose tensor and unit maps are characterised by
  {forward}`CategoryTheory.Functor.toTensorObj_comp_sheafPushforwardContinuous_μ_hom` and
  {forward}`CategoryTheory.Functor.toTensorUnit_comp_sheafPushforwardContinuous_ε_hom`.
* {forward}`CategoryTheory.Functor.sheafPullbackOplaxMonoidal`: the oplax monoidal structure on
  {name}`CategoryTheory.Functor.sheafPullback` applied to $`u`, $`A`, $`J`, $`K`, the left adjoint
  of the lax monoidal pushforward.
* {forward}`CategoryTheory.Functor.toTensorObj_app_comp_unit_app_comp_sheafPullback_δ_app`: on
  sections, the tensor comparison of $`u^*` sends the image of the sectionwise tensor product
  $`F \otimes G` of the underlying presheaves under the unit of $`u^* \dashv u_*` to the tensor
  product of the units.
* {forward}`CategoryTheory.Functor.toTensorUnit_app_comp_unit_app_comp_sheafPullback_η_app`: the
  same sections formula for the unit comparison of $`u^*`.
-/

public section

open CategoryTheory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor

attribute [local instance] Sheaf.monoidalCategory

variable {C D : Type*} [Category* C] [Category* D] (u : C ⥤ D) (A : Type*) [Category* A]
  [MonoidalCategory A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasWeakSheafify J A] [HasWeakSheafify K A] [(J.W (A := A)).IsMonoidal]
  [(K.W (A := A)).IsMonoidal] [u.IsContinuous J K]

/-- The lax monoidal structure on the restriction along {lean}`u` of underlying presheaves of
sheaves, transported from the composite of the lax monoidal {lean}`sheafToPresheaf K A` with the
strict monoidal restriction along {lean}`u.op`. It is the auxiliary structure from which
{forward}`sheafPushforwardContinuousLaxMonoidal` is obtained by sheafifying. -/
@[instance_reducible]
noncomputable def sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal :
    letI := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
    (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).LaxMonoidal :=
  letI := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  Functor.LaxMonoidal.transport (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm

/-- The pushforward of sheaves along {lean}`u` is lax monoidal. On underlying presheaves it is the
restriction along {lean}`u`, which is strict monoidal, and {lean}`sheafToPresheaf J A` is lax
monoidal as the right adjoint of the monoidal sheafification; sheafifying again recovers $`u_*`
through {name}`sheafificationIso`. Its tensor and unit maps are characterised by
{forward}`toTensorObj_comp_sheafPushforwardContinuous_μ_hom` and
{forward}`toTensorUnit_comp_sheafPushforwardContinuous_ε_hom`. -/
noncomputable instance sheafPushforwardContinuousLaxMonoidal :
    (u.sheafPushforwardContinuous A J K).LaxMonoidal :=
  letI := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  Functor.LaxMonoidal.transport (F := (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) ⋙
      presheafToSheaf J A) (associator _ _ _ ≪≫
    isoWhiskerLeft _ (sheafificationNatIso J A).symm ≪≫ rightUnitor _)

/-- The tensor map of the pushforward of sheaves along {lean}`u` restricts along
{name}`Sheaf.toTensorObj` to the restriction of {name}`Sheaf.toTensorObj` along {lean}`u`; by
{name}`Sheaf.tensorObj_hom_ext` this characterises it. -/
@[reassoc]
lemma toTensorObj_comp_sheafPushforwardContinuous_μ_hom (F G : Sheaf K A) :
    Sheaf.toTensorObj ((u.sheafPushforwardContinuous A J K).obj F)
        ((u.sheafPushforwardContinuous A J K).obj G) ≫
      (μ (u.sheafPushforwardContinuous A J K) F G).hom =
    Functor.whiskerLeft u.op (Sheaf.toTensorObj F G) := by
  let := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  let := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  rw [sheafPushforwardContinuousLaxMonoidal, LaxMonoidal.transport_μ, comp_μ,
    sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal, LaxMonoidal.transport_μ, comp_μ,
    sheafToPresheaf_μ_eq_toTensorObj]
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, associator_inv_app,
    associator_hom_app, isoWhiskerLeft_inv, isoWhiskerLeft_hom, whiskerLeft_app,
    rightUnitor_inv_app, rightUnitor_hom_app, Iso.symm_inv, Iso.symm_hom, sheafificationNatIso,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Category.id_comp, Category.comp_id]
  rw [Sheaf.toTensorObj_def, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]
  -- Restriction along `u.op` is strict monoidal: its tensor map is the identity by definition.
  have hW : μ ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op) F.obj G.obj = 𝟙 _ := (rfl)
  simp only [Monoidal.μIso_inv, comp_obj, ObjectProperty.ι_obj, whiskeringLeft_obj_obj,
    whiskeringLeft_obj_map, Category.assoc, map_comp, id_obj, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp, Monoidal.δ_μ_assoc, ObjectProperty.FullSubcategory.comp_hom,
    sheafificationIso_inv_hom, isoSheafify_inv, sheafifyMap_sheafifyLift, toSheafify_sheafifyLift,
    sheafPushforwardContinuousCompSheafToPresheafIso, Iso.refl_hom, Iso.refl_inv]
  -- The identities are typed through `(u.sheafPushforwardContinuous A J K).obj F).obj`, which is
  -- `u.op ⋙ F.obj` only after unfolding `Functor.sheafPushforwardContinuous`.
  erw [id_tensorHom_id, Category.id_comp, hW, Category.id_comp, Category.comp_id]

/-- The unit map of the pushforward of sheaves along {lean}`u` restricts along
{name}`Sheaf.toTensorUnit` to the restriction of {name}`Sheaf.toTensorUnit` along {lean}`u`; by
{name}`Sheaf.tensorUnit_hom_ext` this characterises it. -/
@[reassoc]
lemma toTensorUnit_comp_sheafPushforwardContinuous_ε_hom :
    Sheaf.toTensorUnit J A ≫ (ε (u.sheafPushforwardContinuous A J K)).hom =
      Functor.whiskerLeft u.op (Sheaf.toTensorUnit K A) := by
  let := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  let := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  rw [sheafPushforwardContinuousLaxMonoidal, LaxMonoidal.transport_ε, comp_ε,
    sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal, LaxMonoidal.transport_ε, comp_ε,
    sheafToPresheaf_ε_eq_toTensorUnit]
  simp only [Iso.trans_hom, NatTrans.comp_app, associator_hom_app, isoWhiskerLeft_hom,
    whiskerLeft_app, rightUnitor_hom_app, Iso.symm_hom, sheafificationNatIso,
    NatIso.ofComponents_inv_app, Category.id_comp]
  rw [Sheaf.toTensorUnit_def, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]
  -- Restriction along `u.op` is strict monoidal: its unit map is the identity by definition.
  have hW : ε ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op) = 𝟙 _ := (rfl)
  simp only [Monoidal.εIso_inv, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    sheafificationIso_inv_hom, isoSheafify_inv, hW, Category.id_comp, whiskeringLeft_obj_map,
    sheafPushforwardContinuousCompSheafToPresheafIso, Iso.refl_inv]
  rw [← Category.assoc (η (presheafToSheaf J A)).hom, ← ObjectProperty.FullSubcategory.comp_hom,
    Monoidal.η_ε]
  have hU := (sheafificationAdjunction J A).unit.naturality
    (u.op.whiskerLeft (Sheaf.toTensorUnit K A))
  simp only [id_obj, comp_obj, sheafificationAdjunction_unit_app, comp_map, id_map] at hU
  simp only [NatTrans.id_app, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  -- The identities are typed through `(u.sheafPushforwardContinuous A J K).obj _`, and `hU`
  -- through `presheafToSheaf J A` composed with `sheafToPresheaf J A`: these agree with the goal
  -- only after unfolding `Functor.sheafPushforwardContinuous` and `sheafToPresheaf`.
  erw [Category.comp_id, Category.comp_id, ← reassoc_of% hU, toSheafify_sheafifyLift,
    Category.comp_id]

variable [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The pullback of sheaves along {lean}`u` is oplax monoidal, as the left adjoint of the lax
monoidal pushforward ({name}`Adjunction.leftAdjointOplaxMonoidal`). -/
noncomputable instance sheafPullbackOplaxMonoidal : (u.sheafPullback A J K).OplaxMonoidal :=
  (u.sheafAdjunctionContinuous A J K).leftAdjointOplaxMonoidal

/-- The adjunction $`u^* \dashv u_*` is compatible with the oplax monoidal structure of the pullback
and the lax monoidal structure of the pushforward. -/
instance isMonoidal_sheafAdjunctionContinuous : (u.sheafAdjunctionContinuous A J K).IsMonoidal :=
  inferInstanceAs (letI := (u.sheafAdjunctionContinuous A J K).leftAdjointOplaxMonoidal
    (u.sheafAdjunctionContinuous A J K).IsMonoidal)

/-- Over $`X : C`, the comparison {lean}`Sheaf.toTensorObj F G` followed by the unit of
$`u^* \dashv u_*` at $`F \otimes G` and the tensor comparison of $`u^*` is the tensor product of the
units at {lean}`F` and {lean}`G` followed by {name}`Sheaf.toTensorObj` over {lean}`u.obj X`. -/
@[reassoc]
lemma toTensorObj_app_comp_unit_app_comp_sheafPullback_δ_app (F G : Sheaf J A) (X : C) :
    (Sheaf.toTensorObj F G).app (op X) ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app (F ⊗ G)).hom.app (op X) ≫
          (δ (u.sheafPullback A J K) F G).hom.app (op (u.obj X)) =
      (((u.sheafAdjunctionContinuous A J K).unit.app F).hom.app (op X) ⊗ₘ
          ((u.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X)) ≫
        (Sheaf.toTensorObj _ _).app (op (u.obj X)) := by
  have h := congrArg (Sheaf.toTensorObj F G ≫ ·.hom)
    ((u.sheafAdjunctionContinuous A J K).unit_app_tensor_comp_map_δ F G)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← Sheaf.toTensorObj_naturality_assoc] at h
  dsimp only [Functor.comp_obj] at h
  rw [toTensorObj_comp_sheafPushforwardContinuous_μ_hom] at h
  have h' := congr_app h (op X)
  simp only [NatTrans.comp_app] at h'
  -- `h'` is the goal up to definitional unfolding: the sections of `u_* (u^* F ⊗ u^* G)` over `X`
  -- are those of `u^* F ⊗ u^* G` over `u X` (`Functor.sheafPushforwardContinuous`), and tensor
  -- products and whiskerings of natural transformations are computed objectwise.
  exact h'

/-- Over $`X : C`, the comparison {lean}`Sheaf.toTensorUnit J A` followed by the unit of
$`u^* \dashv u_*` at {lean}`𝟙_ (Sheaf J A)` and the unit comparison of $`u^*` is
{lean}`Sheaf.toTensorUnit K A` over {lean}`u.obj X`. -/
@[reassoc]
lemma toTensorUnit_app_comp_unit_app_comp_sheafPullback_η_app (X : C) :
    (Sheaf.toTensorUnit J A).app (op X) ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app (𝟙_ (Sheaf J A))).hom.app (op X) ≫
          (η (u.sheafPullback A J K)).hom.app (op (u.obj X)) =
      (Sheaf.toTensorUnit K A).app (op (u.obj X)) := by
  have h := congrArg (Sheaf.toTensorUnit J A ≫ ·.hom)
    (u.sheafAdjunctionContinuous A J K).unit_app_unit_comp_map_η
  rw [ObjectProperty.FullSubcategory.comp_hom,
    toTensorUnit_comp_sheafPushforwardContinuous_ε_hom] at h
  -- As for `δ`, `h` is the goal up to definitional unfolding of the sections of `u_*`.
  exact congr_app h (op X)

end CategoryTheory.Functor
