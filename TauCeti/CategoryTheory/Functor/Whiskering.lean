/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Opposites
import scripts.DocRoles

set_option doc.verso true

/-!
# Whiskering and opposite categories

We transfer equivalences given by precomposition to opposite functor categories using
{name (full := CategoryTheory.Functor.leftOpRightOpEquiv)}`Functor.leftOpRightOpEquiv`.

We also record that whiskering on the right commutes with whiskering on the left on the nose
({forward}`CategoryTheory.Functor.whiskerRight_left'`): Mathlib's
{name}`CategoryTheory.Functor.whiskerRight_left` states this up to the associators of functor
composition, whose components are identities.
-/

public section

namespace CategoryTheory.Functor

open Opposite

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- If precomposition with {lean}`J` is an equivalence for functors valued in $`E^{\mathrm{op}}`,
then precomposition with {lean}`J.op` is an equivalence for functors valued in {lean}`E`. -/
theorem isEquivalence_whiskeringLeft_op (J : C ⥤ D)
    [((whiskeringLeft C D Eᵒᵖ).obj J).IsEquivalence] :
    ((whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op).IsEquivalence := by
  let restrictOp := (whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op
  let restrictionIso : restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor ≅
      (leftOpRightOpEquiv D E).functor ⋙ (whiskeringLeft C D Eᵒᵖ).obj J :=
    NatIso.ofComponents (fun F ↦ rightOpCompOp J F.unop) (by
      intro F G α
      apply NatTrans.ext
      funext X
      dsimp only [restrictOp]
      simp only [Functor.comp_map, NatTrans.comp_app, rightOpCompOp_hom_app,
        leftOpRightOpEquiv_functor_map_app, Functor.op_map, Quiver.Hom.unop_op,
        whiskeringLeft_obj_map, whiskerLeft_app, Functor.op_obj]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : (restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor).IsEquivalence :=
    isEquivalence_of_iso restrictionIso.symm
  let := isEquivalence_of_comp_right restrictOp.op (leftOpRightOpEquiv C E).functor
  exact restrictOp.op.asEquivalence.unop.isEquivalence_functor

/-- Whiskering on the right commutes with whiskering on the left:
{lean}`whiskerRight (F.whiskerLeft α) K` is {lean}`F.whiskerLeft (whiskerRight α K)`. This is
Mathlib's {name}`CategoryTheory.Functor.whiskerRight_left` with its associators
{lean}`(F ⋙ G) ⋙ K ≅ F ⋙ G ⋙ K` cancelled: their components are identities. -/
theorem whiskerRight_left' {B : Type*} [Category* B] (F : B ⥤ C) {G H : C ⥤ D} (α : G ⟶ H)
    (K : D ⥤ E) : whiskerRight (whiskerLeft F α) K = whiskerLeft F (whiskerRight α K) := by
  rw [whiskerRight_left]
  ext b : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id]

end CategoryTheory.Functor
