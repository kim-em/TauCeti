/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import TauCeti.CategoryTheory.Aut.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of a functor precomposed with a right adjoint

Let $`E \dashv P` be an adjunction with $`P : D \to C` whose unit $`\mathbf{1}_C \to E \ggg P` is an
isomorphism, so that $`E` is fully faithful. Whiskering gives the adjunction
{name}`CategoryTheory.Adjunction.whiskerLeft` of $`adj` along $`K` between precomposition with $`P`
and precomposition with $`E`, whose unit is again an isomorphism. So precomposition with $`P` is
fully faithful, and for every functor $`F : C \to K` it is an isomorphism of automorphism groups
$`\operatorname{Aut}(F) \simeq_{*} \operatorname{Aut}(P \ggg F)`. Its inverse precomposes with $`E`
and conjugates by the isomorphism $`F \cong E \ggg P \ggg F` given by the unit of the whiskered
adjunction {name}`CategoryTheory.Adjunction.whiskerLeft` of $`adj` along $`K` at $`F`.

The main application is to étale fundamental groups: for a finite étale monomorphism $`g`, such as
the inclusion of a clopen subscheme, base change along $`g` has the fully faithful left adjoint
"composition with $`g`", so it induces an isomorphism of fundamental groups.

## Main definitions

* {forward}`CategoryTheory.Adjunction.mapAutWhiskeringLeftEquiv` applied to $`adj` and $`F`: the
  isomorphism $`\operatorname{Aut}(F) \simeq_{*} \operatorname{Aut}(P \ggg F)`, which is
  precomposition with $`P`.

## Main results

* {forward}`CategoryTheory.Adjunction.mapAutWhiskeringLeftEquiv_symm_apply`: its inverse is
  precomposition with $`E` followed by conjugation by $`F \cong E \ggg P \ggg F`.
* {forward}`CategoryTheory.Adjunction.mapAut_whiskeringLeft_bijective`: precomposition with $`P` is
  bijective on automorphism groups.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

/-- The components of the automorphism of {lean}`P ⋙ F` obtained from an automorphism {lean}`σ` of
{lean}`F` by precomposition with {lean}`P` are those of {lean}`σ` at the objects {lean}`P.obj X`.
Not {attr}`@[simp]`: its left-hand side is not in simp normal form, and simp does not rewrite
through {name (full := CategoryTheory.Functor.mapAut)}`mapAut`. -/
lemma Functor.mapAut_whiskeringLeft_asIso_hom_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {K : Type u₃} [Category.{v₃} K] (P : D ⥤ C) (F : C ⥤ K) (σ : Aut F)
    (X : D) :
    ((Functor.mapAut F ((Functor.whiskeringLeft D C K).obj P)) σ).asIso.hom.app X =
      σ.asIso.hom.app (P.obj X) := by
  rw [Functor.mapAut_apply_asIso]
  simp

namespace Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {K : Type u₃} [Category.{v₃} K] {E : C ⥤ D} {P : D ⥤ C} (adj : E ⊣ P) [IsIso adj.unit]
  (F : C ⥤ K)

/-- If the unit of {lean}`E ⊣ P` is an isomorphism, so is the unit of the whiskered adjunction
between precomposition with {lean}`P` and precomposition with {lean}`E`. -/
instance isIso_whiskerLeft_unit : IsIso (adj.whiskerLeft K).unit := by
  have (F : C ⥤ K) : IsIso ((adj.whiskerLeft K).unit.app F) := by
    have (X : C) : IsIso (((adj.whiskerLeft K).unit.app F).app X) := by
      rw [whiskerLeft_unit_app_app]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- *Precomposition with a right adjoint with invertible unit is an isomorphism of automorphism
groups.* For an adjunction {lean}`E ⊣ P` whose unit is an isomorphism, precomposition with {lean}`P`
is fully faithful, so it is an isomorphism {lean}`Aut F ≃* Aut (P ⋙ F)`. -/
noncomputable def mapAutWhiskeringLeftEquiv : Aut F ≃* Aut (P ⋙ F) :=
  (adj.whiskerLeft K).fullyFaithfulLOfIsIsoUnit.autMulEquivOfFullyFaithful F

/-- The isomorphism {lean}`mapAutWhiskeringLeftEquiv adj F` is precomposition with {lean}`P`. -/
@[simp]
lemma mapAutWhiskeringLeftEquiv_apply (σ : Aut F) :
    adj.mapAutWhiskeringLeftEquiv F σ = ((Functor.whiskeringLeft D C K).obj P).mapAut F σ :=
  (rfl)

/-- The inverse of {lean}`mapAutWhiskeringLeftEquiv adj F` is precomposition with {lean}`E` followed
by conjugation by the isomorphism {lean}`F ≅ E ⋙ P ⋙ F` given by the unit of
{lean}`adj.whiskerLeft K`. -/
@[simp]
lemma mapAutWhiskeringLeftEquiv_symm_apply (τ : Aut (P ⋙ F)) :
    (adj.mapAutWhiskeringLeftEquiv F).symm τ = (asIso ((adj.whiskerLeft K).unit.app F)).symm.conjAut
      (((Functor.whiskeringLeft C D K).obj E).mapAut (P ⋙ F) τ) := by
  -- It is a right inverse because `P` sends the counit at `Y` to the inverse of the unit at
  -- `P.obj Y`.
  rw [MulEquiv.symm_apply_eq]
  refine Aut.ext (Iso.ext (NatTrans.ext (funext fun Y ↦ ?_)))
  have h := τ.asIso.hom.naturality (adj.counit.app Y)
  simp only [Functor.comp_obj, Functor.comp_map] at h
  rw [mapAutWhiskeringLeftEquiv_apply, Functor.mapAut_whiskeringLeft_asIso_hom_app]
  simp only [Iso.conjAut_apply, Iso.symm_symm_eq, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, asIso_hom, asIso_inv, NatIso.isIso_inv_app, whiskerLeft_unit_app_app]
  rw [Functor.mapAut_whiskeringLeft_asIso_hom_app, ← Functor.map_inv,
    IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components Y), ← h,
    ← F.map_comp_assoc, adj.right_triangle_components]
  simp

include adj in
/-- For an adjunction {lean}`E ⊣ P` with invertible unit, precomposition with {lean}`P` is bijective
on automorphism groups: {lean}`Aut F → Aut (P ⋙ F)`. -/
theorem mapAut_whiskeringLeft_bijective :
    Function.Bijective (((Functor.whiskeringLeft D C K).obj P).mapAut F) :=
  (adj.mapAutWhiskeringLeftEquiv F).bijective

end Adjunction

end CategoryTheory
