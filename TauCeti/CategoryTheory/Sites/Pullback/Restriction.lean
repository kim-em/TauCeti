/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Sheaf pullback commutes with restriction to subsites

Let $`\iota \colon C_0 \to C` and $`\iota' \colon D_0 \to D` be continuous functors such that sheaf
restriction along $`\iota` is a fully faithful right adjoint and sheaf restriction along $`\iota'`
is an equivalence, as for dense subsites
({name (full := CategoryTheory.Functor.IsDenseSubsite.sheafEquiv)}`Functor.IsDenseSubsite.sheafEquiv`),
and let $`F_0 \colon C_0 \to D_0` and $`F \colon C \to D` be continuous functors with
$`e \colon F_0 \ggg \iota' \cong \iota \ggg F`. The square $`e` identifies inverse image along
$`F_0` followed by inverse image along $`\iota'` with inverse image along $`\iota` followed by
inverse image along $`F`
({name (full := CategoryTheory.Functor.sheafPullbackComp')}`Functor.sheafPullbackComp'` and
{name (full := CategoryTheory.Functor.sheafPullbackComp)}`Functor.sheafPullbackComp`). The mate
({name (full := CategoryTheory.mateEquiv)}`mateEquiv`) of this square with respect to the
adjunctions
{name (full := CategoryTheory.Functor.sheafAdjunctionContinuous)}`Functor.sheafAdjunctionContinuous`
for $`\iota` and for $`\iota'` is invertible, because the counit of the first and the unit of the
second are, so it identifies the two ways of restricting and pulling back sheaves.

## Main definitions

* {forward (full := CategoryTheory.Iso.restrictPullbackIso)}`Iso.restrictPullbackIso`: restriction
  to $`C_0` followed by inverse image along $`F_0` agrees with inverse image along $`F` followed by
  restriction to $`D_0`; it is the mate of the square of inverse images.

## Main results

* {forward (full := CategoryTheory.Iso.isRightAdjoint_sheafPushforwardContinuous)}`Iso.isRightAdjoint_sheafPushforwardContinuous`:
  direct image along $`F_0` has a left adjoint whenever direct image along $`F` does.
* {forward (full := CategoryTheory.Iso.restrictPullbackIso_hom_app)}`Iso.restrictPullbackIso_hom_app`
  and
  {forward (full := CategoryTheory.Iso.restrictPullbackIso_inv_app)}`Iso.restrictPullbackIso_inv_app`
  compute the comparison through
  {name (full := CategoryTheory.Functor.sheafPullbackComp')}`Functor.sheafPullbackComp'`,
  {name (full := CategoryTheory.Functor.sheafPullbackComp)}`Functor.sheafPullbackComp`, the unit of
  {name (full := CategoryTheory.Functor.sheafAdjunctionContinuous)}`Functor.sheafAdjunctionContinuous`
  for $`\iota'` and its counit for $`\iota`.
-/

public section

open CategoryTheory

namespace CategoryTheory.Iso

variable {C₀ C D₀ D : Type*} [Category* C₀] [Category* C] [Category* D₀] [Category* D]
  {ι : C₀ ⥤ C} {ι' : D₀ ⥤ D} {F₀ : C₀ ⥤ D₀} {F : C ⥤ D}
  (e : F₀ ⋙ ι' ≅ ι ⋙ F) (A : Type*) [Category* A]
  (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C)
  (K₀ : GrothendieckTopology D₀) (K : GrothendieckTopology D)
  [ι.IsContinuous J₀ J] [ι'.IsContinuous K₀ K] [F₀.IsContinuous J₀ K₀] [F.IsContinuous J K]
  [(ι.sheafPushforwardContinuous A J₀ J).IsRightAdjoint]
  [(ι'.sheafPushforwardContinuous A K₀ K).IsEquivalence]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

include e J K in
/-- Direct image along {lean}`F₀` has a left adjoint whenever direct image along {lean}`F` does,
provided restriction along {lean}`ι` is a right adjoint and restriction along {lean}`ι'` is an
equivalence. -/
theorem isRightAdjoint_sheafPushforwardContinuous :
    (F₀.sheafPushforwardContinuous A J₀ K₀).IsRightAdjoint := by
  let := Functor.isContinuous_comp ι F J₀ J K
  have := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
  exact (Functor.isRightAdjoint_comp_iff_right _ _).mp
    (Functor.isRightAdjoint_of_iso (Functor.sheafPushforwardContinuousComp' e A J₀ K₀ K).symm)

variable [(ι.sheafPushforwardContinuous A J₀ J).Full]
  [(ι.sheafPushforwardContinuous A J₀ J).Faithful]

/-- Restriction to {lean}`C₀` followed by inverse image along {lean}`F₀` agrees with inverse image
along {lean}`F` followed by restriction to {lean}`D₀`. It is the mate ({name}`mateEquiv`), with
respect to {lean}`ι.sheafAdjunctionContinuous` and {lean}`ι'.sheafAdjunctionContinuous`, of
{lean}`Functor.sheafPullbackComp' e` followed by the inverse of
{lean}`Functor.sheafPullbackComp ι F`. The mate is invertible because the counit of
{lean}`ι.sheafAdjunctionContinuous` is (restriction along {lean}`ι` is fully faithful) and the unit
of {lean}`ι'.sheafAdjunctionContinuous` is (restriction along {lean}`ι'` is an equivalence). -/
noncomputable def restrictPullbackIso :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    ι.sheafPushforwardContinuous A J₀ J ⋙ F₀.sheafPullback A J₀ K₀ ≅
      F.sheafPullback A J K ⋙ ι'.sheafPushforwardContinuous A K₀ K :=
  haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
  letI := Functor.isContinuous_comp ι F J₀ J K
  haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
  haveI : IsIso (mateEquiv (ι.sheafAdjunctionContinuous A J₀ J)
      (ι'.sheafAdjunctionContinuous A K₀ K) (Functor.sheafPullbackComp' e A J₀ K₀ K ≪≫
        (Functor.sheafPullbackComp ι F A J₀ J K).symm).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    simp only [Functor.comp_obj, trans_hom, symm_hom, mateEquiv_apply, Functor.whiskerRight_comp,
      Functor.whiskerLeft_comp, Category.assoc, NatTrans.comp_app, Functor.id_obj,
      Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
      Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, isIso_comp_left_iff]
    infer_instance
  asIso (mateEquiv (ι.sheafAdjunctionContinuous A J₀ J) (ι'.sheafAdjunctionContinuous A K₀ K)
    (Functor.sheafPullbackComp' e A J₀ K₀ K ≪≫ (Functor.sheafPullbackComp ι F A J₀ J K).symm).hom)

/-- On a sheaf {lean}`P` on {lean}`C`, {name}`restrictPullbackIso` is the unit of
{lean}`ι'.sheafAdjunctionContinuous`, followed by restriction to {lean}`D₀` of
{lean}`Functor.sheafPullbackComp' e`, of the inverse of {lean}`Functor.sheafPullbackComp ι F` and of
inverse image along {lean}`F` of the counit of {lean}`ι.sheafAdjunctionContinuous`. -/
@[simp]
theorem restrictPullbackIso_hom_app (P : Sheaf J A) :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    letI := Functor.isContinuous_comp ι F J₀ J K
    haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
    (restrictPullbackIso e A J₀ J K₀ K).hom.app P =
      (ι'.sheafAdjunctionContinuous A K₀ K).unit.app
          ((F₀.sheafPullback A J₀ K₀).obj ((ι.sheafPushforwardContinuous A J₀ J).obj P)) ≫
        (ι'.sheafPushforwardContinuous A K₀ K).map
          ((Functor.sheafPullbackComp' e A J₀ K₀ K).hom.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (Functor.sheafPullbackComp ι F A J₀ J K).inv.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (F.sheafPullback A J K).map ((ι.sheafAdjunctionContinuous A J₀ J).counit.app P)) := by
  simp [restrictPullbackIso]

/-- On a sheaf {lean}`P` on {lean}`C`, the inverse of {name}`restrictPullbackIso` is restriction to
{lean}`D₀` of inverse image along {lean}`F` of the inverse of the counit of
{lean}`ι.sheafAdjunctionContinuous`, of {lean}`Functor.sheafPullbackComp ι F` and of the inverse of
{lean}`Functor.sheafPullbackComp' e`, followed by the inverse of the unit of
{lean}`ι'.sheafAdjunctionContinuous`. -/
@[simp]
theorem restrictPullbackIso_inv_app (P : Sheaf J A) :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    letI := Functor.isContinuous_comp ι F J₀ J K
    haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
    (restrictPullbackIso e A J₀ J K₀ K).inv.app P =
      (ι'.sheafPushforwardContinuous A K₀ K).map
          ((F.sheafPullback A J K).map
              (CategoryTheory.inv ((ι.sheafAdjunctionContinuous A J₀ J).counit.app P)) ≫
            (Functor.sheafPullbackComp ι F A J₀ J K).hom.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (Functor.sheafPullbackComp' e A J₀ K₀ K).inv.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P)) ≫
        CategoryTheory.inv ((ι'.sheafAdjunctionContinuous A K₀ K).unit.app
          ((F₀.sheafPullback A J₀ K₀).obj ((ι.sheafPushforwardContinuous A J₀ J).obj P))) := by
  simp [restrictPullbackIso]

end CategoryTheory.Iso
