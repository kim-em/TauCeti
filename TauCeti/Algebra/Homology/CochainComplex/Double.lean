/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import scripts.DocRoles

set_option doc.verso true

/-!
# Two-term complexes and the triangle splitting off the top term

A short exact sequence or a conflation $`X \longrightarrow Y \longrightarrow Z` is studied through
the two-term complex $`Y \longrightarrow Z`. The chain map
$`X[0] \longrightarrow (Y \longrightarrow Z)` induced by $`X \longrightarrow Y` is then a resolution
of $`X`, while the degreewise split short exact sequence
$`Z[-1] \longrightarrow (Y \longrightarrow Z) \longrightarrow Y[0]` gives a distinguished triangle
of the homotopy category. Its third morphism is $`Y \longrightarrow Z`, so its rotation, transported
along the resolution, is the triangle
$`X \longrightarrow Y \longrightarrow Z \longrightarrow X[\![1]\!]` of the derived category.

The maps of two-term complexes are in {module}`TauCeti.Algebra.Homology.HomologicalComplex.Double`,
for any complex shape. This file treats the cohomological complex shape on $`\mathbb{Z}`: the
connecting morphism of the degreewise splitting of
$`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]` is $`g`, and the
short complex $`S : X \longrightarrow Y \longrightarrow Z` gives the two-term complex
{forward}`CategoryTheory.ShortComplex.double` of $`S` in degrees $`0` and $`1`, which receives
{forward}`CategoryTheory.ShortComplex.doubleι` of $`S`, a map
$`X[0] \longrightarrow (Y \longrightarrow Z)`.

## Main definitions

* {forward}`CategoryTheory.ShortComplex.double` and {forward}`CategoryTheory.ShortComplex.doubleι`:
  for a short complex $`X \longrightarrow Y \longrightarrow Z`, the two-term complex
  $`Y \longrightarrow Z` in degrees $`0` and $`1`, and the chain map
  $`X[0] \longrightarrow (Y \longrightarrow Z)` induced by $`X \longrightarrow Y`.

## Main results

* {forward}`ComplexShape.ne_of_up_rel`: adjacent degrees of the cohomological complex shape are
  distinct.
* {forward}`HomologicalComplex.homOfDegreewiseSplit_doubleSplitting_comp_shiftIso`: for cochain
  complexes indexed by $`\mathbb{Z}`, the connecting morphism of the split sequence
  $`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]` is $`g`.
* {forward}`CategoryTheory.ShortComplex.map_doubleι_comp_doubleToMapHomologicalComplex`: the chain
  map $`X[0] \longrightarrow (Y \longrightarrow Z)` commutes with applying a functor termwise.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

/-- Degrees $`0` and $`1` are adjacent for the cohomological complex shape on $`\mathbb{Z}`. -/
theorem ComplexShape.up_rel_zero_one : (ComplexShape.up ℤ).Rel 0 1 := by simp

/-- Adjacent degrees of the cohomological complex shape are distinct. -/
theorem ComplexShape.ne_of_up_rel {α : Type*} [AddCancelMonoid α] [One α] [NeZero (1 : α)]
    {i j : α} (h : (ComplexShape.up α).Rel i j) : i ≠ j := by
  rintro rfl
  exact one_ne_zero (add_eq_left.1 h)

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] {X₀ X₁ : C}
  (g : X₀ ⟶ X₁)

/-- *The connecting morphism of the split sequence
$`X_1[i_1] \longrightarrow (X_0 \longrightarrow X_1) \longrightarrow X_0[i_0]` is {lean}`g`*, up to
the identification $`X_1[i_1][1] \cong X_1[i_0]`. -/
theorem homOfDegreewiseSplit_doubleSplitting_comp_shiftIso {i₀ i₁ : ℤ}
    (hi₀₁ : (ComplexShape.up ℤ).Rel i₀ i₁) :
    CochainComplex.homOfDegreewiseSplit _
        (doubleSplitting g hi₀₁ fun e ↦ (ComplexShape.up ℤ).not_rel_of_eq e hi₀₁) ≫
      ((CochainComplex.singleFunctors C).shiftIso 1 i₀ i₁
        (by rw [ComplexShape.up_Rel] at hi₀₁; lia)).hom.app X₁ =
        (single C (.up ℤ) i₀).map g := by
  have h : i₀ ≠ i₁ := fun e ↦ (ComplexShape.up ℤ).not_rel_of_eq e hi₀₁
  obtain rfl : i₀ + 1 = i₁ := by rwa [ComplexShape.up_Rel] at hi₀₁
  apply from_single_hom_ext
  rw [comp_f, CochainComplex.homOfDegreewiseSplit_f, CochainComplex.cocycleOfDegreewiseSplit,
    CochainComplex.HomComplex.Cocycle.mk_coe, CochainComplex.HomComplex.Cochain.mk_v,
    doubleSplitting_s₀, doubleSplitting_r₁, double_d g hi₀₁ h, single_map_f_self]
  simp [CochainComplex.singleFunctors, singleObjXSelf, singleObjXIsoOfEq]

end HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] (S : ShortComplex C)

/-- The two-term complex $`Y \longrightarrow Z` of a short complex
$`X \longrightarrow Y \longrightarrow Z`, in degrees $`0` and $`1`. -/
noncomputable abbrev double : CochainComplex C ℤ :=
  HomologicalComplex.double S.g ComplexShape.up_rel_zero_one

/-- The chain map $`X[0] \longrightarrow (Y \longrightarrow Z)` induced by {lean}`S.f` in degree
$`0`. -/
noncomputable def doubleι : (HomologicalComplex.single C (.up ℤ) 0).obj S.X₁ ⟶ S.double :=
  HomologicalComplex.mkHomFromSingle
    (S.f ≫ (HomologicalComplex.doubleXIso₀ S.g ComplexShape.up_rel_zero_one).inv)
    (by
      rintro k hk
      obtain rfl : k = 1 := (ComplexShape.up ℤ).next_eq hk ComplexShape.up_rel_zero_one
      simp [HomologicalComplex.double_d S.g ComplexShape.up_rel_zero_one zero_ne_one])

@[simp]
theorem doubleι_f_zero : S.doubleι.f 0 =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₁).hom ≫ S.f ≫
      (HomologicalComplex.doubleXIso₀ S.g ComplexShape.up_rel_zero_one).inv :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- The chain map $`X[0] \longrightarrow (Y \longrightarrow Z)` induced by {lean}`S.f`, followed by
the projection onto $`Y[0]`, is {name}`f`. -/
@[reassoc (attr := simp)]
theorem doubleι_doubleπ : S.doubleι ≫
    HomologicalComplex.doubleπ₀ S.g ComplexShape.up_rel_zero_one zero_ne_one =
      (HomologicalComplex.single C (.up ℤ) 0).map S.f := by
  apply HomologicalComplex.from_single_hom_ext
  simp [doubleι_f_zero, HomologicalComplex.doubleπ₀_f₀, HomologicalComplex.single_map_f_self]

/-- The chain map $`X[0] \longrightarrow (Y \longrightarrow Z)` induced by {lean}`S.f` is natural in
{lean}`S`. -/
@[reassoc (attr := simp)]
theorem doubleι_doubleMap {S' : ShortComplex C} (φ : S ⟶ S') :
    S.doubleι ≫ HomologicalComplex.doubleMap ComplexShape.up_rel_zero_one zero_ne_one φ.τ₂ φ.τ₃
      φ.comm₂₃ = (HomologicalComplex.single C (.up ℤ) 0).map φ.τ₁ ≫ S'.doubleι := by
  apply HomologicalComplex.from_single_hom_ext
  simp [doubleι_f_zero, HomologicalComplex.single_map_f_self, reassoc_of% φ.comm₁₂]

/-- The chain map $`X[0] \longrightarrow (Y \longrightarrow Z)` commutes with applying a functor
{lean}`F` termwise, through the comparisons {name}`HomologicalComplex.doubleToMapHomologicalComplex`
and Mathlib's {name}`HomologicalComplex.singleMapHomologicalComplex`. -/
@[reassoc]
theorem map_doubleι_comp_doubleToMapHomologicalComplex {D : Type*} [Category D]
    [HasZeroMorphisms D] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    (S.map F).doubleι ≫ HomologicalComplex.doubleToMapHomologicalComplex F S.g
        ComplexShape.up_rel_zero_one zero_ne_one =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app S.X₁ ≫
        (F.mapHomologicalComplex (.up ℤ)).map S.doubleι := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, doubleι_f_zero,
    HomologicalComplex.doubleToMapHomologicalComplex_f₀,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, doubleι_f_zero]
  simp only [map_f, map_g, map_X₁, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]

end CategoryTheory.ShortComplex
