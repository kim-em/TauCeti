/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of the functor induced by an exact functor on derived categories

An exact functor $`F : C_1 \to C_2` between abelian categories induces a functor
$`D(C_1) \to D(C_2)`,
{name (scope := "Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor")}`CategoryTheory.Functor.mapDerivedCategory`
of $`F`. Taking homology commutes with it: the homology in degree $`n` of the image of a complex
$`K` under this functor is $`F` applied to the homology of $`K`
({forward}`CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso`). This is the
derived-category form of {name}`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`;
it shows for instance that derived restriction of module sheaves to an open subscheme preserves
quasi-coherence of homology sheaves. In particular the image of $`K` under
{name (scope := "Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor")}`CategoryTheory.Functor.mapDerivedCategory`
of $`F` is zero exactly when $`F` kills every cohomology object of $`K`
({forward}`CategoryTheory.Functor.isZero_mapDerivedCategory_obj_iff`), and for an object $`X` of
$`C_1` placed in one degree it is zero exactly when $`F(X)` is
({forward}`CategoryTheory.Functor.isZero_mapDerivedCategory_singleFunctor_obj_iff`).

Consequently
{name (scope := "Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor")}`CategoryTheory.Functor.mapDerivedCategory`
of $`F` is $`t`-exact for the canonical $`t`-structures {name}`DerivedCategory.TStructure.t`
({forward}`CategoryTheory.Functor.tExact_mapDerivedCategory`): it sends complexes with homology
concentrated in degrees $`\le n` (or $`\ge n`) to such complexes. When $`F` is moreover faithful, so
that it reflects zero objects, the converse holds as well
({forward}`CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff`,
{forward}`CategoryTheory.Functor.isGE_mapDerivedCategory_obj_iff`).
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

namespace CategoryTheory.Functor

variable (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The homology of the functor induced by an exact functor {lean}`F` on derived categories is
{lean}`F` applied to homology. -/
noncomputable def mapDerivedCategoryCompHomologyFunctorIso (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor C₂ n ≅ homologyFunctor C₁ n ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C₁ (.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor C₂ n) (Q ⋙ homologyFunctor C₁ n ⋙ F) _ _
    ((associator _ _ _).symm ≪≫ isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ (homologyFunctorFactors C₂ n) ≪≫
      F.mapHomologicalComplexCompHomologyFunctorIso _ n ≪≫
      isoWhiskerRight (homologyFunctorFactors C₁ n).symm F ≪≫ associator _ _ _)

/-- On a complex, {name}`mapDerivedCategoryCompHomologyFunctorIso` is the comparison of homology of
complexes {name}`CategoryTheory.ShortComplex.mapHomologyIso`, up to the identifications of homology
in the derived category with homology of complexes. -/
@[simp]
lemma mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj (n : ℤ) (K : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (Q.obj K) =
      (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors C₂ n).hom.app _ ≫ ((K.sc n).mapHomologyIso F).hom ≫
          F.map ((homologyFunctorFactors C₁ n).inv.app K) := by
  simp [mapDerivedCategoryCompHomologyFunctorIso, Localization.liftNatTrans_app]

/-- The homology of {lean}`F.mapDerivedCategory.obj K` vanishes in every degree where that of
{lean}`K` does. -/
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj {K : DerivedCategory C₁} {i : ℤ}
    (h : IsZero ((homologyFunctor C₁ i).obj K)) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) :=
  (F.map_isZero h).of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K)

/-- {lean}`F.mapDerivedCategory.obj K` is zero exactly when {lean}`F` kills every cohomology object
of {lean}`K`. -/
lemma isZero_mapDerivedCategory_obj_iff (K : DerivedCategory C₁) :
    IsZero (F.mapDerivedCategory.obj K) ↔ ∀ n : ℤ, IsZero (F.obj ((homologyFunctor C₁ n).obj K)) :=
  (isZero_iff_forall_isZero_homologyFunctor_obj _).trans
    (forall_congr' fun n ↦ ((F.mapDerivedCategoryCompHomologyFunctorIso n).app K).isZero_iff)

/-- The image under {lean}`F.mapDerivedCategory` of an object {lean}`X` of {lean}`C₁` placed in
degree {lean}`n` is zero exactly when {lean}`F.obj X` is. -/
lemma isZero_mapDerivedCategory_singleFunctor_obj_iff (X : C₁) (n : ℤ) :
    IsZero (F.mapDerivedCategory.obj ((singleFunctor C₁ n).obj X)) ↔ IsZero (F.obj X) :=
  ((F.mapDerivedCategorySingleFunctor n).app X).isZero_iff.trans
    ⟨IsZero.of_full_of_faithful_of_isZero (singleFunctor C₂ n) _, (singleFunctor C₂ n).map_isZero⟩

/-- The functor induced by an exact functor on derived categories is $`t`-exact for the canonical
$`t`-structures: it preserves the complexes whose homology vanishes in degrees $`> n`, and those
whose homology vanishes in degrees $`< n`. -/
instance tExact_mapDerivedCategory : F.mapDerivedCategory.TExact TStructure.t TStructure.t where
  rightTExact := .mk _ _ _ fun K _ ↦ (isLE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isLE 0 _ hi)
  leftTExact := .mk _ _ _ fun K _ ↦ (isGE_iff _ _).2 fun _ hi ↦
    F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isGE 0 _ hi)

/-- The homology of {lean}`F.mapDerivedCategory.obj K` vanishes exactly where that of {lean}`K`
does, for a faithful exact functor {lean}`F`. -/
@[simp]
lemma isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff [F.Faithful]
    (K : DerivedCategory C₁) (i : ℤ) :
    IsZero ((homologyFunctor C₂ i).obj (F.mapDerivedCategory.obj K)) ↔
      IsZero ((homologyFunctor C₁ i).obj K) := by
  refine ⟨fun h ↦ ?_, F.isZero_homologyFunctor_obj_mapDerivedCategory_obj⟩
  replace h := h.of_iso ((F.mapDerivedCategoryCompHomologyFunctorIso i).app K).symm
  exact F.isZero_of_isZero_obj h

/-- A faithful exact functor {lean}`F` preserves and reflects complexes whose homology vanishes in
degrees $`> n`: {lean}`F.mapDerivedCategory.obj K` is $`\le n` for the canonical $`t`-structure if
and only if {lean}`K` is. -/
@[simp]
lemma isLE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsLE n ↔ K.IsLE n := by
  simp only [isLE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

/-- A faithful exact functor {lean}`F` preserves and reflects complexes whose homology vanishes in
degrees $`< n`: {lean}`F.mapDerivedCategory.obj K` is $`\ge n` for the canonical $`t`-structure if
and only if {lean}`K` is. -/
@[simp]
lemma isGE_mapDerivedCategory_obj_iff [F.Faithful] (K : DerivedCategory C₁) (n : ℤ) :
    (F.mapDerivedCategory.obj K).IsGE n ↔ K.IsGE n := by
  simp only [isGE_iff, isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]

end CategoryTheory.Functor
