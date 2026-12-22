/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import TauCeti.Algebra.Homology.Bifunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bifunctors on homological complexes preserve homotopy equivalences

Let $`F \colon C_1 \to C_2 \to D` be a bifunctor which is additive in each variable, and let
$`\operatorname{mapBifunctor}(K_1, K_2, F, c)` be the induced total complex of homological complexes
$`K_1` and $`K_2` (for $`F` the tensor product this is the tensor product of complexes). Mathlib's
{name}`HomologicalComplex.mapBifunctorMapHomotopy₁` and
{name}`HomologicalComplex.mapBifunctorMapHomotopy₂` show that
$`\operatorname{mapBifunctorMap}(f_1, f_2, F, c)` only depends on the homotopy classes of $`f_1` and
$`f_2`. The functoriality of {name (full := HomologicalComplex.mapBifunctorMap)}`mapBifunctorMap` in
the pair $`(f_1, f_2)` comes from {module}`TauCeti.Algebra.Homology.Bifunctor.Basic`. This file
deduces that homotopy equivalences $`K_1 \simeq L_1` and $`K_2 \simeq L_2` induce a homotopy
equivalence
$`\operatorname{mapBifunctor}(K_1, K_2, F, c) \simeq \operatorname{mapBifunctor}(L_1, L_2, F, c)`.
In particular the homology of a tensor product of complexes only depends on the homotopy types of
the factors, which is how the Künneth theorem reduces to complexes with zero differential.

## Main definitions and results

* {name}`HomologicalComplex.mapBifunctorMap_id` and {name}`HomologicalComplex.mapBifunctorMap_comp`:
  functoriality of {name (full := HomologicalComplex.mapBifunctorMap)}`mapBifunctorMap` in both
  variables simultaneously.
* {forward}`HomotopyEquiv.mapBifunctor`: the homotopy equivalence of total complexes induced by
  homotopy equivalences of the two factors.
-/

public section

noncomputable section

open CategoryTheory Limits

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}



namespace HomotopyEquiv

open HomologicalComplex

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X₁, (F.obj X₁).Additive]
  {c : ComplexShape J} [DecidableEq J] [TotalComplexShape c₁ c₂ c]
  {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
  [HasMapBifunctor K₁ K₂ F c] [HasMapBifunctor L₁ L₂ F c]

/-- A homotopy between $`f_1 \gg g_1` and $`𝟙` and a homotopy between $`f_2 \gg g_2` and $`𝟙` induce
a homotopy between {lean}`mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c` and $`𝟙`. -/
private def mapBifunctorHomotopyId (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ K₁) (f₂ : K₂ ⟶ L₂)
    (g₂ : L₂ ⟶ K₂) (h₁ : Homotopy (f₁ ≫ g₁) (𝟙 K₁)) (h₂ : Homotopy (f₂ ≫ g₂) (𝟙 K₂)) :
    Homotopy (mapBifunctorMap f₁ f₂ F c ≫ mapBifunctorMap g₁ g₂ F c) (𝟙 _) :=
  (Homotopy.ofEq (mapBifunctorMap_comp F c f₁ g₁ f₂ g₂).symm).trans
    (((mapBifunctorMapHomotopy₁ h₁ (f₂ ≫ g₂) F c).trans
      (mapBifunctorMapHomotopy₂ (𝟙 K₁) h₂ F c)).trans
        (Homotopy.ofEq (mapBifunctorMap_id F c K₁ K₂)))

variable (F c) in
/-- Homotopy equivalences $`K_1 \simeq L_1` and $`K_2 \simeq L_2` induce a homotopy equivalence
$`\operatorname{mapBifunctor}(K_1, K_2, F, c) \simeq \operatorname{mapBifunctor}(L_1, L_2, F, c)`,
given by {name}`mapBifunctorMap` of the two homotopy equivalences and of their inverses. -/
def mapBifunctor (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (HomologicalComplex.mapBifunctor K₁ K₂ F c)
      (HomologicalComplex.mapBifunctor L₁ L₂ F c) where
  hom := mapBifunctorMap e₁.hom e₂.hom F c
  inv := mapBifunctorMap e₁.inv e₂.inv F c
  homotopyHomInvId :=
    mapBifunctorHomotopyId _ _ _ _ e₁.homotopyHomInvId e₂.homotopyHomInvId
  homotopyInvHomId :=
    mapBifunctorHomotopyId _ _ _ _ e₁.homotopyInvHomId e₂.homotopyInvHomId

/-- The forward map of {name}`HomotopyEquiv.mapBifunctor`. -/
@[simp]
lemma mapBifunctor_hom (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    (mapBifunctor F c e₁ e₂).hom = mapBifunctorMap e₁.hom e₂.hom F c :=
  (rfl)

/-- The backward map of {name}`HomotopyEquiv.mapBifunctor`. -/
@[simp]
lemma mapBifunctor_inv (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    (mapBifunctor F c e₁ e₂).inv = mapBifunctorMap e₁.inv e₂.inv F c :=
  (rfl)

end HomotopyEquiv
