/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Internal currying-uncurrying lemmas for closed monoidal categories

This file supplements {module}`Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying` with:

* {forward}`CategoryTheory.MonoidalClosed.unitNatIso_inv_app`: component formula for the
  inverse of {name (full := CategoryTheory.MonoidalClosed.unitNatIso)}`unitNatIso`;
* {forward}`CategoryTheory.MonoidalClosed.ihomCurryIso_hom_comp_unitNatIso_inv`: comparing
  $`\operatorname{ihomCurryIso}(A, 𝟙_C, Z)` with the inverse
  of {name (full := CategoryTheory.MonoidalClosed.unitNatIso)}`unitNatIso` recovers
  precomposition by $`(\rho_A)^{-1}`;
* {forward}`CategoryTheory.MonoidalClosed.uncurry_uncurry_comp_ihomCurryIso_hom`: double uncurrying
  after $`\operatorname{ihomCurryIso}(A, B, Z)` undoes the associator and uncurries.
* {forward}`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`: naturality of
  $`\operatorname{ihomCurryIso}(A, B, Z)` in $`B`.
-/

public section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- On components, {lean}`MonoidalClosed.unitNatIso.inv.app X` unitor-shifts and evaluates at
$`𝟙_C`. -/
@[reassoc]
lemma unitNatIso_inv_app [Closed (𝟙_ C)] (X : C) :
    unitNatIso.inv.app X = (λ_ ((ihom (𝟙_ C)).obj X)).inv ≫ (ihom.ev (𝟙_ C)).app X := by
  simp [unitNatIso]

/-- Comparing {lean}`ihomCurryIso A (𝟙_ C) Z` with {lean}`(MonoidalClosed.unitNatIso (C := C)).inv`
recovers precomposition with the inverse right unitor {lean}`(ρ_ A).inv`. -/
@[reassoc]
theorem ihomCurryIso_hom_comp_unitNatIso_inv (A Z : C)
    [Closed A] [Closed (𝟙_ C)] [Closed (A ⊗ 𝟙_ C)] :
    (ihomCurryIso A (𝟙_ C) Z).hom ≫ unitNatIso.inv.app ((ihom A).obj Z) =
      (pre (ρ_ A).inv).app Z := by
  apply uncurry_injective
  rw [uncurry_pre, uncurry_eq, unitNatIso_inv_app,
    ← Category.assoc (ihomCurryIso A (𝟙_ C) Z).hom,
    leftUnitor_inv_naturality, Category.assoc, whiskerLeft_comp, Category.assoc,
    ← uncurry_eq, ← uncurry_eq,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry]
  simp only [Functor.id_obj]
  rw [← Category.assoc]
  congr 1
  monoidal

/-- Double uncurrying after {lean}`ihomCurryIso A B Z` undoes the associator and uncurries. -/
theorem uncurry_uncurry_comp_ihomCurryIso_hom {A B X Z : C}
    [Closed A] [Closed B] [Closed (A ⊗ B)] (f : X ⟶ (ihom (A ⊗ B)).obj Z) :
    uncurry (uncurry (f ≫ (ihomCurryIso A B Z).hom)) = (α_ A B X).inv ≫ uncurry f := by
  rw [uncurry_natural_left, uncurry_natural_left,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, ← uncurry_eq]

/-- The internal currying isomorphism $`C(A \otimes B, Z) \cong C(B, C(A, Z))` is natural in
{lean}`B`: precomposition with {lean}`A ◁ f` corresponds to precomposition with {lean}`f`. -/
@[reassoc]
theorem pre_whiskerLeft_app_comp_ihomCurryIso_hom {A B B' : C} (Z : C) [Closed A] [Closed B]
    [Closed B'] [Closed (A ⊗ B)] [Closed (A ⊗ B')] (f : B ⟶ B') :
    (pre (A ◁ f)).app Z ≫ (ihomCurryIso A B Z).hom =
      (ihomCurryIso A B' Z).hom ≫ (pre f).app ((ihom A).obj Z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_pre_app, uncurry_natural_left,
    ihomCurryIso_hom, uncurry_uncurry_ihomCurry, associator_inv_naturality_middle_assoc]

end CategoryTheory.MonoidalClosed
