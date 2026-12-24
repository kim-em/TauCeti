/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import TauCeti.CategoryTheory.Adjunction.Whiskering
import scripts.DocRoles

set_option doc.verso true

/-!
# Right derived functors along localizations with a right adjoint

Let $`\mathrm{adj} : L \dashv R` be an adjunction between $`L : C \to D` and $`R : D \to C`. For
every functor $`F : C \to H`, the composite $`R \ggg F`, together with the transformation
$`F \longrightarrow L \ggg R \ggg F` induced by the unit of $`\mathrm{adj}`, is a left Kan extension
of $`F` along $`L` ({forward}`CategoryTheory.Adjunction.isLeftKanExtension_whiskerRightUnit`).
Hence, whenever $`L` is a localization functor (for instance a reflective localization, where $`R`
is fully faithful), $`R \ggg F` is a right derived functor of $`F`
({forward}`CategoryTheory.Adjunction.isRightDerivedFunctor_whiskerRightUnit`).

This is how right derived functors are computed from functorial fibrant replacements, for
instance from K-injective replacements in the unbounded derived category: $`R` sends an object to
its replacement, and the unit is the replacement map.
-/

public section

open CategoryTheory Functor Limits

namespace CategoryTheory.Adjunction

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (F : C ⥤ H)

/-- For an adjunction {lean}`L ⊣ R`, the functor {lean}`R ⋙ F` is a left Kan extension of {lean}`F`
along {lean}`L`, with unit induced by the unit of the adjunction. -/
lemma isLeftKanExtension_whiskerRightUnit :
    (R ⋙ F).IsLeftKanExtension (adj.whiskerRightUnit F) where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun G ↦ StructuredArrow.homMk
      (whiskerLeft R G.hom ≫ (associator R L G.right).inv ≫
        whiskerRight adj.counit G.right ≫ G.right.leftUnitor.hom) (by
        ext X
        have := G.hom.naturality (adj.unit.app X)
        dsimp at this ⊢
        simp only [whiskerRightUnit_app, Category.id_comp, Category.comp_id]
        rw [reassoc_of% this, ← G.right.map_comp, left_triangle_components, G.right.map_id,
          Category.comp_id]))
    (fun G γ ↦ by
      ext Y
      have h₁ := congr_app (StructuredArrow.w γ) (R.obj Y)
      have h₂ := γ.right.naturality (adj.counit.app Y)
      dsimp at h₁ h₂ ⊢
      simp only [whiskerRightUnit_app, Category.id_comp, Category.comp_id] at h₁ ⊢
      rw [← h₁, Category.assoc, ← h₂, ← F.map_comp_assoc, right_triangle_components]
      simp)⟩

/-- If {lean}`L` is a localization functor for {lean}`W` and {lean}`L ⊣ R`, then {lean}`R ⋙ F` is a
right derived functor of {lean}`F` with respect to {lean}`W`. -/
lemma isRightDerivedFunctor_whiskerRightUnit (W : MorphismProperty C) [L.IsLocalization W] :
    (R ⋙ F).IsRightDerivedFunctor (adj.whiskerRightUnit F) W where
  isLeftKanExtension := adj.isLeftKanExtension_whiskerRightUnit F

end CategoryTheory.Adjunction
