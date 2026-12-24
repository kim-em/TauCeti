/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Semisimple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Simple constituents of tensor products

In a finite semisimple monoidal category, a simple constituent of an object $`Y` is a simple object
with a nonzero morphism to $`Y`. This file relates the simple constituents of a tensor product
$`X \otimes Y` to those of its factors.

## Main results

* {forward}`TauCeti.comp_whiskerRight_ne_zero` and {forward}`TauCeti.comp_whiskerLeft_ne_zero`: a
  nonzero morphism into $`X \otimes Y` stays nonzero after whiskering a nonzero morphism out of a
  simple factor onto it.
* {forward}`TauCeti.exists_simple_of_nonzero_to_tensor_left` and
  {forward}`TauCeti.exists_simple_of_nonzero_to_tensor_right`: a nonzero morphism into
  $`X \otimes Y` gives a nonzero morphism into $`W \otimes Y` (resp. $`X \otimes W`) for a simple
  constituent $`W` of $`X` (resp. $`Y`).
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  [MonoidalCategory C]

/-- A nonzero morphism into $`X \otimes Y`, with {lean}`X` simple, stays nonzero after whiskering a
nonzero morphism out of {lean}`X` onto it. -/
theorem comp_whiskerRight_ne_zero {U X X' Y : C} [Simple X] {f : U ⟶ X ⊗ Y} (hf : f ≠ 0)
    {g : X ⟶ X'} (hg : g ≠ 0) : f ≫ g ▷ Y ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hg
  exact hf (by simpa [← comp_whiskerRight] using h =≫ retraction g ▷ Y)

/-- A nonzero morphism into $`X \otimes Y`, with {lean}`Y` simple, stays nonzero after whiskering a
nonzero morphism out of {lean}`Y` onto it. -/
theorem comp_whiskerLeft_ne_zero {U X Y Y' : C} [Simple Y] {f : U ⟶ X ⊗ Y} (hf : f ≠ 0)
    {g : Y ⟶ Y'} (hg : g ≠ 0) : f ≫ X ◁ g ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hg
  exact hf (by simpa [← whiskerLeft_comp] using h =≫ X ◁ retraction g)

variable [MonoidalPreadditive C]

/-- A nonzero morphism into $`X \otimes Y` gives a nonzero morphism into $`W \otimes Y` for some
simple constituent $`W` of {lean}`X`: a summand of a decomposition of {lean}`X` into simple objects.
-/
theorem exists_simple_of_nonzero_to_tensor_left {U X Y : C} {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ W ⊗ Y) (j : W ⟶ X), g ≠ 0 ∧ j ≠ 0 := by
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨i, hi⟩ : ∃ i, f ≫ (e.hom ≫ biproduct.π a i) ▷ Y ≠ 0 := by
    by_contra! h
    -- The components of `f` along `(⨁ a) ⊗ Y ≅ ⨁ i, a i ⊗ Y` all vanish.
    refine hf <| (cancel_mono (e.hom ▷ Y ≫ (rightDistributor a Y).hom)).1 ?_
    ext i
    simpa using h i
  exact ⟨a i, ha i, _, biproduct.ι a i ≫ e.inv, hi,
    fun h ↦ Simple.not_isZero (a i) (.of_mono_eq_zero _ h)⟩

/-- A nonzero morphism into $`X \otimes Y` gives a nonzero morphism into $`X \otimes W` for some
simple constituent $`W` of {lean}`Y`: a summand of a decomposition of {lean}`Y` into simple objects.
-/
theorem exists_simple_of_nonzero_to_tensor_right {U X Y : C} {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ X ⊗ W) (j : W ⟶ Y), g ≠ 0 ∧ j ≠ 0 := by
  obtain ⟨ι, hι, a, ha, hba, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨i, hi⟩ : ∃ i, f ≫ X ◁ (e.hom ≫ biproduct.π a i) ≠ 0 := by
    by_contra! h
    -- The components of `f` along `X ⊗ ⨁ a ≅ ⨁ i, X ⊗ a i` all vanish.
    refine hf <| (cancel_mono (X ◁ e.hom ≫ (leftDistributor X a).hom)).1 ?_
    ext i
    simpa using h i
  exact ⟨a i, ha i, _, biproduct.ι a i ≫ e.inv, hi,
    fun h ↦ Simple.not_isZero (a i) (.of_mono_eq_zero _ h)⟩

end TauCeti
