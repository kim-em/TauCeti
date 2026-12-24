/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Global sections of internal Homs under pre- and postcomposition

In a closed monoidal category, Mathlib identifies morphisms $`A \longrightarrow Z` with global
sections $`𝟙_C \longrightarrow (A \longrightarrow[C] Z)` of the internal Hom through
{name (full := CategoryTheory.MonoidalClosed.curry')}`MonoidalClosed.curry'`, and records that
postcomposition on internal Homs corresponds to postcomposition of morphisms
({name (full := CategoryTheory.MonoidalClosed.curry'_ihom_map)}`MonoidalClosed.curry'_ihom_map`).
This file adds the contravariant counterpart: precomposition
{name (full := CategoryTheory.MonoidalClosed.pre)}`MonoidalClosed.pre` $`f` on internal Homs
corresponds to precomposition with $`f`
({forward (full := CategoryTheory.MonoidalClosed.curry'_pre_app)}`MonoidalClosed.curry'_pre_app`),
and the counterpart for
{name (full := CategoryTheory.MonoidalClosed.uncurry')}`MonoidalClosed.uncurry'` of the naturality
of uncurrying in the target
({forward (full := CategoryTheory.MonoidalClosed.uncurry'_natural_right)}`MonoidalClosed.uncurry'_natural_right`).
In a braided closed monoidal category, precomposition is moreover internal: the morphism
$`(X \longrightarrow[C] Y) \longrightarrow ((Y \longrightarrow[C] Z) \longrightarrow[C] (X \longrightarrow[C] Z))`
adjoint to the braided composition sends the global section of $`f : X \longrightarrow Y` to the
global section of $`\operatorname{pre}(f)`
({forward (full := CategoryTheory.MonoidalClosed.curry'_comp_curry_braiding_comp)}`MonoidalClosed.curry'_comp_curry_braiding_comp`).
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Precomposing the global section {lean}`curry' g : 𝟙_ C ⟶ (A ⟶[C] Z)` of
$`g : A \longrightarrow Z` with $`f : B \longrightarrow A` gives the global section of $`f \gg g`.
-/
theorem curry'_pre_app {A B Z : C} [Closed A] [Closed B] (f : B ⟶ A) (g : A ⟶ Z) :
    curry' g ≫ (pre f).app Z = curry' (f ≫ g) := by
  rw [curry', curry', curry_pre_app, rightUnitor_naturality_assoc]

/-- Uncurrying a global section $`f : 𝟙_C \longrightarrow (A \longrightarrow[C] Y)` postcomposed on
the internal Hom with $`g : Y \longrightarrow Z` gives the uncurried morphism $`A \longrightarrow Y`
followed by {lean}`g`. -/
theorem uncurry'_natural_right {A Y Z : C} [Closed A] (f : 𝟙_ C ⟶ (ihom A).obj Y) (g : Y ⟶ Z) :
    uncurry' (f ≫ (ihom A).map g) = uncurry' f ≫ g := by
  rw [uncurry', uncurry', uncurry_natural_right, Category.assoc]

/-- In a braided closed monoidal category, internal precomposition
{lean}`curry ((β_ _ _).hom ≫ comp X Y Z) : (X ⟶[C] Y) ⟶ ((Y ⟶[C] Z) ⟶[C] (X ⟶[C] Z))` sends the
global section of $`f : X \longrightarrow Y` to the global section of precomposition
{lean}`(pre f).app Z` with {lean}`f`. -/
theorem curry'_comp_curry_braiding_comp [BraidedCategory C] {X Y Z : C} [Closed X] [Closed Y]
    [Closed ((ihom Y).obj Z)] (f : X ⟶ Y) :
    curry' f ≫ curry ((β_ _ _).hom ≫ comp X Y Z) = curry' ((pre f).app Z) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc,
    curry'_whiskerRight_comp, curry', uncurry_curry]
  simp

end CategoryTheory.MonoidalClosed
