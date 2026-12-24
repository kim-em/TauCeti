/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Enriched ordinary categories: basic lemmas

Let $`C` be an ordinary category enriched over a monoidal category $`V`.

* For a full subcategory
  {forward_lean (ns := CategoryTheory)}`ObjectProperty.FullSubcategory P` of $`C`, enriched
  hom objects, identities, composition, and
  {forward_lean (ns := CategoryTheory.ObjectProperty.FullSubcategory)}`eHomEquiv` agree with those
  of $`C`
  ({forward (full := CategoryTheory.ObjectProperty.FullSubcategory.eHom_eq)}`ObjectProperty.FullSubcategory.eHom_eq`,
  {forward (full := CategoryTheory.ObjectProperty.FullSubcategory.eId_eq)}`ObjectProperty.FullSubcategory.eId_eq`,
  {forward (full := CategoryTheory.ObjectProperty.FullSubcategory.eComp_eq)}`ObjectProperty.FullSubcategory.eComp_eq`,
  {forward (full := CategoryTheory.ObjectProperty.FullSubcategory.eHomEquiv_eq)}`ObjectProperty.FullSubcategory.eHomEquiv_eq`).
* When $`V` is Cartesian monoidal, a morphism $`f : a \longrightarrow b` of $`C` gives, for every
  object $`X` of $`V`, the map $`X \longrightarrow (a \longrightarrow[V] b)` which is constant at
  $`f`, namely $`\operatorname{toUnit}(X) \gg \operatorname{eHomEquiv}(V, f)`. Enriched composition
  of two such constant maps is the constant map at the composite
  ({forward}`CategoryTheory.toUnit_eHomEquiv_tensorHom_comp_eComp`).

## Main declarations

* {forward}`CategoryTheory.ObjectProperty.FullSubcategory.eHom_eq`,
  {forward}`CategoryTheory.ObjectProperty.FullSubcategory.eId_eq`,
  {forward}`CategoryTheory.ObjectProperty.FullSubcategory.eComp_eq`,
  {forward}`CategoryTheory.ObjectProperty.FullSubcategory.eHomEquiv_eq`: enriched hom objects,
  identities, composition, and
  {forward_lean (ns := CategoryTheory.ObjectProperty.FullSubcategory)}`eHomEquiv` in a full
  subcategory are those of the underlying objects.
* {forward}`CategoryTheory.eHomEquiv_comp_eqToHom`: compatibility of
  {forward_lean (ns := CategoryTheory.ObjectProperty.FullSubcategory)}`eHomEquiv` with conjugation
  and {name (full := CategoryTheory.eqToHom)}`eqToHom` transports on hom objects.
* {forward}`CategoryTheory.toUnit_eHomEquiv_tensorHom_comp_eComp`: enriched composition of the
  constant maps at $`f` and $`g` is the constant map at $`f \gg g`.
-/

public section

universe v' v u' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

namespace ObjectProperty.FullSubcategory

section

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
  {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory V C] {P : ObjectProperty C}

/-- Enriched hom objects in a full subcategory are the enriched hom objects of the underlying
objects. -/
lemma eHom_eq (X Y : P.FullSubcategory) :
    (X ⟶[V] Y) = (X.obj ⟶[V] Y.obj) :=
  (rfl)

/-- Enriched identities in a full subcategory are the enriched identities of the underlying
objects, transported along {name}`eHom_eq`. -/
@[reassoc]
lemma eId_eq (X : P.FullSubcategory) :
    eId V X = eId V X.obj ≫ eqToHom (eHom_eq V X X).symm := by
  rw [eqToHom_refl, Category.comp_id]
  -- `FullSubcategory`'s enrichment is defined by restriction, so `eId V X` is `eId V X.obj`.
  rfl

/-- Enriched composition in a full subcategory is the enriched composition of the underlying
objects, transported along {name}`eHom_eq`. -/
@[reassoc]
lemma eComp_eq (X Y Z : P.FullSubcategory) :
    eComp V X Y Z =
      (eqToHom (eHom_eq V X Y) ⊗ₘ eqToHom (eHom_eq V Y Z)) ≫
        eComp V X.obj Y.obj Z.obj ≫ eqToHom (eHom_eq V X Z).symm := by
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
  -- `FullSubcategory`'s enrichment is defined by restriction, so `eComp V X Y Z` is
  -- `eComp V X.obj Y.obj Z.obj`.
  rfl

/-- Enriched {name (full := CategoryTheory.EnrichedOrdinaryCategory.homEquiv)}`homEquiv` in a full
subcategory is {name}`eHomEquiv` of the underlying morphism, transported along {name}`eHom_eq`. -/
@[reassoc]
lemma eHomEquiv_eq {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    eHomEquiv V f = eHomEquiv V f.hom ≫ eqToHom (eHom_eq V X Y).symm := by
  rw [eqToHom_refl, Category.comp_id]
  -- `FullSubcategory`'s enrichment is defined by restriction, so `eHomEquiv V f` is
  -- `eHomEquiv V f.hom`.
  rfl

end

end ObjectProperty.FullSubcategory

section Transport

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] {C : Type u}
  [Category.{v} C] [EnrichedOrdinaryCategory V C]

/-- {name}`eHomEquiv` is compatible with conjugating a morphism and transporting hom objects along
equalities of objects. -/
@[reassoc]
lemma eHomEquiv_comp_eqToHom {X₀ X₁ Y₀ Y₁ : C} (h₀ : X₀ = Y₀) (h₁ : X₁ = Y₁) (f : Y₀ ⟶ Y₁) :
    eHomEquiv V (eqToHom h₀ ≫ f ≫ eqToHom h₁.symm) ≫ eqToHom (by rw [h₀, h₁]) =
      eHomEquiv V f := by
  subst h₀ h₁
  simp

end Transport

variable {V : Type u'} [Category.{v'} V] [CartesianMonoidalCategory V] {C : Type u}
  [Category.{v} C] [EnrichedOrdinaryCategory V C]

/-- Tensoring two maps which are constant at morphisms {lean}`f` and {lean}`g` and then composing
gives the map which is constant at $`f \gg g`. -/
@[reassoc]
lemma toUnit_eHomEquiv_tensorHom_comp_eComp {X Y : V} {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ((toUnit X ≫ eHomEquiv V f) ⊗ₘ (toUnit Y ≫ eHomEquiv V g)) ≫ eComp V a b c =
      toUnit _ ≫ eHomEquiv V (f ≫ g) := by
  have : toUnit X ⊗ₘ toUnit Y = toUnit _ ≫ (λ_ (𝟙_ V)).inv :=
    CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _)
  rw [← tensorHom_comp_tensorHom_assoc, this, eHomEquiv_comp, Category.assoc]

end CategoryTheory
