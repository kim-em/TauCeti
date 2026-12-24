/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving an object past a finite biproduct, summand by summand

In a monoidal preadditive category with finite biproducts, Mathlib's distributors
{name}`CategoryTheory.rightDistributor` and {name}`CategoryTheory.leftDistributor` identify
$`(\bigoplus f) \otimes U` and $`U \otimes \bigoplus f` with the biproducts of the summands
$`f j \otimes U` and $`U \otimes f j`. So a family of isomorphisms
$`\beta j : f j \otimes U \cong U \otimes f j` assembles into an isomorphism
$`(\bigoplus f) \otimes U \cong U \otimes \bigoplus f`, {forward}`CategoryTheory.biproductCommIso`
applied to f, U and β, which restricts to $`\beta j` on the summand $`f j`.

With $`\beta j` the components at $`U` of half-braidings on the summands, these are the components
of the half-braiding on $`\bigoplus f`, both for the Drinfeld centre and for the centre of a lax
monoidal functor; this file is the part of that construction that involves no half-braiding.

## Main declarations

* {forward}`CategoryTheory.biproductCommIso`: the isomorphism
  $`(\bigoplus f) \otimes U \cong U \otimes \bigoplus f` assembled from isomorphisms on the
  summands, characterized by {forward}`CategoryTheory.biproduct_ι_comp_biproductCommIso_hom` and
  {forward}`CategoryTheory.biproductCommIso_hom_comp_biproduct_π`.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C] {J : Type} [Finite J]

/-- The isomorphism $`(\bigoplus f) \otimes U \cong U \otimes \bigoplus f` assembled from
isomorphisms $`\beta j : f j \otimes U \cong U \otimes f j` on the summands: it distributes
$`(\bigoplus f) \otimes U` over the summands, applies the isomorphisms $`\beta j`, and collects
$`U \otimes \bigoplus f` again. -/
noncomputable def biproductCommIso (f : J → C) (U : C) (β : ∀ j, f j ⊗ U ≅ U ⊗ f j) :
    (⨁ f) ⊗ U ≅ U ⊗ ⨁ f :=
  rightDistributor f U ≪≫ biproduct.mapIso β ≪≫ (leftDistributor U f).symm

/-- On the summand {lean}`f j`, the isomorphism {lean}`biproductCommIso f U β` is {lean}`β j`. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_comp_biproductCommIso_hom (f : J → C) (U : C)
    (β : ∀ j, f j ⊗ U ≅ U ⊗ f j) (j : J) :
    biproduct.ι f j ▷ U ≫ (biproductCommIso f U β).hom = (β j).hom ≫ U ◁ biproduct.ι f j := by
  simp [biproductCommIso]

/-- Projected to the summand {lean}`f j`, the isomorphism {lean}`biproductCommIso f U β` is
{lean}`β j`. -/
@[reassoc (attr := simp)]
theorem biproductCommIso_hom_comp_biproduct_π (f : J → C) (U : C)
    (β : ∀ j, f j ⊗ U ≅ U ⊗ f j) (j : J) :
    (biproductCommIso f U β).hom ≫ U ◁ biproduct.π f j = biproduct.π f j ▷ U ≫ (β j).hom := by
  simp [biproductCommIso]

end CategoryTheory
