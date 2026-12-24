/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Braided universal property of localized monoidal categories

Let $`L : C \rightsquigarrow D` be a braided monoidal localization functor for $`W`, and let
$`F : D \rightsquigarrow E` lift a braided monoidal functor $`G : C \rightsquigarrow E` along $`L`.
Mathlib's {name}`CategoryTheory.Localization.Monoidal.functorMonoidalOfComp` equips $`F` with a
strong monoidal structure making the lifting isomorphism $`L \ggg F \cong G` monoidal. This file
upgrades that structure to a braided monoidal structure
({forward}`CategoryTheory.Localization.Monoidal.functorBraidedOfComp`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open CategoryTheory.Functor LaxMonoidal OplaxMonoidal

namespace CategoryTheory.Localization.Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.Braided]
  (F : D ⥤ E) (G : C ⥤ E) [G.Braided] [W.ContainsIdentities] [Lifting L W G F]

/-- When {lean}`L : C ⥤ D` is a braided monoidal localization functor and {lean}`F : D ⥤ E` lifts a
braided monoidal functor {lean}`G : C ⥤ E` along {lean}`L`, the monoidal structure
{lean}`functorMonoidalOfComp L W F G` on {lean}`F` respects the braiding. -/
theorem curriedTensorPreIsoPost_braiding (M N : D) :
    ((curriedTensorPreIsoPost L W F G).hom.app M).app N ≫ F.map (β_ M N).hom =
      (β_ (F.obj M) (F.obj N)).hom ≫
        ((curriedTensorPreIsoPost L W F G).hom.app N).app M := by
  have := Localization.essSurj L W
  let X := L.objPreimage M
  let Y := L.objPreimage N
  let eM : M ≅ L.obj X := (L.objObjPreimageIso M).symm
  let eN : N ≅ L.obj Y := (L.objObjPreimageIso N).symm
  rw [curriedTensorPreIsoPost_hom_app_app' L W F G eM eN,
    curriedTensorPreIsoPost_hom_app_app' L W F G eN eM]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [BraidedCategory.braiding_naturality, Functor.δ_braiding_assoc L X Y, Functor.map_comp,
    ← reassoc_of% (Lifting.iso L W G F).inv.naturality (β_ X Y).hom,
    reassoc_of% (Functor.LaxBraided.braided (F := G) X Y),
    reassoc_of% (BraidedCategory.braiding_naturality
      (F.map eM.hom ≫ (Lifting.iso L W G F).hom.app X)
      (F.map eN.hom ≫ (Lifting.iso L W G F).hom.app Y))]

-- `@[expose]` is required so `(functorBraidedOfComp L W F G).toLaxBraided.toLaxMonoidal` unfolds to
-- `(functorMonoidalOfComp L W F G).toLaxMonoidal` during downstream typeclass synthesis.
/-- Braided monoidal structure on {lean}`F`, given that {lean}`F` lifts a braided monoidal functor
{lean}`G` along a braided monoidal localization functor {lean}`L`. Its underlying monoidal structure
is {lean}`functorMonoidalOfComp L W F G`. -/
@[expose, instance_reducible]
noncomputable def functorBraidedOfComp : F.Braided :=
  letI : F.Monoidal := functorMonoidalOfComp L W F G
  { toMonoidal := functorMonoidalOfComp L W F G
    braided M N := curriedTensorPreIsoPost_braiding L W F G M N }

/-- The underlying strong monoidal structure of {name}`functorBraidedOfComp` is
{name}`functorMonoidalOfComp`. -/
@[simp]
theorem functorBraidedOfComp_toMonoidal :
    (functorBraidedOfComp L W F G).toMonoidal = functorMonoidalOfComp L W F G :=
  (rfl)

end CategoryTheory.Localization.Monoidal
