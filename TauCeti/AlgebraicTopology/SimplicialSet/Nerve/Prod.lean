/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The nerve of a product of categories

The nerve functor is a right adjoint (Mathlib's
{forward_lean (ns := CategoryTheory.nerve)}`nerveAdjunction`), so it preserves binary products. For
categories $`C` and $`D` with objects and morphisms in one universe,
{forward}`CategoryTheory.nerve.prodIso` of $`C` and $`D`, an isomorphism
$`\operatorname{nerve}(C \times D) \cong \operatorname{nerve}(C) \otimes \operatorname{nerve}(D)` is
Mathlib's comparison isomorphism
{name (full := CategoryTheory.CartesianMonoidalCategory.prodComparisonIso)}`prodComparisonIso` of
{name (full := CategoryTheory.nerveFunctor)}`nerveFunctor` at the objects
{name (full := CategoryTheory.Cat.of)}`Cat.of` $`C` and
{name (full := CategoryTheory.Cat.of)}`Cat.of` $`D` of {name (full := CategoryTheory.Cat)}`Cat`,
with its source and target written as $`\operatorname{nerve}(C \times D)` and
$`\operatorname{nerve}(C) \otimes \operatorname{nerve}(D)`. Followed by the two projections of the
product, it gives the nerves of the two projection functors of $`C \times D`
({forward}`CategoryTheory.nerve.prodIso_hom_fst`, {forward}`CategoryTheory.nerve.prodIso_hom_snd`).
Under this identification, the nerve of the diagonal functor $`C \to C \times C` is the diagonal of
the nerve of $`C` ({forward}`CategoryTheory.nerve.nerveMap_diag_comp_prodIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe u

namespace CategoryTheory.nerve

variable (C D : Type u) [Category.{u} C] [Category.{u} D]

/-- The nerve of $`C \times D` is the product of the nerves of {lean}`C` and {lean}`D`: Mathlib's
comparison isomorphism for the nerve functor, which preserves products as a right adjoint. -/
noncomputable def prodIso : nerve (C × D) ≅ nerve C ⊗ nerve D :=
  prodComparisonIso nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- Followed by the first projection, {lean}`nerve.prodIso C D` is the nerve of the first projection
functor {lean}`C × D ⥤ C`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_fst :
    (prodIso C D).hom ≫ fst _ _ = nerveMap (CategoryTheory.Prod.fst C D) :=
  prodComparison_fst nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- Followed by the second projection, {lean}`nerve.prodIso C D` is the nerve of the second
projection functor {lean}`C × D ⥤ D`. -/
@[reassoc (attr := simp)]
lemma prodIso_hom_snd :
    (prodIso C D).hom ≫ snd _ _ = nerveMap (CategoryTheory.Prod.snd C D) :=
  prodComparison_snd nerveFunctor.{u, u} (Cat.of C) (Cat.of D)

/-- The nerve of the diagonal functor {lean}`C ⥤ C × C`, followed by {lean}`nerve.prodIso C C`, is
the diagonal of the nerve of {lean}`C`. -/
@[reassoc (attr := simp)]
lemma nerveMap_diag_comp_prodIso_hom :
    nerveMap (Functor.diag C) ≫ (prodIso C C).hom = lift (𝟙 (nerve C)) (𝟙 (nerve C)) := by
  -- The composites of the diagonal functor with the two projections are the identity functor,
  -- by definition.
  ext : 1
  · rw [Category.assoc, prodIso_hom_fst, lift_fst, ← Functor.nerveMap_comp,
      show Functor.diag C ⋙ CategoryTheory.Prod.fst C C = 𝟭 C from rfl, TauCeti.nerveMap_id]
  · rw [Category.assoc, prodIso_hom_snd, lift_snd, ← Functor.nerveMap_comp,
      show Functor.diag C ⋙ CategoryTheory.Prod.snd C C = 𝟭 C from rfl, TauCeti.nerveMap_id]

end CategoryTheory.nerve
