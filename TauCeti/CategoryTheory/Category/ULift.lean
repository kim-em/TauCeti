/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Products.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict functor identities for {forward_lean (ns := CategoryTheory.AsSmall)}`AsSmall`

Composing {name (full := CategoryTheory.AsSmall.up)}`AsSmall.up`, the functor from $`C` to
$`\operatorname{AsSmall}.\{w\}(C)`, with {name (full := CategoryTheory.AsSmall.down)}`AsSmall.down`
is strictly the identity functor $`\mathbb{1}_C` ({forward}`CategoryTheory.AsSmall.up_comp_down`),
so conjugating a functor $`F` from $`C` to $`D` by
{name (full := CategoryTheory.AsSmall.down)}`AsSmall.down` and
{name (full := CategoryTheory.AsSmall.up)}`AsSmall.up` is strictly undone by
{name (full := CategoryTheory.AsSmall.up)}`AsSmall.up` and
{name (full := CategoryTheory.AsSmall.down)}`AsSmall.down`
({forward}`CategoryTheory.AsSmall.up_comp_down_comp_up_comp_down`). On a product $`C \times D`,
lifting both factors and lowering them again, in either order, is strictly the identity
({forward}`CategoryTheory.AsSmall.prod_up_comp_prod_down`,
{forward}`CategoryTheory.AsSmall.prod_down_comp_prod_up`), with independent lift universes for the
two factors.
-/

public section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

namespace CategoryTheory.AsSmall

/-- Composing {lean}`AsSmall.up : C ⥤ AsSmall.{w} C` with {name}`AsSmall.down` is strictly the
identity functor {lean}`𝟭 C`. -/
lemma up_comp_down (C : Type u) [Category.{v} C] :
    (AsSmall.up : C ⥤ AsSmall.{w} C) ⋙ AsSmall.down = 𝟭 C :=
  rfl

/-- Conjugating a functor {lean}`F : C ⥤ D` by {name}`AsSmall.down` and {name}`AsSmall.up` and
undoing the conjugation with {name}`AsSmall.up` and {name}`AsSmall.down` recovers {lean}`F`. -/
lemma up_comp_down_comp_up_comp_down {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    (AsSmall.up ⋙
      (AsSmall.down (C := C) ⋙ F ⋙ AsSmall.up : AsSmall.{w₁} C ⥤ AsSmall.{w₂} D)) ⋙
      AsSmall.down = F := by
  rw [← Functor.assoc, up_comp_down, Functor.id_comp, Functor.assoc, up_comp_down, Functor.comp_id]

/-- Lifting both factors of $`C \times D` with {name}`AsSmall.up` and lowering them again with
{name}`AsSmall.down` is strictly the identity functor of $`C \times D`. -/
lemma prod_up_comp_prod_down (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    (AsSmall.up : C ⥤ AsSmall.{w₁} C).prod (AsSmall.up : D ⥤ AsSmall.{w₂} D) ⋙
      AsSmall.down.prod AsSmall.down = 𝟭 (C × D) :=
  rfl

/-- Lowering both factors of {lean}`AsSmall C × AsSmall D` with {name}`AsSmall.down` and lifting
them again with {name}`AsSmall.up` is strictly the identity functor. -/
lemma prod_down_comp_prod_up (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    (AsSmall.down : AsSmall.{w₁} C ⥤ C).prod (AsSmall.down : AsSmall.{w₂} D ⥤ D) ⋙
      (AsSmall.up : C ⥤ AsSmall.{w₁} C).prod (AsSmall.up : D ⥤ AsSmall.{w₂} D) = 𝟭 _ :=
  rfl

end CategoryTheory.AsSmall
