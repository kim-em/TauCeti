/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Braiding coherence and naturality lemmas

In a braided monoidal category, braiding an object $`Z` past a morphism
$`f : A \otimes A' \longrightarrow B` or $`g : B \longrightarrow A \otimes A'` moves $`Z` from one
side of the morphism to the other. Splitting the braiding of $`Z` with $`A \otimes A'` into
crossings with $`A` and $`A'` by the hexagon identities, the crossing with one factor can be traded
for the inverse crossing with the other factor, together with a crossing of $`Z` and $`B`. With
$`B = 𝟙_C` these identities move objects past evaluations and coevaluations of exact pairings, for
which no rigidity is needed; the crossing with $`𝟙_C` is then given by unitors
({name (full := CategoryTheory.braiding_tensorUnit_left)}`braiding_tensorUnit_left`,
{name (full := CategoryTheory.braiding_tensorUnit_right)}`braiding_tensorUnit_right`).

Two further identities in three objects trade a crossing of two factors followed by a braiding of
the third past one of them for a braiding past their tensor product followed by an inverse crossing
({forward}`TauCeti.whiskerLeft_braiding_inv_comp_braiding_whiskerRight` and
{forward}`TauCeti.braiding_inv_whiskerRight_comp_whiskerLeft_braiding`).

This file also records naturality of the double braiding in both arguments
({forward}`TauCeti.braiding_comp_braiding_naturality_left` and
{forward}`TauCeti.braiding_comp_braiding_naturality_right`), its invariance under a retraction pair
({forward}`TauCeti.whiskerRight_comp_braiding_comp_braiding_comp_whiskerRight`), naturality of the
re-associated crossing
$`\alpha_{X,Y,Z}^{-1} \gg (\beta_{X,Y} \triangleright Z) \gg \alpha_{Y,X,Z} : X \otimes (Y \otimes Z) \longrightarrow Y \otimes (X \otimes Z)`
of the first two factors of a right-bracketed triple with respect to whiskered and tensor-product
morphisms, and the unitor identity $`(\lambda_X \triangleright 𝟙_C) \gg \rho_X` expressed through
the braiding $`\beta_X (𝟙_C)` of $`X` past the tensor unit.

Braiding $`X \otimes Y` past $`Y' \otimes X'` turns the nested contraction of $`X' \otimes X` inside
$`Y' \otimes Y`, by any morphisms $`f : X' \otimes X \longrightarrow 𝟙_C` and
$`g : Y' \otimes Y \longrightarrow 𝟙_C`, into the braided contraction of $`Y \otimes Y'` nested
inside that of $`X \otimes X'`, up to the inverse double braiding of $`Y' \otimes X'`
({forward}`TauCeti.braiding_comp_whiskerLeft_whiskerRight_comp`). For evaluations of exact pairings
this is the braided evaluation of a tensor product pairing, but no pairing is needed.

It also records that the inverse tensorator $`\delta` of a braided functor commutes with the
braiding ({forward}`CategoryTheory.Functor.δ_braiding`), the $`\delta`-form of
{name (full := CategoryTheory.Functor.map_braiding)}`Functor.map_braiding`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Braiding {lean}`A` past {lean}`Z` and then applying $`f : A \otimes A' \longrightarrow B` after
{lean}`Z` is braiding {lean}`A'` back under {lean}`Z`, applying {lean}`f` before {lean}`Z`, and then
braiding {lean}`B` past {lean}`Z`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_whiskerLeft {A A' B : C} (Z : C) (f : A ⊗ A' ⟶ B) :
    (β_ A Z).hom ▷ A' ≫ (α_ Z A A').hom ≫ Z ◁ f =
      (α_ A Z A').hom ≫ A ◁ (β_ A' Z).inv ≫ (α_ A A' Z).inv ≫ f ▷ Z ≫ (β_ B Z).hom := by
  rw [braiding_naturality_left, braiding_tensor_left_hom]
  simp

/-- Braiding {lean}`Z` past {lean}`A` and then applying $`f : A' \otimes A \longrightarrow B` before
{lean}`Z` is braiding {lean}`Z` back under {lean}`A'`, applying {lean}`f` after {lean}`Z`, and then
braiding {lean}`Z` past {lean}`B`. -/
@[reassoc]
theorem whiskerLeft_braiding_comp_whiskerRight {A A' B : C} (Z : C) (f : A' ⊗ A ⟶ B) :
    A' ◁ (β_ Z A).hom ≫ (α_ A' A Z).inv ≫ f ▷ Z =
      (α_ A' Z A).inv ≫ (β_ Z A').inv ▷ A ≫ (α_ Z A' A).hom ≫ Z ◁ f ≫ (β_ Z B).hom := by
  rw [braiding_naturality_right, braiding_tensor_right_hom]
  simp

/-- Applying $`g : B \longrightarrow A \otimes A'` after {lean}`Z` and then braiding {lean}`Z` past
{lean}`A` is braiding {lean}`Z` past {lean}`B`, applying {lean}`g` before {lean}`Z`, and then
braiding {lean}`Z` back under {lean}`A'`. -/
@[reassoc]
theorem whiskerLeft_comp_braiding_whiskerRight {A A' B : C} (Z : C) (g : B ⟶ A ⊗ A') :
    Z ◁ g ≫ (α_ Z A A').inv ≫ (β_ Z A).hom ▷ A' =
      (β_ Z B).hom ≫ g ▷ Z ≫ (α_ A A' Z).hom ≫ A ◁ (β_ Z A').inv ≫ (α_ A Z A').inv := by
  rw [← braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp

/-- Applying $`g : B \longrightarrow A' \otimes A` before {lean}`Z` and then braiding {lean}`A` past
{lean}`Z` is braiding {lean}`B` past {lean}`Z`, applying {lean}`g` after {lean}`Z`, and then
braiding {lean}`A'` back under {lean}`Z`. -/
@[reassoc]
theorem whiskerRight_comp_whiskerLeft_braiding {A A' B : C} (Z : C) (g : B ⟶ A' ⊗ A) :
    g ▷ Z ≫ (α_ A' A Z).hom ≫ A' ◁ (β_ A Z).hom =
      (β_ B Z).hom ≫ Z ◁ g ≫ (α_ Z A' A).inv ≫ (β_ A' Z).inv ▷ A ≫ (α_ A' Z A).hom := by
  rw [← braiding_naturality_left_assoc, braiding_tensor_left_hom]
  simp

/-- Crossing {lean}`Y` back under {lean}`X` behind {lean}`Z` and then braiding {lean}`Z` past
{lean}`Y` is braiding {lean}`Z` past $`X \otimes Y` and then crossing {lean}`X` back under
$`Y \otimes Z`. -/
@[reassoc]
theorem whiskerLeft_braiding_inv_comp_braiding_whiskerRight (X Y Z : C) :
    Z ◁ (β_ Y X).inv ≫ (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X =
      (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom ≫ (β_ (Y ⊗ Z) X).inv := by
  rw [← cancel_epi (Z ◁ (β_ Y X).hom), braiding_naturality_right_assoc]
  simp [braiding_tensor_right_hom, braiding_tensor_left_inv]

/-- Crossing {lean}`Y` back under {lean}`X` before {lean}`Z` and then braiding {lean}`X` past
{lean}`Z` is braiding $`X \otimes Y` past {lean}`Z` and then crossing $`Z \otimes X` back under
{lean}`Y`. -/
@[reassoc]
theorem braiding_inv_whiskerRight_comp_whiskerLeft_braiding (X Y Z : C) :
    (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
      (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ Y (Z ⊗ X)).inv := by
  rw [← cancel_epi ((β_ Y X).hom ▷ Z), braiding_naturality_left_assoc]
  simp [braiding_tensor_left_hom, braiding_tensor_right_inv]

/-- Whiskering a morphism on the first factor of $`X \otimes (Y \otimes Z)` commutes with swapping
the first two factors via {lean}`(α_ _ Y Z).inv ≫ (β_ _ Y).hom ▷ Z ≫ (α_ Y _ Z).hom`, moving the
morphism onto the middle factor. -/
@[reassoc]
theorem whiskerRight_comp_associator_inv_braiding_associator_hom {X X' : C} (f : X ⟶ X')
    (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ (α_ X' Y Z).inv ≫ (β_ X' Y).hom ▷ Z ≫ (α_ Y X' Z).hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (f ▷ Z) := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- Whiskering {lean}`f ⊗ₘ g` on the right two factors of $`X \otimes (Y \otimes Z)` commutes with
swapping the first two factors via {lean}`(α_ X _ _).inv ≫ (β_ X _).hom ▷ _ ≫ (α_ _ X _).hom`,
moving {lean}`f` onto the first factor and {lean}`g` onto the third factor. -/
@[reassoc]
theorem whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom (X : C)
    {Y Y' Z Z' : C} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    X ◁ (f ⊗ₘ g) ≫ (α_ X Y' Z').inv ≫ (β_ X Y').hom ▷ Z' ≫ (α_ Y' X Z').hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ f ▷ (X ⊗ Z) ≫ Y' ◁ (X ◁ g) := by
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc]

/-- Whiskering {lean}`g` on the third factor of $`X \otimes (Y \otimes Z)` commutes with swapping
the first two factors via {lean}`(α_ X _ _).inv ≫ (β_ X _).hom ▷ _ ≫ (α_ _ X _).hom`. -/
@[reassoc]
theorem whiskerLeft_whiskerLeft_comp_associator_inv_braiding_associator_hom (X Y : C)
    {Z Z' : C} (g : Z ⟶ Z') :
    X ◁ Y ◁ g ≫ (α_ X Y Z').inv ≫ (β_ X Y).hom ▷ Z' ≫ (α_ Y X Z').hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ X ◁ g := by
  simpa using whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom X (𝟙 Y) g

/-- *Unitors through the braiding with the unit.* The two ways of mapping
$`(𝟙_C \otimes X) \otimes 𝟙_C` to {lean}`X` agree: whiskering the left unitor and applying the right
unitor, or reassociating, braiding {lean}`X` past the unit, reassociating back, and applying the
unitors. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_rightUnitor_eq (X : C) :
    (λ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom =
      (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (β_ X (𝟙_ C)).hom ≫
        (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X ≫ (λ_ X).hom := by
  rw [braiding_tensorUnit_right]
  monoidal

/-- Naturality of the double braiding {lean}`(β_ X Y).hom ≫ (β_ Y X).hom` in its first argument. -/
@[reassoc]
theorem braiding_comp_braiding_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- Naturality of the double braiding {lean}`(β_ X Y).hom ≫ (β_ Y X).hom` in its second argument. -/
@[reassoc]
theorem braiding_comp_braiding_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (β_ X Y').hom ≫ (β_ Y' X).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ f := by
  rw [braiding_naturality_right_assoc, braiding_naturality_left]

/-- Conjugating the double braiding {lean}`(β_ X' Y).hom ≫ (β_ Y X').hom` in its first argument by a
retraction pair $`s \gg r = 𝟙 X` recovers {lean}`(β_ X Y).hom ≫ (β_ Y X).hom`. -/
@[reassoc]
theorem whiskerRight_comp_braiding_comp_braiding_comp_whiskerRight {X X' : C}
    {s : X ⟶ X'} {r : X' ⟶ X} (Y : C) (h : s ≫ r = 𝟙 X) :
    s ▷ Y ≫ ((β_ X' Y).hom ≫ (β_ Y X').hom) ≫ r ▷ Y = (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [Category.assoc, braiding_comp_braiding_naturality_left_assoc, ← comp_whiskerRight, h,
    id_whiskerRight, Category.comp_id]

/-- *Braiding a nested contraction.* Let $`f : X' \otimes X \longrightarrow 𝟙_C` and
$`g : Y' \otimes Y \longrightarrow 𝟙_C`. Braiding $`X \otimes Y` past $`Y' \otimes X'` and then
contracting $`X' \otimes X` by {lean}`f` inside $`Y' \otimes Y`, contracted by {lean}`g`, is the
inverse of the double braiding $`\beta_{Y',X'} \gg \beta_{X',Y'}` of $`Y' \otimes X'`, followed by
the braided contraction {lean}`(β_ Y Y').hom ≫ g` of $`Y \otimes Y'` nested inside the braided
contraction {lean}`(β_ X X').hom ≫ f` of $`X \otimes X'`. For the evaluations of exact pairings this
is
{name (scope := "TauCeti.CategoryTheory.Monoidal.Rigid.Braided")}`TauCeti.braiding_comp_tensor_evaluation`;
no rigidity is needed. -/
theorem braiding_comp_whiskerLeft_whiskerRight_comp {X X' Y Y' : C} (f : X' ⊗ X ⟶ 𝟙_ C)
    (g : Y' ⊗ Y ⟶ 𝟙_ C) :
    (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫ (𝟙 _ ⊗≫ Y' ◁ (f ▷ Y) ⊗≫ g) =
      (X ⊗ Y) ◁ ((β_ X' Y').inv ≫ (β_ Y' X').inv) ⊗≫
        X ◁ (((β_ Y Y').hom ≫ g) ▷ X') ⊗≫ (β_ X X').hom ≫ f := by
  -- Expand the braiding of `X ⊗ Y` past `Y' ⊗ X'` into four elementary crossings. By
  -- `braiding_whiskerRight_comp_whiskerLeft`, the crossing of `X` past `Y'` is traded for one of
  -- `X'` under `Y'`, after which the loop of `X` closes. The crossings of `Y` past `Y' ⊗ X'` and of
  -- `X'` under `Y'` are then rearranged, by naturality of the braiding, into a crossing of `Y'`
  -- under `X'` followed by those of `Y` past `X' ⊗ Y'`, and the loop of `Y` closes in the same way.
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y Y').hom ▷ X' ⊗≫ (X ⊗ Y') ◁ (β_ Y X').hom ⊗≫
          ((β_ X Y').hom ▷ X' ≫ (α_ Y' X X').hom ≫ Y' ◁ ((β_ X X').hom ≫ f)) ▷ Y ⊗≫ g := by
      calc
        _ = 𝟙 _ ⊗≫ X ◁ (β_ Y Y').hom ▷ X' ⊗≫
              ((β_ X Y').hom ▷ (Y ⊗ X') ≫ (Y' ⊗ X) ◁ (β_ Y X').hom) ⊗≫
                Y' ◁ ((β_ X X').hom ≫ f) ▷ Y ⊗≫ g := by
          rw [braiding_tensor_right_hom (X ⊗ Y) Y' X', braiding_tensor_left_hom X Y Y',
            braiding_tensor_left_hom X Y X']
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y Y').hom ▷ X' ⊗≫ Y' ◁ (β_ Y X').hom ⊗≫ (β_ X' Y').inv ▷ Y) ⊗≫
          (((β_ X X').hom ≫ f) ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [braiding_whiskerRight_comp_whiskerLeft, braiding_tensorUnit_left]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y (Y' ⊗ X')).hom ≫ (β_ X' Y').inv ▷ Y) ⊗≫
          ((X ⊗ X') ◁ g ≫ ((β_ X X').hom ≫ f) ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [← whisker_exchange, braiding_tensor_right_hom Y Y' X']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ (β_ X' Y').inv ⊗≫
          ((β_ Y X').hom ▷ Y' ≫ (α_ X' Y Y').hom ≫ X' ◁ ((β_ Y Y').hom ≫ g))) ⊗≫
            ((β_ X X').hom ≫ f) := by
      rw [← braiding_naturality_right, braiding_tensor_right_hom Y X' Y']; monoidal
    _ = _ := by rw [braiding_whiskerRight_comp_whiskerLeft, braiding_tensorUnit_left]; monoidal

/-- The inverse tensorator $`\delta` of a braided functor intertwines the braiding of the images
with the image of the braiding. This is the $`\delta` counterpart of {name}`Functor.map_braiding`.
-/
@[reassoc]
theorem _root_.CategoryTheory.Functor.δ_braiding {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] (X Y : C) :
    Functor.OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
      F.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ F Y X := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F Y X)]
  simp

end TauCeti
