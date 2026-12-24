/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The internal hom out of a dualizable object

Let $`C` be a monoidal category in which an object $`Y` is closed, so that
$`(Y \longrightarrow[C] -)` is right adjoint to $`Y \otimes -`. If $`Y` also admits a left dual,
that is, if
{forward_lean}`∀ {C : Type} [CategoryTheory.Category C] [CategoryTheory.MonoidalCategory C] (D Y : C), CategoryTheory.ExactPairing D Y = CategoryTheory.ExactPairing D Y`
holds for some object $`D`, then $`D \otimes -` is a second right adjoint of $`Y \otimes -`, and the
two agree:

```
(Y ⟶[C] Z) ≅ D ⊗ Z,      in particular      (Y ⟶[C] 𝟙_ C) ≅ D.
```

So the internal hom into the unit computes the left dual, and the internal hom out of $`Y` is
tensoring with that dual. The comparison is characterized by the evaluation of the internal hom:
under it, the evaluation becomes the composite
$`Y \otimes (D \otimes Z) \longrightarrow (Y \otimes D) \otimes Z \longrightarrow 𝟙_C \otimes Z \longrightarrow Z`
built from the pairing $`\varepsilon_D Y`, and over the unit the evaluation becomes the pairing
itself.

The dual $`D` is an explicit argument rather than {name}`CategoryTheory.HasLeftDual`, so that a
caller with a preferred model of the dual — for instance a finite free sheaf of modules, which is
its own dual — gets the comparison with that model. Taking $`D = {}^{\vee}Y` gives
$`(Y \longrightarrow[C] \mathbb{1}_C) \cong {}^{\vee}Y`.

Mathlib builds the two adjunctions separately, as {name}`CategoryTheory.ihom.adjunction` for the
closed structure and {name}`CategoryTheory.tensorLeftAdjunction` for the pairing; the comparison
here is their uniqueness isomorphism {name}`CategoryTheory.Adjunction.rightAdjointUniq`.

## Main declarations

* {forward}`TauCeti.ihomIsoTensorLeft`: the natural isomorphism
  $`\operatorname{ihom}(Y) \cong \operatorname{tensorLeft}(D)`, together with the componentwise
  formulas {forward}`TauCeti.ihomIsoTensorLeft_hom_app`,
  {forward}`TauCeti.ihomIsoTensorLeft_inv_app` and
  {forward}`TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev`;
* {forward}`TauCeti.ihomUnitIso`: the isomorphism $`(Y \longrightarrow[C] 𝟙_C) \cong D` between the
  internal hom into the unit and the dual, whose inverse transposes the pairing
  ({forward}`TauCeti.ihomUnitIso_inv`);
* {forward}`TauCeti.exactPairingIhomUnit`: the internal hom into the unit is itself a left dual of
  $`Y`, with evaluation and coevaluation exposed by
  {forward}`TauCeti.exactPairingIhomUnit_evaluation` and
  {forward}`TauCeti.exactPairingIhomUnit_coevaluation`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (D Y : C) [ExactPairing D Y]

variable [Closed Y]

/-- The internal hom out of {lean}`Y` is left tensoring by a left dual {lean}`D` of {lean}`Y`: both
functors are right adjoint to $`Y \otimes -`. -/
def ihomIsoTensorLeft : ihom Y ≅ tensorLeft D :=
  (ihom.adjunction Y).rightAdjointUniq (tensorLeftAdjunction D Y)

variable {D Y}

/-- Under the comparison $`D \otimes Z \longrightarrow (Y \longrightarrow[C] Z)`, the evaluation of
the internal hom becomes the evaluation of the pairing. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev (Z : C) :
    Y ◁ (ihomIsoTensorLeft D Y).inv.app Z ≫ (ihom.ev Y).app Z =
      (α_ Y D Z).inv ≫ ε_ D Y ▷ Z ≫ (λ_ Z).hom := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (tensorLeftAdjunction D Y) (ihom.adjunction Y) Z
  rw [tensorLeftAdjunction_counit_app] at h
  simpa [ihomIsoTensorLeft, Adjunction.rightAdjointUniq_inv_app] using h

/-- Under the comparison $`(Y \longrightarrow[C] Z) \longrightarrow D \otimes Z`, the evaluation of
the pairing becomes the evaluation of the internal hom. -/
@[reassoc]
theorem whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation (Z : C) :
    Y ◁ (ihomIsoTensorLeft D Y).hom.app Z ≫ (α_ Y D Z).inv ≫ ε_ D Y ▷ Z ≫ (λ_ Z).hom =
      (ihom.ev Y).app Z := by
  rw [← whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev (D := D) (Y := Y) Z, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
  simp

/-- The comparison $`(Y \longrightarrow[C] Z) \longrightarrow D \otimes Z` inserts the coevaluation
and then evaluates. -/
theorem ihomIsoTensorLeft_hom_app (Z : C) :
    (ihomIsoTensorLeft D Y).hom.app Z =
      (λ_ _).inv ≫ η_ D Y ▷ _ ≫ (α_ D Y _).hom ≫ D ◁ (ihom.ev Y).app Z := by
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (ihom.adjunction Y) (tensorLeftAdjunction D Y) Z
  rw [Equiv.symm_apply_eq] at h
  simpa [ihomIsoTensorLeft, tensorLeftAdjunction, tensorLeftHomEquiv] using h

/-- The comparison $`D \otimes Z \longrightarrow (Y \longrightarrow[C] Z)` is the transpose of the
evaluation of the pairing. -/
theorem ihomIsoTensorLeft_inv_app (Z : C) :
    (ihomIsoTensorLeft D Y).inv.app Z =
      curry ((α_ Y D Z).inv ≫ ε_ D Y ▷ Z ≫ (λ_ Z).hom) := by
  rw [← whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev, ← uncurry_eq, curry_uncurry]

/-- The comparison is natural in the source: precomposing the internal hom with
$`f : Y \longrightarrow Y'` corresponds to tensoring with the left adjoint mate {lean}`ᘁf`. -/
theorem ihomIsoTensorLeft_hom_app_comp_whiskerRight_leftAdjointMate {Y Y' : C} [HasLeftDual Y]
    [HasLeftDual Y'] [Closed Y] [Closed Y'] (f : Y ⟶ Y') (Z : C) :
    (ihomIsoTensorLeft (ᘁY') Y').hom.app Z ≫ (ᘁf) ▷ Z =
      (pre f).app Z ≫ (ihomIsoTensorLeft (ᘁY) Y).hom.app Z := by
  apply (tensorLeftHomEquiv ((ihom Y').obj Z) (ᘁY) Y Z).symm.injective
  simp only [curriedTensor_obj_obj, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation, id_tensor_pre_app_comp_ev]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    leftAdjointMate_comp_evaluation, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]
  -- This last exchange is a separate `rw` because its pattern only becomes visible once the
  -- rewrites above have fixed the objects around the comparison.
  rw [whisker_exchange_assoc, whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation]

variable (D Y)

/-- The internal hom of {lean}`Y` into the unit is a left dual of {lean}`Y`. -/
def ihomUnitIso : (Y ⟶[C] 𝟙_ C) ≅ D :=
  (ihomIsoTensorLeft D Y).app (𝟙_ C) ≪≫ ρ_ D

/-- The comparison $`(Y \longrightarrow[C] 𝟙_C) \longrightarrow D` inserts the coevaluation and then
evaluates. -/
theorem ihomUnitIso_hom :
    (ihomUnitIso D Y).hom =
      (λ_ _).inv ≫ η_ D Y ▷ _ ≫ (α_ D Y _).hom ≫ D ◁ (ihom.ev Y).app (𝟙_ C) ≫ (ρ_ D).hom := by
  simp [ihomUnitIso, ihomIsoTensorLeft_hom_app]

/-- Under the comparison $`D \longrightarrow (Y \longrightarrow[C] 𝟙_C)`, the evaluation of the
internal hom becomes the evaluation of the pairing. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ihomUnitIso_inv_comp_ev :
    Y ◁ (ihomUnitIso D Y).inv ≫ (ihom.ev Y).app (𝟙_ C) = ε_ D Y := by
  simp only [ihomUnitIso, Iso.trans_inv, Iso.app_inv, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev]
  rw [unitors_equal, rightUnitor_naturality]
  monoidal

/-- The comparison $`D \longrightarrow (Y \longrightarrow[C] 𝟙_C)` is the transpose of the
evaluation of the pairing. -/
theorem ihomUnitIso_inv : (ihomUnitIso D Y).inv = curry (ε_ D Y) := by
  rw [← whiskerLeft_ihomUnitIso_inv_comp_ev, ← uncurry_eq, curry_uncurry]

/-- Pairing against the comparison $`D \longrightarrow (Y \longrightarrow[C] 𝟙_C)` is pairing
against the dual. -/
@[reassoc]
theorem tensorHom_ihomUnitIso_inv_comp_ev {M N : C} (f : M ⟶ Y) (g : N ⟶ D) :
    (f ⊗ₘ (g ≫ (ihomUnitIso D Y).inv)) ≫ (ihom.ev Y).app (𝟙_ C) = (f ⊗ₘ g) ≫ ε_ D Y := by
  have h : f ⊗ₘ (g ≫ (ihomUnitIso D Y).inv) = (f ⊗ₘ g) ≫ Y ◁ (ihomUnitIso D Y).inv := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h, Category.assoc, whiskerLeft_ihomUnitIso_inv_comp_ev]

/-- Transporting the pairing along {name}`TauCeti.ihomUnitIso` exhibits the internal hom of
{lean}`Y` into the unit as a left dual of {lean}`Y`: the categorical dual of {lean}`Y` is
$`\operatorname{Hom}(Y, 𝟙_C)`.

This is deliberately not an instance because the chosen dual {lean}`D` is not determined by the
resulting {name}`ExactPairing` type. -/
@[reducible]
def exactPairingIhomUnit : ExactPairing (Y ⟶[C] 𝟙_ C) Y :=
  exactPairingCongrLeft (ihomUnitIso D Y)

/-- The evaluation of the pairing transported to the internal hom is the internal-hom
evaluation. -/
@[simp]
theorem exactPairingIhomUnit_evaluation :
    @ExactPairing.evaluation C _ _ (Y ⟶[C] 𝟙_ C) Y (exactPairingIhomUnit D Y) =
      (ihom.ev Y).app (𝟙_ C) := by
  rw [exactPairingIhomUnit, exactPairingCongrLeft_evaluation]
  rw [← whiskerLeft_ihomUnitIso_inv_comp_ev (D := D) (Y := Y),
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
  simp

/-- The coevaluation of the pairing transported to the internal hom is obtained by composing
the original coevaluation with the inverse comparison. -/
@[simp]
theorem exactPairingIhomUnit_coevaluation :
    @ExactPairing.coevaluation C _ _ (Y ⟶[C] 𝟙_ C) Y (exactPairingIhomUnit D Y) =
      η_ D Y ≫ (ihomUnitIso D Y).inv ▷ Y := by
  rw [exactPairingIhomUnit, exactPairingCongrLeft_coevaluation]

end TauCeti
