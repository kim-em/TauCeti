/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.FDRep.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of one-dimensional representations

The one-dimensional representations {name}`FDRep.ofLinearCharacter` of $`\chi` multiply like
their characters:
$`\chi \otimes \psi \cong \chi\psi` along the multiplication $`k \otimes k \simeq k`, and the
trivial character is the monoidal unit. So a character whose square is trivial, such as the sign of
a permutation, gives an object $`L` of $`\operatorname{FDRep}(k, G)` with
$`L \otimes L \cong \mathbb{1}_{\operatorname{FDRep}(k, G)}`, and more generally a character $`\chi`
and its inverse give mutually inverse lines, so tensoring with $`L` is then an autoequivalence
({name (scope := "TauCeti.CategoryTheory.Monoidal.InvertibleObject")}`CategoryTheory.MonoidalCategory.tensorRightEquivalenceOfIso`).

## Main definitions

* {forward}`FDRep.ofTensorOfIso`: $`\chi \otimes \psi \cong \chi\psi` on the bundled lines
  {name}`FDRep.of` of {name}`Representation.ofLinearCharacter` $`\chi`,
  along $`k \otimes k \simeq k`.
* {forward}`FDRep.ofLinearCharacterTensorIso`: $`\chi \otimes \psi \cong \chi\psi`.
* {forward}`FDRep.ofLinearCharacterTensorIsoOfMulEqOne`:
  $`\chi \otimes \psi \cong \mathbb{1}_{\operatorname{FDRep}(k, G)}` when $`\chi\psi = 1`.

## Main results

* {forward}`FDRep.ofLinearCharacter_one`: the trivial character is the monoidal unit.
-/

public section

namespace FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- *The multiplication $`k \otimes k \simeq k` intertwines $`\chi \otimes \psi` with $`\chi\psi`*,
on the bundled lines {lean}`FDRep.of (Representation.ofLinearCharacter χ)`: the bundled form of
{name}`Representation.ofLinearCharacterTprodEquiv`. -/
noncomputable def ofTensorOfIso (χ ψ : G →* kˣ) :
    FDRep.of (Representation.ofLinearCharacter χ) ⊗ FDRep.of (Representation.ofLinearCharacter ψ) ≅
      FDRep.of (Representation.ofLinearCharacter (χ * ψ)) :=
  Action.mkIso (TensorProduct.lid k k).toFGModuleCatIso fun g => by
    have h (x : (FDRep.of (Representation.ofLinearCharacter χ) ⊗
        FDRep.of (Representation.ofLinearCharacter ψ) : FDRep k G)) :
        TensorProduct.lid k k ((FDRep.of (Representation.ofLinearCharacter χ) ⊗
          FDRep.of (Representation.ofLinearCharacter ψ)).ρ g x) =
        (FDRep.of (Representation.ofLinearCharacter (χ * ψ))).ρ g (TensorProduct.lid k k x) := by
      rw [tensor_ρ, of_ρ', of_ρ', of_ρ', ← Representation.tprod_apply,
        Representation.lid_ofLinearCharacter_tprod_ofLinearCharacter_apply]
    exact FGModuleCat.hom_ext (by simpa using LinearMap.ext h)

/-- The linear equivalence underlying {name}`FDRep.ofTensorOfIso` is the multiplication
{lean}`TensorProduct.lid k k`. -/
@[simp]
theorem isoToLinearEquiv_ofTensorOfIso (χ ψ : G →* kˣ) :
    isoToLinearEquiv (ofTensorOfIso χ ψ) = TensorProduct.lid k k :=
  (rfl)

-- Not `@[simp]`: `simp` rewrites the carrier in the left-hand side, so it would violate `simpNF`.
/-- {name}`FDRep.ofTensorOfIso` multiplies the two coordinates of a pure tensor. -/
theorem ofTensorOfIso_hom_hom_hom_hom_tmul (χ ψ : G →* kˣ) (x y : k) :
    (ofTensorOfIso χ ψ).hom.hom.hom.hom (x ⊗ₜ y) = x * y :=
  (rfl)

/-- *The tensor product of two one-dimensional representations is the representation of the
product character*, along the multiplication {lean}`TensorProduct.lid k k : k ⊗ k ≃ k`. -/
noncomputable def ofLinearCharacterTensorIso (χ ψ : G →* kˣ) :
    ofLinearCharacter χ ⊗ ofLinearCharacter ψ ≅ ofLinearCharacter (χ * ψ) :=
  (eqToIso (ofLinearCharacter_def χ) ⊗ᵢ eqToIso (ofLinearCharacter_def ψ)) ≪≫
    ofTensorOfIso χ ψ ≪≫ eqToIso (ofLinearCharacter_def (χ * ψ)).symm

/-- {name}`FDRep.ofLinearCharacterTensorIso` is {name}`FDRep.ofTensorOfIso`, read through
{name}`FDRep.ofLinearCharacter_def`. -/
theorem ofLinearCharacterTensorIso_def (χ ψ : G →* kˣ) :
    ofLinearCharacterTensorIso χ ψ =
      (eqToIso (ofLinearCharacter_def χ) ⊗ᵢ eqToIso (ofLinearCharacter_def ψ)) ≪≫
        ofTensorOfIso χ ψ ≪≫ eqToIso (ofLinearCharacter_def (χ * ψ)).symm :=
  (rfl)

/-- *The one-dimensional representation of the trivial character is the monoidal unit* of
{lean}`FDRep k G`; both are the line {lean}`k` with the trivial action. -/
theorem ofLinearCharacter_one : ofLinearCharacter (1 : G →* kˣ) = 𝟙_ (FDRep k G) := by
  rw [ofLinearCharacter_def, Representation.ofLinearCharacter_one]
  rfl

/-- *Two linear characters with trivial product give mutually inverse lines*:
$`\chi \otimes \psi \cong \mathbb{1}_{\operatorname{FDRep}(k, G)}` when $`\chi \cdot \psi = 1`. -/
noncomputable def ofLinearCharacterTensorIsoOfMulEqOne {χ ψ : G →* kˣ} (h : χ * ψ = 1) :
    ofLinearCharacter χ ⊗ ofLinearCharacter ψ ≅ 𝟙_ (FDRep k G) :=
  ofLinearCharacterTensorIso χ ψ ≪≫ eqToIso (congrArg ofLinearCharacter h) ≪≫
    eqToIso ofLinearCharacter_one

/-- {name}`FDRep.ofLinearCharacterTensorIsoOfMulEqOne` is {name}`FDRep.ofLinearCharacterTensorIso`
followed by the equalities
$`\operatorname{ofLinearCharacter}(\chi * \psi) = \operatorname{ofLinearCharacter}(1) = \mathbb{1}_{\operatorname{FDRep}(k, G)}`.
-/
theorem ofLinearCharacterTensorIsoOfMulEqOne_def {χ ψ : G →* kˣ} (h : χ * ψ = 1) :
    ofLinearCharacterTensorIsoOfMulEqOne h =
      ofLinearCharacterTensorIso χ ψ ≪≫ eqToIso (congrArg ofLinearCharacter h) ≪≫
        eqToIso ofLinearCharacter_one :=
  (rfl)

end FDRep
