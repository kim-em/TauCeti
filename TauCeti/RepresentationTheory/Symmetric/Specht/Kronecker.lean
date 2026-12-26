/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.RepresentationTheory.LinearCharacter.Tensor
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Transposing the factors of a Kronecker product of Specht modules

The *Kronecker product* of two Specht modules is their tensor product $`S^{\mu}_1 \otimes S^{\mu}_2`
as a representation of the one group $`S_n`, and its *multiplicity spaces* are the spaces of
intertwiners $`S^{\nu} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2`; their dimensions are the
Kronecker coefficients.

Since $`S^{\mu^t} \cong S^{\mu} \otimes \operatorname{sgn}`
({name}`TauCeti.spechtModuleTensorSignIso`) and $`\operatorname{sgn} \otimes \operatorname{sgn}` is
trivial, the sign twists of two transposed factors cancel, while a single transposed factor leaves
one sign twist, which can be moved onto the output:

* $`S^{\mu_1^t} \otimes S^{\mu_2^t} \cong S^{\mu}_1 \otimes S^{\mu}_2`;
* $`S^{\mu_1^t} \otimes S^{\mu}_2 \cong (S^{\mu}_1 \otimes S^{\mu}_2) \otimes \operatorname{sgn}`,
  hence
  $`(S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu}_2) \simeq (S^{\nu^t} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2)`.

So the Kronecker coefficients are invariant under transposing both factors, and under transposing
one factor together with the output. Transposing all three indices is not a symmetry: for $`n \ge 2`
the trivial module occurs once in $`S^{(n)} \otimes S^{(n)}`, which is trivial, but the sign module
does not occur in $`S^{(1^n)} \otimes S^{(1^n)} = \operatorname{sgn} \otimes \operatorname{sgn}`,
which is trivial as well.

## Main definitions

* {forward}`TauCeti.kroneckerDoubleTranspose`:
  $`S^{\mu_1^t} \otimes S^{\mu_2^t} \cong S^{\mu}_1 \otimes S^{\mu}_2`.
* {forward}`TauCeti.kroneckerSingleTranspose`:
  $`S^{\mu_1^t} \otimes S^{\mu}_2 \cong (S^{\mu}_1 \otimes S^{\mu}_2) \otimes \operatorname{sgn}`.
* {forward}`TauCeti.kroneckerHomTransposeEquiv`: the linear equivalence of multiplicity spaces
  $`(S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu_2}) \simeq_{\mathbb{Q}} (S^{\nu^t} \longrightarrow S^{\mu_1} \otimes S^{\mu_2})`.

## Main results

* {forward}`TauCeti.finrank_hom_spechtModule_tensor_conjugate_conjugate`: transposing both factors
  does not change a Kronecker coefficient.
* {forward}`TauCeti.finrank_hom_spechtModule_tensor_conjugate_left`: transposing one factor and the
  output does not change a Kronecker coefficient.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Theorem
  8.15, for the sign twist $`S^{\mu^t} \cong S^{\mu} \otimes \operatorname{sgn}` of a single Specht
  module that both symmetries are derived from.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4,
  Exercise 4.4, for the same sign twist.
-/

public section

open CategoryTheory MonoidalCategory Module

namespace TauCeti

variable {n : ℕ}

/-- The sign representation of $`S_n` squares to the monoidal unit. -/
private noncomputable def signTensorSignIso :
    FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) ⊗
        FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) ≅
      𝟙_ (FDRep ℚ (Equiv.Perm (Fin n))) :=
  FDRep.ofLinearCharacterTensorIsoOfMulEqOne signLinearCharacter_mul_self

/-- *Transposing both factors of a Kronecker product of Specht modules gives an isomorphic
representation*: $`S^{\mu_1^t} \otimes S^{\mu_2^t} \cong S^{\mu}_1 \otimes S^{\mu}_2`, the two sign
twists of {name}`TauCeti.spechtModuleTensorSignIso` cancelling. -/
noncomputable def kroneckerDoubleTranspose (μ₁ μ₂ : n.Partition) :
    spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂.conjugate ≅
      spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂ :=
  ((spechtModuleTensorSignIso μ₁).symm ⊗ᵢ (spechtModuleTensorSignIso μ₂).symm) ≪≫
    Functor.Monoidal.μIso (tensor _) (_, _) (_, _) ≪≫ whiskerLeftIso _ signTensorSignIso ≪≫ ρ_ _

/-- {name}`TauCeti.kroneckerDoubleTranspose` untwists both factors by
{name}`TauCeti.spechtModuleTensorSignIso`, interchanges the middle factors, and cancels
$`\operatorname{sgn} \otimes \operatorname{sgn} \cong 1`. -/
theorem kroneckerDoubleTranspose_hom (μ₁ μ₂ : n.Partition) :
    (kroneckerDoubleTranspose μ₁ μ₂).hom =
      ((spechtModuleTensorSignIso μ₁).inv ⊗ₘ (spechtModuleTensorSignIso μ₂).inv) ≫
        tensorμ _ _ _ _ ≫
          _ ◁ (FDRep.ofLinearCharacterTensorIsoOfMulEqOne signLinearCharacter_mul_self).hom ≫
            (ρ_ _).hom :=
  (rfl)

/-- *Transposing one factor of a Kronecker product of Specht modules twists it by the sign*:
$`S^{\mu_1^t} \otimes S^{\mu}_2 \cong (S^{\mu}_1 \otimes S^{\mu}_2) \otimes \operatorname{sgn}`,
from {name}`TauCeti.spechtModuleTensorSignIso` and the braiding. -/
noncomputable def kroneckerSingleTranspose (μ₁ μ₂ : n.Partition) :
    spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂ ≅
      (spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂) ⊗
        FDRep.ofLinearCharacter (signLinearCharacter ℚ (Fin n)) :=
  whiskerRightIso (spechtModuleTensorSignIso μ₁).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm

/-- {name}`TauCeti.kroneckerSingleTranspose` untwists the first factor by
{name}`TauCeti.spechtModuleTensorSignIso` and braids the sign past the second factor. -/
theorem kroneckerSingleTranspose_hom (μ₁ μ₂ : n.Partition) :
    (kroneckerSingleTranspose μ₁ μ₂).hom =
      (spechtModuleTensorSignIso μ₁).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom ≫
        (α_ _ _ _).inv :=
  (rfl)

/-- *The Kronecker coefficients are unchanged by transposing both factors*: the dimension of
$`S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu_2^t}` is that of
$`S^{\nu} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2`. -/
theorem finrank_hom_spechtModule_tensor_conjugate_conjugate (ν μ₁ μ₂ : n.Partition) :
    finrank ℚ (spechtModule (R := ℚ) ν ⟶
        spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂.conjugate) =
      finrank ℚ (spechtModule (R := ℚ) ν ⟶ spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂) :=
  (Linear.homCongr ℚ (Iso.refl _) (kroneckerDoubleTranspose μ₁ μ₂)).finrank_eq

/-- *Transposing one factor and the output identifies the Kronecker multiplicity spaces*:
$`(S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu_2}) \simeq_{\mathbb{Q}} (S^{\nu^t} \longrightarrow S^{\mu_1} \otimes S^{\mu_2})`.
An intertwiner $`f` is sent to its sign twist $`f \triangleright \operatorname{sgn}`, read through
{name}`TauCeti.kroneckerSingleTranspose`, $`\operatorname{sgn} \otimes \operatorname{sgn} \cong 1`
and $`S^{\nu^t} \cong S^{\nu} \otimes \operatorname{sgn}` (see
{forward}`TauCeti.kroneckerHomTransposeEquiv_apply`). -/
noncomputable def kroneckerHomTransposeEquiv (ν μ₁ μ₂ : n.Partition) :
    (spechtModule (R := ℚ) ν ⟶ spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂) ≃ₗ[ℚ]
      (spechtModule (R := ℚ) ν.conjugate ⟶
        spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂) :=
  Linear.homCongr ℚ (Iso.refl _) (kroneckerSingleTranspose μ₁ μ₂) ≪≫ₗ
    tensorRightHomLinearEquivOfIso ℚ signTensorSignIso signTensorSignIso _ _ ≪≫ₗ
    Linear.homCongr ℚ (spechtModuleTensorSignIso ν) (Iso.refl _)

/-- *The multiplicity-space equivalence is the sign twist*: {name}`kroneckerHomTransposeEquiv` sends
$`f : S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu}_2` to the composite
$`S^{\nu^t} \cong S^{\nu} \otimes \operatorname{sgn} \longrightarrow ((S^{\mu}_1 \otimes S^{\mu}_2) \otimes \operatorname{sgn}) \otimes \operatorname{sgn} \cong S^{\mu}_1 \otimes S^{\mu}_2`
through $`f \triangleright \operatorname{sgn}`. -/
theorem kroneckerHomTransposeEquiv_apply (ν μ₁ μ₂ : n.Partition)
    (f : spechtModule (R := ℚ) ν ⟶
      spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂) :
    kroneckerHomTransposeEquiv ν μ₁ μ₂ f =
      (spechtModuleTensorSignIso ν).inv ≫
        (f ≫ (kroneckerSingleTranspose μ₁ μ₂).hom) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (FDRep.ofLinearCharacterTensorIsoOfMulEqOne signLinearCharacter_mul_self).hom ≫
            (ρ_ _).hom := by
  simp [kroneckerHomTransposeEquiv, Linear.homCongr_apply, tensorRightHomLinearEquivOfIso_apply,
    signTensorSignIso]

/-- The inverse of {name}`TauCeti.kroneckerHomTransposeEquiv` sends
$`g : S^{\nu^t} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2` to the intertwiner
$`S^{\nu} \longrightarrow (S^{\mu}_1 \otimes S^{\mu}_2) \otimes \operatorname{sgn}` corresponding to
$`S^{\nu} \otimes \operatorname{sgn} \cong S^{\nu^t} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2`
under {name}`CategoryTheory.MonoidalCategory.tensorRightHomLinearEquivOfIso`, read back through
{name}`TauCeti.kroneckerSingleTranspose`. -/
theorem kroneckerHomTransposeEquiv_symm_apply (ν μ₁ μ₂ : n.Partition)
    (g : spechtModule (R := ℚ) ν.conjugate ⟶
      spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂) :
    (kroneckerHomTransposeEquiv ν μ₁ μ₂).symm g =
      (tensorRightHomLinearEquivOfIso ℚ
          (FDRep.ofLinearCharacterTensorIsoOfMulEqOne signLinearCharacter_mul_self)
          (FDRep.ofLinearCharacterTensorIsoOfMulEqOne signLinearCharacter_mul_self) _ _).symm
          ((spechtModuleTensorSignIso ν).hom ≫ g) ≫
        (kroneckerSingleTranspose μ₁ μ₂).inv := by
  simp [kroneckerHomTransposeEquiv, Linear.homCongr_symm_apply, signTensorSignIso]

/-- *The Kronecker coefficients are unchanged by transposing one factor and the output*: the
dimension of $`S^{\nu} \longrightarrow S^{\mu_1^t} \otimes S^{\mu}_2` is that of
$`S^{\nu^t} \longrightarrow S^{\mu}_1 \otimes S^{\mu}_2`. -/
theorem finrank_hom_spechtModule_tensor_conjugate_left (ν μ₁ μ₂ : n.Partition) :
    finrank ℚ (spechtModule (R := ℚ) ν ⟶
        spechtModule (R := ℚ) μ₁.conjugate ⊗ spechtModule (R := ℚ) μ₂) =
      finrank ℚ (spechtModule (R := ℚ) ν.conjugate ⟶
        spechtModule (R := ℚ) μ₁ ⊗ spechtModule (R := ℚ) μ₂) :=
  (kroneckerHomTransposeEquiv ν μ₁ μ₂).finrank_eq

end TauCeti
