/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.NumberTheory.Padics.GroupAlgebra.Reduction
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular $`\mathbb{Z}_2`-lattice of
{forward (full := TauCeti.RegularLatticeCTwoExample.C₂)}`C₂`

For {forward (full := TauCeti.RegularLatticeCTwoExample.C₂)}`C₂` at $`p = 2` with
$`O = \mathbb{Z}_2`, the regular lattice $`\mathbb{Z}_2[C_2]` is indecomposable projective with
reduction the projective cover of the trivial module, and its ordinary character is
$`1 + \operatorname{sgn}`.

* $`\mathbb{Z}_2[C_2]` and $`\mathbb{F}_2[C_2]` are local rings, because
  {forward (full := TauCeti.RegularLatticeCTwoExample.C₂)}`C₂` is a $`2`-group and $`2` is not a
  unit of $`\mathbb{Z}_2` or $`\mathbb{F}_2`; so each is indecomposable (and free, hence projective)
  as a module over itself.
* Reduction of coefficients $`\mathbb{Z}_2[C_2] \to \mathbb{F}_2[C_2]` is surjective with kernel
  $`2 \mathbb{Z}_2[C_2]`, the extension of the maximal ideal $`2 \mathbb{Z}_2` of $`\mathbb{Z}_2`;
  so $`\mathbb{F}_2[C_2]` is the reduction $`\mathbb{Z}_2[C_2] / 2 \mathbb{Z}_2[C_2]`.
* The quotient map of $`\mathbb{F}_2[C_2]` by the augmentation ideal, onto the trivial module, is a
  projective cover.
* The ordinary character of $`\mathbb{Q}_2 \otimes \mathbb{Z}_2[C_2]`, which is the regular
  permutation representation $`\mathbb{Q}_2[C_2]` ({name}`TauCeti.baseChangeOfMulActionEquiv`), is
  $`1 + \operatorname{sgn}`: $`2` at the identity and $`0` at the other element.
-/

public section

namespace TauCeti.RegularLatticeCTwoExample

open _root_.MonoidAlgebra

/-- The cyclic group {name}`C₂` of order $`2`. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- *$`\mathbb{Z}_2[C_2]` is a local ring.* -/
instance isLocalRing_padicInt : IsLocalRing (MonoidAlgebra ℤ_[2] C₂) :=
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup
    (PadicInt.not_isUnit_iff.mpr (by rw [PadicInt.norm_p]; norm_num))
    (ZModModule.isPGroup_multiplicative 2 (ZMod 2))

/-- *$`\mathbb{F}_2[C_2]` is a local ring.* -/
instance isLocalRing_zmod : IsLocalRing (MonoidAlgebra (ZMod 2) C₂) :=
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup (by decide)
    (ZModModule.isPGroup_multiplicative 2 (ZMod 2))

/-- *The regular lattice $`\mathbb{Z}_2[C_2]` is indecomposable*, and it is projective, being free
of rank one over itself. -/
theorem isIndecomposableModule_and_projective_padicInt :
    IsIndecomposableModule (MonoidAlgebra ℤ_[2] C₂) (MonoidAlgebra ℤ_[2] C₂) ∧
      Module.Projective (MonoidAlgebra ℤ_[2] C₂) (MonoidAlgebra ℤ_[2] C₂) :=
  ⟨isIndecomposableModule_self _, inferInstance⟩

/-- *The reduction $`\mathbb{F}_2[C_2]` is indecomposable* as a module over itself. -/
theorem isIndecomposableModule_zmod :
    IsIndecomposableModule (MonoidAlgebra (ZMod 2) C₂) (MonoidAlgebra (ZMod 2) C₂) :=
  isIndecomposableModule_self _

/-- Reduction of coefficients $`\mathbb{Z}_2[C_2] \to \mathbb{F}_2[C_2]` is surjective. -/
theorem mapRingHom_toZMod_surjective :
    Function.Surjective (mapRingHom C₂ (PadicInt.toZMod (p := 2))) :=
  padicMonoidAlgebraReduction_surjective 2 C₂

/-- *The kernel of reduction $`\mathbb{Z}_2[C_2] \to \mathbb{F}_2[C_2]` is $`2 \mathbb{Z}_2[C_2]`*,
the extension of the maximal ideal $`2 \mathbb{Z}_2` of $`\mathbb{Z}_2`; with
{name}`mapRingHom_toZMod_surjective`, $`\mathbb{F}_2[C_2]` is the reduction of $`\mathbb{Z}_2[C_2]`.
-/
theorem ker_mapRingHom_toZMod :
    RingHom.ker (mapRingHom C₂ (PadicInt.toZMod (p := 2))) =
      Ideal.span {(2 : MonoidAlgebra ℤ_[2] C₂)} :=
  mod_cast ker_padicMonoidAlgebraReduction 2 C₂

/-- The augmentation ideal of $`\mathbb{F}_2[C_2]`, with quotient the trivial module. -/
noncomputable abbrev augmentationIdeal : Ideal (MonoidAlgebra (ZMod 2) C₂) :=
  RingHom.ker (augmentation (ZMod 2) C₂)

instance nontrivial_quotient_augmentationIdeal :
    Nontrivial (MonoidAlgebra (ZMod 2) C₂ ⧸ augmentationIdeal) :=
  Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)

/-- *$`\mathbb{F}_2[C_2]` is the projective cover of the trivial module*: the quotient map by the
augmentation ideal is a projective cover. -/
theorem isProjectiveCover_mkQ_augmentationIdeal :
    IsProjectiveCover (augmentationIdeal.mkQ) :=
  isIndecomposableModule_zmod.isProjectiveCover_of_surjective _ _
    (Submodule.mkQ_surjective _)

/-- *The ordinary character of the regular lattice is $`1 + \operatorname{sgn}`*: the character of
$`\mathbb{Q}_2 \otimes \mathbb{Z}_2[C_2]`, the regular lattice with scalars extended to
$`\mathbb{Q}_2`, is the sum of the trivial and sign ({name}`TauCeti.cyclicTwoSign`) characters of
{name}`C₂`. -/
theorem character_baseChange_ofMulAction (g : C₂) :
    (Representation.baseChange ℚ_[2] (Representation.ofMulAction ℤ_[2] C₂ C₂)).character g =
      1 + cyclicTwoSign ℚ_[2] g := by
  -- transport the character along `ℚ₂ ⊗ ℤ₂[C₂] ≃ ℚ₂[C₂]`, then count the fixed points of `g`
  rw [Representation.char_iso (baseChangeOfMulActionEquiv ℤ_[2] ℚ_[2] C₂ C₂), char_ofMulAction,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hg : g = 1
  · subst hg
    norm_num
  · obtain rfl : g = Multiplicative.ofAdd 1 := (by decide : ∀ g : C₂, g ≠ 1 → g = .ofAdd 1) g hg
    simp

end TauCeti.RegularLatticeCTwoExample
