/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Intertwiner
public import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
public import Mathlib.RepresentationTheory.FinGroupCharZero
-- Non-public: `Complex.isAlgClosed` is what puts `ℂ` in the scope of the orthogonality relations,
-- and `FDRep.nonempty_iso_of_character_eq_of_simple` consumes it; both are used only inside the
-- proofs below, and no statement here mentions algebraic closedness.
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Independence
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex Specht modules classify the irreducible complex representations of $`S_n`

The Specht module $`S^{\mu}` is defined over $`\mathbb{Q}`, and this file extends its scalars to
$`\mathbb{C}`: {forward_lean}`TauCeti.spechtModuleℂ μ` is
$`\mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}`, an object of $`\operatorname{FDRep}(\mathbb{C}, S_n)`.
The point of the file is that nothing is lost and nothing is gained in the passage — the complex
Specht modules are again *simple*, again pairwise *non-isomorphic*, and again *all* of the simple
objects — so the partitions of $`n` classify the irreducible complex representations of the
symmetric group exactly as they classify the rational ones
({name}`TauCeti.partitionEquivSimpleFDRepClasses`).

Simplicity is where the rational theory could fail and does not, and the reason is *absolute
irreducibility*: irreducibility over $`\mathbb{Q}` alone says nothing about
$`\mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}`, but {name}`TauCeti.spechtModuleIntertwiningEndAlgEquiv`
says the intertwiner algebra of $`S^{\mu}` is $`\mathbb{Q}` itself, one-dimensional, and the
intertwiner space is the kernel of a linear map, so its dimension is unchanged by the flat extension
$`\mathbb{Q} \to \mathbb{C}` ({name}`Representation.finrank_intertwiningMap_baseChange`). So the
complex endomorphism algebra is one-dimensional too, which over $`\mathbb{C}` is simplicity
({name}`FDRep.simple_iff_char_is_norm_one`). The same dimension count with two different partitions
is $`0` on the rational side by Schur's lemma, hence $`0` on the complex side, which is
distinctness; and the partitions of $`n` are as many as the conjugacy classes of $`S_n`, which
bounds the number of isomorphism classes of simple objects over a field whose group algebra is
semisimple, as $`\mathbb{C}[S_n]` is, so distinctness already forces exhaustion.

Because the character of $`S^{\mu}` is integer-valued ({name}`TauCeti.spechtChar`), the complex
characters are the same integers read in $`\mathbb{C}`, and the integer-valued character table of
$`S_n` ({name}`TauCeti.symmetricCharacterTable`, a
{forward_lean}`Matrix (Nat.Partition n) (Nat.Partition n) ℤ`), whose casts recover the rational
character values, therefore records the complex ones just as well: the irreducible complex
characters of $`S_n` are exactly the $`\chi^{\mu}`.

## Main definitions

* {forward}`TauCeti.spechtModuleℂ`: the complex Specht module
  $`\mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}`.
* {forward}`TauCeti.spechtModuleℂFDRepClass`: its isomorphism class as a simple object of
  $`\operatorname{FDRep}(\mathbb{C}, S_n)`.
* {forward}`TauCeti.partitionEquivSimpleFDRepClassesℂ`: *the classification*,
  $`\mu \mapsto \mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}` as a bijection from
  {forward_lean}`Nat.Partition n` to the isomorphism classes of simple objects of
  $`\operatorname{FDRep}(\mathbb{C}, S_n)`.

## Main results

* {forward}`TauCeti.character_spechtModuleℂ` and {forward}`TauCeti.character_spechtModuleℂ_intCast`:
  the complex character is the rational character, equivalently the integer character $`\chi^{\mu}`,
  read in $`\mathbb{C}`.
* {forward}`TauCeti.finrank_spechtModuleℂ`: extending the scalars does not change the dimension.
* {forward}`TauCeti.instSimpleSpechtModuleℂ`: *the complex Specht module is simple.*
* {forward}`TauCeti.spechtModuleℂ_iso_iff`: complex Specht modules of distinct shapes are
  non-isomorphic.
* {forward}`TauCeti.existsUnique_nonempty_iso_spechtModuleℂ`: every simple object of
  $`\operatorname{FDRep}(\mathbb{C}, S_n)` is a complex Specht module for exactly one partition.
* {forward}`TauCeti.existsUnique_character_eq_spechtChar`: *the ℂ-corollary* — the irreducible
  complex characters of $`S_n` are exactly the integer characters $`\chi^{\mu}`, one for each
  partition of $`n`.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 4.
* B. E. Sagan, _The Symmetric Group_, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open CategoryTheory Module
open scoped MonoidAlgebra

variable {n : ℕ}

/-! ### The complex Specht module -/

/-- *The complex Specht module* $`\mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}`, the scalar extension of
the rational Specht module {name}`TauCeti.spechtModule` to $`\mathbb{C}`. It is simple
({forward}`TauCeti.instSimpleSpechtModuleℂ`), and as {lean}`μ` ranges over the partitions of
{lean}`n` these exhaust the simple objects of $`\operatorname{FDRep}(\mathbb{C}, S_n)` without
repetition ({forward}`TauCeti.partitionEquivSimpleFDRepClassesℂ`). -/
noncomputable def spechtModuleℂ (μ : n.Partition) : FDRep ℂ (Equiv.Perm (Fin n)) :=
  FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) μ).ρ)

/-- The complex Specht module is the object of $`\operatorname{FDRep}(\mathbb{C}, S_n)` carrying the
base change of the rational Specht representation. -/
theorem spechtModuleℂ_def (μ : n.Partition) :
    spechtModuleℂ μ = FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) μ).ρ) := (rfl)

/-- *The complex character is the rational character read in $`\mathbb{C}`.* -/
theorem character_spechtModuleℂ (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℂ μ).character σ = algebraMap ℚ ℂ ((spechtModule (R := ℚ) μ).character σ) := by
  rw [spechtModuleℂ_def, FDRep.character, FDRep.of_ρ']
  exact Representation.character_baseChange _ σ

/-- *The complex character is the integer character $`\chi^{\mu}` read in $`\mathbb{C}`.* Combined
with {name}`TauCeti.spechtChar_eq_value` this says that the integer-valued character table of
$`S_n`, {name}`TauCeti.symmetricCharacterTable`, whose casts recover the rational character values,
records the complex ones too. -/
@[simp]
theorem character_spechtModuleℂ_intCast (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℂ μ).character σ = (spechtChar μ σ : ℂ) := by
  rw [character_spechtModuleℂ, ← spechtChar_cast, eq_ratCast, Rat.cast_intCast]

/-- *Extending the scalars does not change the dimension.* -/
theorem finrank_spechtModuleℂ (μ : n.Partition) :
    finrank ℂ (spechtModuleℂ μ) = finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [spechtModuleℂ_def]
  exact Module.finrank_baseChange

/-- *The dimension of an intertwiner space is unchanged by complexification.* This is the whole
mechanism of the file: the rational intertwiner dimensions, $`1` on the diagonal and $`0` off it,
are inherited verbatim by the complex Specht modules. -/
private theorem finrank_intertwiningMap_spechtModuleℂ (μ ν : n.Partition) :
    finrank ℂ (Representation.IntertwiningMap (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)
      = finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule (R
        := ℚ) ν).ρ) := by
  rw [spechtModuleℂ_def, spechtModuleℂ_def, FDRep.of_ρ', FDRep.of_ρ']
  exact Representation.finrank_intertwiningMap_baseChange _ _

/-! ### Simplicity and distinctness -/

/-- Specht modules of distinct shapes are inequivalent as rational representations. This is
{name}`TauCeti.spechtModule_iso_iff` read at the level of {name}`Representation.Equiv`. -/
private theorem isEmpty_equiv_spechtModule {μ ν : n.Partition} (h : μ ≠ ν) :
    IsEmpty (Representation.Equiv (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ) ν).ρ) := by
  rw [← not_nonempty_iff]
  intro hne
  exact h ((spechtModule_iso_iff μ ν).mp (nonempty_fdRepIso_iff.mpr hne))

/-- Schur's lemma over $`\mathbb{Q}`: there are no nonzero intertwiners between Specht modules of
distinct shapes. -/
private theorem finrank_intertwiningMap_spechtModule_eq_zero {μ ν : n.Partition} (h : μ ≠ ν) :
    finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ)
      ν).ρ) = 0 := by
  have _ : Representation.IsIrreducible (spechtModule (R := ℚ) μ).ρ := isIrreducible_spechtModule μ
  have _ : Representation.IsIrreducible (spechtModule (R := ℚ) ν).ρ := isIrreducible_spechtModule ν
  have _ := isEmpty_equiv_spechtModule h
  have : Subsingleton (Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule
    (R := ℚ) ν).ρ) :=
    inferInstance
  exact Module.finrank_zero_of_subsingleton

/-- *The character inner product of two complex Specht modules is the rational intertwiner
dimension times $`|S_n|`.* Unnormalized, because this is the shape both
{name}`FDRep.simple_iff_char_is_norm_one` and {name}`FDRep.char_orthonormal` consume. -/
private theorem sum_character_spechtModuleℂ_mul_character_spechtModuleℂ_inv_eq_finrank_mul_card
    (μ ν : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n),
        (spechtModuleℂ μ).character σ * (spechtModuleℂ ν).character σ⁻¹
      = (finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ (spechtModule (R
        := ℚ) μ).ρ) : ℂ) *
        (Nat.card (Equiv.Perm (Fin n)) : ℂ) := by
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (spechtModuleℂ ν).ρ (spechtModuleℂ μ).ρ
  rw [finrank_intertwiningMap_spechtModuleℂ] at h
  have hN : ((Nat.card (Equiv.Perm (Fin n)) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp at h
  rw [mul_comm]
  exact h

/-- *The complex Specht module is simple.* Its endomorphism algebra is one-dimensional, because
that of the rational Specht module is ({name}`TauCeti.spechtModuleIntertwiningEndAlgEquiv`) and the
dimension survives complexification; over $`\mathbb{C}` a one-dimensional endomorphism algebra is
simplicity. -/
instance instSimpleSpechtModuleℂ (μ : n.Partition) : Simple (spechtModuleℂ μ) := by
  have hend : finrank ℚ
      (Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ) μ).ρ) =
        1 := by
    rw [(spechtModuleIntertwiningEndAlgEquiv μ).toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  rw [FDRep.simple_iff_char_is_norm_one,
    sum_character_spechtModuleℂ_mul_character_spechtModuleℂ_inv_eq_finrank_mul_card, hend]
  simp

/-- *Complex Specht modules of distinct shapes are non-isomorphic.* -/
@[simp]
theorem spechtModuleℂ_iso_iff (μ ν : n.Partition) :
    Nonempty (spechtModuleℂ μ ≅ spechtModuleℂ ν) ↔ μ = ν := by
  refine ⟨fun hiso => ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  by_contra hne
  have h := FDRep.char_orthonormal (spechtModuleℂ μ) (spechtModuleℂ ν)
  rw [sum_character_spechtModuleℂ_mul_character_spechtModuleℂ_inv_eq_finrank_mul_card,
    finrank_intertwiningMap_spechtModule_eq_zero (Ne.symm hne)] at h
  simp [hiso] at h

/-- *A complex Specht module is determined by its character.* A simple object of
$`\operatorname{FDRep}(\mathbb{C}, S_n)` is determined by its character
({name}`FDRep.nonempty_iso_of_character_eq_of_simple`), and complex Specht modules of distinct
shapes are non-isomorphic. -/
theorem spechtModuleℂ_character_injective :
    Function.Injective fun μ : n.Partition => (spechtModuleℂ μ).character := fun _ _ h =>
  (spechtModuleℂ_iso_iff _ _).mp (FDRep.nonempty_iso_of_character_eq_of_simple _ _ h)

/-! ### The classification -/

/-- *The isomorphism class of the complex Specht module $`\mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}`*
as a simple object of $`\operatorname{FDRep}(\mathbb{C}, S_n)`. The complex counterpart of
{name}`TauCeti.spechtModuleFDRepClass`. -/
noncomputable def spechtModuleℂFDRepClass (μ : n.Partition) :
    SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)) :=
  SimpleFDRepClasses.mk (spechtModuleℂ μ)

@[simp]
theorem spechtModuleℂFDRepClass_def (μ : n.Partition) :
    spechtModuleℂFDRepClass μ = SimpleFDRepClasses.mk (spechtModuleℂ μ) :=
  (rfl)

/-- *The complex Specht modules exhaust the simple objects of
$`\operatorname{FDRep}(\mathbb{C}, S_n)`.* They are pairwise non-isomorphic and as many as the
conjugacy classes of $`S_n`, and over a field whose group algebra is semisimple, as
$`\mathbb{C}[S_n]` is, the conjugacy classes bound the isomorphism classes of simple objects
({name}`TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le`), so there is no
room for any other. -/
theorem spechtModuleℂFDRepClass_bijective :
    Function.Bijective (spechtModuleℂFDRepClass (n := n)) := by
  refine SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le ?_
    (Nat.card_congr (partitionEquivConjClasses n).symm).le
  intro μ ν h
  rw [spechtModuleℂFDRepClass_def, spechtModuleℂFDRepClass_def,
    SimpleFDRepClasses.mk_eq_mk_iff] at h
  exact (spechtModuleℂ_iso_iff μ ν).mp h

/-- *The classification of the irreducible complex representations of the symmetric group*:
$`\mu \mapsto \mathbb{C} \otimes_{\mathbb{Q}} S^{\mu}` is a bijection from the partitions of
{lean}`n` to the isomorphism classes of simple objects of $`\operatorname{FDRep}(\mathbb{C}, S_n)`.
It is the complex counterpart of {name}`TauCeti.partitionEquivSimpleFDRepClasses`, indexed by the
same partitions. -/
noncomputable def partitionEquivSimpleFDRepClassesℂ (n : ℕ) :
    n.Partition ≃ SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective _ spechtModuleℂFDRepClass_bijective

@[simp]
theorem partitionEquivSimpleFDRepClassesℂ_apply (μ : n.Partition) :
    partitionEquivSimpleFDRepClassesℂ n μ = spechtModuleℂFDRepClass μ :=
  (rfl)

/-- The partition a complex Specht module's class names is the partition it was built from: the
{name}`symm` companion of {name}`TauCeti.partitionEquivSimpleFDRepClassesℂ_apply`. -/
@[simp]
theorem partitionEquivSimpleFDRepClassesℂ_symm_mk_spechtModuleℂ (μ : n.Partition) :
    (partitionEquivSimpleFDRepClassesℂ n).symm
      (SimpleFDRepClasses.mk (spechtModuleℂ μ)) = μ := by
  rw [← spechtModuleℂFDRepClass_def, ← partitionEquivSimpleFDRepClassesℂ_apply,
    Equiv.symm_apply_apply]

/-- *Every simple object of $`\operatorname{FDRep}(\mathbb{C}, S_n)` is a complex Specht module for
exactly one partition.* -/
theorem existsUnique_nonempty_iso_spechtModuleℂ (X : FDRep ℂ (Equiv.Perm (Fin n))) [Simple X] :
    ∃! μ : n.Partition, Nonempty (X ≅ spechtModuleℂ μ) := by
  obtain ⟨μ, hμ⟩ := spechtModuleℂFDRepClass_bijective.surjective (SimpleFDRepClasses.mk X)
  rw [spechtModuleℂFDRepClass_def, SimpleFDRepClasses.mk_eq_mk_iff] at hμ
  refine ⟨μ, ⟨hμ.some.symm⟩, fun ν hν => ?_⟩
  exact (spechtModuleℂ_iso_iff ν μ).mp ⟨hν.some.symm.trans hμ.some.symm⟩

/-- *The $`\mathbb{C}`-corollary: the irreducible complex characters of $`S_n` are exactly the
$`\chi^{\mu}`.* Every simple object of $`\operatorname{FDRep}(\mathbb{C}, S_n)` has, for exactly one
partition $`\mu` of {lean}`n`, the integer character {name}`TauCeti.spechtChar` of the Specht module
$`S^{\mu}` read in $`\mathbb{C}`. With {name}`TauCeti.spechtChar_eq_value` this identifies the
integer-valued {lean}`TauCeti.symmetricCharacterTable n`, whose casts recover the rational character
values, as recording the complex character table of $`S_n` as well. -/
theorem existsUnique_character_eq_spechtChar (X : FDRep ℂ (Equiv.Perm (Fin n))) [Simple X] :
    ∃! μ : n.Partition, X.character = fun σ => (spechtChar μ σ : ℂ) := by
  obtain ⟨μ, ⟨e⟩, -⟩ := existsUnique_nonempty_iso_spechtModuleℂ X
  have hμ : X.character = fun σ => (spechtChar μ σ : ℂ) := by
    rw [FDRep.char_iso e]
    exact funext (character_spechtModuleℂ_intCast μ)
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  have hchar : (spechtModuleℂ ν).character = (spechtModuleℂ μ).character := by
    funext σ
    rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast]
    exact congrFun (hν.symm.trans hμ) σ
  exact spechtModuleℂ_character_injective hchar

end TauCeti
