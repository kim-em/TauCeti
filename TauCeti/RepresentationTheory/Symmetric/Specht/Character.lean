/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.Symmetric.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer character of a Specht module, and the character table of $`S_n`

The Specht module $`S^{\mu}` is a representation of $`S_n` over $`\mathbb{Q}`, so its character
$`\chi^{\mu}` takes values in $`\mathbb{Q}`. Those values are in fact *integers*: a
character value at an element of finite order is an algebraic integer, and a rational algebraic
integer is an integer. That refinement is what this file records, as
{forward_lean}`(TauCeti.spechtChar μ : Equiv.Perm (Fin n) → ℤ)`, together with the cast
{forward}`TauCeti.spechtChar_cast` back to the rational character; integrality is a theorem, not
part of the definition.

A character is a class function, and the conjugacy classes of $`S_n` are the partitions of $`n`
({name}`TauCeti.partitionEquivConjClasses`), so {forward_lean (ns := TauCeti)}`spechtChar μ`
descends to a function of a partition $`\nu`, its *character value*
{forward_lean}`TauCeti.spechtCharValue μ ν`. Both indices being partitions of $`n`, these values
assemble into a square integer matrix, the *character table of the symmetric group*
{forward_lean}`TauCeti.symmetricCharacterTable n`. Its rows are indexed by the Specht modules, which
are precisely the irreducible rational representations of $`S_n`
({name (scope := "TauCeti.RepresentationTheory.Symmetric.Specht.Completeness")}`TauCeti.partitionEquivSimpleModuleClasses`),
and its columns by the conjugacy classes; the column of the identity holds the degrees.

The general half of the argument is stated for an arbitrary rational representation of a finite
group, as {name}`FDRep.intCharacter`, and is what this file specializes. Nothing here computes an
entry of the table: the recursion that does is the Murnaghan--Nakayama rule, which needs rim hooks
and is not proved here. The comparison with the library's general table
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Table")}`TauCeti.characterTable`
of $`k` and $`G`, which lives over an algebraically closed field and enumerates its rows by
{name}`Fin` of {name}`Nat.card` of {name}`ConjClasses` of $`G`, and the table properties that
one carries — the orthogonality relations and the specification
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Specification")}`TauCeti.IsCharacterTableSpec`
— are in {module -checked}`TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality`.

## Main definitions

* {forward}`TauCeti.spechtChar`: the $`\mathbb{Z}`-valued character $`\chi^{\mu}` of the Specht
  module $`S^{\mu}`.
* {forward}`TauCeti.spechtCharConjClasses`: its descent to the conjugacy classes of $`S_n`.
* {forward}`TauCeti.spechtCharValue`: its value on the class of cycle type $`\nu`.
* {forward}`TauCeti.symmetricCharacterTable`: the character table of $`S_n`, a
  {forward_lean}`Matrix (Nat.Partition n) (Nat.Partition n) ℤ`.

## Main results

* {forward}`TauCeti.character_spechtModule_apply`: the character of the partition-indexed $`S^{\mu}`
  is that of the diagram-indexed Specht module of {forward_lean}`YoungDiagram.ofPartition μ`.
* {forward}`TauCeti.spechtChar_cast`: the integer character casts to the rational character of
  $`S^{\mu}`.
* {forward}`TauCeti.spechtChar_eq_of_partition_eq`: it depends only on the cycle type.
* {forward}`TauCeti.spechtChar_one`: the value at the identity is the degree
  $`\dim_{\mathbb{Q}} S^{\mu}`.
* {forward}`TauCeti.spechtChar_one_eq_finrank`: this ordinary degree is the rank of $`S^{\mu}` over
  any nontrivial commutative ring.
* {forward}`TauCeti.spechtChar_one_pos`: that degree is positive.
* {forward}`TauCeti.spechtChar_shapePartition`: the character of the Specht module of a Young
  diagram $`D` is $`\chi^{\mu}` for the shape partition $`\mu` of $`D`.
* {forward}`TauCeti.spechtChar_eq_value`: the character is read off the character table.
* {forward}`TauCeti.intCast_symmetricCharacterTable_apply`: conversely the table recovers the
  rational character, so no information is lost in passing to $`\mathbb{Z}`.
* {forward}`TauCeti.symmetricCharacterTable_one`: the column of the identity class holds the
  degrees.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 6.
* B. E. Sagan, _The Symmetric Group_, 2nd ed. (2001), Section 4.10.
-/

public section

namespace TauCeti

open Module

variable {n : ℕ}

/-- *The character of $`S^{\mu}` is the character of the diagram-indexed Specht module*
{lean}`TauCeti.spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition μ)`, read through the
identification of $`S_n` with the permutations of the {lean}`(YoungDiagram.ofPartition μ).card = n`
cells. -/
theorem character_spechtModule_apply (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModule (R := ℚ) μ).character σ =
      (spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition μ)).toRepresentation.character
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr σ) :=
  (rfl)

/-! ## The integer character -/

/-- *The integer character $`\chi^{\mu}` of the Specht module* $`S^{\mu}`. The character of
$`S^{\mu}` takes rational values, and those values are integers ({name}`FDRep.intCharacter`); this
is the integer-valued refinement, related to the rational character by
{forward}`TauCeti.spechtChar_cast`. -/
noncomputable def spechtChar (μ : n.Partition) : Equiv.Perm (Fin n) → ℤ :=
  FDRep.intCharacter (spechtModule (R := ℚ) μ)

theorem spechtChar_def (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ = FDRep.intCharacter (spechtModule (R := ℚ) μ) σ := (rfl)

/-- *The integer character of $`S^{\mu}` casts to its rational character.* This is the whole content
of {name}`TauCeti.spechtChar`: the character of a Specht module is integer-valued. -/
@[simp]
theorem spechtChar_cast (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtChar μ σ : ℚ) = (spechtModule (R := ℚ) μ).character σ := by
  rw [spechtChar_def, FDRep.intCharacter_cast]

/-- *The integer character is a class function.* -/
@[simp]
theorem spechtChar_conj (μ : n.Partition) (σ τ : Equiv.Perm (Fin n)) :
    spechtChar μ (τ * σ * τ⁻¹) = spechtChar μ σ :=
  FDRep.intCharacter_conj (spechtModule (R := ℚ) μ) σ τ

/-- Conjugate permutations have the same integer character. -/
theorem spechtChar_eq_of_isConj (μ : n.Partition) {σ τ : Equiv.Perm (Fin n)} (h : IsConj σ τ) :
    spechtChar μ σ = spechtChar μ τ :=
  FDRep.intCharacter_eq_of_isConj (spechtModule (R := ℚ) μ) h

/-- *The integer character depends only on the cycle type*, two permutations of {lean}`Fin n` being
conjugate exactly when they have the same partition. -/
theorem spechtChar_eq_of_partition_eq (μ : n.Partition) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition = τ.partition) : spechtChar μ σ = spechtChar μ τ :=
  spechtChar_eq_of_isConj μ (Equiv.Perm.partition_eq_of_isConj.mpr h)

/-- *The value at the identity is the degree* $`\dim_{\mathbb{Q}} S^{\mu}`. -/
@[simp]
theorem spechtChar_one (μ : n.Partition) : spechtChar μ 1 = finrank ℚ (spechtModule (R := ℚ) μ) :=
  FDRep.intCharacter_one (spechtModule (R := ℚ) μ)

/-- The ordinary degree $`\chi^{\mu}(1)` equals the rank of the Specht module over any nontrivial
commutative ring {lean}`R`: both count the standard tableaux of shape {lean}`μ` by
{name}`TauCeti.finrank_spechtModule`. -/
theorem spechtChar_one_eq_finrank (R : Type*) [CommRing R] [Nontrivial R] (μ : n.Partition) :
    spechtChar μ 1 = finrank R (spechtModule (R := R) μ) := by
  rw [spechtChar_one, finrank_spechtModule, finrank_spechtModule]

/-- *The value at the identity is positive*, the Specht module $`S^{\mu}` being nonzero. -/
theorem spechtChar_one_pos (μ : n.Partition) : 0 < spechtChar μ 1 := by
  rw [spechtChar_one]
  exact_mod_cast finrank_spechtModule_pos μ

/-- *The character of the Specht module of a diagram*: for a Young diagram {lean}`D`, the character
of {lean}`TauCeti.spechtSubrepresentation (R := ℚ) D`, a representation of the permutations of its
{lean}`D.card` cells, is the integer character of the Specht module of the shape partition of
{lean}`D`. This is {name}`TauCeti.character_spechtModule_apply` with the transport along
{lean}`YoungDiagram.ofPartition (shapePartition D) = D` removed, which is what lets results about
the diagram-indexed Specht modules be read against $`\chi^{\mu}`. -/
theorem spechtChar_shapePartition (D : YoungDiagram) (σ : Equiv.Perm (Fin D.card)) :
    (spechtChar (shapePartition D) σ : ℚ) =
      (spechtSubrepresentation (R := ℚ) D).toRepresentation.character σ := by
  rw [spechtChar_cast, character_spechtModule_apply]
  -- transport along an equality of diagrams is the identity once the equality is `rfl`
  suffices h : ∀ (D' : YoungDiagram), D' = D → ∀ (p : D.card = D'.card),
      (spechtSubrepresentation (R := ℚ) D').toRepresentation.character ((finCongr p).permCongr σ) =
        (spechtSubrepresentation (R := ℚ) D).toRepresentation.character σ from
    h _ (ofPartition_shapePartition D) _
  rintro D' rfl p
  rw [finCongr_refl, Equiv.permCongr_def, Equiv.refl_symm, Equiv.refl_trans, Equiv.trans_refl]

/-! ## Descent to the conjugacy classes -/

/-- *The integer character as a function of the conjugacy class*, the descent
({name}`TauCeti.ClassFunction.toConjClasses`) of the class function {name}`FDRep.intClassFunction`
of $`S^{\mu}`. -/
noncomputable def spechtCharConjClasses (μ : n.Partition) : ConjClasses (Equiv.Perm (Fin n)) → ℤ :=
  ClassFunction.toConjClasses (FDRep.intClassFunction (spechtModule (R := ℚ) μ))

theorem spechtCharConjClasses_def (μ : n.Partition) :
    spechtCharConjClasses μ =
      ClassFunction.toConjClasses (FDRep.intClassFunction (spechtModule (R := ℚ) μ)) := (rfl)

@[simp]
theorem spechtCharConjClasses_mk (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtCharConjClasses μ (ConjClasses.mk σ) = spechtChar μ σ := by
  rw [spechtCharConjClasses_def, ClassFunction.toConjClasses_mk, FDRep.intClassFunction_apply,
    spechtChar_def]

/-- *The character value of $`S^{\mu}` on the class of cycle type {lean}`ν`*, the entry
$`\chi^{\mu}(\nu)` of the character table. -/
noncomputable def spechtCharValue (μ ν : n.Partition) : ℤ :=
  spechtCharConjClasses μ (partitionEquivConjClasses n ν)

theorem spechtCharValue_def (μ ν : n.Partition) :
    spechtCharValue μ ν = spechtCharConjClasses μ (partitionEquivConjClasses n ν) := (rfl)

/-- The character value is computed at any permutation representing the class of {lean}`ν`. -/
theorem spechtCharValue_eq_spechtChar (μ ν : n.Partition) {σ : Equiv.Perm (Fin n)}
    (hσ : ConjClasses.mk σ = partitionEquivConjClasses n ν) :
    spechtCharValue μ ν = spechtChar μ σ := by
  rw [spechtCharValue_def, ← hσ, spechtCharConjClasses_mk]

/-- *The integer character is read off the character table*, at the partition indexing the class
of the permutation. -/
theorem spechtChar_eq_value (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ =
      spechtCharValue μ ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) := by
  rw [spechtCharValue_def, Equiv.apply_symm_apply, spechtCharConjClasses_mk]

/-! ## The character table -/

/-- *The character table of the symmetric group $`S_n`*: the integer matrix whose $`(\mu, \nu)`
entry is the value $`\chi^{\mu}(\nu)` of the character of the Specht module $`S^{\mu}` on the
conjugacy class of cycle type $`\nu`. Both indices are partitions of {lean}`n`, which index the
irreducible rational representations
({name (scope := "TauCeti.RepresentationTheory.Symmetric.Specht.Completeness")}`TauCeti.partitionEquivSimpleModuleClasses`)
and the conjugacy classes ({name}`TauCeti.partitionEquivConjClasses`) respectively.

Implementation note: this is not the library's general table
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Table")}`TauCeti.characterTable`
of $`k` and $`G`, which is defined over an algebraically closed field, takes values there, and
enumerates its rows by {name}`Fin` of {name}`Nat.card` of {name}`ConjClasses` of $`G` through
an arbitrary choice of ordering of the irreducible characters. This matrix is the
$`\mathbb{Z}`-valued table of $`S_n` re-indexed on both sides by the partitions of {lean}`n`;
the comparison with
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Table")}`TauCeti.characterTable`
of $`\mathbb{C}` and $`S_n` and the table properties the general table carries —
the orthogonality relations and the character-table specification
{name (scope := "TauCeti.RepresentationTheory.CharacterTable.Specification")}`TauCeti.IsCharacterTableSpec`
— are proved in {module -checked}`TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality`. -/
noncomputable def symmetricCharacterTable (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  Matrix.of fun μ ν => spechtCharValue μ ν

@[simp]
theorem symmetricCharacterTable_apply (μ ν : n.Partition) :
    symmetricCharacterTable n μ ν = spechtCharValue μ ν := (rfl)

/-- *The character table recovers the rational characters of the Specht modules*, so passing from
$`\mathbb{Q}` to $`\mathbb{Z}` and from permutations to cycle types loses nothing. -/
theorem intCast_symmetricCharacterTable_apply (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    ((symmetricCharacterTable n μ
        ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) : ℤ) : ℚ) =
      (spechtModule (R := ℚ) μ).character σ := by
  rw [symmetricCharacterTable_apply, ← spechtChar_eq_value, spechtChar_cast]

/-- *The column of the identity holds the degrees* $`\dim_{\mathbb{Q}} S^{\mu}`. -/
theorem symmetricCharacterTable_one (μ : n.Partition) :
    symmetricCharacterTable n μ ((partitionEquivConjClasses n).symm (ConjClasses.mk 1)) =
      finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [symmetricCharacterTable_apply, ← spechtChar_eq_value, spechtChar_one]

end TauCeti
