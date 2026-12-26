/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating the shape multiplies a row of the character table of $`S_n` by the signs

Tensoring with the sign representation sends the Specht module $`S^{\mu}` to $`S^{\mu^t}`
({name}`TauCeti.spechtModule_tensor_sign_iso`), so
$`\chi^{\mu^t}(\sigma) = \operatorname{sgn}(\sigma) \chi^{\mu}(\sigma)`
({name}`TauCeti.spechtChar_conjugate`). This file reads that identity on the character table of
$`S_n`.

On the integer table {forward_lean}`TauCeti.symmetricCharacterTable n`, whose columns are the cycle
types $`\nu`, the sign of the class of cycle type $`\nu` is $`(-1)^{n + \mathcal{l}(\nu)}`, where
$`\mathcal{l}(\nu)` is the number of parts of $`\nu` (the fixed points count as parts), equivalently
$`(-1)^{n - \mathcal{l}(\nu)}`. Hence $`X(\mu^t, \nu) = (-1)^{n + \mathcal{l}(\nu)} X(\mu, \nu)`:
the row of $`\mu^t` is the row of $`\mu` multiplied entrywise by the row of signs
$`X((1^n), \cdot)`. In particular a self-conjugate shape has a character vanishing on every odd
permutation.

On the complex table, whose rows are an arbitrary enumeration of the irreducible characters,
conjugation of partitions becomes a row involution
{forward_lean}`TauCeti.conjugateIrreducibleIndex n`, carried across by
{name}`TauCeti.partitionEquivIrreducibleIndex`. The same identity then holds for
{name}`TauCeti.irreducibleCharacter` and for the table
{forward_lean}`TauCeti.symmetricCharacterTableℂ n`, which is the complex character table of $`S_n`
and satisfies the character-table specification {name}`TauCeti.IsCharacterTableSpec`
({name}`TauCeti.isCharacterTableSpec_symmetricCharacterTableℂ`).

## Main definitions

* {forward}`TauCeti.conjugateIrreducibleIndex`: the involution of the rows of the complex character
  table of $`S_n` induced by {name}`Nat.Partition.conjugate`.

## Main results

* {forward}`TauCeti.spechtCharValue_conjugate`,
  {forward}`TauCeti.symmetricCharacterTable_conjugate`:
  $`X(\mu^t, \nu) = (-1)^{n + \mathcal{l}(\nu)} X(\mu, \nu)`.
* {forward}`TauCeti.spechtCharValue_eq_zero_of_conjugate_eq`: the character value of a
  self-conjugate shape vanishes on the odd classes.
* {forward}`TauCeti.irreducibleCharacter_conjugateIrreducibleIndex`,
  {forward}`TauCeti.symmetricCharacterTableℂ_conjugateIrreducibleIndex`,
  {forward}`TauCeti.characterTable_conjugateIrreducibleIndex`: the same identity on the complex
  character table of $`S_n`.
* {forward}`TauCeti.IsCharacterTableSpec.exists_involutive_apply_eq_neg_one_pow_mul`: the same
  identity for every matrix satisfying the character-table specification of $`S_n`, along an
  involution of its rows.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4, Exercise 4.4.
* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Theorem
  8.15.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-! ### The integer table -/

/-- *Conjugating the shape multiplies a character value by the sign of the class*:
$`\chi^{\mu^t}(\nu) = (-1)^{n + \mathcal{l}(\nu)} \chi^{\mu}(\nu)`, where $`\mathcal{l}(\nu)` is the
number of parts of the cycle type {lean}`ν`. -/
@[simp]
theorem spechtCharValue_conjugate (μ ν : n.Partition) :
    spechtCharValue μ.conjugate ν = (-1) ^ (n + Multiset.card ν.parts) * spechtCharValue μ ν := by
  obtain ⟨σ, hσ⟩ := ConjClasses.mk_surjective (partitionEquivConjClasses n ν)
  rw [← spechtCharValue_ones, spechtCharValue_eq_spechtChar _ _ hσ,
    spechtCharValue_eq_spechtChar _ _ hσ, spechtCharValue_eq_spechtChar _ _ hσ,
    spechtChar_conjugate, spechtChar_ones]

/-- *The row of $`\mu^t` in the character table of $`S_n` is the row of {lean}`μ` times the row of
signs*: $`X(\mu^t, \nu) = (-1)^{n + \mathcal{l}(\nu)} X(\mu, \nu)`, the signs being the row
$`X((1^n), \cdot)` ({name}`TauCeti.symmetricCharacterTable_ones`).

This is not a {tactic}`simp` lemma, for the reason given at
{name}`TauCeti.symmetricCharacterTable_indiscrete`. -/
theorem symmetricCharacterTable_conjugate (μ ν : n.Partition) :
    symmetricCharacterTable n μ.conjugate ν =
      (-1) ^ (n + Multiset.card ν.parts) * symmetricCharacterTable n μ ν := by
  rw [symmetricCharacterTable_apply, symmetricCharacterTable_apply, spechtCharValue_conjugate]

/-- *The character value of a self-conjugate shape vanishes on the odd classes*: if $`\mu^t = \mu`
and $`n + \mathcal{l}(\nu)` is odd, then $`\chi^{\mu}(\nu) = 0`. -/
theorem spechtCharValue_eq_zero_of_conjugate_eq {μ : n.Partition} (hμ : μ.conjugate = μ)
    {ν : n.Partition} (hν : Odd (n + Multiset.card ν.parts)) : spechtCharValue μ ν = 0 := by
  have h := spechtCharValue_conjugate μ ν
  rw [hμ, hν.neg_one_pow] at h
  omega

/-! ### The complex table -/

/-- The involution of the rows of the complex character table of $`S_n` induced by conjugating
partitions: it sends the row of $`\chi^{\mu}` to the row of $`\chi^{\mu^t}`
({forward}`TauCeti.conjugateIrreducibleIndex_partitionEquivIrreducibleIndex`), and multiplies each
irreducible character by the sign
({forward}`TauCeti.irreducibleCharacter_conjugateIrreducibleIndex`). -/
noncomputable def conjugateIrreducibleIndex (n : ℕ) :
    Equiv.Perm (Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :=
  (partitionEquivIrreducibleIndex n).permCongr
    (Function.Involutive.toPerm Nat.Partition.conjugate Nat.Partition.conjugate_conjugate)

/-- The row involution sends the row of $`\chi^{\mu}` to the row of $`\chi^{\mu^t}`. -/
@[simp]
theorem conjugateIrreducibleIndex_partitionEquivIrreducibleIndex (μ : n.Partition) :
    conjugateIrreducibleIndex n (partitionEquivIrreducibleIndex n μ) =
      partitionEquivIrreducibleIndex n μ.conjugate := by
  rw [conjugateIrreducibleIndex, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  -- `Function.Involutive.toPerm f` applies `f` by definition (`Function.Involutive.coe_toPerm`).
  rfl

/-- The row involution read through the labelling of the rows by partitions. -/
theorem conjugateIrreducibleIndex_apply (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :
    conjugateIrreducibleIndex n i =
      partitionEquivIrreducibleIndex n ((partitionEquivIrreducibleIndex n).symm i).conjugate := by
  rw [← conjugateIrreducibleIndex_partitionEquivIrreducibleIndex, Equiv.apply_symm_apply]

/-- The row involution conjugates the partition labelling a row. -/
@[simp]
theorem partitionEquivIrreducibleIndex_symm_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :
    (partitionEquivIrreducibleIndex n).symm (conjugateIrreducibleIndex n i) =
      ((partitionEquivIrreducibleIndex n).symm i).conjugate := by
  rw [conjugateIrreducibleIndex_apply, Equiv.symm_apply_apply]

/-- The row involution is an involution. -/
@[simp]
theorem conjugateIrreducibleIndex_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :
    conjugateIrreducibleIndex n (conjugateIrreducibleIndex n i) = i := by
  simp [conjugateIrreducibleIndex_apply]

/-- The row involution is an involution, as a function. -/
theorem conjugateIrreducibleIndex_involutive : Function.Involutive (conjugateIrreducibleIndex n) :=
  conjugateIrreducibleIndex_conjugateIrreducibleIndex

/-- The row involution is its own inverse. -/
@[simp]
theorem conjugateIrreducibleIndex_symm :
    (conjugateIrreducibleIndex n).symm = conjugateIrreducibleIndex n :=
  Function.Involutive.symm_eq_self_of_involutive _ conjugateIrreducibleIndex_involutive

/-- The row involution composed with itself is the identity. -/
@[simp]
theorem conjugateIrreducibleIndex_trans_self :
    (conjugateIrreducibleIndex n).trans (conjugateIrreducibleIndex n) = Equiv.refl _ :=
  Equiv.ext conjugateIrreducibleIndex_conjugateIrreducibleIndex

/-- The row involution squares to the identity permutation. -/
@[simp]
theorem conjugateIrreducibleIndex_mul_self :
    conjugateIrreducibleIndex n * conjugateIrreducibleIndex n = 1 :=
  Equiv.ext conjugateIrreducibleIndex_conjugateIrreducibleIndex

/-- The row involution is its own inverse in the permutation group. -/
@[simp]
theorem conjugateIrreducibleIndex_inv :
    (conjugateIrreducibleIndex n)⁻¹ = conjugateIrreducibleIndex n :=
  conjugateIrreducibleIndex_symm

/-- *Conjugating the shape multiplies an irreducible character of $`S_n` by the sign*: the character
enumerated at the row {lean}`conjugateIrreducibleIndex n i` is
$`\sigma \mapsto \operatorname{sgn}(\sigma) \chi_i(\sigma)`. -/
@[simp]
theorem irreducibleCharacter_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) (σ : Equiv.Perm (Fin n)) :
    irreducibleCharacter ℂ (conjugateIrreducibleIndex n i) σ =
      (Equiv.Perm.sign σ : ℤ) * irreducibleCharacter ℂ i σ := by
  obtain ⟨μ, rfl⟩ := (partitionEquivIrreducibleIndex n).surjective i
  rw [conjugateIrreducibleIndex_partitionEquivIrreducibleIndex,
    irreducibleCharacter_partitionEquivIrreducibleIndex,
    irreducibleCharacter_partitionEquivIrreducibleIndex, spechtChar_conjugate]
  norm_cast

/-- The row involution preserves the degrees of the irreducible characters of $`S_n`. -/
@[simp]
theorem characterDegree_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) :
    characterDegree ℂ (conjugateIrreducibleIndex n i) = characterDegree ℂ i := by
  have h := irreducibleCharacter_conjugateIrreducibleIndex i 1
  rw [irreducibleCharacter_one, irreducibleCharacter_one, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul] at h
  exact_mod_cast h

/-- *The sign-transpose identity on the character table of $`S_n` in the shape of the
specification*: in {lean}`TauCeti.symmetricCharacterTableℂ n`, the row
{lean}`conjugateIrreducibleIndex n i` is the row {lean}`i` multiplied by the sign
$`(-1)^{n + \mathcal{l}(\nu)}` of each class, $`\nu` being the cycle type of the class. -/
theorem symmetricCharacterTableℂ_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) (C : ConjClasses (Equiv.Perm (Fin n))) :
    symmetricCharacterTableℂ n (conjugateIrreducibleIndex n i) C =
      (-1) ^ (n + Multiset.card ((partitionEquivConjClasses n).symm C).parts) *
        symmetricCharacterTableℂ n i C := by
  rw [symmetricCharacterTableℂ_apply, symmetricCharacterTableℂ_apply,
    conjugateIrreducibleIndex_apply, Equiv.symm_apply_apply, symmetricCharacterTable_conjugate]
  norm_cast

/-- *The sign-transpose identity on the complex character table of $`S_n`*: in
{lean}`TauCeti.characterTable ℂ (Equiv.Perm (Fin n))`, the row {lean}`conjugateIrreducibleIndex n i`
is the row {lean}`i` multiplied by the sign $`(-1)^{n + \mathcal{l}(\nu)}` of each class, $`\nu`
being the cycle type of the class. -/
theorem characterTable_conjugateIrreducibleIndex
    (i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))) (C : ConjClasses (Equiv.Perm (Fin n))) :
    characterTable ℂ (Equiv.Perm (Fin n)) (conjugateIrreducibleIndex n i) C =
      (-1) ^ (n + Multiset.card ((partitionEquivConjClasses n).symm C).parts) *
        characterTable ℂ (Equiv.Perm (Fin n)) i C := by
  rw [← symmetricCharacterTableℂ_eq_characterTable,
    symmetricCharacterTableℂ_conjugateIrreducibleIndex]

/-- *The sign-transpose identity for every matrix satisfying the character-table specification of
$`S_n`*: an involution $`\tau` of its rows multiplies each row by the sign
$`(-1)^{n + \mathcal{l}(\nu)}` of each class, $`\nu` being the cycle type of the class. Such a
matrix is the character table up to a permutation $`\sigma` of its rows
({name}`TauCeti.characterTable_unique_rows`), and $`\tau` is {lean}`conjugateIrreducibleIndex n`
conjugated by $`\sigma`. -/
theorem IsCharacterTableSpec.exists_involutive_apply_eq_neg_one_pow_mul
    {M : Matrix (Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n)))))
      (ConjClasses (Equiv.Perm (Fin n))) ℂ}
    (hM : IsCharacterTableSpec (Equiv.Perm (Fin n)) M) :
    ∃ τ : Equiv.Perm (Fin (Nat.card (ConjClasses (Equiv.Perm (Fin n))))),
      Function.Involutive τ ∧ ∀ i C, M (τ i) C =
        (-1) ^ (n + Multiset.card ((partitionEquivConjClasses n).symm C).parts) * M i C := by
  obtain ⟨σ, rfl⟩ := characterTable_unique_rows hM
  refine ⟨(σ.trans (conjugateIrreducibleIndex n)).trans σ.symm, fun i ↦ by simp, fun i C ↦ ?_⟩
  simp [characterTable_conjugateIrreducibleIndex]

end TauCeti
