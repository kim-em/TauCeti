/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.TensorGeneration
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.CharacterTable.Determined
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor powers of the two-dimensional representation of $`S_3`

This file works out the faithful-tensor-generation theory of
{module}`TauCeti.RepresentationTheory.CharacterTable.TensorGeneration` for the symmetric group
{forward_lean}`S₃ = Equiv.Perm (Fin 3)` and its two-dimensional representation $`U`, the standard
representation {name}`TauCeti.standardRepresentation` on the vectors of $`k[\operatorname{Fin} 3]`
whose coefficients sum to zero, over a field $`k`. It is irreducible when $`3 \ne 0` in $`k`
({name}`TauCeti.isIrreducible_standardRepresentation`).

The character of $`U` is $`2` at the identity, $`0` at the three transpositions and $`-1` at the two
three-cycles ({name}`TauCeti.char_standardRepresentation_fin_three`), so it takes $`r_U = 3` values
when $`6 \ne 0` in $`k`. Since $`U` is faithful, the Burnside–Brauer theorem
{name}`FDRep.exists_pos_finrank_hom_tensorPower` puts every irreducible complex representation of
$`S_3` into some $`U^{\otimes n}` with $`n < 3`. Summing over the group computes the dimension of
$`\operatorname{Hom}(X, U^{\otimes n})` for every representation $`X`, as an element of $`k`
whenever $`6 \ne 0` in $`k`. For the trivial representation, the sign representation
$`\operatorname{sgn}` and $`U` these dimensions are

$`(2^n + 3\cdot0^n + 2(-1)^n)/6`, $`(2^n - 3\cdot0^n + 2(-1)^n)/6` and $`(2^n - (-1)^n)/3`,

with $`0^0 = 1`. In characteristic zero these are the multiplicities of the three irreducible
representations in $`U^{\otimes n}`, $`U^{\otimes 2} \cong 1 \oplus \operatorname{sgn} \oplus U`,
and the sign representation occurs in neither $`U^{\otimes 0}` nor $`U^{\otimes 1}`: the bound
$`n < r_U` is attained.

## Main statements

* {forward}`TauCeti.characterValues_standardRepresentation_fin_three`,
  {forward}`TauCeti.characterValueCount_standardRepresentation_fin_three`: the character values
  $`2, 0, -1`.
* {forward}`FDRep.finrank_hom_tensorPower_standardRepresentation_fin_three`: the dimension of
  $`\operatorname{Hom}(X, U^{\otimes n})` for an arbitrary representation $`X`, as an element of
  $`k`, from three values of the character of $`X`.
* {forward}`TauCeti.finrank_hom_trivial_tensorPower_standardRepresentation_fin_three`,
  {forward}`TauCeti.finrank_hom_sign_tensorPower_standardRepresentation_fin_three`,
  {forward}`TauCeti.finrank_hom_standardRepresentation_fin_three_tensorPower`: the dimensions of the
  spaces of maps from the three irreducible representations into $`U^{\otimes n}`, as elements of
  $`k`.
* {forward}`TauCeti.nonempty_iso_tensorPower_two_standardRepresentation_fin_three`:
  $`U^{\otimes 2} \cong 1 \oplus \operatorname{sgn} \oplus U`.
* {forward}`FDRep.exists_lt_three_pos_finrank_hom_tensorPower_standardRepresentation_fin_three`:
  every nonzero complex representation maps nontrivially into some $`U^{\otimes n}` with $`n < 3`,
  and {forward}`TauCeti.finrank_hom_sign_tensorPower_standardRepresentation_fin_three_of_lt_two`
  shows that the sign representation needs $`n = 2`.

## References

* I. M. Isaacs, _Character Theory of Finite Groups_, Theorem 4.3.
* B. Steinberg, _On the Burnside–Brauer–Steinberg theorem_, arXiv:1409.7632, Introduction.
-/

public section

open CategoryTheory Equiv

namespace TauCeti

universe u

/-- The character values of the standard representation of $`S_3` are $`2`, $`0` and $`-1`. -/
theorem characterValues_standardRepresentation_fin_three (k : Type u) [Field k] [DecidableEq k] :
    (FDRep.of (standardRepresentation k (Fin 3))).characterValues = {2, 0, -1} := by
  ext z
  simp only [FDRep.mem_characterValues, FDRep.character_of, char_standardRepresentation_fin_three,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl⟩
    split_ifs <;> simp only [true_or, or_true]
  · have h₁ : swap (0 : Fin 3) 1 ≠ 1 ∧ Perm.sign (swap (0 : Fin 3) 1) = -1 := by decide
    have h₂ : finRotate 3 ≠ 1 ∧ Perm.sign (finRotate 3) ≠ -1 := by decide
    rintro (rfl | rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨swap 0 1, by simp [h₁]⟩, ⟨finRotate 3, by simp [h₂]⟩]

section NeZero

variable (k : Type u) [Field k] [NeZero ((6 : ℕ) : k)]

/-- The standard representation of $`S_3` has three distinct character values. -/
theorem characterValueCount_standardRepresentation_fin_three :
    (FDRep.of (standardRepresentation k (Fin 3))).characterValueCount = 3 := by
  classical
  have h₆ : (6 : k) ≠ 0 := by exact_mod_cast NeZero.ne ((6 : ℕ) : k)
  have h₂ : (2 : k) ≠ 0 := fun h ↦ h₆ (by linear_combination 3 * h)
  have h₃ : (3 : k) ≠ 0 := fun h ↦ h₆ (by linear_combination 2 * h)
  rw [← FDRep.card_characterValues, characterValues_standardRepresentation_fin_three,
    Finset.card_insert_of_notMem, Finset.card_pair_eq_two_iff.mpr (by simp)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h₂, fun h ↦ h₃ (by linear_combination h)⟩

variable {k} in
/-- *The dimension of $`\operatorname{Hom}(X, U^{\otimes n})`*, for $`U` the standard representation
of $`S_3` and {lean}`X` any representation, as an element of {lean}`k`: it is determined by the
values of the character of {lean}`X` at the identity, the transposition $`(0\,1)` and the
three-cycle {lean}`finRotate 3`. When {lean}`X` is irreducible and {lean}`k` has characteristic
zero, this is the multiplicity of {lean}`X` in $`U^{\otimes n}`. -/
theorem _root_.FDRep.finrank_hom_tensorPower_standardRepresentation_fin_three
    (X : FDRep k (Perm (Fin 3))) (n : ℕ) :
    (Module.finrank k (X ⟶ (FDRep.of (standardRepresentation k (Fin 3))).tensorPower n) : k) =
      (2 ^ n * X.character 1 + 3 * 0 ^ n * X.character (swap 0 1) +
        2 * (-1) ^ n * X.character (finRotate 3)) / 6 := by
  have hX (σ : Perm (Fin 3)) : X.character σ = if σ = 1 then X.character 1 else
      if Perm.sign σ = -1 then X.character (swap 0 1) else X.character (finRotate 3) := by
    obtain ⟨g, hg⟩ : ∃ g : Perm (Fin 3), g * (if σ = 1 then 1 else
        if Perm.sign σ = -1 then swap 0 1 else finRotate 3) * g⁻¹ = σ := by
      revert σ
      decide
    conv_lhs => rw [← hg]
    rw [FDRep.char_conj]
    split_ifs <;> rfl
  have : Invertible (Nat.card (Perm (Fin 3)) : k) := invertibleOfNonzero <| by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial] using
      NeZero.ne ((6 : ℕ) : k)
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant]
  have hsum : ∑ σ : Perm (Fin 3),
      ((FDRep.of (standardRepresentation k (Fin 3))).tensorPower n).character σ *
        X.character σ⁻¹ =
      ∑ σ : Perm (Fin 3), if σ = 1 then 2 ^ n * X.character 1 else
        if Perm.sign σ = -1 then 0 ^ n * X.character (swap 0 1) else
          (-1) ^ n * X.character (finRotate 3) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [FDRep.char_tensorPower, FDRep.character_of, char_standardRepresentation_fin_three, hX]
    simp only [inv_eq_one, Perm.sign_inv]
    split_ifs <;> rfl
  have h₁ : (Finset.univ.filter fun σ : Perm (Fin 3) ↦ σ = 1).card = 1 := by decide
  have h₂ : ((Finset.univ.filter fun σ : Perm (Fin 3) ↦ ¬σ = 1).filter
      fun σ ↦ Perm.sign σ = -1).card = 3 := by decide
  have h₃ : ((Finset.univ.filter fun σ : Perm (Fin 3) ↦ ¬σ = 1).filter
      fun σ ↦ ¬Perm.sign σ = -1).card = 2 := by decide
  rw [hsum, Finset.sum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    h₁, h₂, h₃, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [Nat.factorial, nsmul_eq_mul]
  push_cast
  ring

/-- *The dimension of $`\operatorname{Hom}(1, U^{\otimes n})`*, for $`1` the trivial representation
and $`U` the standard representation of $`S_3`, is $`(2^n + 3\cdot0^n + 2(-1)^n)/6` as an element of
{lean}`k`, with $`0^0 = 1`. In characteristic zero this is the multiplicity of the trivial
representation in $`U^{\otimes n}`.
-/
theorem finrank_hom_trivial_tensorPower_standardRepresentation_fin_three (n : ℕ) :
    (Module.finrank k (FDRep.ofLinearCharacter 1 ⟶
        (FDRep.of (standardRepresentation k (Fin 3))).tensorPower n) : k) =
      (2 ^ n + 3 * 0 ^ n + 2 * (-1) ^ n) / 6 := by
  rw [FDRep.finrank_hom_tensorPower_standardRepresentation_fin_three]
  simp only [FDRep.char_ofLinearCharacter, MonoidHom.one_apply, Units.val_one]
  ring

/-- *The dimension of $`\operatorname{Hom}(\operatorname{sgn}, U^{\otimes n})`*, for
$`\operatorname{sgn}` the sign representation and $`U` the standard representation of $`S_3`, is
$`(2^n - 3\cdot0^n + 2(-1)^n)/6` as an element of {lean}`k`, with $`0^0 = 1`. In characteristic zero
this is the multiplicity of the sign representation in $`U^{\otimes n}`. -/
theorem finrank_hom_sign_tensorPower_standardRepresentation_fin_three (n : ℕ) :
    (Module.finrank k (FDRep.ofLinearCharacter (signLinearCharacter k (Fin 3)) ⟶
        (FDRep.of (standardRepresentation k (Fin 3))).tensorPower n) : k) =
      (2 ^ n - 3 * 0 ^ n + 2 * (-1) ^ n) / 6 := by
  have h₁ : Perm.sign (swap (0 : Fin 3) 1) = -1 := by decide
  have h₂ : Perm.sign (finRotate 3) = 1 := by decide
  rw [FDRep.finrank_hom_tensorPower_standardRepresentation_fin_three]
  simp only [FDRep.char_ofLinearCharacter, coe_signLinearCharacter_apply, Perm.sign_one, h₁, h₂]
  push_cast
  ring

/-- *The dimension of $`\operatorname{Hom}(U, U^{\otimes n})`*, for $`U` the standard representation
of $`S_3`, is $`(2^n - (-1)^n)/3` as an element of {lean}`k`. In characteristic zero this is the
multiplicity of $`U` in $`U^{\otimes n}`. -/
theorem finrank_hom_standardRepresentation_fin_three_tensorPower (n : ℕ) :
    (Module.finrank k (FDRep.of (standardRepresentation k (Fin 3)) ⟶
        (FDRep.of (standardRepresentation k (Fin 3))).tensorPower n) : k) =
      (2 ^ n - (-1) ^ n) / 3 := by
  have h₆ : (6 : k) ≠ 0 := by exact_mod_cast NeZero.ne ((6 : ℕ) : k)
  have h₃ : (3 : k) ≠ 0 := fun h ↦ h₆ (by linear_combination 2 * h)
  have h₁ : swap (0 : Fin 3) 1 ≠ 1 ∧ Perm.sign (swap (0 : Fin 3) 1) = -1 := by decide
  have h₂ : finRotate 3 ≠ 1 ∧ Perm.sign (finRotate 3) ≠ -1 := by decide
  rw [FDRep.finrank_hom_tensorPower_standardRepresentation_fin_three]
  simp only [FDRep.character_of, char_standardRepresentation_fin_three, h₁, h₂, ↓reduceIte]
  field_simp
  ring

end NeZero

section CharZero

variable (k : Type u) [Field k] [CharZero k]

/-- *The tensor square of the standard representation $`U` of $`S_3`* is
$`1 \oplus \operatorname{sgn} \oplus U`. -/
theorem nonempty_iso_tensorPower_two_standardRepresentation_fin_three :
    Nonempty ((FDRep.of (standardRepresentation k (Fin 3))).tensorPower 2 ≅
      FDRep.ofLinearCharacter 1 ⊞ FDRep.ofLinearCharacter (signLinearCharacter k (Fin 3)) ⊞
        FDRep.of (standardRepresentation k (Fin 3))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_tensorPower, FDRep.char_biprod, FDRep.char_biprod, Pi.add_apply, Pi.add_apply,
    FDRep.char_ofLinearCharacter, FDRep.char_ofLinearCharacter, coe_signLinearCharacter_apply,
    FDRep.character_of, char_standardRepresentation_fin_three]
  by_cases h₁ : σ = 1
  · subst h₁
    norm_num
  · rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> norm_num [h₁, h]

/-- *The sign representation of $`S_3` occurs in neither $`U^{\otimes 0}` nor $`U^{\otimes 1}`*, for
$`U` the standard representation: the exponent $`n < 3` of the Burnside–Brauer theorem cannot be
lowered. -/
theorem finrank_hom_sign_tensorPower_standardRepresentation_fin_three_of_lt_two {n : ℕ}
    (hn : n < 2) :
    Module.finrank k (FDRep.ofLinearCharacter (signLinearCharacter k (Fin 3)) ⟶
      (FDRep.of (standardRepresentation k (Fin 3))).tensorPower n) = 0 := by
  have h := finrank_hom_sign_tensorPower_standardRepresentation_fin_three k n
  interval_cases n <;> norm_num at h <;> exact_mod_cast h

/-- The sign representation of $`S_3` occurs exactly once in $`U^{\otimes 2}`, for $`U` the standard
representation. -/
theorem finrank_hom_sign_tensorPower_two_standardRepresentation_fin_three :
    Module.finrank k (FDRep.ofLinearCharacter (signLinearCharacter k (Fin 3)) ⟶
      (FDRep.of (standardRepresentation k (Fin 3))).tensorPower 2) = 1 := by
  have h := finrank_hom_sign_tensorPower_standardRepresentation_fin_three k 2
  norm_num at h
  exact_mod_cast h

end CharZero

/-- *Burnside–Brauer for the standard representation $`U` of $`S_3`.* Every nonzero
finite-dimensional complex representation of $`S_3` has a nonzero map into $`U^{\otimes n}` for some
$`n < 3`, the number of character values of $`U`. The bound is attained by the sign representation
({name}`TauCeti.finrank_hom_sign_tensorPower_standardRepresentation_fin_three_of_lt_two`). -/
theorem _root_.FDRep.exists_lt_three_pos_finrank_hom_tensorPower_standardRepresentation_fin_three
    (X : FDRep ℂ (Perm (Fin 3))) (hX : 0 < Module.finrank ℂ X) :
    ∃ n < 3,
      0 < Module.finrank ℂ (X ⟶ (FDRep.of (standardRepresentation ℂ (Fin 3))).tensorPower n) := by
  have hU : Function.Injective (FDRep.of (standardRepresentation ℂ (Fin 3))).ρ := by
    rw [FDRep.of_ρ']
    exact standardRepresentation_injective (by simp)
  obtain ⟨n, hn, h⟩ := FDRep.exists_pos_finrank_hom_tensorPower _ X hU hX
  rw [characterValueCount_standardRepresentation_fin_three] at hn
  exact ⟨n, hn, h⟩

end TauCeti
