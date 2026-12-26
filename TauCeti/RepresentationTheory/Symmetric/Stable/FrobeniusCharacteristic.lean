/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RepresentationTheory.Induction.DoubleCosetPairing
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import scripts.DocRoles

set_option doc.verso true

/-!
# The stable Frobenius characteristic

The finite-variable Frobenius characteristic {name}`TauCeti.frobeniusCharacteristic` identifies the
complex class functions of $`S_n` with the symmetric polynomials of degree $`n` in an alphabet of at
least $`n` letters. This file removes the dependence on the alphabet: the *Frobenius characteristic*
$`ch_n` is the linear equivalence from the class functions of $`S_n` onto the symmetric functions of
degree $`n`, {forward_lean}`TauCeti.stableSymmetricSubmodule ℂ n`, sending the character
$`\chi^{\mu}` of the complex Specht module $`S^{\mu}` to the Schur function $`s_{\mu}`.

Projecting $`ch_n` to an alphabet of $`d \ge n` letters gives back the finite-variable
characteristic. The *cycle-type formula* $`ch_n(f) = \sum_{\rho} (f(\rho) / z_{\rho}) p_{\rho}`
expands $`ch_n(f)` in the power-sum products $`p_{\rho}` =
{forward_lean}`TauCeti.stablePsumPart ℂ ρ`; in every alphabet, including those with fewer than $`n`
letters, the projection of $`ch_n(f)` is the ungrouped average
$`(1 / n!) \sum_{\pi \in S_n} f(\pi) p_{\rho(\pi)}`. The trivial character goes to the complete
homogeneous symmetric function $`h_n` and the sign character to the elementary symmetric function
$`e_n`.

The monomial coordinates of $`ch_n(f)` are the pairings $`\langle\psi^{\nu}, f\rangle` with the
permutation characters $`\psi^{\nu}` of $`S_n` on the cosets of the Young subgroups $`S_{\nu}`, the
characters of the Young permutation modules $`M^{\nu}`. In every alphabet
$`p_{\rho(\pi)} = \sum_{\nu} \psi^{\nu}(\pi) m_{\nu}`, where partitions $`\nu` with more parts than
the alphabet has letters contribute nothing, their $`m_{\nu}` vanishing there; so the projection
$`(1 / n!) \sum_{\pi} f(\pi) p_{\rho(\pi)}` of $`ch_n(f)` expands as
$`\sum_{\nu} ((1 / n!) \sum_{\pi} f(\pi) \psi^{\nu}(\pi)) m_{\nu}`, and the coefficient
$`(1 / n!) \sum_{\pi} f(\pi) \psi^{\nu}(\pi)` is $`\langle\psi^{\nu}, f\rangle` since $`\pi` and
$`\pi^{-1}` fix the same cosets. As this holds in every alphabet,
$`ch_n(f) = \sum_{\nu} \langle\psi^{\nu}, f\rangle m_{\nu}` as symmetric functions, and the pairings
are the coordinates of $`ch_n(f)` in the monomial basis of the symmetric functions of degree $`n`.
When $`f` is the permutation character of a finite $`S_n`-set $`Y`, the pairing
$`\langle\psi^{\nu}, f\rangle` is the number $`o_{\nu}` of orbits of $`S_{\nu}` on $`Y`, so that the
characteristic of the permutation character of $`Y` is $`\sum_{\nu} o_{\nu} m_{\nu}`.

The Schur coordinates of $`ch_n(f)` are the character pairings $`\langle\chi^{\mu}, f\rangle`, which
are the multiplicities of the irreducible characters when $`f` is a character. Hence $`f` is a
virtual character, an integer combination of characters, exactly when all Schur coordinates of
$`ch_n(f)` are integers: $`ch_n` identifies the virtual characters of $`S_n` with the complex
symmetric functions of degree $`n` having integer Schur coordinates, the $`\mathbb{Z}`-span of the
Schur basis.

## Main definitions

* {forward_lean}`TauCeti.stableFrobeniusCharacteristic n`: the Frobenius characteristic
  {forward_lean (ns := TauCeti)}`ClassFunction ℂ (Equiv.Perm (Fin n)) ≃ₗ[ℂ] stableSymmetricSubmodule ℂ n`.

## Main results

* {forward}`TauCeti.stableFrobeniusCharacteristic_spechtCharacter`: $`ch_n(\chi^{\mu}) = s_{\mu}`,
  with the inverse form {forward}`TauCeti.stableFrobeniusCharacteristic_symm_stableSchur`.
* {forward}`TauCeti.stableSchurBasis_repr_stableFrobeniusCharacteristic`: the Schur coordinates of
  $`ch_n(f)` are the character pairings $`\langle\chi^{\mu}, f\rangle`.
* {forward}`TauCeti.stableSymmetricProj_stableFrobeniusCharacteristic`: in $`d \ge n` variables,
  $`ch_n` is the finite-variable Frobenius characteristic.
* {forward}`TauCeti.stableFrobeniusCharacteristic_eq_sum_stablePsumPart`: the cycle-type formula
  $`ch_n(f) = \sum_{\rho} (f(\rho) / z_{\rho}) p_{\rho}`.
* {forward}`TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristic_eq_sum_psumPart`: the
  ungrouped cycle-type formula, in every alphabet.
* {forward}`TauCeti.stableFrobeniusCharacteristic_trivial`,
  {forward}`TauCeti.stableFrobeniusCharacteristic_sign`: $`ch_n(1) = h_n` and
  $`ch_n(\operatorname{sgn}) = e_n`, with inverse forms
  {forward}`TauCeti.stableFrobeniusCharacteristic_symm_stableHsymm` and
  {forward}`TauCeti.stableFrobeniusCharacteristic_symm_stableEsymm`.
* {forward}`TauCeti.mem_virtualCharacters_iff_forall_exists_stableSchurBasis_repr_eq_intCast`: a
  class function is a virtual character exactly when its characteristic has integral Schur
  coordinates.
* {forward}`TauCeti.stableFrobeniusCharacteristic_eq_sum_stableMsymm`: the monomial expansion
  $`ch_n(f) = \sum_{\nu} \langle\psi^{\nu}, f\rangle m_{\nu}`, with the coordinate form
  {forward}`TauCeti.stableMsymmBasis_repr_stableFrobeniusCharacteristic`.
* {forward}`TauCeti.stableFrobeniusCharacteristic_ofMulAction`: the characteristic of the
  permutation character of a finite $`S_n`-set $`Y` is $`\sum_{\nu} o_{\nu} m_{\nu}`, with
  $`o_{\nu}` the number of orbits of the Young subgroup $`S_{\nu}` on $`Y`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 7: the characteristic map $`ch : R \to \Lambda`, (7.2) for
  $`ch(f) = \sum_{\rho} z_{\rho}^{-1} f(\rho) p_{\rho}`, and $`ch(\chi^{\lambda}) = s_{\lambda}`,
  $`ch(1) = h_n` and $`ch(\varepsilon) = e_n`.
-/

public section

namespace TauCeti

open Equiv MvPolynomial

variable {n : ℕ}

variable (n) in
/-- *The Frobenius characteristic* $`ch_n`: the linear equivalence from the complex class functions
of $`S_n` to the symmetric functions of degree {lean}`n` sending the character of each complex
Specht module $`S^{\mu}` to the Schur function $`s_{\mu}`. -/
noncomputable def stableFrobeniusCharacteristic :
    ClassFunction ℂ (Perm (Fin n)) ≃ₗ[ℂ] stableSymmetricSubmodule ℂ n :=
  (spechtCharacterBasis n).equiv (stableSchurBasis ℂ n) (Equiv.refl _)

/-- *The Frobenius characteristic of an irreducible character is its Schur function*,
$`ch_n(\chi^{\mu}) = s_{\mu}`. -/
@[simp]
theorem stableFrobeniusCharacteristic_spechtCharacter (μ : n.Partition) :
    stableFrobeniusCharacteristic n (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) =
      stableSchur ℂ μ := by
  rw [← spechtCharacterBasis_apply, stableFrobeniusCharacteristic, Module.Basis.equiv_apply,
    Equiv.refl_apply, stableSchurBasis_apply]

/-- The inverse of the Frobenius characteristic takes the Schur function $`s_{\mu}` to the
irreducible character $`\chi^{\mu}`. -/
@[simp]
theorem stableFrobeniusCharacteristic_symm_stableSchur (μ : n.Partition) :
    (stableFrobeniusCharacteristic n).symm (stableSchur ℂ μ) =
      ClassFunction.ofCharacter (spechtModuleℂ μ).ρ := by
  rw [LinearEquiv.symm_apply_eq, stableFrobeniusCharacteristic_spechtCharacter]

/-- *The Schur coordinates of a Frobenius characteristic are character pairings*: the coefficient of
$`s_{\mu}` in $`ch_n(f)` is $`\langle\chi^{\mu}, f\rangle`, the multiplicity of $`\chi^{\mu}` when
{lean}`f` is a character. -/
@[simp]
theorem stableSchurBasis_repr_stableFrobeniusCharacteristic (f : ClassFunction ℂ (Perm (Fin n)))
    (μ : n.Partition) :
    (stableSchurBasis ℂ n).repr (stableFrobeniusCharacteristic n f) μ =
      ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f := by
  rw [← spechtCharacterBasis_repr]
  conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
  simp only [map_sum, map_smul, spechtCharacterBasis_apply,
    stableFrobeniusCharacteristic_spechtCharacter, ← stableSchurBasis_apply,
    Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.univ_sum_single]

/-- *The Schur expansion of a Frobenius characteristic*:
$`ch_n(f) = \sum_{\mu} \langle\chi^{\mu}, f\rangle s_{\mu}`. -/
theorem stableFrobeniusCharacteristic_apply (f : ClassFunction ℂ (Perm (Fin n))) :
    stableFrobeniusCharacteristic n f =
      ∑ μ : n.Partition,
        ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f •
          stableSchur ℂ μ := by
  conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
  simp only [map_sum, map_smul, spechtCharacterBasis_apply,
    stableFrobeniusCharacteristic_spechtCharacter, spechtCharacterBasis_repr]

/-- *In $`d \ge n` variables the Frobenius characteristic is the finite-variable one*: projecting
$`ch_n(f)` to the alphabet {lean}`Fin d` gives {lean}`TauCeti.frobeniusCharacteristic (Fin d) n`. -/
theorem stableSymmetricProj_stableFrobeniusCharacteristic {d : ℕ} (h : n ≤ d)
    (f : ClassFunction ℂ (Perm (Fin n))) :
    stableSymmetricProj ℂ n d (stableFrobeniusCharacteristic n f) =
      frobeniusCharacteristic (Fin d) n (by simpa using h) f := by
  have key : stableSymmetricProj ℂ n d ∘ₗ (stableFrobeniusCharacteristic n).toLinearMap =
      (frobeniusCharacteristic (Fin d) n (by simpa using h)).toLinearMap :=
    (spechtCharacterBasis n).ext fun μ => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, spechtCharacterBasis_apply,
        stableFrobeniusCharacteristic_spechtCharacter, coe_stableSymmetricProj_stableSchur,
        frobeniusCharacteristic_spechtCharacter]
  exact congr($key f)

/-- *The ungrouped cycle-type formula for the Frobenius characteristic*: in every alphabet
{lean}`Fin d`, the projection of $`ch_n(f)` is $`(1 / n!) \sum_{\pi \in S_n} f(\pi) p_{\rho(\pi)}`.
Unlike {name}`TauCeti.frobeniusCharacteristic_eq_sum_psumPart`, there is no condition on the number
of letters: in fewer than {lean}`n` variables both sides are projections of the same symmetric
function. -/
theorem coe_stableSymmetricProj_stableFrobeniusCharacteristic_eq_sum_psumPart (d : ℕ)
    (f : ClassFunction ℂ (Perm (Fin n))) :
    (stableSymmetricProj ℂ n d (stableFrobeniusCharacteristic n f) : MvPolynomial (Fin d) ℂ) =
      (n.factorial : ℂ)⁻¹ •
        ∑ π : Perm (Fin n), (f : Perm (Fin n) → ℂ) π • psumPart (Fin d) ℂ π.partition := by
  simp only [stableFrobeniusCharacteristic_apply, map_sum, map_smul, Submodule.coe_sum,
    Submodule.coe_smul, coe_stableSymmetricProj_stableSchur, sum_characterPairing_smul_schurPoly]

/-- *The cycle-type formula for the Frobenius characteristic*,
$`ch_n(f) = \sum_{\rho} (f(\rho) / z_{\rho}) p_{\rho}`: the coefficient of the power-sum product
$`p_{\rho}` is the value of {lean}`f` on the permutations of cycle type $`\rho` divided by the order
$`z_{\rho}` of their centralizer. -/
theorem stableFrobeniusCharacteristic_eq_sum_stablePsumPart (f : ClassFunction ℂ (Perm (Fin n))) :
    stableFrobeniusCharacteristic n f =
      ∑ ρ : n.Partition,
        (ClassFunction.toConjClasses f (partitionEquivConjClasses n ρ) / (zPart ρ : ℂ)) •
          stablePsumPart ℂ ρ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  classical
  -- the summand `π ↦ f(π) p_{ρ(π)}` is a class function, so the sum runs over conjugacy classes
  let g : ClassFunction (MvPolynomial (Fin d) ℂ) (Perm (Fin n)) :=
    ClassFunction.ofConjClasses fun C =>
      ClassFunction.toConjClasses f C • psumPart (Fin d) ℂ ((partitionEquivConjClasses n).symm C)
  have hg (π : Perm (Fin n)) :
      g.val π = (f : Perm (Fin n) → ℂ) π • psumPart (Fin d) ℂ π.partition := by
    simp only [g, ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_mk,
      psumPart_eq_psumPart_partition ℂ ((partitionEquivConjClasses n).apply_symm_apply _).symm]
  rw [coe_stableSymmetricProj_stableFrobeniusCharacteristic_eq_sum_psumPart,
    ← Finset.sum_congr rfl fun π _ => hg π, ClassFunction.sum_eq_sum_conjClasses,
    ← (partitionEquivConjClasses n).sum_comp, Finset.smul_sum]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
    coe_stableSymmetricProj_stablePsumPart, g, ClassFunction.toConjClasses_ofConjClasses,
    Equiv.symm_apply_apply]
  -- the class of cycle type `ρ` has `n! / z_ρ` elements
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hcard : (Nat.card (partitionEquivConjClasses n ρ).carrier : ℂ) * zPart ρ =
      n.factorial := by
    exact_mod_cast card_carrier_partitionEquivConjClasses_mul_zPart ρ
  have hz : (zPart ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
  have hc : (Nat.card (partitionEquivConjClasses n ρ).carrier : ℂ) ≠ 0 :=
    left_ne_zero_of_mul (hcard ▸ Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← hcard]
  congr 1
  field_simp

/-- *The Frobenius characteristic of the trivial character is the complete homogeneous symmetric
function*, $`ch_n(1) = h_n`. -/
@[simp]
theorem stableFrobeniusCharacteristic_trivial :
    stableFrobeniusCharacteristic n
        (ClassFunction.ofCharacter (Representation.trivial ℂ (Perm (Fin n)) ℂ)) =
      stableHsymm ℂ n := by
  have h : ClassFunction.ofCharacter (Representation.trivial ℂ (Perm (Fin n)) ℂ) =
      ClassFunction.ofCharacter (spechtModuleℂ (Nat.Partition.indiscrete n)).ρ :=
    Subtype.ext <| funext fun π => by
      simp only [ClassFunction.ofCharacter_apply, Representation.char_trivial,
        Module.finrank_self, Nat.cast_one, FDRep.character_ρ, character_spechtModuleℂ_intCast,
        spechtChar_indiscrete, Int.cast_one]
  rw [h, stableFrobeniusCharacteristic_spechtCharacter, stableSchur_indiscrete]

/-- *The Frobenius characteristic of the sign character is the elementary symmetric function*,
$`ch_n(\operatorname{sgn}) = e_n`. -/
@[simp]
theorem stableFrobeniusCharacteristic_sign :
    stableFrobeniusCharacteristic n
        (ClassFunction.ofCharacter
          (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin n)))) =
      stableEsymm ℂ n := by
  have h : ClassFunction.ofCharacter
        (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin n))) =
      ClassFunction.ofCharacter (spechtModuleℂ (Nat.Partition.ones n)).ρ :=
    Subtype.ext <| funext fun π => by
      simp only [ClassFunction.ofCharacter_apply, Representation.char_ofLinearCharacter,
        coe_signLinearCharacter_apply, FDRep.character_ρ, character_spechtModuleℂ_intCast,
        spechtChar_ones]
  rw [h, stableFrobeniusCharacteristic_spechtCharacter, stableSchur_ones]

/-- The inverse of the Frobenius characteristic takes the complete homogeneous symmetric function
$`h_n` to the trivial character. -/
@[simp]
theorem stableFrobeniusCharacteristic_symm_stableHsymm :
    (stableFrobeniusCharacteristic n).symm (stableHsymm ℂ n) =
      ClassFunction.ofCharacter (Representation.trivial ℂ (Perm (Fin n)) ℂ) := by
  rw [LinearEquiv.symm_apply_eq, stableFrobeniusCharacteristic_trivial]

/-- The inverse of the Frobenius characteristic takes the elementary symmetric function $`e_n` to
the sign character. -/
@[simp]
theorem stableFrobeniusCharacteristic_symm_stableEsymm :
    (stableFrobeniusCharacteristic n).symm (stableEsymm ℂ n) =
      ClassFunction.ofCharacter
        (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin n))) := by
  rw [LinearEquiv.symm_apply_eq, stableFrobeniusCharacteristic_sign]

/-- The inverse of the Frobenius characteristic in degree $`0` takes the unit of the symmetric
functions to the trivial character of $`S_0`. -/
@[simp]
theorem stableFrobeniusCharacteristic_zero_symm_stableSymmetricOne :
    (stableFrobeniusCharacteristic 0).symm (stableSymmetricOne ℂ) =
      ClassFunction.ofCharacter (Representation.trivial ℂ (Perm (Fin 0)) ℂ) := by
  rw [← stableHsymm_zero, stableFrobeniusCharacteristic_symm_stableHsymm]

/-- *The virtual characters are the class functions with integral Schur coordinates*: a class
function {lean}`f` of $`S_n` is an integer combination of characters exactly when every Schur
coordinate $`\langle\chi^{\mu}, f\rangle` of its Frobenius characteristic is an integer. The virtual
characters form a sublattice of the integer-valued class functions, which can be proper: for
$`n = 2` the class function with values $`1` at the identity and $`0` at the transposition is
integer-valued, but its Schur coordinates are $`1 / 2`. -/
theorem mem_virtualCharacters_iff_forall_exists_stableSchurBasis_repr_eq_intCast
    (f : ClassFunction ℂ (Perm (Fin n))) :
    (f : Perm (Fin n) → ℂ) ∈ virtualCharacters ℂ (Perm (Fin n)) ↔
      ∀ μ : n.Partition, ∃ z : ℤ,
        (stableSchurBasis ℂ n).repr (stableFrobeniusCharacteristic n f) μ = z := by
  have hχ (μ : n.Partition) :
      ((ClassFunction.ofCharacter (spechtModuleℂ μ).ρ : ClassFunction ℂ (Perm (Fin n))) :
        Perm (Fin n) → ℂ) = (spechtModuleℂ μ).character :=
    funext fun π => by rw [ClassFunction.ofCharacter_apply, FDRep.character_ρ]
  simp only [stableSchurBasis_repr_stableFrobeniusCharacteristic]
  refine ⟨fun hf μ => exists_characterPairing_eq_intCast ?_ hf, fun h => ?_⟩
  · rw [hχ]
    exact character_mem_virtualCharacters (spechtModuleℂ μ)
  choose z hz using h
  have hf : (f : Perm (Fin n) → ℂ) = ∑ μ, z μ • (spechtModuleℂ μ).character := by
    conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
    simp only [spechtCharacterBasis_repr, hz, spechtCharacterBasis_apply,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, hχ, Int.cast_smul_eq_zsmul]
  rw [hf]
  exact AddSubgroup.sum_mem _ fun μ _ =>
    AddSubgroup.zsmul_mem _ (character_mem_virtualCharacters (spechtModuleℂ μ)) _

/-! ### The monomial expansion and permutation characters -/

/-- *The monomial expansion of a Frobenius characteristic*:
$`ch_n(f) = \sum_{\nu} \langle\psi^{\nu}, f\rangle m_{\nu}`, where $`\psi^{\nu}` is the permutation
character of $`S_n` on the cosets of the Young subgroup $`S_{\nu}`, the character of the Young
permutation module $`M^{\nu}`. -/
theorem stableFrobeniusCharacteristic_eq_sum_stableMsymm (f : ClassFunction ℂ (Perm (Fin n))) :
    stableFrobeniusCharacteristic n f =
      ∑ ν : n.Partition,
        ClassFunction.characterPairing
            (ClassFunction.ofCharacter
              (Representation.ofMulAction ℂ (Perm (Fin n)) (Perm (Fin n) ⧸ youngSubgroup ν))) f •
          stableMsymm ℂ ν := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  -- the power-sum product over the cycle type of `π` expands in the monomial symmetric polynomials
  -- with the fixed-tabloid counts of `π` as weights
  have hpsum (π : Perm (Fin n)) : psumPart (Fin d) ℂ π.partition = ∑ ν : n.Partition,
      (Nat.card (MulAction.fixedBy (Perm (Fin n) ⧸ youngSubgroup ν) π) : ℂ) •
        msymm (Fin d) ℂ ν := by
    have hπ := ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm
    rw [← psumPart_eq_psumPart_partition ℂ hπ, psumPart_eq_sum_card_fixedPoints_smul_msymm ℂ hπ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    -- the expansion counts the tabloids `q` with `π • q = q`, the members of `fixedBy _ π`
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun q => MulAction.mem_fixedBy (m := π) (a := q))]
    -- the expansion is stated with a classical decidable equality on the alphabet
    exact congrArg (_ • @msymm (Fin d) ℂ _ _ · _ ν) (Subsingleton.elim _ _)
  -- and the pairing with `ψ^ν` averages `f` against the same counts
  have hpair (ν : n.Partition) :
      ClassFunction.characterPairing
          (ClassFunction.ofCharacter
            (Representation.ofMulAction ℂ (Perm (Fin n)) (Perm (Fin n) ⧸ youngSubgroup ν))) f =
        (n.factorial : ℂ)⁻¹ * ∑ π : Perm (Fin n),
          (Nat.card (MulAction.fixedBy (Perm (Fin n) ⧸ youngSubgroup ν) π) : ℂ) * f.val π := by
    simp only [ClassFunction.characterPairing_symm, Nat.card_perm, Nat.card_fin, nsmul_eq_mul,
      characterPairing_ofMulAction_eq_inv_card_mul_sum]
  simp only [coe_stableSymmetricProj_stableFrobeniusCharacteristic_eq_sum_psumPart, hpsum, hpair,
    map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, coe_stableSymmetricProj_stableMsymm,
    Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun π _ => ?_
  rw [mul_comm (f.val π)]

/-- *The monomial coordinates of a Frobenius characteristic are pairings with permutation
characters*: the coefficient of $`m_{\nu}` in $`ch_n(f)` is $`\langle\psi^{\nu}, f\rangle`, where
$`\psi^{\nu}` is the permutation character of $`S_n` on the cosets of the Young subgroup $`S_{\nu}`.
-/
@[simp]
theorem stableMsymmBasis_repr_stableFrobeniusCharacteristic (f : ClassFunction ℂ (Perm (Fin n)))
    (ν : n.Partition) :
    (stableMsymmBasis ℂ n).repr (stableFrobeniusCharacteristic n f) ν =
      ClassFunction.characterPairing
        (ClassFunction.ofCharacter
          (Representation.ofMulAction ℂ (Perm (Fin n)) (Perm (Fin n) ⧸ youngSubgroup ν))) f := by
  simp [stableFrobeniusCharacteristic_eq_sum_stableMsymm, ← stableMsymmBasis_apply,
    Finsupp.single_apply]

/-- *The Frobenius characteristic of a permutation character*: for a finite set {lean}`Y` on which
$`S_n` acts, the characteristic of the permutation character
$`\pi \mapsto \#\{y \in Y \mid \pi \cdot y = y\}` is $`\sum_{\nu} o_{\nu} m_{\nu}`, where $`o_{\nu}`
is the number of orbits of the Young subgroup $`S_{\nu}` on {lean}`Y`. -/
theorem stableFrobeniusCharacteristic_ofMulAction (Y : Type*) [MulAction (Perm (Fin n)) Y]
    [Finite Y] :
    stableFrobeniusCharacteristic n
        (ClassFunction.ofCharacter (Representation.ofMulAction ℂ (Perm (Fin n)) Y)) =
      ∑ ν : n.Partition,
        (Nat.card (MulAction.orbitRel.Quotient (youngSubgroup ν) Y) : ℂ) • stableMsymm ℂ ν := by
  have hG : IsUnit (Nat.card (Perm (Fin n)) : ℂ) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  rw [stableFrobeniusCharacteristic_eq_sum_stableMsymm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [ClassFunction.characterPairing_symm,
    (youngSubgroup ν).characterPairing_ofMulAction_ofMulAction_quotient_eq_card_orbits hG]

end TauCeti
