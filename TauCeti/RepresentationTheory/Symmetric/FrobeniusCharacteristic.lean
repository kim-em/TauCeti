/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
public import TauCeti.RepresentationTheory.Symmetric.Specht.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite-variable Frobenius characteristic and Frobenius's formula

For a finite alphabet $`\sigma` of at least $`n` letters, the complex class functions of $`S_n` and
the symmetric homogeneous polynomials of degree $`n` in the variables $`\sigma` have bases indexed
by the partitions of $`n`. The first basis consists of the characters of the complex Specht modules;
the second consists of the Schur polynomials. The Frobenius characteristic is the linear equivalence
taking one basis to the other.

Its classical description is the *cycle-type formula*: the Frobenius characteristic of a class
function $`f` is the average of the power-sum products over the cycle types,

$`ch(f) = (1 / n!) \cdot \sum_{\pi \in S_n} f(\pi) \cdot p_{\rho(\pi)}`.

That formula rests on *Frobenius's formula*, which expands the power-sum products in the Schur
polynomials with the character table of $`S_n` as the matrix of coefficients,

$`p_{\rho} = \sum_{\lambda \vdash n} \chi^{\lambda}(\rho) \cdot s_{\lambda}`,

and on its inverse $`\sum_{\pi \in S_n} \chi^{\mu}(\pi) \cdot p_{\rho(\pi)} = n! \cdot s_{\mu}`.
Both are proved here, in any finite alphabet and over any commutative ring, through the monomial
symmetric polynomials $`m_{\nu}`. The power sums expand as
$`p_{\rho} = \sum_{\nu} \psi^{\nu}(\rho) m_{\nu}` with the permutation characters $`\psi^{\nu}` as
coefficients ({name}`TauCeti.psumPart_eq_sum_character_smul_msymm`), and the Schur polynomials as
$`s_{\lambda} = \sum_{\nu} K_{\lambda\nu} m_{\nu}` with the Kostka numbers
({name}`TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`). Young's rule
$`\psi^{\nu} = \sum_{\lambda} K_{\lambda\nu} \chi^{\lambda}`
({name}`TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`) converts the first
expansion into the second, which is Frobenius's formula; its character-pairing form
$`\sum_{\pi} \chi^{\mu}(\pi) \psi^{\nu}(\pi) = n! K_{\mu\nu}`
({name}`TauCeti.sum_spechtChar_mul_char_permutationModule`) gives the inverse directly.

## Main definitions

* {forward}`TauCeti.frobeniusCharacteristic`: the basis-preserving linear equivalence to symmetric
  homogeneous polynomials.

## Main results

* {forward}`TauCeti.frobeniusCharacteristic_spechtCharacter`: the image of the character of
  $`S^{\mu}` is the Schur polynomial $`s_{\mu}`.
* {forward}`TauCeti.schurPolyBasis_repr_frobeniusCharacteristic`: each Schur coordinate is the
  pairing with the corresponding Specht character.
* {forward}`TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly`: *Frobenius's formula*
  $`p_{\rho} = \sum_{\lambda} \chi^{\lambda}(\rho) s_{\lambda}`.
* {forward}`TauCeti.sum_spechtChar_smul_psumPart`: *its inverse*,
  $`\sum_{\pi} \chi^{\mu}(\pi) p_{\rho(\pi)} = n! s_{\mu}`.
* {forward}`TauCeti.sum_characterPairing_smul_schurPoly`: the cycle-type formula in every alphabet,
  $`\sum_{\mu} \langle\chi^{\mu}, f\rangle s_{\mu} = (1 / n!) \sum_{\pi} f(\pi) p_{\rho(\pi)}`.
* {forward}`TauCeti.frobeniusCharacteristic_eq_sum_psumPart`: *the cycle-type formula* for the
  Frobenius characteristic.
* {forward}`TauCeti.hallInner_psumPart_schurPolyBasis`: for the Hall inner product
  {name}`TauCeti.hallInner`, $`\langle p_{\rho}, s_{\mu}\rangle = \chi^{\mu}(\rho)`.
* {forward}`TauCeti.hallInner_psumPart`: *the power sums are orthogonal*,
  $`\langle p_{\rho}, p_{\rho'}\rangle = z_{\rho} \delta_{\rho\rho'}`.
* {forward}`TauCeti.hallInner_frobeniusCharacteristic`: *the Frobenius characteristic is an
  isometry* from the character pairing to the Hall inner product.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7,
  where the power sums are expanded in the Schur functions with the characters of $`S_n` as
  coefficients and the characteristic map is shown to be an isometry; and Section 4 for the
  orthogonality of the power sums.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4, §4.1
  (Frobenius's formula) and Appendix A.
-/

public section

namespace TauCeti

variable {n : ℕ} {σ : Type*} [Fintype σ]

section Characteristic

variable (σ)

/-- The finite-variable Frobenius characteristic, for an alphabet {lean}`σ` of at least {lean}`n`
letters, is the linear equivalence sending the character of each complex Specht module to the Schur
polynomial of the same shape. -/
noncomputable def frobeniusCharacteristic (n : ℕ) (h : n ≤ Fintype.card σ) :
    ClassFunction ℂ (Equiv.Perm (Fin n)) ≃ₗ[ℂ] symmetricHomogeneousSubmodule σ ℂ n :=
  (spechtCharacterBasis n).equiv (schurPolyBasis σ ℂ n) (partitionEquivSchurIndex σ n h)

/-- The Frobenius characteristic takes an irreducible character to its Schur polynomial. -/
@[simp]
theorem frobeniusCharacteristic_spechtCharacter (h : n ≤ Fintype.card σ) (μ : n.Partition) :
    ((frobeniusCharacteristic σ n h (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) :
        symmetricHomogeneousSubmodule σ ℂ n) : MvPolynomial σ ℂ) =
      schurPoly σ ℂ μ := by
  rw [← spechtCharacterBasis_apply, frobeniusCharacteristic, Module.Basis.equiv_apply]
  simpa only [partitionEquivSchurIndex_apply] using
    coe_schurPolyBasis (partitionEquivSchurIndex σ n h μ)

/-- The Schur coordinate of a Frobenius characteristic is the pairing with the corresponding
Specht character. -/
@[simp]
theorem schurPolyBasis_repr_frobeniusCharacteristic (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n)))
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    (schurPolyBasis σ ℂ n).repr (frobeniusCharacteristic σ n h f) μ =
      ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ.val).ρ) f := by
  let e := partitionEquivSchurIndex σ n h
  have hμ : e μ.val = μ := by
    apply Subtype.ext
    exact partitionEquivSchurIndex_apply σ n h μ.val
  conv_lhs => rw [← hμ]
  rw [frobeniusCharacteristic]
  have hrepr := Module.Basis.repr_reindex_apply (schurPolyBasis σ ℂ n)
    ((spechtCharacterBasis n).equiv (schurPolyBasis σ ℂ n) e f) e.symm μ.val
  simp only [Equiv.symm_symm] at hrepr
  rw [← hrepr]
  rw [← Module.Basis.map_equiv (spechtCharacterBasis n) (schurPolyBasis σ ℂ n) e]
  simp only [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact spechtCharacterBasis_repr f μ.val

/-- The Schur coefficient of a class function under the Frobenius characteristic is its
character pairing with the corresponding Specht character. This gives an explicit formula for
the map on arbitrary class functions. -/
theorem frobeniusCharacteristic_apply (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    ((frobeniusCharacteristic σ n h f : symmetricHomogeneousSubmodule σ ℂ n) :
      MvPolynomial σ ℂ) =
      ∑ μ : n.Partition,
        ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f •
          schurPoly σ ℂ μ := by
  conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
  simp [spechtCharacterBasis_repr, frobeniusCharacteristic_spechtCharacter]

end Characteristic

/-! ### Frobenius's formula -/

section Formula

open Equiv MvPolynomial

variable (R : Type*) [CommRing R]

/-- *Frobenius's formula*: the power-sum product of a partition {lean}`ρ` of {lean}`n` expands in
the Schur polynomials as $`p_{\rho} = \sum_{\lambda \vdash n} \chi^{\lambda}(\rho) s_{\lambda}`, the
coefficients being the column of {lean}`ρ` in the character table of $`S_n`. This holds in every
finite alphabet and over every commutative ring; the Schur polynomials of the partitions with more
parts than the alphabet has letters vanish. -/
theorem psumPart_eq_sum_spechtCharValue_smul_schurPoly (ρ : n.Partition) :
    psumPart σ R ρ = ∑ l : n.Partition, spechtCharValue l ρ • schurPoly σ R l := by
  obtain ⟨π, hπ⟩ := (partitionEquivConjClasses n ρ).exists_rep
  have hχ (l : n.Partition) : spechtCharValue l ρ = spechtChar l π :=
    spechtCharValue_eq_spechtChar l ρ hπ
  classical
  rw [psumPart_eq_sum_character_smul_msymm R hπ]
  conv_lhs =>
    enter [2, ν]
    rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, Finset.sum_smul]
  simp_rw [hχ, schurPoly_eq_sum_kostkaNumber_smul_msymm, Finset.smul_sum, ← smul_assoc,
    zsmul_eq_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- *The inverse of Frobenius's formula*: weighting the power-sum products over the cycle types by a
Specht character recovers the Schur polynomial,
$`\sum_{\pi \in S_n} \chi^{\mu}(\pi) p_{\rho(\pi)} = n! s_{\mu}`. Over a $`\mathbb{Q}`-algebra this
says that $`(1 / n!) \sum_{\pi} \chi^{\mu}(\pi) p_{\rho(\pi)}` is $`s_{\mu}`. -/
theorem sum_spechtChar_smul_psumPart (μ : n.Partition) :
    ∑ π : Perm (Fin n), spechtChar μ π • psumPart σ R π.partition =
      n.factorial • schurPoly σ R μ := by
  classical
  have hπ (π : Perm (Fin n)) :=
    ((partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk π)).symm
  simp_rw [← psumPart_eq_psumPart_partition R (hπ _), psumPart_eq_sum_character_smul_msymm R (hπ _),
    schurPoly_eq_sum_kostkaNumber_smul_msymm, Finset.smul_sum, ← smul_assoc, zsmul_eq_mul,
    nsmul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  exact sum_spechtChar_mul_char_permutationModule μ ν

end Formula

/-! ### The cycle-type formula -/

section CycleType

open Equiv MvPolynomial

variable (σ)

/-- *The cycle-type formula in every alphabet*: weighting the Schur polynomials by the character
pairings of a class function {lean}`f` of $`S_n` gives
$`(1 / n!) \sum_{\pi \in S_n} f(\pi) p_{\rho(\pi)}`. There is no condition on the number of letters;
when there are at least {lean}`n`, the left side is the Frobenius characteristic of {lean}`f`
({forward}`TauCeti.frobeniusCharacteristic_eq_sum_psumPart`). -/
theorem sum_characterPairing_smul_schurPoly (f : ClassFunction ℂ (Perm (Fin n))) :
    ∑ μ : n.Partition,
        ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) f •
          schurPoly σ ℂ μ =
      (n.factorial : ℂ)⁻¹ •
        ∑ π : Perm (Fin n), (f : Perm (Fin n) → ℂ) π • psumPart σ ℂ π.partition := by
  -- both sides are linear in `f`, and they agree on the basis of Specht characters
  let L : ClassFunction ℂ (Perm (Fin n)) →ₗ[ℂ] MvPolynomial σ ℂ :=
    (n.factorial : ℂ)⁻¹ • (Fintype.linearCombination ℂ fun π : Perm (Fin n) =>
      psumPart σ ℂ π.partition) ∘ₗ (ClassFunction ℂ (Perm (Fin n))).subtype
  have hL : (spechtCharacterBasis n).constr ℂ (schurPoly σ ℂ) = L := by
    refine (spechtCharacterBasis n).ext fun μ => ?_
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [Module.Basis.constr_basis]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, spechtCharacterBasis_apply, L,
      LinearMap.smul_apply, Fintype.linearCombination_apply, ClassFunction.ofCharacter_apply,
      FDRep.character_ρ, character_spechtModuleℂ_intCast, Int.cast_smul_eq_zsmul,
      sum_spechtChar_smul_psumPart, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hfac,
      one_smul]
  simpa only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
    spechtCharacterBasis_repr, L, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, Fintype.linearCombination_apply] using congr($hL f)

/-- *The cycle-type formula for the Frobenius characteristic*: the Frobenius characteristic of a
class function {lean}`f` of $`S_n` is $`(1 / n!) \sum_{\pi \in S_n} f(\pi) p_{\rho(\pi)}`, the
average of the power-sum products over the cycle types weighted by {lean}`f`. -/
theorem frobeniusCharacteristic_eq_sum_psumPart (h : n ≤ Fintype.card σ)
    (f : ClassFunction ℂ (Perm (Fin n))) :
    ((frobeniusCharacteristic σ n h f : symmetricHomogeneousSubmodule σ ℂ n) :
      MvPolynomial σ ℂ) =
      (n.factorial : ℂ)⁻¹ •
        ∑ π : Perm (Fin n), (f : Perm (Fin n) → ℂ) π • psumPart σ ℂ π.partition := by
  rw [frobeniusCharacteristic_apply, sum_characterPairing_smul_schurPoly]

end CycleType

/-! ### The Hall inner product -/

section HallInner

open Equiv MvPolynomial

variable {R : Type*} [CommRing R]

/-- *A power sum pairs with a Schur polynomial to a character value*:
$`\langle p_{\rho}, s_{\mu}\rangle = \chi^{\mu}(\rho)` for the Hall inner product, over every
commutative ring. This is Frobenius's formula
$`p_{\rho} = \sum_{\lambda} \chi^{\lambda}(\rho) s_{\lambda}` read in the Schur basis. It is not a
{tactic}`simp` lemma: {name}`TauCeti.hallInner_schurPolyBasis_right` already reduces the left side
to a Schur coordinate. -/
theorem hallInner_psumPart_schurPolyBasis (ρ : n.Partition)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    hallInner σ R n ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
      (schurPolyBasis σ R n μ) = spechtCharValue μ.val ρ := by
  rw [hallInner_schurPolyBasis_right]
  refine schurPolyBasis_repr_of_coe_eq_sum (c := fun l => (spechtCharValue l ρ : R)) ?_ μ
  simp only [Int.cast_smul_eq_zsmul]
  exact psumPart_eq_sum_spechtCharValue_smul_schurPoly R ρ

/-- *The power sums are orthogonal for the Hall inner product*: in an alphabet of at least {lean}`n`
letters, $`\langle p_{\rho}, p_{\rho'}\rangle = z_{\rho} \delta_{\rho\rho'}`, where
$`z_{\rho} = \prod_{i} i^{m_i} m_i!` is the order of the centralizer of a permutation of cycle type
{lean}`ρ` ({name}`TauCeti.zPart`). This holds over every commutative ring: by
{name}`TauCeti.hallInner_psumPart_schurPolyBasis` it is the column orthogonality of the character
table of $`S_n`. With fewer letters the formula can fail: the family of the power sums of all
partitions of {lean}`n` is then larger than the Schur basis, so it is linearly dependent over a
nontrivial ring. -/
@[simp]
theorem hallInner_psumPart (h : n ≤ Fintype.card σ) (ρ ρ' : n.Partition) :
    hallInner σ R n ⟨psumPart σ R ρ, psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩
        ⟨psumPart σ R ρ', psumPart_mem_symmetricHomogeneousSubmodule R ρ'⟩ =
      if ρ = ρ' then (zPart ρ : R) else 0 := by
  have hcard (μ : n.Partition) : μ.parts.card ≤ Fintype.card σ := μ.card_parts_le.trans h
  rw [hallInner_apply]
  simp only [← hallInner_schurPolyBasis_right, hallInner_psumPart_schurPolyBasis]
  rw [Fintype.sum_equiv (Equiv.subtypeUnivEquiv hcard)
    (fun μ => (spechtCharValue μ.val ρ : R) * spechtCharValue μ.val ρ')
    (fun μ => (spechtCharValue μ ρ : R) * spechtCharValue μ ρ') fun _ => rfl]
  have hc := congrArg (Int.cast : ℤ → R) (symmetricCharacterTable_column_orthogonality ρ ρ')
  push_cast [symmetricCharacterTable_apply] at hc
  exact hc

/-- *The Frobenius characteristic is an isometry*: it carries the character pairing
$`\langle f, g\rangle = (1 / n!) \sum_{\pi} f(\pi) g(\pi^{-1})` of class functions of $`S_n` to the
Hall inner product of symmetric polynomials. Both forms make the bases matched by the Frobenius
characteristic orthonormal: the characters of the Specht modules and the Schur polynomials. -/
@[simp]
theorem hallInner_frobeniusCharacteristic (h : n ≤ Fintype.card σ)
    (f g : ClassFunction ℂ (Perm (Fin n))) :
    hallInner σ ℂ n (frobeniusCharacteristic σ n h f) (frobeniusCharacteristic σ n h g) =
      ClassFunction.characterPairing f g := by
  have key : (hallInner σ ℂ n).compl₁₂ (frobeniusCharacteristic σ n h).toLinearMap
      (frobeniusCharacteristic σ n h).toLinearMap = ClassFunction.characterPairing := by
    refine LinearMap.BilinForm.ext_basis (spechtCharacterBasis n) fun μ ν => ?_
    have hν := spechtCharacterBasis_repr (spechtCharacterBasis n ν) μ
    rw [← spechtCharacterBasis_apply, Module.Basis.repr_self] at hν
    rw [← hν, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, frobeniusCharacteristic,
      Module.Basis.equiv_apply, Module.Basis.equiv_apply, hallInner_schurPolyBasis,
      Finsupp.single_apply]
    exact if_congr ((partitionEquivSchurIndex σ n h).injective.eq_iff) rfl rfl
  exact congr($key f g)

end HallInner

end TauCeti
