/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Multiplicity
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.LinearAlgebra.Matrix.Cholesky.Unitriangular
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
import scripts.DocRoles

set_option doc.verso true

/-!
# Young's rule

Over $`\mathbb{Q}`, the Young permutation module $`M^{\nu}` of a partition $`\nu` of $`n`, the
permutation representation of $`S_n` on the $`\nu`-tabloids, decomposes into Specht modules
according to the Kostka numbers: the multiplicity of $`S^{\lambda}` in $`M^{\nu}` is the number
$`K_{\lambda\nu}` of semistandard tableaux of shape $`\lambda` and content $`\nu`. This is *Young's
rule* ({forward}`TauCeti.spechtMultiplicity_eq_kostkaNumber`).

The character identities hold over every commutative ring, with $`\psi^{\nu}` the character of
$`M^{\nu}` over that ring and $`\chi^{\lambda}` the ordinary integer Specht character cast into it:

* {forward}`TauCeti.sum_spechtChar_mul_char_permutationModule`:
  $`\sum_{\pi} \chi^{\lambda}(\pi) \psi^{\nu}(\pi) = n! K_{\lambda\nu}`;
* {forward}`TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`:
  $`\psi^{\nu} = \sum_{\lambda} K_{\lambda\nu} \chi^{\lambda}`.

## The argument

Over $`\mathbb{Q}`, write $`m_{\lambda\nu} = \langle\chi^{\lambda}, \psi^{\nu}\rangle` for the
multiplicities. Both $`m` and $`K` are unitriangular for the dominance order: $`K_{\lambda\nu}`
vanishes unless $`\lambda` dominates $`\nu` and $`K_{\nu\nu} = 1`
({name}`TauCeti.kostkaNumber_eq_zero_of_not_dominates`, {name}`TauCeti.kostkaNumber_self`), and the
same holds for $`m` ({name}`TauCeti.spechtMultiplicity_eq_zero_of_not_dominates`,
{name}`TauCeti.spechtMultiplicity_self`). They also have the same Gram matrix. Expanding
$`\psi^{\nu}` and $`\psi^{\xi}` in the Specht characters ({name}`TauCeti.eq_sum_spechtChar`) gives
$`\sum_{\lambda} m_{\lambda\nu} m_{\lambda\xi} = \langle\psi^{\nu}, \psi^{\xi}\rangle`. On the other
side, $`\sum_{\pi} \psi^{\nu}(\pi) p_{\rho(\pi)} = n! h_{\nu}`
({name}`TauCeti.sum_card_fixedPoints_smul_psumPart_partition`), whose coefficient at the monomial of
$`\xi` is $`n! \langle\psi^{\nu}, \psi^{\xi}\rangle` on the left and, by
$`h_{\nu} = \sum_{\mu} K_{\mu\nu} s_{\mu}`, $`n! \sum_{\mu} K_{\mu\nu} K_{\mu\xi}` on the right
({forward}`TauCeti.sum_char_permutationModule_mul_char_permutationModule`). A unitriangular matrix
is determined by its Gram matrix ({name}`Matrix.transpose_mul_self_inj`), so $`m = K`.

The permutation character counts fixed tabloids ({name}`TauCeti.char_permutationModule`), so the
expansion of $`\psi^{\nu}` descends to $`\mathbb{Z}` and hence holds over any commutative ring.
Integral row orthogonality ({name}`TauCeti.sum_perm_spechtChar_mul_spechtChar`) then gives the
unnormalized pairing without dividing by $`n!`.

## Main results

* {forward}`TauCeti.sum_char_permutationModule_mul_char_permutationModule`:
  *$`\sum_{\pi} \psi^{\nu}(\pi) \psi^{\xi}(\pi)` is $`n! \sum_{\mu} K_{\mu\nu} K_{\mu\xi}`*.
* {forward}`TauCeti.sum_spechtChar_shapePartition_mul_char_permutationModule`: the unnormalized
  pairing of a diagram's Specht character with a permutation character is $`n!` times the Specht
  multiplicity.
* {forward}`TauCeti.sum_spechtChar_mul_char_permutationModule`:
  *$`\sum_{\pi} \chi^{\lambda}(\pi) \psi^{\nu}(\pi) = n! K_{\lambda\nu}`*.
* {forward}`TauCeti.spechtMultiplicity_eq_kostkaNumber`: *Young's rule*, the Specht multiplicity in
  a Young permutation module is a Kostka number.
* {forward}`TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`:
  *$`\psi^{\nu} = \sum_{\lambda} K_{\lambda\nu} \chi^{\lambda}`*.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 14.
* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Sections 6 and 7.
* B. E. Sagan, _The Symmetric Group_, 2nd ed. (2001), Section 2.11.
-/

public section

namespace TauCeti

open Equiv MvPolynomial

variable {n : ℕ}

/-- *The inner product of two permutation characters*:
$`\sum_{\pi} \psi^{\nu}(\pi) \psi^{\xi}(\pi) = n! \sum_{\mu} K_{\mu\nu} K_{\mu\xi}`. Both sides are
the coefficient of the monomial of {lean}`ξ` in
$`\sum_{\pi} \psi^{\nu}(\pi) p_{\rho(\pi)} = n! h_{\nu}`, read on the left through the monomial
expansion of the power sums and on the right through the Schur expansion
$`h_{\nu} = \sum_{\mu} K_{\mu\nu} s_{\mu}`. -/
theorem sum_char_permutationModule_mul_char_permutationModule (ν ξ : n.Partition) :
    ∑ π : Perm (Fin n),
        (permutationModule (R := ℚ) ν).ρ.character π * (permutationModule (R := ℚ)
          ξ).ρ.character π =
      n.factorial * ∑ μ : n.Partition, (kostkaNumber μ ν * kostkaNumber μ ξ : ℚ) := by
  -- a partition of `n` has at most `n` parts, so `n` letters record its sorted monomial
  have hξ : ξ.parts.card ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact ξ.card_parts_le
  have key := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff (partWeight (Fin n) ξ))
    (sum_card_fixedPoints_smul_psumPart_partition (σ := Fin n) ℚ ν)
  simp only [← Nat.cast_smul_eq_nsmul ℚ, coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, coeff_partWeight_psumPart_partition ℚ _ ξ hξ,
    coeff_hsymmPart_partWeight ν ξ (by rwa [YoungDiagram.colLen_zero_ofPartition])] at key
  rw [← key]
  exact Finset.sum_congr rfl fun π _ => by rw [char_permutationModule, char_permutationModule]

/-- *The pairing of a Specht character with a permutation character is the Specht multiplicity*: for
a Young diagram {lean}`D` and a partition {lean}`μ` of its size,
$`\sum_{\pi} \chi^{D}(\pi) \psi^{\mu}(\pi) = |D|! \cdot m`, where
{forward_lean}`m = TauCeti.spechtMultiplicity D μ` is the dimension of the space of intertwiners
from the Specht module of {lean}`D` to $`M^{\mu}`. -/
theorem sum_spechtChar_shapePartition_mul_char_permutationModule (D : YoungDiagram)
    (μ : D.card.Partition) :
    ∑ π, (spechtChar (shapePartition D) π : ℚ) * (permutationModule (R := ℚ) μ).ρ.character π =
      D.card.factorial * spechtMultiplicity D μ := by
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (spechtSubrepresentation (R := ℚ) D).toRepresentation (permutationModule (R := ℚ) μ).ρ
  rw [← spechtMultiplicity_def, Nat.card_perm, Nat.card_fin] at h
  have hfac : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← h, mul_inv_cancel_left₀ hfac]
  -- a permutation is conjugate to its inverse, so the Specht character does not see the inverse
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_comm, ← spechtChar_shapePartition, spechtChar_eq_of_isConj _
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv π).symm)]

/-- The pairing of $`\chi^{\lambda}` with $`\psi^{\nu}` vanishes unless $`\lambda` dominates
{lean}`ν`: this is the vanishing of the Specht multiplicity outside the dominance cone. -/
private theorem sum_spechtChar_mul_char_permutationModule_eq_zero {l ν : n.Partition}
    (h : ¬l.Dominates ν) :
    ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ) ν).ρ.character π = 0 := by
  obtain ⟨D, hc, rfl⟩ : ∃ (D : YoungDiagram) (hc : D.card = n), D.toPartition hc = l :=
    ⟨_, _, YoungDiagram.toPartition_ofPartition (p := l)⟩
  subst hc
  rw [toPartition_eq_shapePartition] at h ⊢
  rw [sum_spechtChar_shapePartition_mul_char_permutationModule,
    spechtMultiplicity_eq_zero_of_not_dominates ν h, Nat.cast_zero, mul_zero]

/-- The pairing of $`\chi^{\lambda}` with $`\psi^{\lambda}` is $`1`, up to the factor $`n!`: this is
the diagonal Specht multiplicity. -/
private theorem sum_spechtChar_mul_char_permutationModule_self (l : n.Partition) :
    ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ) l).ρ.character π = n.factorial := by
  obtain ⟨D, hc, rfl⟩ : ∃ (D : YoungDiagram) (hc : D.card = n), D.toPartition hc = l :=
    ⟨_, _, YoungDiagram.toPartition_ofPartition (p := l)⟩
  subst hc
  rw [toPartition_eq_shapePartition, sum_spechtChar_shapePartition_mul_char_permutationModule,
    spechtMultiplicity_self, Nat.cast_one, mul_one]

open scoped DominanceOrder in
/-- The coefficient of $`\chi^{\lambda}` in the rational character expansion of $`\psi^{\nu}` is
$`K_{\lambda\nu}`. -/
private theorem inv_factorial_mul_sum_char_permutationModule_mul_spechtChar (l ν : n.Partition) :
    (n.factorial : ℚ)⁻¹ * ∑ π, (permutationModule (R := ℚ) ν).ρ.character π * spechtChar l π =
      kostkaNumber l ν := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  -- the matrix of multiplicities `m_{λν} = ⟨χ^λ, ψ^ν⟩` and the Kostka matrix
  let U : Matrix n.Partition n.Partition ℚ := Matrix.of fun l ν =>
    (n.factorial : ℚ)⁻¹ * ∑ π, (permutationModule (R := ℚ) ν).ρ.character π * spechtChar l π
  let V : Matrix n.Partition n.Partition ℚ := Matrix.of fun l ν => (kostkaNumber l ν : ℚ)
  have hU : ∀ l ν : n.Partition, ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ)
    ν).ρ.character π =
      n.factorial * U l ν := fun l ν => by
    simp only [U, Matrix.of_apply, mul_inv_cancel_left₀ hfac, mul_comm]
  have hUV : U = V := by
    refine (Matrix.transpose_mul_self_inj (fun l ν h => ?_) (fun l ν h => ?_) (fun l => ?_)
      (fun l => ?_)).1 ?_
    · rw [DominanceOrder.partition_le_iff]
      by_contra hd
      exact h (by rw [← mul_right_inj' hfac, ← hU, mul_zero,
        sum_spechtChar_mul_char_permutationModule_eq_zero hd])
    · rw [DominanceOrder.partition_le_iff]
      by_contra hd
      exact h (by simp [V, kostkaNumber_eq_zero_of_not_dominates hd])
    · rw [← mul_right_inj' hfac, ← hU, sum_spechtChar_mul_char_permutationModule_self, mul_one]
    · simp [V, kostkaNumber_self]
    · -- the Gram matrices agree: both are `⟨ψ^ν, ψ^ξ⟩`
      ext ν ξ
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hE : ∀ π, ∑ l, U l ν * spechtChar l π = (permutationModule (R := ℚ) ν).ρ.character π :=
        fun π => by
          have h := eq_sum_spechtChar (ClassFunction.ofCharacter (permutationModule (R := ℚ) ν).ρ) π
          simp only [ClassFunction.ofCharacter_apply] at h
          exact h.symm
      have hL : ∑ l, U l ν * U l ξ = (n.factorial : ℚ)⁻¹ * ∑ π,
          (permutationModule (R := ℚ) ν).ρ.character π * (permutationModule (R := ℚ)
            ξ).ρ.character π := by
        have hUξ : ∀ l, U l ξ = (n.factorial : ℚ)⁻¹ *
            ∑ π, (permutationModule (R := ℚ) ξ).ρ.character π * spechtChar l π := fun l => rfl
        simp_rw [hUξ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← hE π, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hL, sum_char_permutationModule_mul_char_permutationModule, inv_mul_cancel_left₀ hfac]
      rfl
  exact congr($hUV l ν)

/-- *Young's rule*: the multiplicity of the Specht module $`S^{\lambda}` in the Young permutation
module $`M^{\mu}` over $`\mathbb{Q}`, the dimension of the space of intertwiners
{name}`TauCeti.spechtMultiplicity` λ μ, is the Kostka number $`K_{\lambda\mu}`, the number of
semistandard tableaux of shape $`\lambda` and content {lean}`μ`. -/
theorem spechtMultiplicity_eq_kostkaNumber (lam : YoungDiagram) (μ : lam.card.Partition) :
    spechtMultiplicity lam μ = kostkaNumber (shapePartition lam) μ := by
  have h := inv_factorial_mul_sum_char_permutationModule_mul_spechtChar (shapePartition lam) μ
  rw [Finset.sum_congr rfl fun π _ => mul_comm _ _,
    sum_spechtChar_shapePartition_mul_char_permutationModule,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr lam.card.factorial_ne_zero)] at h
  exact_mod_cast h

variable {R : Type*} [CommRing R]

/-- *Young's rule, on characters*: over any commutative ring the permutation character of $`M^{\nu}`
is $`\psi^{\nu} = \sum_{\lambda} K_{\lambda\nu} \chi^{\lambda}`, with the ordinary integer
characters $`\chi^{\lambda}` cast into {lean}`R`. -/
theorem char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar (ν : n.Partition)
    (σ : Perm (Fin n)) :
    (permutationModule (R := R) ν).ρ.character σ =
      ∑ l : n.Partition, (kostkaNumber l ν : R) * spechtChar l σ := by
  have h : (permutationModule (R := ℚ) ν).ρ.character σ =
      ∑ l : n.Partition, (kostkaNumber l ν : ℚ) * spechtChar l σ := by
    have hχ := eq_sum_spechtChar (ClassFunction.ofCharacter (permutationModule (R := ℚ) ν).ρ) σ
    simp only [ClassFunction.ofCharacter_apply] at hχ
    rw [hχ]
    exact Finset.sum_congr rfl fun l _ => by
      rw [inv_factorial_mul_sum_char_permutationModule_mul_spechtChar]
  rw [char_permutationModule] at h ⊢
  norm_cast at h
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using congrArg (Int.cast : ℤ → R) h

/-- *Young's rule, as an unnormalized character pairing*:
$`\sum_{\pi} \chi^{\lambda}(\pi) \psi^{\nu}(\pi) = n! K_{\lambda\nu}`. This identity holds even when
$`n!` vanishes in {lean}`R`. -/
theorem sum_spechtChar_mul_char_permutationModule (l ν : n.Partition) :
    ∑ π, (spechtChar l π : R) * (permutationModule (R := R) ν).ρ.character π =
      (n.factorial : R) * kostkaNumber l ν := by
  have horth (μ : n.Partition) := congrArg (Int.cast : ℤ → R)
    (sum_perm_spechtChar_mul_spechtChar l μ)
  push_cast at horth
  conv_lhs =>
    enter [2, π]
    rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, Finset.mul_sum]
    enter [2, μ]
    rw [mul_left_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, horth, mul_ite, mul_zero]
  simp [mul_comm]

end TauCeti
