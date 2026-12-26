/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.PowerSum
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schur-Weyl decomposition of the character of a tensor power

The symmetric group $`S_d` and the general linear group $`\operatorname{GL}(n, k)` act on the tensor
power $`(k^n)^{\otimes d}` with commuting actions, and Schur-Weyl duality decomposes it under their
product as

$`(k^n)^{\otimes d} \cong \bigoplus_{\mu \vdash d} S^{\mu} \otimes \mathbb{S}^{\mu}(k^n)`,

with $`S^{\mu}` the Specht module and $`\mathbb{S}^{\mu}(k^n)` the Weyl module. This file proves the
shadow of that decomposition on characters of $`\operatorname{GL}(n, k)`, over a field $`k` of
characteristic zero: for every $`g \in \operatorname{GL} n k`,

$`\operatorname{char}(k^n)^{\otimes d}(g) = \sum_{\mu \vdash d} f^{\mu} \cdot \operatorname{char} \mathbb{S}^{\mu}(k^n)(g)`,

where $`f^{\mu} = \dim S^{\mu}`, and at $`g = 1` the dimension count
$`n^d = \sum_{\mu \vdash d} f^{\mu} \cdot \dim \mathbb{S}^{\mu}(k^n)`. Only the partitions with at
most $`n` parts contribute, the other Weyl modules being zero
({name}`TauCeti.weylModuleOfShape_eq_bot_iff`).

The route is through the Specht characters $`\chi^{\mu}`. The character of the Weyl module
$`\mathbb{S}_t(k^n) = c_t \cdot (k^n)^{\otimes d}` of a $`\mu`-tableau $`t` is $`f^{\mu} / d!` times
the pairing of the coefficients of the Young symmetrizer $`c_t` with the class function
$`\sigma \mapsto tr(\sigma \circ g^{\otimes d})` of $`S_d`
({name}`TauCeti.YoungTableau.char_weylRep_eq_sum`), and pairing $`c_t` with a class function is
pairing $`\chi^{\mu}` with it up to the factor $`f^{\mu}`
({name}`TauCeti.YoungTableau.sum_char_spechtSubrepresentation_smul`). So

$`\operatorname{char} \mathbb{S}^{\mu}(k^n) (g) = (1 / d!) \cdot \sum_{\sigma \in S_d} \chi^{\mu}(\sigma) \cdot tr(\sigma \circ g^{\otimes d})`,

which on the diagonal torus is the Frobenius-characteristic expression
$`(1 / d!) \cdot \sum_{\sigma} \chi^{\mu}(\sigma) \cdot p_{\rho(\sigma)}(x)` in the power sums.
Summing against the degrees $`f^{\mu}`, column orthogonality against the identity class
({name}`TauCeti.sum_finrank_spechtModule_mul_spechtChar`) leaves only $`\sigma = 1`, whose term is
the character of the tensor power.

That the character of $`\mathbb{S}^{\mu}(k^n)` on the torus is the Schur polynomial $`s_{\mu}` is
the identity $`(1 / d!) \cdot \sum_{\sigma} \chi^{\mu}(\sigma) \cdot p_{\rho(\sigma)} = s_{\mu}` of
Frobenius
({name (scope := "TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic")}`TauCeti.sum_spechtChar_smul_psumPart`);
the conclusion is drawn in
{module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character`
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character")}`TauCeti.char_weylRepOfShape_ofPartition_diagonal`).

## Main results

* {forward}`TauCeti.YoungTableau.char_weylRep_eq_sum_character`: the character of the Weyl module of
  a tableau as the pairing of the Specht character with traces on the tensor power.
* {forward}`TauCeti.char_weylRepOfShape_ofPartition_eq_sum_spechtChar`: the same for the Weyl module
  of a partition, with the integer character $`\chi^{\mu}` of $`S_d`.
* {forward}`TauCeti.char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar`: *the character of
  $`\mathbb{S}^{\mu}(k^n)` on the diagonal torus is
  $`(1 / d!) \cdot \sum_{\sigma} \chi^{\mu}(\sigma) \cdot p_{\rho(\sigma)}`*.
* {forward}`TauCeti.sum_finrank_spechtModule_mul_char_weylRepOfShape_ofPartition`: *the character of
  $`(k^n)^{\otimes d}` is
  $`\sum_{\mu \vdash d} f^{\mu} \cdot \operatorname{char} \mathbb{S}^{\mu}(k^n)`*.
* {forward}`TauCeti.char_weylFDRepOfShape_ofPartition_eq_sum_spechtChar`,
  {forward}`TauCeti.char_weylFDRepOfShape_ofPartition_diagonal_eq_sum_spechtChar` and
  {forward}`TauCeti.sum_finrank_spechtModule_mul_char_weylFDRepOfShape_ofPartition`: the bundled
  forms of the last three, for {name}`TauCeti.weylFDRepOfShape` and
  {name}`TauCeti.tensorPowerFDRep`.
* {forward}`TauCeti.sum_finrank_spechtModule_mul_finrank_weylModuleOfShape`:
  *$`\sum_{\mu \vdash d} f^{\mu} \cdot \dim \mathbb{S}^{\mu}(k^n) = n^d`*.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, §6.1.
* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7.
-/

public section

open Module MvPolynomial

universe u

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

namespace YoungTableau

variable {μ : YoungDiagram}

/-- *The character of a Weyl module through the Specht character.* For a {lean}`μ`-tableau {lean}`t`
with $`d` cells and $`g \in \operatorname{GL} n k`,

$`\operatorname{char} \mathbb{S}_t(k^n) (g) = (1 / d!) \cdot \sum_{\sigma \in S_d} \chi^{\mu}(\sigma) \cdot tr(\sigma \circ g^{\otimes d})`,

where $`\chi^{\mu}` is the character of the Specht module $`S^{\mu}`. -/
theorem char_weylRep_eq_sum_character (t : YoungTableau μ) (g : GL (Fin n) k) :
    Representation.character (V := (weylModule k n t).toSubmodule) (weylRep k n t) g =
      (μ.card.factorial : k)⁻¹ *
        ∑ σ, (spechtSubrepresentation (R := ℚ) μ).toRepresentation.character σ •
          LinearMap.trace k _ (permTensorAction k n μ.card σ * tensorPowerRep k n μ.card g) := by
  rw [sum_char_spechtSubrepresentation_smul t _
      fun σ τ => trace_permTensorAction_conj_mul_tensorPowerRep σ τ g,
    char_weylRep_eq_sum]
  simp_rw [youngSymmetrizerOver_coeff, ← smul_eq_mul (algebraMap ℚ k _), algebraMap_smul]
  rw [← algebraMap_smul k, smul_eq_mul, map_natCast,
    finrank_spechtIdeal_eq_spechtSubrepresentation]
  ring

end YoungTableau

/-- Transporting the symmetric group along {lean}`Fin m ≃ Fin d` does not change the normalized
pairing of a function on $`S_m` with the traces on the tensor power. -/
private theorem factorial_inv_mul_sum_permCongr {m d : ℕ} (h : m = d)
    (χ : Equiv.Perm (Fin m) → ℚ) (g : GL (Fin n) k) :
    (m.factorial : k)⁻¹ * ∑ σ, χ σ •
        LinearMap.trace k _ (permTensorAction k n m σ * tensorPowerRep k n m g) =
      (d.factorial : k)⁻¹ * ∑ σ : Equiv.Perm (Fin d), χ ((finCongr h.symm).permCongr σ) •
        LinearMap.trace k _ (permTensorAction k n d σ * tensorPowerRep k n d g) := by
  subst h
  simp only [finCongr_refl, Equiv.permCongr_def, Equiv.refl_symm, Equiv.refl_trans,
    Equiv.trans_refl]

/-- *The character of the Weyl module of a partition through the Specht character.* For a
partition {lean}`μ` of {lean}`d` and $`g \in \operatorname{GL} n k`,

$`\operatorname{char} \mathbb{S}^{\mu}(k^n) (g) = (1 / d!) \cdot \sum_{\sigma \in S_d} \chi^{\mu}(\sigma) \cdot tr(\sigma \circ g^{\otimes d})`.
-/
theorem char_weylRepOfShape_ofPartition_eq_sum_spechtChar {d : ℕ} (μ : d.Partition)
    (g : GL (Fin n) k) :
    Representation.character (V := (weylModuleOfShape k n (ofPartition μ)).toSubmodule)
        (weylRepOfShape k n (ofPartition μ)) g =
      (d.factorial : k)⁻¹ * ∑ σ : Equiv.Perm (Fin d), spechtChar μ σ •
        LinearMap.trace k _ (permTensorAction k n d σ * tensorPowerRep k n d g) := by
  let t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  rw [← Representation.char_iso (V := (YoungTableau.weylModule k n t).toSubmodule)
      (W := (weylModuleOfShape k n (ofPartition μ)).toSubmodule)
      (YoungTableau.weylRepEquivOfShape k n t),
    YoungTableau.char_weylRep_eq_sum_character,
    factorial_inv_mul_sum_permCongr (card_ofPartition μ)]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ, spechtChar_cast, character_spechtModule_apply]

/-- *The character of the bundled Weyl module of a partition through the Specht character*: the
{name}`FDRep` form of {name}`TauCeti.char_weylRepOfShape_ofPartition_eq_sum_spechtChar`. -/
theorem char_weylFDRepOfShape_ofPartition_eq_sum_spechtChar {d : ℕ} (μ : d.Partition)
    (g : GL (Fin n) k) :
    (weylFDRepOfShape k n (ofPartition μ)).character g =
      (d.factorial : k)⁻¹ * ∑ σ : Equiv.Perm (Fin d), spechtChar μ σ •
        LinearMap.trace k _ (permTensorAction k n d σ * tensorPowerRep k n d g) :=
  char_weylRepOfShape_ofPartition_eq_sum_spechtChar μ g

/-- *The character of the Weyl module of a partition on the diagonal torus* is the
Frobenius-characteristic expression in the power sums: for a partition {lean}`μ` of {lean}`d`,

$`\operatorname{char} \mathbb{S}^{\mu}(k^n)(\operatorname{diag}(x)) = (1 / d!) \cdot \sum_{\sigma \in S_d} \chi^{\mu}(\sigma) \cdot p_{\rho(\sigma)}(x)`,

where $`\rho(\sigma)` is the cycle type of $`\sigma`. -/
theorem char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar {d : ℕ} (μ : d.Partition)
    (x : Fin n → kˣ) :
    Representation.character (V := (weylModuleOfShape k n (ofPartition μ)).toSubmodule)
        (weylRepOfShape k n (ofPartition μ)) (Matrix.GeneralLinearGroup.diagonal x) =
      (d.factorial : k)⁻¹ * eval (fun i => (x i : k))
        (∑ σ : Equiv.Perm (Fin d), spechtChar μ σ • psumPart (Fin n) k σ.partition) := by
  simp_rw [char_weylRepOfShape_ofPartition_eq_sum_spechtChar,
    trace_permTensorAction_mul_tensorPowerRep_diagGL, map_sum, map_zsmul]

/-- *The character of the bundled Weyl module of a partition on the diagonal torus* is the
Frobenius-characteristic expression in the power sums: the {name}`FDRep` form of
{name}`TauCeti.char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar`. -/
theorem char_weylFDRepOfShape_ofPartition_diagonal_eq_sum_spechtChar {d : ℕ} (μ : d.Partition)
    (x : Fin n → kˣ) :
    (weylFDRepOfShape k n (ofPartition μ)).character (Matrix.GeneralLinearGroup.diagonal x) =
      (d.factorial : k)⁻¹ * eval (fun i => (x i : k))
        (∑ σ : Equiv.Perm (Fin d), spechtChar μ σ • psumPart (Fin n) k σ.partition) :=
  char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar μ x

/-- *The Schur-Weyl decomposition of the character of a tensor power.* For every
$`g \in \operatorname{GL} n k`, the character of $`(k^n)^{\otimes d}` at {lean}`g` is the sum over
the partitions $`\mu` of {lean}`d` of the characters of the Weyl modules $`\mathbb{S}^{\mu}(k^n)` at
{lean}`g`, each weighted by the dimension $`f^{\mu}` of the Specht module $`S^{\mu}`. -/
theorem sum_finrank_spechtModule_mul_char_weylRepOfShape_ofPartition (d : ℕ) (g : GL (Fin n) k) :
    ∑ μ : d.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : k) *
        Representation.character (V := (weylModuleOfShape k n (ofPartition μ)).toSubmodule)
          (weylRepOfShape k n (ofPartition μ)) g =
      (tensorPowerRep k n d).character g := by
  have hd : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  set T := fun σ : Equiv.Perm (Fin d) =>
    LinearMap.trace k _ (permTensorAction k n d σ * tensorPowerRep k n d g)
  simp_rw [char_weylRepOfShape_ofPartition_eq_sum_spechtChar]
  calc ∑ μ : d.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : k) *
        ((d.factorial : k)⁻¹ * ∑ σ, spechtChar μ σ • T σ)
      _ = (d.factorial : k)⁻¹ *
          ∑ σ, (∑ μ : d.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : ℤ) * spechtChar μ σ) •
            T σ := by
        simp_rw [Finset.sum_smul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
        ring
      _ = (tensorPowerRep k n d).character g := by
        -- column orthogonality leaves only the identity permutation
        simp_rw [sum_finrank_spechtModule_mul_spechtChar (R := ℚ), ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, T, map_one, one_mul, zsmul_eq_mul,
          Int.cast_natCast, inv_mul_cancel_left₀ hd, Representation.character]

/-- *The Schur-Weyl decomposition of the character of the bundled tensor power*: the {name}`FDRep`
form of {name}`TauCeti.sum_finrank_spechtModule_mul_char_weylRepOfShape_ofPartition`. -/
theorem sum_finrank_spechtModule_mul_char_weylFDRepOfShape_ofPartition (d : ℕ) (g : GL (Fin n) k) :
    ∑ μ : d.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : k) *
        (weylFDRepOfShape k n (ofPartition μ)).character g =
      (tensorPowerFDRep k n d).character g :=
  sum_finrank_spechtModule_mul_char_weylRepOfShape_ofPartition d g

variable (k) in
/-- *The Schur-Weyl dimension count*:
$`\sum_{\mu \vdash d} f^{\mu} \cdot \dim \mathbb{S}^{\mu}(k^n) = n^d`, where $`f^{\mu}` is the
dimension of the Specht module $`S^{\mu}`. -/
theorem sum_finrank_spechtModule_mul_finrank_weylModuleOfShape (n d : ℕ) :
    ∑ μ : d.Partition, finrank ℚ (spechtModule (R := ℚ) μ) *
        finrank k (weylModuleOfShape k n (ofPartition μ)).toSubmodule = n ^ d := by
  have h := sum_finrank_spechtModule_mul_char_weylFDRepOfShape_ofPartition (k := k) (n := n) d 1
  simp only [FDRep.char_one] at h
  rw [← finrank_tensorPower (R := k)]
  exact Nat.cast_injective (R := k) (by push_cast; exact h)

end TauCeti
