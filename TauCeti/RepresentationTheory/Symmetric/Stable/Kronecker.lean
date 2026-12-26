/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic
public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Kronecker
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetry of the internal product, its unit and the Kronecker coefficients

This file continues {module}`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Kronecker` with the
properties of the internal product $`f * g` ({name}`TauCeti.SymmetricFunction.internalMul`) that
rest on the orthogonality of the power sums,
$`\langle p_{\mu}, p_{\nu}\rangle = \delta_{\mu\nu} z_{\mu}`, which comes from the character table
of the symmetric group.

The power sums are group-like for the internal coproduct, so over a $`\mathbb{Q}`-algebra, where
they form a basis, the power-sum products are orthogonal idempotents up to scalars, so that
$`\langle f * g, h\rangle` is symmetric in its three arguments. This passes to $`\mathbb{Z}`, since
changing the coefficients along the injection $`\mathbb{Z} \to \mathbb{Q}` is injective, and then to
every commutative ring $`R`, along $`\mathbb{Z} \to R`, since the Schur functions are defined over
$`\mathbb{Z}`. Rotating the pairing then evaluates the internal product directly over every
commutative ring: $`p_{\mu} * p_{\nu} = \delta_{\mu\nu} z_{\mu} p_{\mu}`, since
$`\delta(p_{\nu}) = p_{\nu} \otimes p_{\nu}`; $`h_n` is the unit of the internal product on
$`\Lambda^n`, since $`\delta(h_n)` is the Cauchy element; and $`e_n * f = \omega f` on $`\Lambda^n`.

The Kronecker coefficients $`g(\mu, \nu, \rho) = \langle s_{\mu} * s_{\nu}, s_{\rho}\rangle`
({name}`Nat.Partition.kroneckerCoeff`) are therefore symmetric in their three arguments,
$`g(\mu, \nu, (n)) = \delta_{\mu\nu}` and $`g(\mu, \nu, (1^n)) = \delta_{\mu \nu^t}`, and they
expand the internal coproduct of a Schur function,
$`\delta(s_{\mu}) = \sum_{\nu, \rho} g(\mu, \nu, \rho) s_{\nu} \otimes s_{\rho}`.

Under the Frobenius characteristic $`ch_n`, which sends the class function of cycle type $`\mu` to
$`p_{\mu} / z_{\mu}`, the pointwise product of class functions over $`\mathbb{C}` corresponds to the
internal product, $`ch_n(f g) = ch_n(f) * ch_n(g)`: both sides expand in the power sums with
coefficients $`f(\rho) g(\rho) / z_{\rho}`, by the value of $`p_{\mu} * p_{\nu}`. For two
characters, $`f g` is the character of the inner tensor product of the representations of the
symmetric group. Since $`ch_n(\chi^{\mu}) = s_{\mu}`, the Kronecker coefficient $`g(\mu, \nu, \rho)`
is the character pairing $`\langle\chi^{\rho}, \chi^{\mu} \chi^{\nu}\rangle`, which is the
multiplicity of the complex Specht module $`S^{\rho}` in $`S^{\mu} \otimes S^{\nu}`; in particular
it is a natural number.

## Main results

* {forward}`TauCeti.SymmetricFunction.hallInner_internalMul_right`:
  $`\langle f, g * h\rangle = \langle f * g, h\rangle`.
* {forward}`TauCeti.SymmetricFunction.internalMul_of_stablePsumPart_of_stablePsumPart`:
  $`p_{\mu} * p_{\nu} = \delta_{\mu\nu} z_{\mu} p_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.internalMul_of_stableHsymm`: $`h_n * f` is the component of
  $`f` of degree $`n`; {forward}`TauCeti.SymmetricFunction.internalMul_of_stableEsymm`: $`e_n * f`
  is its image under $`\omega`.
* {forward}`Nat.Partition.kroneckerCoeff_rotate`: with {name}`Nat.Partition.kroneckerCoeff_comm`,
  the Kronecker coefficients are symmetric in their three arguments;
  {forward}`Nat.Partition.kroneckerCoeff_indiscrete`, {forward}`Nat.Partition.kroneckerCoeff_ones`:
  their values at $`(n)` and $`(1^n)`.
* {forward}`TauCeti.SymmetricFunction.internalComul_of_stableSchur`:
  $`\delta(s_{\mu}) = \sum g(\mu, \nu, \rho) s_{\nu} \otimes s_{\rho}`.
* {forward}`TauCeti.stableFrobeniusCharacteristic_mul`: $`ch_n(f g) = ch_n(f) * ch_n(g)`.
* {forward}`Nat.Partition.kroneckerCoeff_eq_characterPairing`:
  $`g(\mu, \nu, \rho) = \langle\chi^{\rho}, \chi^{\mu} \chi^{\nu}\rangle`;
  {forward}`Nat.Partition.kroneckerCoeff_eq_finrank`: $`g(\mu, \nu, \rho)` is the dimension of the
  space of intertwiners $`S^{\rho} \longrightarrow S^{\mu} \otimes S^{\nu}`,
  {forward}`Nat.Partition.kroneckerCoeff_eq_finrank_tensor_hom`: also that of the space of
  intertwiners $`S^{\mu} \otimes S^{\nu} \longrightarrow S^{\rho}`, and
  {forward}`Nat.Partition.kroneckerCoeff_nonneg`: it is nonnegative.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 7: the internal product (7.12), its value on the power sums, its comparison with the
  pointwise product of class functions, and the Kronecker coefficients; Example 7.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Exercise 2.9.4 and Remark 2.9.5.
-/

public section

open DirectSum TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- A bilinear map {lean}`β` satisfies $`\beta (f * g) h = \beta f (g * h)` once it does on a basis.
With {lean}`β` the Hall inner product this is the symmetry of $`\langle f * g, h\rangle`. -/
private theorem apply_internalMul_of_basis {T ι N : Type*} [CommRing T] [AddCommGroup N]
    [Module T N] (b : Module.Basis ι T (SymmetricFunction T))
    (β : SymmetricFunction T →ₗ[T] SymmetricFunction T →ₗ[T] N)
    (h : ∀ i j k, β (internalMul T (b i) (b j)) (b k) = β (b i) (internalMul T (b j) (b k)))
    (x y z : SymmetricFunction T) :
    β (internalMul T x y) z = β x (internalMul T y z) := by
  have h3 : (internalMul T).compr₂ β =
      ((LinearMap.llcomp T _ _ _).comp β).compl₂ (internalMul T) :=
    b.ext fun i => b.ext fun j => b.ext fun k => h i j k
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ h3 x y) z

/-- Changing the coefficients along $`\mathbb{Z} \to R` carries the integral Schur basis to the
Schur basis. -/
private theorem map_intCast_schurBasis (μ : Σ n : ℕ, n.Partition) :
    map (Int.castRingHom R) (schurBasis ℤ μ) = schurBasis R μ := by
  simp

section Rat

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Over a $`\mathbb{Q}`-algebra, $`p_{\mu} * p_{\nu} = \delta_{\mu\nu} z_{\mu} p_{\mu}`, read off
the power-sum basis. -/
private theorem internalMul_psumPartBasis (μ ν : Σ n : ℕ, n.Partition) :
    internalMul K (psumPartBasis K μ) (psumPartBasis K ν) =
      if μ = ν then (zPart μ.2 : K) • psumPartBasis K μ else 0 := by
  refine hallInner_injective ((psumPartBasis K).ext fun γ => ?_)
  have hδ : internalComul K (psumPartBasis K γ) = psumPartBasis K γ ⊗ₜ psumPartBasis K γ := by
    simp
  rw [hallInner_internalMul, hδ, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_psumPartBasis,
    hallInner_psumPartBasis]
  by_cases hμν : μ = ν
  · subst hμν
    by_cases hμγ : μ = γ
    · subst hμγ
      simp [-psumPartBasis_apply, hallInner_psumPartBasis]
    · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hμγ]
  · by_cases hνγ : ν = γ
    · subst hνγ
      simp [hμν]
    · simp [hμν, hνγ]

/-- Over $`\mathbb{Q}`, $`\langle f, g * h\rangle = \langle f * g, h\rangle`, checked on the
power-sum basis. -/
private theorem hallInner_internalMul_right_rat (x y z : SymmetricFunction ℚ) :
    hallInner ℚ x (internalMul ℚ y z) = hallInner ℚ (internalMul ℚ x y) z :=
  (apply_internalMul_of_basis (psumPartBasis ℚ) (hallInner ℚ) (fun i j k => Eq.symm <| by
    rw [internalMul_psumPartBasis, internalMul_psumPartBasis]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp [-psumPartBasis_apply, hallInner_psumPartBasis]
      · simp [-psumPartBasis_apply, hallInner_psumPartBasis, hik]
    · by_cases hjk : j = k
      · subst hjk
        simp [-psumPartBasis_apply, hallInner_psumPartBasis, hij]
      · simp [hij, hjk]) x y z).symm

end Rat

/-- Over $`\mathbb{Z}`, $`\langle f, g * h\rangle = \langle f * g, h\rangle`, since changing the
coefficients along $`\mathbb{Z} \to \mathbb{Q}` is injective. -/
private theorem hallInner_internalMul_right_int (x y z : SymmetricFunction ℤ) :
    hallInner ℤ x (internalMul ℤ y z) = hallInner ℤ (internalMul ℤ x y) z :=
  (Int.castRingHom ℚ).injective_int <| by
    simp only [← hallInner_map, map_internalMul, hallInner_internalMul_right_rat]

/-- *The pairing $`\langle f * g, h\rangle` is symmetric in its three arguments*:
$`\langle f, g * h\rangle = \langle f * g, h\rangle`, which with the commutativity of $`*` and of
the Hall inner product gives every permutation. -/
theorem hallInner_internalMul_right (x y z : SymmetricFunction R) :
    hallInner R x (internalMul R y z) = hallInner R (internalMul R x y) z :=
  (apply_internalMul_of_basis (schurBasis R) (hallInner R) (fun i j k => by
    simpa only [← hallInner_map, map_internalMul, map_intCast_schurBasis] using
      congrArg (Int.castRingHom R) (hallInner_internalMul_right_int (schurBasis ℤ i)
        (schurBasis ℤ j) (schurBasis ℤ k)).symm) x y z).symm

/-- *The power-sum products are orthogonal idempotents up to scalars for the internal product*:
$`p_{\mu} * p_{\nu} = \delta_{\mu\nu} z_{\mu} p_{\mu}`, over every commutative ring, since
$`\delta(p_{\nu}) = p_{\nu} \otimes p_{\nu}`. Over $`\mathbb{F}_2` it gives
$`p_{(2)} * p_{(2)} = 0`, as $`z_{(2)} = 2`. -/
@[simp]
theorem internalMul_of_stablePsumPart_of_stablePsumPart {n : ℕ} (μ ν : n.Partition) :
    internalMul R (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) • of _ n (stablePsumPart R μ) else 0 := by
  refine hallInner_injective (LinearMap.ext fun z => ?_)
  rw [internalMul_comm, ← hallInner_internalMul_right, hallInner_comm, hallInner_internalMul,
    internalComul_of_stablePsumPart, LinearMap.BilinForm.tensorDistrib_tmul, hallInner_of_of,
    stableHallInner_stablePsumPart]
  split_ifs with h
  · subst h
    simp [hallInner_comm z, mul_comm]
  · simp

/-- *$`h_n` is the unit of the internal product in degree {lean}`n`*: $`h_n * f` is the homogeneous
component of $`f` of degree {lean}`n`, since $`\delta(h_n)` is the Cauchy element. -/
@[simp]
theorem internalMul_of_stableHsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableHsymm R n)) x = of _ n (x n) := by
  refine hallInner_injective (LinearMap.ext fun z => ?_)
  rw [internalMul_comm, ← hallInner_internalMul_right, internalMul_comm,
    hallInner_internalMul_right, hallInner_internalMul, internalComul_of_stableHsymm,
    stableCauchy_def, map_sum, map_sum, hallInner_of_left, stableHallInner_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.BilinForm.tensorDistrib_tmul, lof_eq_of,
    hallInner_of_stableSchur_right, hallInner_of_stableSchur_right, smul_eq_mul, mul_comm]

/-- *$`e_n * f` is $`\omega` of the component of $`f` of degree {lean}`n`.* On $`\Lambda^n`, the
internal product with $`e_n` is the involution $`\omega`. -/
@[simp]
theorem internalMul_of_stableEsymm (n : ℕ) (x : SymmetricFunction R) :
    internalMul R (of _ n (stableEsymm R n)) x = omega R (of _ n (x n)) := by
  rw [← omega_of_stableHsymm, ← omega_internalMul, internalMul_of_stableHsymm]

end SymmetricFunction

end TauCeti

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction

variable {n : ℕ}

/-- *The Kronecker coefficients are invariant under rotating their arguments*:
$`g(\mu, \nu, \rho) = g(\nu, \rho, \mu)`. With {name}`Nat.Partition.kroneckerCoeff_comm` this makes
them symmetric in all three arguments. -/
theorem kroneckerCoeff_rotate (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ = ν.kroneckerCoeff ρ μ := by
  rw [kroneckerCoeff_def, kroneckerCoeff_def, ← hallInner_internalMul_right,
    SymmetricFunction.hallInner_comm]

/-- *The Kronecker coefficients with the trivial partition*: $`g(\mu, \nu, (n))` is $`1` when
$`\mu = \nu` and $`0` otherwise, as $`h_n = s_{(n)}` is the unit of the internal product. -/
@[simp]
theorem kroneckerCoeff_indiscrete (μ ν : n.Partition) :
    μ.kroneckerCoeff ν (Nat.Partition.indiscrete n) = if μ = ν then 1 else 0 := by
  rw [kroneckerCoeff_def, stableSchur_indiscrete, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableHsymm, of_eq_same, hallInner_of_of, stableHallInner_stableSchur]

/-- *The Kronecker coefficients with the sign partition*: $`g(\mu, \nu, (1^n))` is $`1` when
$`\mu = \nu^t` and $`0` otherwise, as $`e_n = s_{(1^n)}` acts on $`\Lambda^n` by the involution
$`\omega`, which sends $`s_{\nu}` to $`s_{\nu^t}`. -/
@[simp]
theorem kroneckerCoeff_ones (μ ν : n.Partition) :
    μ.kroneckerCoeff ν (Nat.Partition.ones n) = if μ = ν.conjugate then 1 else 0 := by
  rw [kroneckerCoeff_def, stableSchur_ones, ← hallInner_internalMul_right, internalMul_comm,
    internalMul_of_stableEsymm, of_eq_same, omega_of_stableSchur, hallInner_of_of,
    stableHallInner_stableSchur]

end Nat.Partition

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *The internal coproduct of a Schur function*:
$`\delta(s_{\mu}) = \sum_{\nu, \rho} g(\mu, \nu, \rho) s_{\nu} \otimes s_{\rho}`, the sum over the
partitions $`\nu` and $`\rho` of {lean}`n`. -/
theorem internalComul_of_stableSchur {n : ℕ} (μ : n.Partition) :
    internalComul R (of _ n (stableSchur R μ)) = ∑ ν : n.Partition, ∑ ρ : n.Partition,
      (μ.kroneckerCoeff ν ρ : R) • (of _ n (stableSchur R ν) ⊗ₜ[R] of _ n (stableSchur R ρ)) := by
  refine ((schurBasis R).tensorProduct (schurBasis R)).ext_elem fun ⟨α, β⟩ => ?_
  rw [tensorProduct_schurBasis_repr, tensorProduct_schurBasis_repr]
  obtain ⟨k, α⟩ := α
  obtain ⟨l, β⟩ := β
  simp only [schurBasis_apply, map_sum, map_smul, LinearMap.BilinForm.tensorDistrib_tmul,
    smul_eq_mul]
  by_cases hk : k = n
  · subst hk
    by_cases hl : l = k
    · subst hl
      rw [← hallInner_internalMul, hallInner_internalMul_of_stableSchur,
        Nat.Partition.kroneckerCoeff_rotate, Nat.Partition.kroneckerCoeff_rotate β]
      simp [Finsupp.single_apply]
    · rw [tmul_hallInner_internalComul_eq_zero (Or.inr hl)]
      simp [hallInner_of_of_of_ne hl]
  · rw [tmul_hallInner_internalComul_eq_zero (Or.inl hk)]
    simp [hallInner_of_of_of_ne hk]

end SymmetricFunction

end TauCeti

/-! ### The internal product and the pointwise product of class functions -/

namespace TauCeti

open Equiv SymmetricFunction

variable {n : ℕ}

/-- *The internal product of two power-sum products of degree {lean}`n`*:
$`p_{\mu} * p_{\nu} = \delta_{\mu\nu} z_{\mu} p_{\mu}` in $`\Lambda^n`. -/
@[simp]
theorem stableInternalMul_stablePsumPart {R : Type*} [CommRing R] (μ ν : n.Partition) :
    stableInternalMul R n (stablePsumPart R μ) (stablePsumPart R ν) =
      if μ = ν then (zPart μ : R) • stablePsumPart R μ else 0 := by
  refine DirectSum.of_injective (β := fun k => stableSymmetricSubmodule R k) n ?_
  rw [of_stableInternalMul, internalMul_of_stablePsumPart_of_stablePsumPart]
  split_ifs <;> simp [DirectSum.of_smul]

/-- *The Frobenius characteristic carries the pointwise product of class functions to the internal
product*: $`ch_n(f g) = ch_n(f) * ch_n(g)`. For two characters, {lean}`f * g` is the character of
the inner tensor product of the representations ({name}`TauCeti.ClassFunction.ofFDRep_tensor`). -/
@[simp]
theorem stableFrobeniusCharacteristic_mul (f g : ClassFunction ℂ (Perm (Fin n))) :
    stableFrobeniusCharacteristic n (f * g) =
      stableInternalMul ℂ n (stableFrobeniusCharacteristic n f)
        (stableFrobeniusCharacteristic n g) := by
  simp only [stableFrobeniusCharacteristic_eq_sum_stablePsumPart, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, stableInternalMul_stablePsumPart, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ClassFunction.toConjClasses_mul,
    smul_smul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hz : (zPart ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
  congr 1
  field_simp

end TauCeti

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction CategoryTheory MonoidalCategory

variable {n : ℕ}

/-- *The Kronecker coefficients are character pairings*:
$`g(\mu, \nu, \rho) = \langle\chi^{\rho}, \chi^{\mu} \chi^{\nu}\rangle`, the multiplicity of the
irreducible character $`\chi^{\rho}` in the product of the characters of the complex Specht modules
$`S^{\mu}` and $`S^{\nu}`. -/
theorem kroneckerCoeff_eq_characterPairing (μ ν ρ : n.Partition) :
    (μ.kroneckerCoeff ν ρ : ℂ) =
      ClassFunction.characterPairing (ClassFunction.ofCharacter (spechtModuleℂ ρ).ρ)
        (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ *
          ClassFunction.ofCharacter (spechtModuleℂ ν).ρ) := by
  rw [← stableSchurBasis_repr_stableFrobeniusCharacteristic, stableFrobeniusCharacteristic_mul,
    stableFrobeniusCharacteristic_spechtCharacter, stableFrobeniusCharacteristic_spechtCharacter,
    ← stableHallInner_stableSchur_right, ← hallInner_of_of, of_stableInternalMul,
    hallInner_internalMul_of_stableSchur]

/-- *The Kronecker coefficients are the multiplicities of the Specht modules in the inner tensor
products of Specht modules*: $`g(\mu, \nu, \rho)` is the dimension of the space of intertwiners
$`S^{\rho} \longrightarrow S^{\mu} \otimes S^{\nu}` between complex representations of $`S_n`. -/
theorem kroneckerCoeff_eq_finrank (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ =
      Module.finrank ℂ (spechtModuleℂ ρ ⟶ spechtModuleℂ μ ⊗ spechtModuleℂ ν) := by
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine (Int.castRingHom ℂ).injective_int ?_
  rw [eq_intCast, kroneckerCoeff_eq_characterPairing, ← ClassFunction.ofFDRep_eq_ofCharacter,
    ← ClassFunction.ofFDRep_eq_ofCharacter, ← ClassFunction.ofFDRep_eq_ofCharacter,
    ← ClassFunction.ofFDRep_tensor, ClassFunction.characterPairing_symm,
    ClassFunction.characterPairing_ofFDRep_eq_finrank]
  simp

/-- *The Kronecker coefficients are nonnegative.* -/
theorem kroneckerCoeff_nonneg (μ ν ρ : n.Partition) : 0 ≤ μ.kroneckerCoeff ν ρ := by
  rw [kroneckerCoeff_eq_finrank]
  exact Int.natCast_nonneg _

/-- *The Kronecker coefficient $`g(\mu, \nu, \rho)` is the dimension of the space of
$`S_n`-equivariant maps from $`S^{\mu} \otimes S^{\nu}` to $`S^{\rho}`*, for the complex Specht
modules. -/
theorem kroneckerCoeff_eq_finrank_tensor_hom (μ ν ρ : n.Partition) :
    μ.kroneckerCoeff ν ρ =
      Module.finrank ℂ (spechtModuleℂ μ ⊗ spechtModuleℂ ν ⟶ spechtModuleℂ ρ) := by
  have : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine (Int.castRingHom ℂ).injective_int ?_
  rw [eq_intCast, kroneckerCoeff_eq_characterPairing, ← ClassFunction.ofFDRep_eq_ofCharacter,
    ← ClassFunction.ofFDRep_eq_ofCharacter, ← ClassFunction.ofFDRep_eq_ofCharacter,
    ← ClassFunction.ofFDRep_tensor, ClassFunction.characterPairing_ofFDRep_eq_finrank]
  simp

end Nat.Partition
