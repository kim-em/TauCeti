/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about the Eisenstein integers

Let $`K = \mathbb{Q}(\zeta_3)`, so that $`\mathcal{O} K = \mathbb{Z}[\zeta]` for a primitive cube
root of unity $`\zeta`. This file records elementary facts about $`\mathbb{Z}[\zeta]` complementing
Mathlib's file on cyclotomic fields of conductor three:

* {forward}`TauCeti.finrank_ringOfIntegers_three`: $`\mathcal{O} K` has rank $`2` over
  $`\mathbb{Z}`;
* {forward}`IsPrimitiveRoot.toInteger_sub_one_dvd_three`: $`\zeta - 1`, the prime above $`3`,
  divides $`3`;
* {forward}`IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_X_add_one`: the minimal polynomial of
  $`\zeta` over $`\mathbb{Z}` is $`X^2 + X + 1`, in any field of characteristic zero;
* {forward}`IsPrimitiveRoot.trace_toInteger_of_three`,
  {forward}`IsPrimitiveRoot.norm_toInteger_of_three`: $`\zeta` has trace $`-1` and norm $`1`;
* {forward}`IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_three`: the norm of
  $`a + b \zeta` is $`a^2 - ab + b^2`;
* {forward}`TauCeti.exists_gal_apply_eq_sq_of_three`: complex conjugation, the automorphism of
  $`\mathcal{O} K` corresponding to {lean}`(-1 : (ZMod 3)ˣ)`, squares every cube root of unity;
* {forward}`TauCeti.intCast_norm_eq_mul_of_three`, {forward}`TauCeti.apply_apply_eq_self_of_three`:
  a ring endomorphism $`\sigma` of $`\mathcal{O} K` squaring the cube roots of unity satisfies
  $`N(x) = x \sigma(x)` and is an involution.

That $`(\zeta - 1)^2` divides $`3` is the case $`p = 3` of
{name}`IsPrimitiveRoot.associated_sub_one_pow_prime`, and that every unit of $`\mathbb{Z}[\zeta]`
has norm $`1` is the case of the totally complex field $`K` of
{name (scope := "TauCeti.NumberTheory.NumberField.TotallyPositive")}`Units.norm_eq_one_of_isTotallyPositive`.
-/

public section

open NumberField Polynomial

namespace TauCeti

/-- The ring of integers of the third cyclotomic field has rank $`2` over $`\mathbb{Z}`. -/
theorem finrank_ringOfIntegers_three {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] : Module.finrank ℤ (𝓞 K) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank_ringOfIntegers 3 K, Nat.totient_prime Nat.prime_three]

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- $`\zeta - 1`, the prime above $`3`, divides $`3` in {lean}`𝓞 K`: its square is associated to
$`3` ({name}`IsPrimitiveRoot.associated_sub_one_pow_prime`). -/
theorem toInteger_sub_one_dvd_three : hζ.toInteger - 1 ∣ (3 : 𝓞 K) := by
  have hsq : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    simpa using hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_prime.dvd
  exact (dvd_pow_self _ two_ne_zero).trans hsq

/-- The minimal polynomial over $`\mathbb{Z}` of a primitive cube root of unity
$`\zeta \in \mathcal{O} K` is $`X^2 + X + 1`, for any field {lean}`K` of characteristic zero. -/
theorem minpoly_toInteger_eq_X_sq_add_X_add_one [CharZero K] :
    minpoly ℤ hζ.toInteger = X ^ 2 + X + 1 := by
  rw [← RingOfIntegers.minpoly_coe, coe_toInteger, ← cyclotomic_eq_minpoly hζ (by norm_num),
    cyclotomic_three]

/-- The trace of {lean}`ζ` over $`\mathbb{Z}` is $`-1`, read off from its minimal polynomial
$`X^2 + X + 1`. -/
@[simp]
theorem trace_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.trace ℤ (𝓞 K) hζ.toInteger = -1 := by
  have hdeg : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [← hζ.integralPowerBasis_gen, Algebra.trace_eq_matrix_trace hζ.integralPowerBasis.basis,
    Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_leftMulMatrix, integralPowerBasis_gen,
    minpoly_toInteger_eq_X_sq_add_X_add_one, nextCoeff_of_natDegree_pos (by lia), hdeg]
  simp [coeff_one]

/-- The norm of {lean}`ζ` over $`\mathbb{Z}` is $`1`, read off from its minimal polynomial
$`X^2 + X + 1`. -/
@[simp]
theorem norm_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.norm ℤ hζ.toInteger = 1 := by
  rw [← hζ.integralPowerBasis_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    integralPowerBasis_gen, integralPowerBasis_dim, minpoly_toInteger_eq_X_sq_add_X_add_one,
    Nat.totient_prime Nat.prime_three]
  simp

/-- The norm of $`a + b \zeta` in $`\mathcal{O} K = \mathbb{Z}[\zeta]` is $`a^2 - ab + b^2`. -/
@[simp]
theorem norm_intCast_add_intCast_mul_toInteger_of_three [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + b * hζ.toInteger) = a ^ 2 - a * b + b ^ 2 := by
  have : Algebra.IsQuadraticExtension ℤ (𝓞 K) := ⟨TauCeti.finrank_ringOfIntegers_three⟩
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) a, ← eq_intCast (algebraMap ℤ (𝓞 K)) b,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul, trace_toInteger_of_three,
    norm_toInteger_of_three]
  ring

end IsPrimitiveRoot

namespace TauCeti

open IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Complex conjugation of $`\mathcal{O} K = \mathbb{Z}[\zeta]`, the automorphism corresponding to
{lean}`(-1 : (ZMod 3)ˣ)`, squares every cube root of unity. -/
theorem exists_gal_apply_eq_sq_of_three :
    ∃ σ : Gal(K/ℚ), galEquivZMod 3 K σ = -1 ∧
      ∀ x : 𝓞 K, x ^ 3 = 1 →
        MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ x = x ^ 2 := by
  refine ⟨(galEquivZMod 3 K).symm (-1), MulEquiv.apply_symm_apply _ _, fun x hx ↦ ?_⟩
  -- The representative of `-1` in `ZMod 3` is `2`.
  have h2 : ((-1 : (ZMod 3)ˣ) : ZMod 3).val = 2 := by decide
  rw [MulSemiringAction.toRingEquiv_apply_apply, galEquivZMod_smul_of_pow_eq 3 K _ hx,
    MulEquiv.apply_symm_apply, h2]

variable {F : Type*} [FunLike F (𝓞 K) (𝓞 K)] [RingHomClass F (𝓞 K) (𝓞 K)] {σ : F}

/-- If {lean}`σ` squares the cube roots of unity of $`\mathcal{O} K = \mathbb{Z}[\zeta]`, then the
norm of {lean}`x` is $`x \sigma(x)`. -/
theorem intCast_norm_eq_mul_of_three (hσ : ∀ x : 𝓞 K, x ^ 3 = 1 → σ x = x ^ 2) (x : 𝓞 K) :
    (Algebra.norm ℤ x : 𝓞 K) = x * σ x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hω : hζ.toInteger ^ 2 = -hζ.toInteger - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  simp only [map_add, map_mul, map_intCast, hσ _ hζ.toInteger_cube_eq_one]
  push_cast
  linear_combination (-(a : 𝓞 K) * b) * hω - (b : 𝓞 K) ^ 2 * hζ.toInteger_cube_eq_one

/-- Any ring-homomorphism-like map {lean}`σ` of $`\mathcal{O} K = \mathbb{Z}[\zeta]` that squares
the cube roots of unity is an involution. -/
theorem apply_apply_eq_self_of_three (hσ : ∀ x : 𝓞 K, x ^ 3 = 1 → σ x = x ^ 2) (x : 𝓞 K) :
    σ (σ x) = x := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  simp only [map_add, map_mul, map_intCast, map_pow, hσ _ hζ.toInteger_cube_eq_one]
  linear_combination (b : 𝓞 K) * hζ.toInteger * hζ.toInteger_cube_eq_one

end TauCeti
