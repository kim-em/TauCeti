/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
public import TauCeti.NumberTheory.LFunctions.Hecke.EulerCorrection.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# Deleted Euler factors for rational ray class characters

Mapping height-one primes of $`\mathcal{O} \mathbb{Q}` to their absolute norms identifies the
support of $`\mathfrak{m}` with the prime factors
$`\operatorname{primeFactors}(\operatorname{absNorm}(\mathfrak{m}.\mathrm{finitePart}))` (that is,
{name}`Nat.primeFactors` of {name}`Ideal.absNorm` of the finite part of $`\mathfrak{m}`), expressing
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection)}`RayClassCharacter.eulerCorrection`
over $`\mathbb{Q}` in terms of {name}`Nat.primeFactors` and {name}`DirichletCharacter` values.

## Main results

* {forward}`TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection_eq_prod_primeFactors` and
  {forward (full := TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection_eq_prod_sdiff_primeFactors)}`eulerCorrection_eq_prod_sdiff_primeFactors`:
  rational deleted Euler factors in terms of prime factors of modulus norms.
* {forward}`TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection_ratDirichletEquiv_symm`,
  {forward}`TauCeti.LFunctions.PrimitiveRayClassCharacter.eulerCorrection_character_of`, and
  {forward}`TauCeti.LFunctions.PrimitiveRayClassCharacter.eulerCorrection_toPrimitiveRayClassCharacter`:
  Euler corrections for $`\operatorname{ratDirichletEquiv}(m, hm)^{-1}(\chi)` and primitive ray
  class characters over $`\mathbb{Q}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti

open GlobalNumberFields

namespace GlobalNumberFields.RayClassCharacter

variable {𝔪 : Modulus ℚ}

/-- *Over $`\mathbb{Q}`, the deleted Euler correction of {lean}`η` at {lean}`𝔫` is the product over
all prime factors of {lean}`Ideal.absNorm 𝔫.finitePart`* (primes dividing {lean}`𝔪` contribute $`1`
because {lean}`η.toDirichletCharacter` vanishes there). -/
theorem eulerCorrection_eq_prod_primeFactors (η : RayClassCharacter 𝔪) (𝔫 : Modulus ℚ) (s : ℂ) :
    η.eulerCorrection 𝔫 s = ∏ p ∈ (Ideal.absNorm 𝔫.finitePart).primeFactors,
      (1 - η.toDirichletCharacter p * (p : ℂ) ^ (-s)) := by
  rw [← image_absNorm_support_rat 𝔫,
    Finset.prod_image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn,
    eulerCorrection_eq_prod_support]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by
    rw [toMultiplicativeIdealWeight_eq_toDirichletCharacter_absNorm η 𝔭.ne_bot]

/-- *Over $`\mathbb{Q}`, the deleted Euler correction of {lean}`η` at {lean}`𝔫` is the product over
prime factors of {lean}`Ideal.absNorm 𝔫.finitePart` not dividing
{lean}`Ideal.absNorm 𝔪.finitePart`.* -/
theorem eulerCorrection_eq_prod_sdiff_primeFactors (η : RayClassCharacter 𝔪) (𝔫 : Modulus ℚ)
    (s : ℂ) :
    η.eulerCorrection 𝔫 s =
      ∏ p ∈ (Ideal.absNorm 𝔫.finitePart).primeFactors \ (Ideal.absNorm 𝔪.finitePart).primeFactors,
        (1 - η.toDirichletCharacter p * (p : ℂ) ^ (-s)) := by
  classical
  rw [eulerCorrection_def, ← image_absNorm_support_rat 𝔫, ← image_absNorm_support_rat 𝔪,
    ← Finset.image_sdiff 𝔫.support 𝔪.support Rat.HeightOneSpectrum.absNorm_asIdeal_injective,
    Finset.prod_image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ by
    rw [toMultiplicativeIdealWeight_eq_toDirichletCharacter_absNorm η 𝔭.ne_bot]

/-- For {lean}`χ : DirichletCharacter ℂ m`, the deleted Euler correction of
{lean}`(ratDirichletEquiv m hm).symm χ` at $`(n)\cdot\infty` is
{lean}`∏ p ∈ n.primeFactors \ m.primeFactors, (1 - χ p * p ^ (-s))`. -/
theorem eulerCorrection_ratDirichletEquiv_symm {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (χ : DirichletCharacter ℂ m) (s : ℂ) :
    ((ratDirichletEquiv m hm).symm χ).eulerCorrection (ratModulus n hn) s =
      ∏ p ∈ n.primeFactors \ m.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) := by
  rw [eulerCorrection_eq_prod_sdiff_primeFactors]
  refine Finset.prod_congr ?_ fun p _ ↦ by simp
  rw [absNorm_ratModulus_finitePart, absNorm_ratModulus_finitePart]

end GlobalNumberFields.RayClassCharacter

namespace LFunctions.PrimitiveRayClassCharacter

/-- Over $`\mathbb{Q}`, the deleted Euler correction from the primitive character {lean}`of η` to
{lean}`𝔪` is the product over primes dividing {lean}`Ideal.absNorm 𝔪.finitePart` and not dividing
the Dirichlet conductor of {lean}`η`. -/
theorem eulerCorrection_character_of {𝔪 : Modulus ℚ} (η : RayClassCharacter 𝔪) (s : ℂ) :
    (of η).character.eulerCorrection 𝔪 s =
      ∏ p ∈ (Ideal.absNorm 𝔪.finitePart).primeFactors \
          η.toDirichletCharacter.conductor.primeFactors,
        (1 - η.toDirichletCharacter.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  rw [RayClassCharacter.eulerCorrection_eq_prod_sdiff_primeFactors]
  refine Finset.prod_congr ?_ fun p _ ↦ by simp only [toDirichletCharacter_of_natCast]
  rw [conductor_of, ← RayClassCharacter.conductor_toDirichletCharacter]

/-- For a primitive Dirichlet bundle {lean}`ψ`,
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection)}`eulerCorrection` of
{lean}`(PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter ψ).character` evaluated at any
modulus {lean}`𝔫` of $`\mathbb{Q}` is the product of
{lean}`fun (p : ℕ) => 1 - ψ.character p * (p : ℂ) ^ (-s)` over
{lean}`fun (p : ℕ) => p ∈ (Ideal.absNorm 𝔫.finitePart).primeFactors \ (ψ.level : ℕ).primeFactors`.
When the conductor of $`\operatorname{toPrimitiveRayClassCharacter}(\psi)` divides {lean}`𝔫`, this
represents the deleted Euler factors under induction. -/
theorem eulerCorrection_toPrimitiveRayClassCharacter (ψ : PrimitiveDirichletCharacter)
    (𝔫 : Modulus ℚ) (s : ℂ) :
    (PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter ψ).character.eulerCorrection 𝔫 s =
      ∏ p ∈ (Ideal.absNorm 𝔫.finitePart).primeFactors \ (ψ.level : ℕ).primeFactors,
        (1 - ψ.character p * (p : ℂ) ^ (-s)) := by
  rw [RayClassCharacter.eulerCorrection_eq_prod_sdiff_primeFactors]
  refine Finset.prod_congr ?_ fun p _ ↦ by
    simp only [
      PrimitiveDirichletCharacter.toDirichletCharacter_toPrimitiveRayClassCharacter_natCast]
  rw [PrimitiveDirichletCharacter.absNorm_conductor_finitePart_toPrimitiveRayClassCharacter]

end LFunctions.PrimitiveRayClassCharacter

end TauCeti
