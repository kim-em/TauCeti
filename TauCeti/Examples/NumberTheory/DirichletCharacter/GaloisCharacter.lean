/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter

set_option doc.verso true

/-!
# The Galois character of the Dirichlet character of conductor $`4`

The character $`\chi_4` of $`(\mathbb{Z}/4)^x` (Mathlib's {name}`ZMod.χ₄`) read as a character of
$`G_{\mathbb{Q}}` through {name}`DirichletCharacter.toGalois` sends an arithmetic Frobenius at a
prime $`p \equiv 1 \pmod 4` to $`1`, one at a prime $`p \equiv 3 \pmod 4` to $`-1`, and every
complex conjugation to $`\chi_4(-1) = -1`. In particular $`\operatorname{Frob}_5 \mapsto 1` and
$`\operatorname{Frob}_3 \mapsto -1`. These are the values that fix the arithmetic normalisation of
{name}`DirichletCharacter.toGalois`: the character of $`\mathbb{Q}(i)/\mathbb{Q}` is trivial exactly
at the primes that split in $`\mathbb{Q}(i)`, and is odd. Since $`\chi_4` is stated as a
{lean}`MulChar (ZMod 4) ℤ`, the Galois character is written
{lean}`DirichletCharacter.toGalois ZMod.χ₄ ℚ` rather than with dot notation.
-/

public section

open NumberField IsDedekindDomain ZMod

namespace TauCeti.Examples.DirichletGaloisCharacter

variable {v : HeightOneSpectrum (𝓞 ℚ)} {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}
  {σ : Field.absoluteGaloisGroup ℚ}

/-- An odd norm of a place of $`\mathbb{Q}` does not divide $`4`. -/
private theorem not_absNorm_dvd_four (hv : Ideal.absNorm v.asIdeal % 2 = 1) :
    ¬Ideal.absNorm v.asIdeal ∣ 4 := by
  intro h
  have hne : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  have hle := Nat.le_of_dvd (by norm_num) h
  interval_cases Ideal.absNorm v.asIdeal <;> simp_all

/-- $`\chi_4(\operatorname{Frob}_p) = 1` for $`p \equiv 1 \pmod 4`; for instance
$`\chi_4(\operatorname{Frob}_5) = 1`. -/
theorem coe_toGalois_χ₄_of_mod_four_eq_one (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal % 4 = 1) (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = 1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_absNorm_rat χ₄ hQv
    (not_absNorm_dvd_four (by omega)) hσ]
  exact χ₄_nat_one_mod_four hv

/-- $`\chi_4(\operatorname{Frob}_p) = -1` for $`p \equiv 3 \pmod 4`; for instance
$`\chi_4(\operatorname{Frob}_3) = -1`. -/
theorem coe_toGalois_χ₄_of_mod_four_eq_three (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : Ideal.absNorm v.asIdeal % 4 = 3) (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = -1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_absNorm_rat χ₄ hQv
    (not_absNorm_dvd_four (by omega)) hσ]
  exact χ₄_nat_three_mod_four hv

/-- $`\chi_4(c) = -1` for every complex conjugation $`c \in G_{\mathbb{Q}}`. -/
theorem coe_toGalois_χ₄_of_isConj {ι : AlgebraicClosure ℚ →+* ℂ}
    (hσ : ComplexEmbedding.IsConj ι σ) : (DirichletCharacter.toGalois χ₄ ℚ σ : ℤ) = -1 := by
  rw [DirichletCharacter.coe_toGalois_eq_apply_neg_one_of_isConj χ₄ ℚ hσ]
  simpa using χ₄_int_three_mod_four (n := -1) (by decide)

end TauCeti.Examples.DirichletGaloisCharacter
