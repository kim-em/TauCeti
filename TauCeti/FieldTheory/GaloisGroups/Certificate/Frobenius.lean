/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Certificate.Check

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.GaloisGroups.Certificate.Routes
import TauCeti.FieldTheory.GaloisGroups.Resolvent.Quintic.Pure
import scripts.DocRoles

set_option doc.verso true

/-!
# Pure quintics and the Frobenius certificate for $`X^5 - 2`

A pure quintic $`X^5 - a` with $`a : \mathbb{Z}` that is irreducible over $`\mathbb{Q}` has the
Frobenius group $`F_{20} = \operatorname{AGL}(1, 5)` of order $`20` as Galois group, the label
$`5T_3`. This module proves that from the resolvent data alone. The discriminant
$`3125a^4 = 5(25a^2)^2` is not a square in $`\mathbb{Q}`, and the resolvent sextic $`X^6 - 3125a^4X`
is separable with the rational root $`0`, which is the third row of the quintic decision table.

The Kummer example $`X^5 - 2` is then certified by the Frobenius route: it is irreducible modulo
$`11`, which does not divide its discriminant $`50000 = 2^45^5`, that discriminant is not a square,
and $`0` is a root of its separable resolvent sextic $`X^6 - 50000X`.

## Main results

* {forward}`TauCeti.hasSexticRoot_X_pow_five_sub_C`: for $`a \ne 0`, the integer $`0` is a root of
  the separable resolvent sextic of $`X^5 - a`.
* {forward}`TauCeti.hasGaloisLabel_X_pow_five_sub_C`: for $`a : \mathbb{Z}`, a pure quintic
  $`X^5 - a` that is irreducible over $`\mathbb{Q}` has the label $`5T_3`.
* {forward}`Polynomial.factorDegrees_X_pow_five_sub_two_eleven`: $`X^5 - 2` is irreducible modulo
  $`11`.
* {forward}`TauCeti.QuinticCertificate.check_X_pow_five_sub_two`: the Frobenius-route certificate
  for $`X^5 - 2` checks.
* {forward}`TauCeti.hasGaloisLabel_X_pow_five_sub_two`: $`X^5 - 2` has Galois label $`5T_3`, and
  {forward}`TauCeti.natCard_gal_X_pow_five_sub_two`: its Galois group has order $`20`.

## References

* D. S. Dummit, _Solving solvable quintics_, Mathematics of Computation *57* (1991), §1.
-/

public section
noncomputable section

open Polynomial

namespace TauCeti

/-! ### Pure quintics -/

/-- For $`a \ne 0`, the integer $`0` is a root of the resolvent sextic $`X^6 - 3125a^4X` of the pure
quintic $`X^5 - a`, and that sextic has nonzero discriminant. -/
theorem hasSexticRoot_X_pow_five_sub_C {a : ℤ} (ha : a ≠ 0) :
    HasSexticRoot (X ^ 5 - C a) 0 := by
  refine HasSexticRoot.mk (by simp) ?_
  rw [(monic_resolventSextic _).discr_ne_zero_iff_separable_map ℚ, algebraMap_int_eq]
  exact separable_map_resolventSextic_X_pow_five_sub_C ha

/-- *An irreducible pure quintic $`X^5 - a` with $`a : \mathbb{Z}` has the label $`5T_3`.* For an
integer {lean}`a` with $`X^5 - a` irreducible over $`\mathbb{Q}`, the Galois group of $`X^5 - a`
acting on its five roots is the Frobenius group $`F_{20} = \operatorname{AGL}(1, 5)` of order $`20`:
the discriminant $`3125a^4` is not a square, and the resolvent sextic $`X^6 - 3125a^4X` is separable
with the rational root $`0`. -/
theorem hasGaloisLabel_X_pow_five_sub_C {a : ℤ} (hirr : Irreducible (X ^ 5 - C (a : ℚ))) :
    HasGaloisLabel (X ^ 5 - C (a : ℚ)) (⟨2, by simp⟩ : TransitiveGroupIndex 5) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, C_0, sub_zero] at hirr
    exact not_irreducible_pow (by norm_num) hirr
  have hmap : (X ^ 5 - C a : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 5 - C (a : ℚ) := by simp
  have hf : (X ^ 5 - C a : ℤ[X]).Monic := monic_X_pow_sub_C a (by norm_num)
  rw [← hmap] at hirr ⊢
  refine hasGaloisLabel_five_two_of_not_isSquare_discr_of_hasSexticRoot hf hirr
    (natDegree_X_pow_sub_C a) ((isSquare_discr_map_rat_iff _).not.mp ?_)
    (hasSexticRoot_X_pow_five_sub_C ha)
  rw [hmap]
  exact not_isSquare_discr_X_pow_five_sub_C (by exact_mod_cast ha)

/-! ### The Kummer quintic $`X^5 - 2` -/

/-- The discriminant of $`X^5 - 2` is $`50000 = 2^4 \cdot 5^5`. -/
theorem discr_X_pow_five_sub_two : (X ^ 5 - 2 : ℤ[X]).discr = 50000 := by
  rw [← C_ofNat, discr_X_pow_sub_C]
  norm_num

end TauCeti

namespace Polynomial

local instance factPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The reduction of $`X^5 - 2` modulo $`11` is irreducible: $`2` is not a fifth power in
$`\mathbb{F}_{11}`. -/
theorem irreducible_X_pow_five_sub_two_zmod_eleven : Irreducible (X ^ 5 - 2 : (ZMod 11)[X]) := by
  rw [← C_ofNat]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_five (by decide)

/-- $`X^5 - 2` has a single irreducible factor of degree five modulo $`11`. -/
@[simp] theorem factorDegrees_X_pow_five_sub_two_eleven :
    (X ^ 5 - 2 : ℤ[X]).factorDegrees 11 = {5} := by
  rw [factorDegrees_eq_singleton_iff]
  norm_num only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  exact ⟨irreducible_X_pow_five_sub_two_zmod_eleven, by compute_degree!⟩

end Polynomial

namespace TauCeti

/-- The Frobenius-route certificate for $`X^5 - 2` checks: it is irreducible modulo $`11`, which
does not divide its discriminant $`50000`, the discriminant is not a square, and $`0` is a root of
its separable resolvent sextic $`X^6 - 50000X`. -/
@[simp] theorem QuinticCertificate.check_X_pow_five_sub_two :
    (QuinticCertificate.frobeniusF20 11 0).check (X ^ 5 - 2) = true := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hgood : IsGoodPrime (X ^ 5 - 2) 11 := by
    rw [isGoodPrime_iff, discr_X_pow_five_sub_two]
    decide
  rw [QuinticCertificate.check_eq_true_iff, QuinticCertificate.verifies_frobeniusF20_iff]
  refine ⟨HasFactorDegrees.mk hgood Polynomial.factorDegrees_X_pow_five_sub_two_eleven, ?_, ?_⟩
  · rw [discr_X_pow_five_sub_two]
    norm_num
  · rw [← C_ofNat]
    exact hasSexticRoot_X_pow_five_sub_C two_ne_zero

/-- *$`X^5 - 2` has Galois label $`5T_3`*: its Galois group over $`\mathbb{Q}` is the Frobenius
group $`F_{20}`. This is the Kummer example. -/
theorem hasGaloisLabel_X_pow_five_sub_two :
    HasGaloisLabel ((X ^ 5 - 2 : ℤ[X]).map (Int.castRingHom ℚ))
      (⟨2, by simp⟩ : TransitiveGroupIndex 5) := by
  have h := QuinticCertificate.check_sound (by monicity! : (X ^ 5 - 2 : ℤ[X]).Monic)
    QuinticCertificate.check_X_pow_five_sub_two
  rwa [QuinticCertificate.label_frobeniusF20] at h

/-- The Galois group of $`X^5 - 2` over $`\mathbb{Q}` has order $`20`. -/
theorem natCard_gal_X_pow_five_sub_two : Nat.card (X ^ 5 - 2 : ℚ[X]).Gal = 20 := by
  have hmap : (X ^ 5 - 2 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 5 - 2 := by simp
  rw [← hmap, hasGaloisLabel_X_pow_five_sub_two.natCard_gal, natCard_referenceSubgroup_five_two]

end TauCeti
