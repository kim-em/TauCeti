/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Factorization
import scripts.DocRoles

set_option doc.verso true

/-!
# The narrow class of $`(\sqrt{d})` in the principal genus

Let $`K = \mathbb{Q}(\sqrt{d})` be a real quadratic field, $`d > 0` squarefree, presented by
$`\theta^2 = d`, with fundamental discriminant $`D`, and let $`J = [\theta]^+` be the narrow class
of the principal ideal $`(\theta)`. It generates the kernel of the forgetful map
$`\operatorname{Cl}^+(K) \to \operatorname{Cl}(K)`. By genus theory $`J` is a square exactly when
every factor in the prime-discriminant factorization of $`D` is positive
({name}`TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff`). This file turns that criterion into
arithmetic:

$`J \in \operatorname{Cl}^+(K)^2 \iff \text{no prime } p \equiv 3 \pmod{4} \text{ divides } D \iff D = x^2 + y^2 \text{ for some integers } x, y`.

The first equivalence is the sign rule for prime discriminants
({name}`TauCeti.Multiquadratic.forall_pos_iff_forall_prime_dvd_mod_four_ne_three`), the second the
two-square theorem for fundamental discriminants ({name}`Int.IsFundamentalDiscr.eq_sq_add_sq_iff`).

The criterion says that $`J` is a square, not that $`J = 1`: for $`\mathbb{Q}(\sqrt{34})`,
$`D = 136 = 6^2 + 10^2`, yet no unit has norm $`-1`, so $`J \ne 1`. If on the other hand some prime
$`p \equiv 3 (\operatorname{mod}(4))` divides $`D`, then $`J` is not a square. In particular
$`J \ne 1`, which already follows from any natural number $`p \equiv 3 (\operatorname{mod}(4))`
dividing $`D`: no unit of $`\mathcal{O} K` has norm $`-1`, and the narrow class number is twice the
class number.

## Main results

* {forward}`TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three`:
  $`J` is a square exactly when no prime $`p \equiv 3 (\operatorname{mod}(4))` divides $`D`.
* {forward}`TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff_exists_eq_sq_add_sq`: $`J` is a
  square exactly when $`D` is a sum of two integer squares.
* {forward (full := TauCeti.Multiquadratic.mkPrincipal_gen_ne_one_of_dvd_of_mod_four_eq_three)}`mkPrincipal_gen_ne_one_of_dvd_of_mod_four_eq_three`
  and
  {forward (full := TauCeti.Multiquadratic.card_narrowClassGroup_eq_two_mul_card_classGroup_of_dvd_of_mod_four_eq_three)}`card_narrowClassGroup_eq_two_mul_card_classGroup_of_dvd_of_mod_four_eq_three`,
  both in the namespace TauCeti.Multiquadratic: a natural number
  $`p \equiv 3 (\operatorname{mod}(4))` dividing $`D` forces $`J \ne 1` and $`h^+ = 2 h`. That no
  unit then has norm $`-1` is
  {name}`TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, _Geometric invariants for real quadratic fields_, Ann. of
  Math. 184 (2016), §2, p. 951, and §4, p. 960.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- *The narrow class of $`(\sqrt{d})` is a square exactly when no prime
$`p \equiv 3 (\operatorname{mod}(4))` divides the discriminant.* For a real quadratic field
$`K = \mathbb{Q}(\sqrt{d})`, $`d > 0` squarefree, presented by $`\theta^2 = d`, the narrow class
$`[\theta]^+` lies in $`\operatorname{Cl}^+(K)^2` if and only if no prime
$`p \equiv 3 (\operatorname{mod}(4))` divides the fundamental discriminant $`D` of {lean}`K`. -/
theorem isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) :
    IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant d → p % 4 ≠ 3 := by
  obtain ⟨s, hs, heven, hprod⟩ :=
    (isFundamentalDiscr_fundamentalDiscriminant hsf).exists_finset_primeDiscriminant
  rw [isSquare_mkPrincipal_gen_iff hs hprod hmin hgen hsf hd]
  exact forall_pos_iff_forall_prime_dvd_mod_four_ne_three hs heven hprod
    (fundamentalDiscriminant_pos_iff.mpr hd)

/-- *The narrow class of $`(\sqrt{d})` is a square exactly when the discriminant is a sum of two
squares.* For a real quadratic field $`K = \mathbb{Q}(\sqrt{d})`, $`d > 0` squarefree, presented by
$`\theta^2 = d`, the narrow class $`[\theta]^+` lies in $`\operatorname{Cl}^+(K)^2` if and only if
the fundamental discriminant $`D` of {lean}`K` is $`x^2 + y^2` for some integers $`x`, $`y`. This
does not make $`[\theta]^+` trivial: for $`d = 34`, $`D = 136 = 6^2 + 10^2` but $`[\theta]^+ \ne 1`
({name (scope := "TauCeti.NumberTheory.Multiquadratic.ThirtyFour.NarrowClassGroup")}`TauCeti.Multiquadratic.mkPrincipal_gen_ne_one_of_minpoly_eq_X_sq_sub_thirty_four`).
-/
theorem isSquare_mkPrincipal_gen_iff_exists_eq_sq_add_sq
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) :
    IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) ↔
      ∃ x y : ℤ, fundamentalDiscriminant d = x ^ 2 + y ^ 2 := by
  rw [isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three hmin hgen hsf hd,
    (isFundamentalDiscr_fundamentalDiscriminant hsf).eq_sq_add_sq_iff,
    and_iff_right (fundamentalDiscriminant_pos_iff.mpr hd)]

/-- *A divisor $`p \equiv 3 (\operatorname{mod}(4))` of the discriminant makes the narrow class of
$`(\sqrt{d})` nontrivial.* For a real quadratic field $`K = \mathbb{Q}(\sqrt{d})`, $`d > 0`
squarefree, presented by $`\theta^2 = d`, if some natural number
$`p \equiv 3 (\operatorname{mod}(4))` divides the fundamental discriminant then no unit has norm
$`-1` ({name}`TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd`), so
$`[\theta]^+ \ne 1` and $`\operatorname{Cl}^+(K) \to \operatorname{Cl}(K)` is not injective. -/
theorem mkPrincipal_gen_ne_one_of_dvd_of_mod_four_eq_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) {p : ℕ}
    (hpD : (p : ℤ) ∣ fundamentalDiscriminant d) (hp3 : p % 4 = 3) :
    NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) ≠ 1 := fun h =>
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have ⟨u, hu⟩ :=
    (NarrowClassGroup.mkPrincipal_gen_eq_one_iff_exists_norm_eq_neg_one hmin hgen hd).mp h
  TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd hmin hgen hsf hp3
    ((dvd_fundamentalDiscriminant_iff hcop).mp hpD) u hu

/-- *A divisor $`p \equiv 3 (\operatorname{mod}(4))` of the discriminant doubles the class number.*
For a real quadratic field $`K = \mathbb{Q}(\sqrt{d})`, $`d > 0` squarefree, presented by
$`\theta^2 = d`, if some natural number $`p \equiv 3 (\operatorname{mod}(4))` divides the
fundamental discriminant then no unit has norm $`-1`
({name}`TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd`), so the narrow class
number is twice the class number. -/
theorem card_narrowClassGroup_eq_two_mul_card_classGroup_of_dvd_of_mod_four_eq_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) {p : ℕ}
    (hpD : (p : ℤ) ∣ fundamentalDiscriminant d) (hp3 : p % 4 = 3) :
    Nat.card (NarrowClassGroup K) = 2 * Nat.card (ClassGroup (𝓞 K)) :=
  have hcop : IsCoprime (p : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
    hmin hgen hd fun u => TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd hmin hgen
      hsf hp3 ((dvd_fundamentalDiscriminant_iff hcop).mp hpD) u

end TauCeti.Multiquadratic
