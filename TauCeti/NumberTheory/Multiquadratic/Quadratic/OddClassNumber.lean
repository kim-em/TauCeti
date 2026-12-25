/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusDivisibility
import TauCeti.NumberTheory.Multiquadratic.Quadratic.SplitPrimeBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Imaginary quadratic fields of odd class number

Let $`K` be an imaginary quadratic field, given as a number field of degree two over $`\mathbb{Q}`
with {lean}`∀ (K : Type) [Field K] [NumberField K], NumberField.discr K < 0`. Genus theory leaves an
imaginary quadratic field of odd class number only one ramified prime, so its discriminant is $`-4`,
$`-8` or $`-p` for a prime $`p \equiv 3 (\operatorname{mod}(4))`
({name}`TauCeti.Multiquadratic.discr_eq_neg_four_or_eq_neg_eight_or_exists_prime_of_odd_classNumber`).
The fields of discriminant $`-4` and $`-8` have class number one, because the principal form is the
only reduced form of these discriminants
({name}`TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants`). Hence an odd class
number other than one forces a prime discriminant:

$`h` odd, $`h \ne 1` ⟹ $`\operatorname{disc}(K) = -p` with $`p` prime,
$`p \equiv 3 (\operatorname{mod}(4))`.

For class number three one can say more. When $`p \equiv 7 (\operatorname{mod}(8))` the discriminant
is $`1` modulo $`8`, so $`2` splits in $`K`, and the split-prime bound
{name (full := TauCeti.Multiquadratic.natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one)}`natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one`
gives $`p \le 4 \cdot 2^3 = 32`. The primes $`p \equiv 7 (\operatorname{mod}(8))` up to $`32` are
$`7`, $`23` and $`31`, and $`\mathbb{Q}(\sqrt{-}7)` has class number one. So a field of class number
three has discriminant $`-p` with $`p \equiv 3 (\operatorname{mod}(8))`, or discriminant $`-23` or
$`-31`. Both exceptions occur: the reduced forms of discriminant $`-23` are $`(1, 1, 6)`,
$`(2, \pm1, 3)`, and those of discriminant $`-31` are $`(1, 1, 8)`, $`(2, \pm1, 4)`.

This is the first step in the determination of the imaginary quadratic fields of class number
three: once the discriminant is a prime $`-p`, the class number is odd, the ramified-prime weight
$`\theta(p)` is one, and for $`p > 32` the prime $`2` is inert in $`K`.

## Main results

All in the namespace TauCeti.Multiquadratic:

* {forward (full := TauCeti.Multiquadratic.exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one)}`exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one`:
  an imaginary quadratic field of odd class number other than one has discriminant $`-p` for a prime
  $`p \equiv 3 (\operatorname{mod}(4))`.
* {forward (full := TauCeti.Multiquadratic.exists_prime_discr_eq_neg_of_classNumber_eq_three)}`exists_prime_discr_eq_neg_of_classNumber_eq_three`:
  an imaginary quadratic field of class number three has discriminant $`-p` for a prime $`p` with
  $`p \equiv 3 (\operatorname{mod}(8))`, $`p = 23` or $`p = 31`.

## References

* B. H. Gross and D. B. Zagier, _Heegner points and derivatives of L-series_, Invent. Math. 84
  (1986), Chapter I, §8, p. 232.
* D. H. Lehmer, E. Lehmer and D. Shanks, *Integer sequences having prescribed quadratic
  character*, Math. Comp. 24 (1970), pp. 445–446.
* J. Oesterlé, _Nombres de classes des corps quadratiques imaginaires_, Séminaire Bourbaki,
  exposé 631 (1983–84), Astérisque 121–122 (1985), §1.4, p. 312.
-/

public section

open NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- *Odd class number other than one forces a prime discriminant.* If {lean}`K` has degree two over
$`\mathbb{Q}`, negative discriminant, and odd class number $`h \ne 1`, then
$`\operatorname{disc}(K) = -p` for a prime $`p \equiv 3 (\operatorname{mod}(4))`.

The hypothesis $`h \ne 1` is needed: $`\mathbb{Q}(i)` has class number one and discriminant $`-4`.
-/
theorem exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) (hh : Odd (classNumber K)) (h1 : classNumber K ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ discr K = -p := by
  rcases discr_eq_neg_four_or_eq_neg_eight_or_exists_prime_of_odd_classNumber hK hD hh with
    h | h | h
  · exact absurd (NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK (n := 4)
      (by simpa using h) (by simp)) h1
  · exact absurd (NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK (n := 8)
      (by simpa using h) (by simp)) h1
  · exact h

/-- *Class number three forces a prime discriminant.* If {lean}`K` has degree two over
$`\mathbb{Q}`, negative discriminant and class number three, then $`\operatorname{disc}(K) = -p` for
a prime $`p` with $`p \equiv 3 (\operatorname{mod}(8))`, $`p = 23` or $`p = 31`. In particular
$`p \equiv 3 (\operatorname{mod}(4))`, and $`p \equiv 3 (\operatorname{mod}(8))` as soon as
$`p > 32`: when $`p \equiv 7 (\operatorname{mod}(8))` the prime $`2` splits in {lean}`K`, so
$`p \le 4 \cdot 2^3` by the split-prime bound. -/
theorem exists_prime_discr_eq_neg_of_classNumber_eq_three (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) (h3 : classNumber K = 3) :
    ∃ p : ℕ, p.Prime ∧ discr K = -p ∧ (p % 8 = 3 ∨ p = 23 ∨ p = 31) := by
  obtain ⟨p, hp, hp4, hDp⟩ := exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one hK hD
    (by rw [h3]; decide) (by omega)
  refine ⟨p, hp, hDp, ?_⟩
  by_cases hp8 : p % 8 = 3
  · exact Or.inl hp8
  right
  -- Now `p ≡ 7 (mod 8)`, so `disc K ≡ 1 (mod 8)` and `2` splits in `K`.
  have hsplit :=
    natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD 2
      (by
        rw [Nat.cast_ofNat, fundamentalDiscriminantChar_two_eq_one_iff, hDp]
        omega)
  rw [h3, hDp, Int.natAbs_neg, Int.natAbs_natCast] at hsplit
  -- The field `ℚ(√-7)` has class number one.
  have h7 : p ≠ 7 := by
    rintro rfl
    have := NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK hDp (by simp)
    omega
  interval_cases p <;> first | omega | exact absurd hp (by decide)

end TauCeti.Multiquadratic

/-! ### Both exceptional discriminants occur

The field $`\mathbb{Q}(\sqrt{-}31)` has class number three
({name}`TauCeti.BinaryQuadraticForm.classNumber_neg_thirty_one_eq_three`). The discriminant $`-23`
also has exactly three primitive reduced forms, so $`\mathbb{Q}(\sqrt{-}23)` has class number three
({name}`TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms`). Hence neither
alternative $`p = 23`, $`p = 31` can be dropped from
{forward (full := TauCeti.Multiquadratic.exists_prime_discr_eq_neg_of_classNumber_eq_three)}`exists_prime_discr_eq_neg_of_classNumber_eq_three`.
-/

open Finset in
example : #(TauCeti.primitiveReducedForms 23) = 3 := by decide +kernel
