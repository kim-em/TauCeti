/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas

import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gauss and Jacobi sums of a cubic character

Let $`\chi` be a multiplicative character of order $`3` on a finite field $`F` with $`q` elements,
with values in an integral domain, and let $`\psi` be a primitive additive character of $`F`. Then
$`\chi (-1) = 1`, since $`-1` has order dividing $`2` (Mathlib's
{name}`MulChar.val_neg_one_eq_one_of_odd_order`), and Mathlib's
{name}`gaussSum_pow_eq_prod_jacobiSum` specialises to $`g(\chi, \psi)^3 = q \cdot J(\chi, \chi)`.
This identity expresses the Jacobi sum $`J(\chi, \chi)` through Gauss sums, and is an input for the
identification of $`J(\chi, \chi)` with a primary prime of $`\mathbb{Z}[\omega]` used in cubic
reciprocity. Independently of Gauss sums, $`J(\chi, \chi)` is congruent to $`-1` modulo $`3`.

## Main results

* {forward}`TauCeti.gaussSum_pow_three_eq_card_mul_jacobiSum`:
  $`g(\chi, \psi)^3 = q \cdot J(\chi, \chi)`.
* {forward}`TauCeti.three_dvd_jacobiSum_add_one`:
  $`J(\chi, \chi) \equiv -1 (\operatorname{mod}(3))`. This is Mathlib's
  {name}`exists_jacobiSum_eq_neg_one_add` for $`n = 3`, which gives
  $`J(\chi, \chi) \equiv -1 \pmod{(\mu - 1)^2}` for a primitive cube root of unity $`\mu`, here a
  value of $`\chi`; and $`(\mu - 1)^2 = -3 \mu`.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, Chapter 8, §3,
  Propositions 8.3.3 and 8.3.4.
* S. D. Adhikari, _The early reciprocity laws: from Gauss to Eisenstein_, §3, Proposition 3.3
  and Lemma 3.2.
* N. Xu, _Reciprocity Laws_, Propositions 4.7 and 4.8.
-/

public section

namespace TauCeti

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

/-- *The cube of a cubic Gauss sum.* If {lean}`χ` is a multiplicative character of order $`3` on a
finite field {lean}`F` and {lean}`ψ` is a primitive additive character of {lean}`F`, then
$`g(\chi, \psi)^3 = \#F \cdot J(\chi, \chi)`. -/
theorem gaussSum_pow_three_eq_card_mul_jacobiSum {χ : MulChar F R} (hχ : orderOf χ = 3)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = Fintype.card F * jacobiSum χ χ := by
  have h := gaussSum_pow_eq_prod_jacobiSum (hχ ▸ by norm_num : 2 ≤ orderOf χ) hψ
  have h₁ : χ (-1) = 1 :=
    χ.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (hχ ▸ pow_orderOf_eq_one χ)
  simpa [hχ, h₁] using h

/-- *The Jacobi sum of a cubic character is $`-1` modulo $`3`.* If {lean}`χ` is a multiplicative
character of order $`3` on a finite field {lean}`F`, with values in an integral domain {lean}`R`,
then $`J(\chi, \chi) \equiv -1 (\operatorname{mod}(3))` in {lean}`R`. -/
theorem three_dvd_jacobiSum_add_one {χ : MulChar F R} (hχ : orderOf χ = 3) :
    (3 : R) ∣ jacobiSum χ χ + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hχ3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  -- A value `μ = χ a ≠ 1` of `χ` is a primitive cube root of unity.
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    simp at hχ
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ1
  have hμ : IsPrimitiveRoot (χ a) 3 := by
    refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ?_ ha)
    rw [← MulChar.pow_apply' χ three_ne_zero, hχ3, MulChar.one_apply_coe]
  obtain ⟨z, -, hz⟩ := exists_jacobiSum_eq_neg_one_add (by norm_num) hχ3 hχ3
    (hχ ▸ χ.orderOf_dvd_card_sub_one) hμ
  -- `μ ^ 2 + μ + 1 = 0`, so `J(χ, χ) + 1 = z * (μ - 1) ^ 2 = -3 * z * μ`.
  exact ⟨-z * χ a, by rw [hz]; linear_combination z * hμ.one_add_add_sq⟩

end TauCeti
