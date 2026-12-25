/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi sum of a quartic character

Let $`\chi` be a multiplicative character with $`\chi^4 = 1` on a finite field $`F` with
$`q \equiv 1 (\operatorname{mod}(4))` elements, such as a character of order $`4`, with values in an
integral domain $`R`, and let $`\iota \in R` be a primitive fourth root of unity. Then
$`\chi (-1) J(\chi, \chi) \equiv -1` modulo $`(1 + \iota)^3`. For the quartic residue symbol
$`\chi = (\cdot / \pi)_4` of a prime $`\pi` of $`\mathbb{Z}[i]` this says that
$`-\chi (-1) J(\chi, \chi)` is _primary_, the normalisation that identifies
$`-\chi (-1) J(\chi, \chi)` with the primary generator $`\pi`.

The proof evaluates $`J(\chi, \chi) = \sum_t \chi(t) \chi(1 - t)` term by term.

* The terms $`t = 0` and $`t = 1` vanish.
* Since $`q \equiv 1 (\operatorname{mod}(4))`, the field $`F` contains a square root $`j` of $`-1`,
  and $`-4 = (1 + j)^4` is a fourth power. Hence the term $`t = 1 / 2` is
  $`\chi (1 / 4) = \chi (-1)`.
* The remaining $`q - 3` terms are fourth roots of unity, each congruent to $`1` modulo
  $`1 + \iota`, and the terms at $`t` and $`1 - t` agree. So they contribute $`q - 3` modulo
  $`2 (1 + \iota)`, an associate of $`(1 + \iota)^3`.

So $`J(\chi, \chi) \equiv \chi (-1) + q - 3`, and $`q \equiv 1 (\operatorname{mod}(4))` with
$`4 \in ((1 + \iota)^3)` gives the claim.

## Main results

* {forward}`TauCeti.one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one`:
  $`(1 + \iota)^3 \mid \chi (-1) J(\chi, \chi) + 1`.
* {forward}`TauCeti.gaussSum_pow_four_eq_card_mul_jacobiSum_sq`:
  $`g(\chi, \psi)^4 = q \cdot J(\chi, \chi)^2` for a character $`\chi` of order $`4` and a primitive
  additive character $`\psi` of $`F`.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, Chapter 9, §9.
* N. Xu, _Reciprocity Laws_, §5, Proposition 5.9, and the proof of Proposition 4.8.
* S. D. Adhikari, _The early reciprocity laws: from Gauss to Eisenstein_, §3, proof of Lemma 3.2.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R]

omit [Fintype F] [IsDomain R] in
/-- The middle term $`t = 1 / 2` of $`J(\chi, \chi)`: if $`\chi^4 = 1` and $`-1` is a square in
{lean}`F`, then $`-4 = (1 + j)^4` for a square root $`j` of $`-1`, so
$`\chi (1 / 4) = \chi (-4)^{-1} \chi (-1) = \chi (-1)`. -/
private theorem apply_inv_two_mul_apply_one_sub_inv_two {χ : MulChar F R} (hχ : χ ^ 4 = 1)
    (h2 : (2 : F) ≠ 0) (hF : IsSquare (-1 : F)) : χ 2⁻¹ * χ (1 - 2⁻¹) = χ (-1) := by
  obtain ⟨j, hj⟩ := hF
  have hj4 := one_add_pow_four_of_sq_eq_neg_one (by linear_combination -hj : j ^ 2 = -1)
  have hj0 : 1 + j ≠ 0 := by
    intro h
    rw [h] at hj4
    exact h2 (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hj4))
  have hχ' : χ (-4) = 1 := by
    rw [← hj4, map_pow, ← MulChar.pow_apply' χ (by norm_num), hχ, MulChar.one_apply hj0.isUnit]
  rw [show (1 : F) - 2⁻¹ = 2⁻¹ by linear_combination -(mul_inv_cancel₀ h2), ← map_mul,
    ← mul_one (χ _), ← hχ', ← map_mul]
  congr 1
  linear_combination (-1 - 2⁻¹ * 2) * mul_inv_cancel₀ h2

/-- The terms of $`J(\chi, \chi)` off $`t \in \{0, 1, 1 / 2\}`: the terms at $`t` and $`1 - t` agree
and are fourth roots of unity, hence $`1` modulo $`1 + \iota`, so each pair contributes $`2` modulo
$`2 (1 + \iota)`, an associate of $`(1 + \iota)^3`. -/
private theorem one_add_pow_three_dvd_sum_erase_inv_two [DecidableEq F] {χ : MulChar F R}
    (hχ : χ ^ 4 = 1) {ι : R} (hι : IsPrimitiveRoot ι 4) (h2 : (2 : F) ≠ 0) :
    (1 + ι) ^ 3 ∣ ∑ t ∈ (univ \ {0, 1}).erase 2⁻¹, (χ t * χ (1 - t) - 1) := by
  have hsq := hι.sq_eq_neg_one
  have hS (t : F) : t ∈ (univ \ {0, 1}).erase 2⁻¹ ↔ t ≠ 2⁻¹ ∧ t ≠ 0 ∧ t ≠ 1 := by
    simp [not_or]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum]
  refine sum_involution (fun t _ ↦ 1 - t) (fun t ht ↦ ?_) (fun t ht _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun t _ ↦ sub_sub_cancel 1 t)
  · obtain ⟨-, ht0, ht1⟩ := (hS t).mp ht
    -- `χ t χ (1 - t) = ι ^ m` is `1` modulo `ι - 1 = ι (1 + ι)`.
    obtain ⟨m, -, hm⟩ :=
      χ.exists_apply_eq_pow hχ hι (mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1)))
    obtain ⟨c, hc⟩ : 1 + ι ∣ χ t * χ (1 - t) - 1 := by
      rw [← map_mul, hm]
      refine (Dvd.intro ι (by linear_combination hsq) : 1 + ι ∣ ι - 1).trans ?_
      simpa using sub_dvd_pow_sub_pow ι 1 m
    rw [← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sub_sub_cancel,
      mul_comm (χ (1 - t))]
    exact ⟨-ι * c, by linear_combination 2 * hc + c * (1 + ι) * (ι + 2) * hsq⟩
  · exact ((hS t).mp ht).1 (eq_inv_of_mul_eq_one_left (by linear_combination -h))
  · obtain ⟨hth, ht0, ht1⟩ := (hS t).mp ht
    refine (hS _).mpr ⟨fun h ↦ hth ?_, sub_ne_zero.mpr (Ne.symm ht1), fun h ↦ ht0 ?_⟩
    · linear_combination -h - mul_inv_cancel₀ h2
    · linear_combination -h

/-- *The Jacobi sum of a quartic character.* Let {lean}`χ` be a multiplicative character with
$`\chi^4 = 1` on a finite field {lean}`F` with $`\#F \equiv 1 \pmod{4}`, such as a character of
order $`4`, with values in an integral domain {lean}`R`. If $`\iota \in R` is a primitive fourth
root of unity, then $`\chi (-1) J(\chi, \chi) \equiv -1` modulo $`(1 + \iota)^3`. -/
theorem one_add_pow_three_dvd_apply_neg_one_mul_jacobiSum_add_one {χ : MulChar F R}
    (hχ : χ ^ 4 = 1) (hq : 4 ∣ Fintype.card F - 1) {ι : R} (hι : IsPrimitiveRoot ι 4) :
    (1 + ι) ^ 3 ∣ χ (-1) * jacobiSum χ χ + 1 := by
  classical
  -- `q = 4 k + 5`, since `4 ∣ q - 1` and `q > 1`.
  have hlt := Fintype.one_lt_card (α := F)
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = 4 * k + 5 :=
    ⟨(Fintype.card F - 5) / 4, by omega⟩
  have h2 : (2 : F) ≠ 0 :=
    Ring.two_ne_zero (by rw [ne_eq, FiniteField.even_card_iff_char_two]; omega)
  have hF : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  -- Split `J(χ, χ) = ∑ t ∈ F \ {0, 1}, χ t χ (1 - t)` into the middle term `t = 1 / 2` and the
  -- remaining `q - 3` terms.
  have hmem : (2 : F)⁻¹ ∈ (univ \ {0, 1} : Finset F) := by
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, inv_eq_zero, inv_eq_one, h2,
      true_and, false_or]
    exact fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)
  have hJ : jacobiSum χ χ = χ (-1) + ∑ t ∈ (univ \ {0, 1}).erase 2⁻¹, (χ t * χ (1 - t) - 1) +
      (4 * k + 2 : ℕ) := by
    rw [jacobiSum_eq_sum_sdiff, ← add_sum_erase _ _ hmem,
      apply_inv_two_mul_apply_one_sub_inv_two hχ h2 hF, sum_sub_distrib, sum_const,
      card_erase_of_mem hmem, card_univ_sdiff, card_pair zero_ne_one, hk, nsmul_one,
      show 4 * k + 5 - 2 - 1 = 4 * k + 2 by omega]
    ring
  -- Conclude from `χ (-1) = ± 1` and `(1 + ι) ^ 3 ∣ 4`.
  have hsq := hι.sq_eq_neg_one
  obtain ⟨c, hc⟩ := one_add_pow_three_dvd_sum_erase_inv_two hχ hι h2
  obtain ⟨d, hd⟩ : (1 + ι) ^ 3 ∣ (4 : R) :=
    Dvd.intro (-(1 + ι)) (by linear_combination -one_add_pow_four_of_sq_eq_neg_one hsq)
  rw [hJ, hc]
  push_cast
  rcases mul_self_eq_one_iff.mp χ.apply_neg_one_mul_self with h | h <;> rw [h]
  · exact ⟨c + d * (k + 1), by linear_combination ((k : R) + 1) * hd⟩
  · exact ⟨-c - d * k, by linear_combination -(k : R) * hd⟩

/-- *The fourth power of a quartic Gauss sum.* If {lean}`χ` is a multiplicative character of order
$`4` on a finite field {lean}`F` and {lean}`ψ` is a primitive additive character of {lean}`F`, then
$`g(\chi, \psi)^4 = \#F \cdot J(\chi, \chi)^2`. -/
theorem gaussSum_pow_four_eq_card_mul_jacobiSum_sq {χ : MulChar F R} (hχ : orderOf χ = 4)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 4 = Fintype.card F * jacobiSum χ χ ^ 2 := by
  -- `χ ^ 2` is a nontrivial quadratic character with `χ ^ 2 (-1) = χ (1) = 1`.
  have h1 : χ ^ 2 ≠ 1 := fun h ↦ by
    have := Nat.le_of_dvd two_pos (hχ ▸ orderOf_dvd_of_pow_eq_one h)
    omega
  have hquad : (χ ^ 2).IsQuadratic := by
    rw [MulChar.isQuadratic_iff_sq_eq_one, ← pow_mul, show 2 * 2 = orderOf χ by omega,
      pow_orderOf_eq_one]
  have hneg : (χ ^ 2) (-1) = 1 := by
    rw [MulChar.pow_apply' χ two_ne_zero, ← map_pow, neg_one_sq, map_one]
  -- `g(χ) ^ 2 = J(χ, χ) g(χ ^ 2)` and `g(χ ^ 2) ^ 2 = #F`.
  have hJ := jacobiSum_mul_nontrivial (by rwa [← sq]) ψ
  rw [← sq, ← sq] at hJ
  rw [show 4 = 2 * 2 by rfl, pow_mul, ← hJ, mul_pow, gaussSum_sq h1 hquad hψ, hneg, one_mul]

end TauCeti
