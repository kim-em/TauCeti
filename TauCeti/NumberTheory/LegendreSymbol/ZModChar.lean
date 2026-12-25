/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Data.ZMod.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Parity and vanishing of the characters $`\chi_4` and $`\chi_8`

This file adds to Mathlib's {name}`ZMod.χ₄` and {name}`ZMod.χ₈` the facts that $`\chi_4` is odd and
$`\chi_8` is even, in the form used under reflection $`b \mapsto b'` with $`n \mid b + b'`, together
with $`\chi_4 a^2 = 1` for odd $`a`, the change of sign of $`\chi_8` under $`x \mapsto x + 4` and
$`x \mapsto 4 - x`, the normalization $`a \cdot \chi_4(a) \equiv 1 \pmod 4` for odd integers, the
description of the zeros of $`\chi_8`, and the formula $`\chi_8 a = (-1)^{(a^2 - 1) / 8}` for odd
integers.

## Main statements

* {forward}`ZMod.χ₄_neg`, {forward}`ZMod.χ₈_neg`: $`\chi_4` is odd and $`\chi_8` is even.
* {forward}`ZMod.χ₈_add_four`, {forward}`ZMod.χ₈_four_sub`:
  $`\chi_8 (x + 4) = \chi_8 (4 - x) = -\chi_8 x`.
* {forward}`ZMod.χ₄_two_mul_add_one`: $`\chi_4 (2 v + 1) = (-1)^v`.
* {forward}`ZMod.χ₄_natCast_eq_neg_of_dvd_add`, {forward}`ZMod.χ₈_natCast_eq_of_dvd_add`: the same
  statements for natural numbers $`b`, $`b'` with $`4 \mid b + b'`, respectively $`8 \mid b + b'`.
* {forward}`ZMod.int_mul_χ₄_modEq_one`: sign-normalizing an odd integer gives $`1` modulo $`4`.
* {forward}`ZMod.χ₈_intCast_eq_zero_iff`: $`\chi_8 a = 0` exactly when $`a` is even.
* {forward}`ZMod.χ₈_intCast_eq_negOnePow`: $`\chi_8 a = (-1)^{(a^2 - 1) / 8}` for odd $`a`.
-/

public section

namespace ZMod

/-- The character {name}`χ₄` is odd. -/
theorem χ₄_neg (x : ZMod 4) : χ₄ (-x) = -χ₄ x := by
  revert x
  decide

/-- The character {name}`χ₈` is even. -/
theorem χ₈_neg (x : ZMod 8) : χ₈ (-x) = χ₈ x := by
  revert x
  decide

/-- Adding $`4` changes the sign of {name}`χ₈`. -/
theorem χ₈_add_four (x : ZMod 8) : χ₈ (x + 4) = -χ₈ x := by
  revert x
  decide

/-- Reflecting {lean}`x` to $`4 - x` changes the sign of {name}`χ₈`. -/
theorem χ₈_four_sub (x : ZMod 8) : χ₈ (4 - x) = -χ₈ x := by
  revert x
  decide

/-- For three residues with nonzero {name}`χ₈`, adding $`4` to the first two and choosing the
sign of each residue can increase their total by $`4`. The first two characters change sign,
while the third stays the same. -/
theorem exists_sum_eq_add_four_of_χ₈_ne_zero : ∀ a b c : ZMod 8, χ₈ a ≠ 0 → χ₈ b ≠ 0 → χ₈ c ≠ 0 →
    ∃ u v w : Bool, (if u then 4 - a else a + 4) + (if v then 4 - b else b + 4) +
      (if w then -c else c) = a + b + c + 4 := by
  decide

/-- If $`4 \mid b + b'`, then {lean}`χ₄ b' = -χ₄ b`, since {name}`χ₄` is odd. -/
theorem χ₄_natCast_eq_neg_of_dvd_add {b b' : ℕ} (h : 4 ∣ b + b') : χ₄ b' = -χ₄ b := by
  rw [natCast_eq_neg_iff_dvd_add.mpr (add_comm b b' ▸ h), χ₄_neg]

/-- If $`8 \mid b + b'`, then {lean}`χ₈ b' = χ₈ b`, since {name}`χ₈` is even. -/
theorem χ₈_natCast_eq_of_dvd_add {b b' : ℕ} (h : 8 ∣ b + b') : χ₈ b' = χ₈ b := by
  rw [natCast_eq_neg_iff_dvd_add.mpr (add_comm b b' ▸ h), χ₈_neg]

/-- The first supplement at {lean}`2 * v + 1`: $`\chi_4 (2 v + 1) = (-1)^v`. -/
theorem χ₄_two_mul_add_one (v : ℕ) : χ₄ ((2 * v + 1 : ℕ) : ZMod 4) = (-1) ^ v := by
  rw [χ₄_eq_neg_one_pow (Nat.odd_iff.mp (odd_two_mul_add_one v)),
    show (2 * v + 1) / 2 = v by omega]

/-- For odd {lean}`a`, {lean}`χ₄ a * χ₄ a = 1`. -/
theorem χ₄_natCast_mul_self {a : ℕ} (ha : Odd a) : χ₄ a * χ₄ a = 1 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul]
  · rw [χ₄_nat_three_mod_four h, neg_one_mul, neg_neg]

/-- Multiplying an odd integer by its {name}`χ₄` value gives its unique sign choice congruent to
$`1` modulo $`4`. -/
theorem int_mul_χ₄_modEq_one {m : ℤ} (hm : Odd m) : m * χ₄ m ≡ 1 [ZMOD 4] := by
  have hm2 := Int.odd_iff.mp hm
  rw [χ₄_int_eq_if_mod_four, ite_eq_right (by omega)]
  split_ifs with h
  · simpa [Int.ModEq] using h
  · simp only [mul_neg_one, Int.ModEq]
    omega

/-- The character {name}`χ₈` vanishes exactly at the even integers. -/
theorem χ₈_intCast_eq_zero_iff (a : ℤ) : χ₈ a = 0 ↔ 2 ∣ a := by
  rw [χ₈_int_eq_if_mod_eight, Int.dvd_iff_emod_eq_zero]
  split_ifs <;> simp_all

/-- For odd {lean}`a`, $`\chi_8 a = (-1)^{(a^2 - 1) / 8}`, the classical form of the second
supplement to quadratic reciprocity. -/
theorem χ₈_intCast_eq_negOnePow {a : ℤ} (ha : Odd a) :
    (χ₈ a : ℤ) = ((a ^ 2 - 1) / 8).negOnePow := by
  -- Write `a = 8 m + r` with `r ∈ {1, 3, 5, 7}` and compute `(a² - 1) / 8` in each case.
  obtain ⟨m, r, hr0, hr8, rfl⟩ : ∃ m r : ℤ, 0 ≤ r ∧ r < 8 ∧ a = 8 * m + r :=
    ⟨a / 8, a % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have hdiv (c : ℤ) (h : (8 * m + r) ^ 2 - 1 = 8 * c) : ((8 * m + r) ^ 2 - 1) / 8 = c := by
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨t, ht⟩ := ha
    omega
  rw [χ₈_int_eq_if_mod_eight]
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hdiv (8 * m ^ 2 + 2 * m) (by ring), Int.negOnePow_even _ ⟨4 * m ^ 2 + m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 6 * m + 1) (by ring), Int.negOnePow_odd _ ⟨4 * m ^ 2 + 3 * m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 10 * m + 3) (by ring),
      Int.negOnePow_odd _ ⟨4 * m ^ 2 + 5 * m + 1, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 14 * m + 6) (by ring),
      Int.negOnePow_even _ ⟨4 * m ^ 2 + 7 * m + 3, by ring⟩]
    split_ifs <;> first | rfl | omega

end ZMod
