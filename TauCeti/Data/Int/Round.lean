/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Nearest multiples of an integer

Every integer $`t` lies within $`|\mu| / 2` of a multiple of a nonzero integer $`\mu`. It is stated
without division, as $`2 \cdot |t - c \mu| \le |\mu|`. The multiple comes from Lean's balanced
division {name}`Int.bdiv`, whose remainder {forward_lean}`Int.bmod t m` lies in
$`[-(m / 2), (m + 1) / 2)` for $`0 < m`. Within $`|t - c \mu| < |\mu|` (and in particular within
$`2 \cdot |t - c \mu| \le |\mu|`), the distance $`|t - c \mu|` vanishes if and only if $`\mu`
divides $`t`. Moreover, $`t` lies strictly closer than $`|\mu| / 2` to some multiple of $`\mu` if
and only if $`\mu \mid 2 t` implies $`\mu \mid t`, isolating the midpoint case of odd multiples of
$`\mu / 2` for even $`\mu`.

For natural numbers $`n` and $`m \ne 0`, both the nearest-multiple index $`i` and the distance $`j`
can be chosen in $`\mathbb{N}`, giving $`2 \cdot j \le m` and
$`(n : \mathbb{Z}) = (i : \mathbb{Z}) \cdot m \pm j`.

## Main results

* {forward}`Int.exists_two_mul_abs_sub_mul_le` :
  {forward_lean (ns := Int)}`∃ c : ℤ, 2 * |t - c * μ| ≤ |μ|` for $`\mu \ne 0`.
* {forward}`Int.abs_sub_mul_eq_zero_iff_dvd_of_lt` :
  $`|t - c \cdot \mu| = 0 \leftrightarrow \mu \mid t` when $`|t - c \cdot \mu| < |\mu|`.
* {forward}`Int.abs_sub_mul_eq_zero_iff_dvd_of_two_mul_le` :
  $`|t - c \cdot \mu| = 0 \leftrightarrow \mu \mid t` when $`2 \cdot |t - c \cdot \mu| \le |\mu|`.
* {forward}`Int.exists_two_mul_abs_sub_mul_lt_iff` : for $`\mu \ne 0`,
  {forward_lean (ns := Int)}`(∃ c : ℤ, 2 * |t - c * μ| < |μ|) ↔ (μ ∣ 2 * t → μ ∣ t)`.
* {forward}`Nat.exists_two_mul_le_and_natCast_eq_mul_add_or_mul_sub` :
  {forward_lean}`∃ i j : ℕ, 2 * j ≤ m` with
  $`(n : \mathbb{Z}) = (i : \mathbb{Z}) \cdot m + j \lor (n : \mathbb{Z}) = (i : \mathbb{Z}) \cdot m - j`
  for $`m \ne 0`.
-/

public section

namespace Int

/-- Every integer lies within $`|\mu| / 2` of a multiple of a nonzero integer {lean}`μ`. -/
theorem exists_two_mul_abs_sub_mul_le (t : ℤ) {μ : ℤ} (hμ : μ ≠ 0) :
    ∃ c : ℤ, 2 * |t - c * μ| ≤ |μ| := by
  have hm : 0 < μ.natAbs := natAbs_pos.mpr hμ
  refine ⟨t.bdiv μ.natAbs * μ.sign, ?_⟩
  have h₁ := t.le_bmod hm
  have h₂ := t.bmod_lt hm
  have h := t.bdiv_add_bmod' μ.natAbs
  rw [mul_assoc, sign_mul_self, abs_eq_natAbs, abs_eq_natAbs]
  omega

/-- If {lean}`t` lies strictly within $`|\mu|` of $`c \cdot \mu`, then $`|t - c \cdot \mu|` vanishes
if and only if {lean}`μ` divides {lean}`t`. -/
theorem abs_sub_mul_eq_zero_iff_dvd_of_lt {t c μ : ℤ} (h : |t - c * μ| < |μ|) :
    |t - c * μ| = 0 ↔ μ ∣ t := by
  rw [abs_eq_zero]
  refine ⟨fun h₀ ↦ ⟨c, by rw [sub_eq_zero.mp h₀, mul_comm]⟩, ?_⟩
  rintro ⟨k, rfl⟩
  rw [abs_eq_natAbs μ] at h
  exact eq_zero_of_abs_lt_dvd (natAbs_dvd.mpr ⟨k - c, by rw [mul_comm c, ← mul_sub]⟩) h

/-- If {lean}`t` lies within $`|\mu| / 2` of $`c \cdot \mu`, in the form
$`2 \cdot |t - c \cdot \mu| \le |\mu|`, then $`|t - c \cdot \mu|` vanishes if and only if {lean}`μ`
divides {lean}`t`. -/
theorem abs_sub_mul_eq_zero_iff_dvd_of_two_mul_le {t c μ : ℤ} (h : 2 * |t - c * μ| ≤ |μ|) :
    |t - c * μ| = 0 ↔ μ ∣ t := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · obtain rfl : t = 0 := by
      rw [mul_zero, sub_zero, abs_zero, abs_eq_natAbs] at h
      omega
    simp
  · refine abs_sub_mul_eq_zero_iff_dvd_of_lt ?_
    rw [abs_eq_natAbs, abs_eq_natAbs] at h ⊢
    omega

/-- For $`\mu \ne 0`, an integer {lean}`t` lies strictly closer than $`|\mu| / 2` to some multiple
of {lean}`μ` if and only if $`\mu \mid 2 \cdot t` implies $`\mu \mid t`. Thus the only integers with
no strict nearest multiple are the odd multiples of $`\mu / 2` when {lean}`μ` is even. -/
theorem exists_two_mul_abs_sub_mul_lt_iff {t μ : ℤ} (hμ : μ ≠ 0) :
    (∃ c : ℤ, 2 * |t - c * μ| < |μ|) ↔ (μ ∣ 2 * t → μ ∣ t) := by
  constructor
  · rintro ⟨c, hc⟩ h₂
    have hlt : |2 * t - (2 * c) * μ| < |μ| := by
      rw [abs_eq_natAbs, abs_eq_natAbs] at hc ⊢
      rw [mul_assoc, ← mul_sub, natAbs_mul]
      simpa using hc
    have hzero := (abs_sub_mul_eq_zero_iff_dvd_of_lt hlt).mpr h₂
    rw [abs_eq_natAbs, mul_assoc] at hzero
    refine ⟨c, ?_⟩
    have ht : t = c * μ := by omega
    rw [ht, mul_comm]
  · intro h
    obtain ⟨c, hc⟩ := exists_two_mul_abs_sub_mul_le t hμ
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact ⟨c, hlt⟩
    · rw [abs_eq_natAbs, abs_eq_natAbs] at heq
      have hdvd₂ : μ ∣ 2 * t := by
        have hsign : 2 * (t - c * μ) = μ ∨ 2 * (t - c * μ) = -μ := by omega
        rcases hsign with h' | h'
        · refine ⟨2 * c + 1, ?_⟩
          rw [mul_add, mul_one, mul_comm μ (2 * c), mul_assoc]
          omega
        · refine ⟨2 * c - 1, ?_⟩
          rw [mul_sub, mul_one, mul_comm μ (2 * c), mul_assoc]
          omega
      obtain ⟨d, rfl⟩ := h hdvd₂
      refine ⟨d, ?_⟩
      have hm : 0 < μ.natAbs := natAbs_pos.mpr hμ
      rw [mul_comm μ d, abs_eq_natAbs, abs_eq_natAbs]
      omega

end Int

namespace Nat

/-- Every natural number {lean}`n` lies within $`m / 2` of a natural multiple $`i \cdot m` of a
nonzero natural number {lean}`m`, with signed decomposition
$`(n : \mathbb{Z}) = (i : \mathbb{Z}) \cdot m \pm j` and $`2 \cdot j \le m`. -/
theorem exists_two_mul_le_and_natCast_eq_mul_add_or_mul_sub (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ i j : ℕ, 2 * j ≤ m ∧
      ((n : ℤ) = (i : ℤ) * m + j ∨ (n : ℤ) = (i : ℤ) * m - j) := by
  have hmod : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
  have hdiv : ((n / m : ℕ) : ℤ) * m + (n % m : ℕ) = n := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']
  by_cases h : 2 * (n % m) ≤ m
  · exact ⟨n / m, n % m, h, .inl hdiv.symm⟩
  · refine ⟨n / m + 1, m - n % m, by omega, .inr ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_sub hmod.le]
    omega

end Nat
