/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Init
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotient and remainder of a successor in $`\mathbb{Z}`, and reflected quotients

Passing from $`m` to $`m + 1` either increases the remainder $`m \bmod n` by one, keeping the
quotient $`m / n`, or, when {forward_lean}`m % n + 1 = n`, resets the remainder to $`0` and
increases the quotient by one. These are the integer counterparts of {name}`Nat.succ_div_of_not_dvd`
and {name}`Nat.succ_div_of_dvd`, phrased by the remainder so that they apply to the periodic
indexing $`m \mapsto (m / n, m \bmod n)`.

## Main results

* {forward}`Int.add_one_ediv_of_emod_add_one_lt`, {forward}`Int.add_one_emod_of_emod_add_one_lt`: if
  {forward_lean}`m % n + 1 < n` then $`(m + 1) / n = m / n` and
  {forward_lean}`(m + 1) % n = m % n + 1`.
* {forward}`Int.add_one_ediv_of_emod_add_one_eq`, {forward}`Int.add_one_emod_of_emod_add_one_eq`: if
  {forward_lean}`m % n + 1 = n` then $`(m + 1) / n = m / n + 1` (for $`n \ne 0`) and
  {forward_lean}`(m + 1) % n = 0`.
* {forward}`Int.exists_lt_eq_add_mul`: every integer is $`k + n \cdot q` with $`k : \mathbb{N}`,
  $`k < n`, for $`n > 0`.
* {forward}`Int.ediv_add_sub_ediv_eq_zero_or_one`: the quotient by $`N` rises by $`0` or $`1` when
  the numerator rises by $`d \in [0, N]`.
* {forward}`Int.abs_ediv_add_one_sub_abs_neg_ediv_add_one`: for $`0 < x` not divisible by $`0 < n`,
  $`|x / n + 1| - |-x / n + 1| = 1`.
* {forward}`Int.sq_emod_eight`: every integer square has remainder $`0`, $`1`, or $`4` modulo $`8`.
* {forward}`Int.sq_mul_emod_four_eq_zero_or_one`: multiplying a residue $`0` or $`1` modulo $`4`
  by a square preserves this property.
* {forward}`Int.four_dvd_sub_sq_iff`: $`4 \mid D - D^2` iff {forward_lean}`D % 4 = 0 ∨ D % 4 = 1`.
* {forward}`Int.exists_dvd_and_sq_dvd_iff`: some $`r` has $`p \mid 2r + b` and
  $`p^2 \mid r^2 + b r + n` iff $`b^2 - 4n = p^2 e` with {forward_lean}`e % 4 = 0` or
  {forward_lean}`e % 4 = 1`.
* {forward}`TauCeti.natCast_mul_sub_div`: reflecting $`x \mapsto T - x` reflects the quotient of
  $`b x` by $`T`: $`\lfloor b (T - x) / T\rfloor = b - 1 - \lfloor b x / T\rfloor` for $`x \le T`
  with $`T \nmid b x`.
* {forward}`TauCeti.mem_of_le_of_modEq`: a set of integers stable under adding $`h` contains every
  integer above one of its elements and congruent to it modulo $`h`.
-/

public section

namespace Int

variable {m n : ℤ}

/-- If the remainder of {lean}`m` modulo {lean}`n` is not the last one, $`m + 1` has the same
quotient. -/
theorem add_one_ediv_of_emod_add_one_lt (h : m % n + 1 < n) : (m + 1) / n = m / n := by
  by_cases hn : n = 0
  · simp [hn]
  have := emod_nonneg m hn
  have := emod_add_mul_ediv m n
  exact ((Int.ediv_emod_unique (r := m % n + 1) (by omega)).2 ⟨by omega, by omega, h⟩).1

/-- If the remainder of {lean}`m` modulo {lean}`n` is not the last one, $`m + 1` has the next
remainder. -/
theorem add_one_emod_of_emod_add_one_lt (h : m % n + 1 < n) : (m + 1) % n = m % n + 1 := by
  rw [emod_def, add_one_ediv_of_emod_add_one_lt h, emod_def]
  omega

/-- If the remainder of {lean}`m` modulo $`n \ne 0` is the last one, $`m + 1` has the next quotient.
-/
theorem add_one_ediv_of_emod_add_one_eq (hn : n ≠ 0) (h : m % n + 1 = n) :
    (m + 1) / n = m / n + 1 :=
  Int.ediv_eq_of_eq_mul_right hn (by have := emod_add_mul_ediv m n; rw [Int.mul_add]; omega)

/-- If the remainder of {lean}`m` modulo {lean}`n` is the last one, $`m + 1` is divisible by
{lean}`n`. -/
theorem add_one_emod_of_emod_add_one_eq (h : m % n + 1 = n) : (m + 1) % n = 0 :=
  emod_eq_zero_of_dvd ⟨m / n + 1, by have := emod_add_mul_ediv m n; rw [Int.mul_add]; omega⟩

/-- The quotient by {lean}`N` rises by $`0` or $`1` when the numerator rises by $`d \in [0, N]`. -/
theorem ediv_add_sub_ediv_eq_zero_or_one {t d N : ℤ} (hd : 0 ≤ d) (hdN : d ≤ N) :
    (t + d) / N - t / N = 0 ∨ (t + d) / N - t / N = 1 := by
  rcases eq_or_lt_of_le (hd.trans hdN) with hN | hN
  · simp [← hN]
  have h₁ : t / N ≤ (t + d) / N := Int.ediv_le_ediv hN (by omega)
  have h₂ : (t + d) / N ≤ (t + N) / N := Int.ediv_le_ediv hN (by omega)
  rw [show t + N = t + 1 * N by ring, Int.add_mul_ediv_right _ _ hN.ne'] at h₂
  omega

/-- For $`0 < x` not divisible by $`0 < n`, negating {lean}`x` lowers the floor quotient
$`x / n + 1` from $`x / n + 1 \ge 1` to $`-(x / n) \le 0`, so $`|x / n + 1| - |-x / n + 1| = 1`. -/
theorem abs_ediv_add_one_sub_abs_neg_ediv_add_one {x : ℤ} (hn : 0 < n) (hx : 0 < x)
    (hdvd : ¬ n ∣ x) : |x / n + 1| - |-x / n + 1| = 1 := by
  simp only [Int.neg_ediv, hdvd, ↓reduceIte, Int.sign_eq_one_of_pos hn]
  have : 0 ≤ x / n := Int.ediv_nonneg hx.le hn.le
  rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
  ring

/-- For $`0 < q`, multiplying the natural residue {lean}`(p % q).toNat` by {lean}`j` and reducing
modulo {lean}`q` in $`\mathbb{N}` gives the integer residue {lean}`j * p % q`. -/
theorem natCast_toNat_emod_mul_mod {p : ℤ} {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (((p % q).toNat * j % q : ℕ) : ℤ) = j * p % q := by
  have h0 := Int.emod_nonneg p (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  push_cast [Int.toNat_of_nonneg h0]
  rw [mul_comm (j : ℤ)]
  exact (Int.mod_modEq p q).mul_right (j : ℤ)

/-- Every integer square has remainder $`0`, $`1`, or $`4` modulo $`8`. -/
theorem sq_emod_eight (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hs : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := (Int.mod_modEq a 8).symm.pow 2
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [hs, h] <;> norm_num

/-- For $`D \equiv 0, 1 \pmod 4` and any integer {lean}`f`, $`f^2 D \equiv 0, 1 \pmod 4`. -/
theorem sq_mul_emod_four_eq_zero_or_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℤ) :
    f ^ 2 * D % 4 = 0 ∨ f ^ 2 * D % 4 = 1 := by
  rw [Int.mul_emod, Int.sq_emod_four]
  rcases hD with hd | hd
  · simp [hd]
  · simp only [hd, mul_one]
    omega

/-- An integer {lean}`D` satisfies $`4 \mid D - D^2` if and only if {lean}`D % 4 = 0 ∨ D % 4 = 1`.
-/
theorem four_dvd_sub_sq_iff (D : ℤ) : (4 : ℤ) ∣ D - D ^ 2 ↔ D % 4 = 0 ∨ D % 4 = 1 := by
  grind [Int.dvd_iff_emod_eq_zero, Int.sq_emod_four]

/-- *Roots modulo $`p^2` and the discriminant.* An integer $`r` with $`p \mid 2r + b` and
$`p^2 \mid r^2 + b r + n` exists exactly when $`b^2 - 4n` is $`p^2 e` with $`e` congruent to $`0` or
$`1` modulo $`4`. -/
theorem exists_dvd_and_sq_dvd_iff (p b n : ℤ) :
    (∃ r : ℤ, p ∣ 2 * r + b ∧ p ^ 2 ∣ r ^ 2 + b * r + n) ↔
      ∃ e : ℤ, b ^ 2 - 4 * n = p ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  constructor
  · rintro ⟨r, ⟨s, hs⟩, ⟨m, hm⟩⟩
    refine ⟨s ^ 2 - 4 * m, by linear_combination (2 * r + b + p * s) * hs - 4 * hm, ?_⟩
    have h := Int.sq_emod_four s
    omega
  · rintro ⟨e, he, he'⟩
    -- `p e - b` is even, as `b² - 4n = p² e`, so `r = (p e - b) / 2` has `2r + b = p e`
    obtain ⟨r, hr⟩ : Even (p * e - b) := by
      have h : Even (b ^ 2 - 4 * n) ↔ Even (p ^ 2 * e) := by rw [he]
      simp [parity_simps] at h ⊢
      tauto
    obtain ⟨t, ht⟩ := (four_dvd_sub_sq_iff e).2 he'
    refine ⟨r, ⟨e, by linear_combination -hr⟩, -t, mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_⟩
    linear_combination (-(2 * r + b + p * e)) * hr - p ^ 2 * ht - he

/-- Every integer is $`k + n \cdot q` for some natural number $`k < n` and integer $`q`, when
$`n > 0`. -/
theorem exists_lt_eq_add_mul {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∃ k < n, ∃ q : ℤ, m = k + n * q := by
  have h0 := emod_nonneg m (by omega : (n : ℤ) ≠ 0)
  have hlt := emod_lt_of_pos m (by omega : (0 : ℤ) < n)
  refine ⟨(m % n).toNat, by omega, m / n, ?_⟩
  rw [toNat_of_nonneg h0, emod_add_mul_ediv]

end Int

namespace TauCeti

/-- *Reflected quotients.* For $`x \le T` with $`T \nmid b x`,
$`\lfloor b (T - x) / T\rfloor = b - 1 - \lfloor b x / T\rfloor`. -/
theorem natCast_mul_sub_div {T b x : ℕ} (hx : x ≤ T) (h : ¬ T ∣ b * x) :
    ((b * (T - x) / T : ℕ) : ℤ) = b - 1 - (b * x / T : ℕ) := by
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact h (by simp [Nat.le_zero.1 hx])
  have hT : (T : ℤ) ≠ 0 := by exact_mod_cast hT0
  push_cast [Nat.cast_sub hx]
  have hsplit : (b : ℤ) * (T - x) = -(b * x) + b * T := by ring
  have hdvd : ¬ (T : ℤ) ∣ b * x := by exact_mod_cast h
  rw [hsplit, Int.add_mul_ediv_right _ _ hT, Int.neg_ediv]
  simp only [hdvd, ↓reduceIte,
    Int.sign_natCast_of_ne_zero hT0]
  ring

/-- A set stable under adding {lean}`h` contains every integer above one of its elements and
congruent to it modulo {lean}`h`. -/
theorem mem_of_le_of_modEq {h : ℕ} {A : Set ℤ} {a b : ℤ} (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A)
    (hb : b ∈ A) (hle : b ≤ a) (hmod : b ≡ a [ZMOD h]) : a ∈ A := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have := Set.MapsTo.add_nsmul hA k.toNat hb
  rw [nsmul_eq_mul] at this
  convert this using 1
  rcases (Int.natCast_nonneg h).eq_or_lt with hh | hh
  · rw [← hh, zero_mul] at hk
    simp only [← hh, mul_zero, add_zero]
    omega
  · rw [Int.toNat_of_nonneg (nonneg_of_mul_nonneg_right (hk ▸ sub_nonneg.mpr hle) hh)]
    linear_combination hk

end TauCeti
