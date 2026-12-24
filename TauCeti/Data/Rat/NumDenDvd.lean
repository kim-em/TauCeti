/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Numerator and denominator of a rational multiplier between integers

If $`a' = r \cdot a` with $`a, a' \in \mathbb{Z}` and $`r \in \mathbb{Q}`, then the denominator of
$`r` divides $`a` and the numerator of $`r` divides $`a'`. This is Mathlib's {name}`Rat.den_dvd` and
{name}`Rat.num_dvd` for the fraction {name}`Rat.divInt` of $`a'` and $`a`, restated for a rational
$`r` given by the relation it satisfies rather than as an explicit quotient, so that it applies with
no case split on $`a = 0` at the point of use. It is what turns a rational scaling between two
integral objects into integer divisibilities, as for the scaling $`(A, B) \mapsto (r^4A, r^6B)`
between two integral short Weierstrass equations.

Also proves the nonnegative specialization {forward}`Rat.den_dvd_iff_exists_mul_natCast_eq` and
simultaneous denominator clearing across a {name}`Finset` of nonnegative rationals
({forward}`Finset.exists_nat_mul_eq_natCast`).

## Main results

* {forward}`Rat.den_dvd_of_intCast_eq_mul_intCast`: $`a' = r \cdot a` implies
  $`\operatorname{den}(r) \mid a`.
* {forward}`Rat.num_dvd_of_intCast_eq_mul_intCast`: $`a' = r \cdot a` implies
  {forward_lean}`(r : ℚ).num ∣ (a' : ℤ)`.
* {forward}`Rat.den_dvd_iff_exists_eq_intCast_div`: for $`n \ne 0`, $`\operatorname{den}(r) \mid n`
  exactly when $`r = k / n` for an integer $`k`.
* {forward}`Rat.den_dvd_iff_exists_mul_intCast_eq`: $`\operatorname{den}(r) \mid a` exactly when
  $`r \cdot a` is an integer.
* {forward}`Rat.exists_mul_factorial_eq_intCast`: {forward_lean}`(q : ℚ) * (n : ℕ).factorial` is an
  integer when {forward_lean}`(q : ℚ).den ≤ (n : ℕ)`.
* {forward}`Rat.den_dvd_iff_exists_mul_natCast_eq`: for $`0 \le r`, $`\operatorname{den}(r) \mid n`
  exactly when $`r \cdot n` is a natural number.
* {forward}`Finset.exists_nat_mul_eq_natCast`: nonnegative rational families on a {name}`Finset`
  clear denominators simultaneously.
-/

public section

namespace Rat

variable {a a' : ℤ}

/-- A rational {lean}`r` with $`a' = r \cdot a` for integers $`a \ne 0` and {lean}`a'` is the
fraction {lean}`a' /. a`. -/
private theorem eq_divInt_of_intCast_eq_mul_intCast {r : ℚ} (h : (a' : ℚ) = r * a) (ha : a ≠ 0) :
    r = divInt a' a := by
  rw [divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr ha)]
  exact h.symm

/-- *The denominator of a rational multiplier between integers divides the multiplicand*: if
$`a' = r \cdot a` with $`a, a'` integers, then $`\operatorname{den}(r) \mid a`. -/
theorem den_dvd_of_intCast_eq_mul_intCast (r : ℚ) (h : (a' : ℚ) = r * a) : (r.den : ℤ) ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero _
  · rw [eq_divInt_of_intCast_eq_mul_intCast h ha]
    exact den_dvd a' a

/-- *The numerator of a rational multiplier between integers divides the result*: if
$`a' = r \cdot a` with $`a, a'` integers, then {lean}`r.num ∣ a'`. -/
theorem num_dvd_of_intCast_eq_mul_intCast (r : ℚ) (h : (a' : ℚ) = r * a) : r.num ∣ a' := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : a' = 0 := by simpa using h
    simp [this]
  · rw [eq_divInt_of_intCast_eq_mul_intCast h ha]
    exact num_dvd a' ha

/-- For $`n \ne 0`, the denominator of {lean}`r` divides {lean}`n` exactly when {lean}`r` is an
integer multiple of $`1 / n`. -/
theorem den_dvd_iff_exists_eq_intCast_div {r : ℚ} {n : ℕ} (hn : n ≠ 0) :
    r.den ∣ n ↔ ∃ k : ℤ, r = k / n := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num * c, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hc0 : (c : ℚ) ≠ 0 := by
      rintro h
      exact hn (by simpa [hc] using h)
    rw [hc, Int.cast_mul, Nat.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hc0,
      num_div_den]
  · have h : ((k : ℤ) : ℚ) = r * (n : ℤ) := by
      rw [hk, Int.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact Int.natCast_dvd_natCast.mp (den_dvd_of_intCast_eq_mul_intCast r h)

/-- *A rational multiple of an integer is an integer exactly when the denominator divides it*:
$`\operatorname{den}(r) \mid a` if and only if $`r \cdot a` is an integer. -/
theorem den_dvd_iff_exists_mul_intCast_eq (r : ℚ) (a : ℤ) :
    (r.den : ℤ) ∣ a ↔ ∃ z : ℤ, r * a = z := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨r.num * c, ?_⟩, fun ⟨z, hz⟩ ↦ den_dvd_of_intCast_eq_mul_intCast r hz.symm⟩
  rw [hc, Int.cast_mul, Int.cast_natCast, ← mul_assoc, mul_den_eq_num, Int.cast_mul]

/-- A rational {lean}`q` becomes an integer after multiplication by {lean}`n.factorial` as soon as
{lean}`q.den ≤ n`: the factorial case of {name}`Rat.den_dvd_iff_exists_mul_intCast_eq`. -/
theorem exists_mul_factorial_eq_intCast (q : ℚ) {n : ℕ} (hn : q.den ≤ n) :
    ∃ a : ℤ, q * n.factorial = a := by
  simpa only [Int.cast_natCast] using (den_dvd_iff_exists_mul_intCast_eq q (n.factorial : ℕ)).1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial q.den_pos hn))

/-- *A nonnegative rational multiple of a natural number is a natural number exactly when the
denominator divides it*: for $`0 \le r`, {lean}`r.den ∣ n` if and only if $`r \cdot n` is a natural
number. -/
theorem den_dvd_iff_exists_mul_natCast_eq {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    r.den ∣ n ↔ ∃ k : ℕ, r * n = k := by
  rw [← Int.natCast_dvd_natCast, den_dvd_iff_exists_mul_intCast_eq r (n : ℤ)]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.toNat, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by exact_mod_cast hk⟩⟩
  have hz0 : 0 ≤ z := by
    have hq : (0 : ℚ) ≤ (z : ℚ) := by
      rw [← hz]
      exact mul_nonneg hr (by exact_mod_cast Nat.zero_le n)
    exact_mod_cast hq
  rw [← Int.cast_natCast (R := ℚ) z.toNat, Int.toNat_of_nonneg hz0]
  exact_mod_cast hz

end Rat

namespace Finset

/-- Any finite subset of a nonnegative rational family $`x : \iota \to \mathbb{Q}` clears
denominators simultaneously to natural numbers. -/
theorem exists_nat_mul_eq_natCast {ι : Type*} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ (D : ℕ) (k : ι → ℕ), 0 < D ∧ ∀ i ∈ s, (D : ℚ) * x i = (k i : ℚ) := by
  classical
  let D : ℕ := ∏ i ∈ s, (x i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (x i).pos
  have hex : ∀ i : s, ∃ m : ℕ, x i.val * D = m := fun i ↦
    (Rat.den_dvd_iff_exists_mul_natCast_eq (hx i.val i.property) D).mp
      (Finset.dvd_prod_of_mem _ i.property)
  choose k hk using hex
  refine ⟨D, fun i ↦ if hi : i ∈ s then k ⟨i, hi⟩ else 0, hD, fun i hi ↦ ?_⟩
  simp only [hi, ↓reduceDIte]
  rw [mul_comm, hk ⟨i, hi⟩]

end Finset

end
