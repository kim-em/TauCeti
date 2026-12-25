/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer convergents and their signed errors

Write $`\operatorname{convergent}(\xi, n) = p_n / q_n` in lowest terms, with $`q_0 = 1`. This file
names the integers $`p_n =` {forward_lean (ns := Real)}`convNum (ξ : ℝ) n` and $`q_n =`
{forward_lean (ns := Real)}`convDen (ξ : ℝ) n` and the signed error
$`\operatorname{convErr}(\xi, n) = q_n \xi - p_n`, and proves the classical facts about them that
the theory of best approximations and the three-gap theorem are built from.

The integer data satisfy the recurrences $`q_{n+2} = a_{n+2} q_{n+1} + q_n` and
$`p_{n+2} = a_{n+2} p_{n+1} + p_n`, where $`a_{n+2}` is a natural number (Mathlib's partial
denominator {forward_lean (ns := Real)}`(GenContFract.of (ξ : ℝ)).partDens.get? (n + 1)`), and the
determinant identity $`p_n q_{n+1} - p_{n+1} q_n = (-1)^{n + 1}`.

The errors alternate in sign: before the expansion terminates, $`q_n \xi - p_n` is positive exactly
for even $`n`. From the alternation and the determinant identity, every error is controlled by its
neighbours:

* $`|q_n \xi - p_n| q_{n+1} + |q_{n+1} \xi - p_{n+1}| q_n = 1`, hence
  $`|q_n \xi - p_n| < 1 / q_{n+1}` if the expansion has not terminated at $`n + 1`;
* $`|q_n \xi - p_n| = a_{n+2} |q_{n+1} \xi - p_{n+1}| + |q_{n+2} \xi - p_{n+2}|`, hence the errors
  strictly decrease in absolute value.

The facts of {module}`TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic` about
{forward_lean (ns := Real)}`((ξ : ℝ).convergent n).num` and
{forward_lean (ns := Real)}`((ξ : ℝ).convergent n).den`, such as {name}`Real.num_convergent`,
{name}`Real.den_convergent` and {name}`Real.monotone_den_convergent`, apply to $`p_n` and $`q_n` by
unfolding {forward}`Real.convNum_def` and {forward}`Real.convDen_def`;
{forward}`Real.monotone_convDen` states the last one for $`q_n`.

Mathlib's {name}`GenContFract.abs_sub_convs_le` gives the bound $`|q_n \xi - p_n| \le 1 / q_{n+1}`
only non-strictly; the strict bound needs the next error to be nonzero.

## Main definitions

* {forward}`Real.convNum`, {forward}`Real.convDen`: the numerator and denominator of
  {forward_lean (ns := Real)}`(ξ : ℝ).convergent n`.
* {forward}`Real.convErr`: the signed error $`q_n \xi - p_n`.
* {forward}`Real.partQuot`: the natural partial quotient, with zero used after termination.

## Main statements

* {forward}`Real.convDen_add_two`, {forward}`Real.convNum_add_two`: the recurrences.
* {forward}`Real.convDen_one_eq_partQuot`, {forward}`Real.convDen_add_two_eq_partQuot_mul_add`: the
  first denominator and its recurrence expressed using {forward}`Real.partQuot`.
* {forward}`Real.partQuot_eq_zero_iff`, {forward}`Real.one_le_partQuot`: the digit is zero at
  termination and positive otherwise.
* {forward}`Real.convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen`: the determinant identity.
* {forward}`Real.exists_eq_mul_convDen_add_mul_convDen`: two consecutive pairs $`(q_n, p_n)`,
  $`(q_{n+1}, p_{n+1})` form a basis of $`\mathbb{Z}^2`.
* {forward}`Real.mul_sub_eq_mul_convErr_add_mul_convErr`: the error is linear in these coordinates,
  $`q \xi - p = a (q_n \xi - p_n) + b (q_{n+1} \xi - p_{n+1})` for
  $`(q, p) = a (q_n, p_n) + b (q_{n+1}, p_{n+1})`.
* {forward}`Real.not_terminatedAt_of_convDen_lt`: the expansion continues while the denominators
  grow.
* {forward}`Real.neg_one_pow_mul_convErr_pos`, {forward}`Real.convErr_eq_zero_iff`: before
  termination the error $`q_n \xi - p_n` has sign $`(-1)^n`; it vanishes exactly after termination.
* {forward}`Real.convErr_pos_iff`: the errors alternate in sign.
* {forward}`Real.abs_convErr_lt_inv_convDen_succ`, {forward}`Real.abs_convErr_le_inv_convDen_succ`:
  $`|q_n \xi - p_n| < 1 / q_{n+1}` if the expansion has not terminated at $`n + 1`, and $`\le`
  always.
* {forward}`Real.abs_convErr_succ_lt`, {forward}`Real.strictAnti_abs_convErr`: the errors strictly
  decrease in absolute value.

## References

* G. H. Hardy and E. M. Wright, _An Introduction to the Theory of Numbers_, 6th ed., ch. X,
  §§10.2, 10.4, 10.7 and 10.8.
* A. Ya. Khinchin, _Continued Fractions_, ch. I, §§2–4.
-/

public section

open GenContFract
open GenContFract (of)

namespace Real

variable {ξ : ℝ} {n : ℕ}

/-! ### Integer data -/

/-- The numerator $`p_n` of the {lean}`n`-th convergent
$`\operatorname{convergent}(\xi, n) = p_n / q_n` of {lean}`ξ`, in lowest terms. -/
noncomputable def convNum (ξ : ℝ) (n : ℕ) : ℤ := (ξ.convergent n).num

/-- The denominator $`q_n` of the {lean}`n`-th convergent
$`\operatorname{convergent}(\xi, n) = p_n / q_n` of {lean}`ξ`, in lowest terms. -/
noncomputable def convDen (ξ : ℝ) (n : ℕ) : ℕ := (ξ.convergent n).den

theorem convNum_def (ξ : ℝ) (n : ℕ) : ξ.convNum n = (ξ.convergent n).num := (rfl)

theorem convDen_def (ξ : ℝ) (n : ℕ) : ξ.convDen n = (ξ.convergent n).den := (rfl)

/-- The convergent is the reduced fraction $`p_n / q_n`. -/
theorem convergent_eq_convNum_div_convDen (ξ : ℝ) (n : ℕ) :
    ξ.convergent n = ξ.convNum n / ξ.convDen n :=
  (Rat.num_div_den _).symm

theorem convDen_pos (ξ : ℝ) (n : ℕ) : 0 < ξ.convDen n :=
  (ξ.convergent n).pos

theorem cast_convDen_pos (ξ : ℝ) (n : ℕ) : (0 : ℝ) < ξ.convDen n :=
  Nat.cast_pos.2 (convDen_pos ξ n)

/-- The denominators $`q_n` of the convergents of a real number are monotone. -/
theorem monotone_convDen (ξ : ℝ) : Monotone ξ.convDen :=
  fun _ _ h ↦ by simpa only [convDen_def] using monotone_den_convergent ξ h

theorem isCoprime_convNum_convDen (ξ : ℝ) (n : ℕ) : IsCoprime (ξ.convNum n) (ξ.convDen n : ℤ) :=
  Rat.isCoprime_num_den _

@[simp]
theorem convNum_zero (ξ : ℝ) : ξ.convNum 0 = ⌊ξ⌋ := by
  simp [convNum, convergent_zero]

@[simp]
theorem convDen_zero (ξ : ℝ) : ξ.convDen 0 = 1 := by
  simp [convDen, convergent_zero]

/-- $`q_1 = a_1`, where $`a_1` is the first partial denominator. -/
theorem convDen_one {a : ℕ} (ha : (of ξ).partDens.get? 0 = some (a : ℝ)) : ξ.convDen 1 = a := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := first_den_eq hs
  rw [← den_convergent, hb] at h
  exact_mod_cast h

/-- $`p_1 = a_1 \lfloor\xi\rfloor + 1`, where $`a_1` is the first partial denominator. -/
theorem convNum_one {a : ℕ} (ha : (of ξ).partDens.get? 0 = some (a : ℝ)) :
    ξ.convNum 1 = a * ⌊ξ⌋ + 1 := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := first_num_eq hs
  rw [← num_convergent, hb, of_partNum_eq_one (partNum_eq_s_a hs), of_h_eq_floor] at h
  exact_mod_cast h

/-- The recurrence $`q_{n+2} = a_{n+2} q_{n+1} + q_n`, where $`a_{n+2}` is the partial denominator
{lean}`(of ξ).partDens.get? (n + 1)`. -/
theorem convDen_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convDen (n + 2) = a * ξ.convDen (n + 1) + ξ.convDen n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := dens_recurrence hs rfl rfl
  rw [of_partNum_eq_one (partNum_eq_s_a hs), hb, one_mul, ← den_convergent, ← den_convergent,
    ← den_convergent] at h
  exact_mod_cast h

/-- The recurrence $`p_{n+2} = a_{n+2} p_{n+1} + p_n`, where $`a_{n+2}` is the partial denominator
{lean}`(of ξ).partDens.get? (n + 1)`. -/
theorem convNum_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convNum (n + 2) = a * ξ.convNum (n + 1) + ξ.convNum n := by
  obtain ⟨gp, hs, hb⟩ := exists_s_b_of_partDen ha
  have h := nums_recurrence hs rfl rfl
  rw [of_partNum_eq_one (partNum_eq_s_a hs), hb, one_mul, ← num_convergent, ← num_convergent,
    ← num_convergent] at h
  exact_mod_cast h

/-! ### Natural partial quotients

For irrational inputs, {name}`Irrational.not_of_terminatedAt` supplies the nontermination hypotheses
at every index.
-/

/-- The partial quotient $`a_{k+1}` of {lean}`ξ`, or zero if the expansion has terminated at
{lean}`k`. -/
noncomputable def partQuot (ξ : ℝ) (k : ℕ) : ℕ :=
  ⌊((of ξ).partDens.get? k).getD 0⌋₊

/-- {name}`partQuot` is the natural floor of the partial denominator, with zero as the default. -/
theorem partQuot_def (ξ : ℝ) (k : ℕ) :
    ξ.partQuot k = ⌊((of ξ).partDens.get? k).getD 0⌋₊ := (rfl)

variable {k : ℕ}

/-- Before termination, the partial denominator at {lean}`k` is the natural digit
{lean}`ξ.partQuot k`. -/
theorem partDens_get?_eq_some_partQuot_of_not_terminatedAt (h : ¬(of ξ).TerminatedAt k) :
    (of ξ).partDens.get? k = some (ξ.partQuot k : ℝ) := by
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h
  have hdigit : ξ.partQuot k = a := by
    simp only [partQuot_def, ha, Option.getD_some, Nat.floor_natCast]
  rw [hdigit, ha]

/-- If the digit at $`k + 1` exists, then $`q_{k+2} = a_{k+2} q_{k+1} + q_k`. -/
theorem convDen_add_two_eq_partQuot_mul_add (h : ¬(of ξ).TerminatedAt (k + 1)) :
    ξ.convDen (k + 2) = ξ.partQuot (k + 1) * ξ.convDen (k + 1) + ξ.convDen k :=
  convDen_add_two (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- If the first partial quotient exists, it equals the denominator {lean}`ξ.convDen 1`. -/
theorem convDen_one_eq_partQuot (h : ¬(of ξ).TerminatedAt 0) : ξ.convDen 1 = ξ.partQuot 0 :=
  convDen_one (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)

/-- The digit {lean}`ξ.partQuot k` vanishes exactly when the expansion has terminated at {lean}`k`.
-/
@[simp]
theorem partQuot_eq_zero_iff : ξ.partQuot k = 0 ↔ (of ξ).TerminatedAt k := by
  constructor
  · intro hzero
    by_contra h
    have hcast : (1 : ℝ) ≤ ξ.partQuot k :=
      of_one_le_get?_partDen (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)
    exact Nat.one_le_cast_iff_ne_zero.mp hcast hzero
  · intro h
    simp only [partQuot_def, terminatedAt_iff_partDen_none.mp h,
      Option.getD_none, Nat.floor_zero]

/-- The digit {lean}`ξ.partQuot k` is at least one if the expansion has not terminated at {lean}`k`.
-/
theorem one_le_partQuot (h : ¬(of ξ).TerminatedAt k) : 1 ≤ ξ.partQuot k :=
  Nat.one_le_iff_ne_zero.mpr (mt partQuot_eq_zero_iff.mp h)

/-- The denominators strictly increase from index $`1` on, as long as the expansion continues. -/
theorem convDen_succ_lt_convDen_add_two (h : ¬(of ξ).TerminatedAt (n + 1)) :
    ξ.convDen (n + 1) < ξ.convDen (n + 2) := by
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h
  have ha1 : 1 ≤ a := by exact_mod_cast of_one_le_get?_partDen ha
  rw [convDen_add_two ha]
  nlinarith [convDen_pos ξ n]

/-- The denominators are constant after termination, so an increase $`q_n < q_{n+1}` shows that the
expansion has not terminated at {lean}`n`. -/
theorem not_terminatedAt_of_convDen_lt (h : ξ.convDen n < ξ.convDen (n + 1)) :
    ¬(of ξ).TerminatedAt n := fun ht ↦
  h.ne' (by rw [convDen_def, convDen_def, convergent_eq_of_terminatedAt ht n.le_succ])

/-- The denominators of the convergents of an irrational number strictly increase from index $`1`
on. -/
theorem strictMono_convDen_succ (hξ : Irrational ξ) : StrictMono fun n ↦ ξ.convDen (n + 1) :=
  strictMono_nat_of_lt_succ fun _ ↦ convDen_succ_lt_convDen_add_two (hξ.not_of_terminatedAt _)

/-- The determinant identity $`p_n q_{n+1} - p_{n+1} q_n = (-1)^{n + 1}`, as long as the expansion
has not terminated at {lean}`n`. -/
theorem convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen (h : ¬(of ξ).TerminatedAt n) :
    ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n = (-1) ^ (n + 1) := by
  have hdet := of_nums_mul_dens_succ_sub h
  rw [← num_convergent, ← num_convergent, ← den_convergent, ← den_convergent] at hdet
  have hR : (ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n : ℝ) =
      (-1) ^ (n + 1) := by
    simp only [convNum_def, convDen_def]
    linear_combination hdet
  exact_mod_cast hR

/-- As long as the expansion has not terminated at {lean}`n`, the pairs $`(q_n, p_n)` and
$`(q_{n+1}, p_{n+1})` form a basis of $`\mathbb{Z}^2`, by the determinant identity: every pair of
integers $`(q, p)` is an integer combination $`a (q_n, p_n) + b (q_{n+1}, p_{n+1})`. -/
theorem exists_eq_mul_convDen_add_mul_convDen (h : ¬(of ξ).TerminatedAt n) (q p : ℤ) :
    ∃ a b : ℤ, q = a * ξ.convDen n + b * ξ.convDen (n + 1) ∧
      p = a * ξ.convNum n + b * ξ.convNum (n + 1) := by
  have hdet := convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen h
  have hD : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  exact ⟨(-1) ^ (n + 1) * (p * ξ.convDen (n + 1) - q * ξ.convNum (n + 1)),
    (-1) ^ (n + 1) * (q * ξ.convNum n - p * ξ.convDen n),
    by linear_combination (-q) * hD - q * (-1) ^ (n + 1) * hdet,
    by linear_combination (-p) * hD - p * (-1) ^ (n + 1) * hdet⟩

/-! ### The signed error -/

/-- The signed error $`q_n \xi - p_n` of the {lean}`n`-th convergent $`p_n / q_n` of {lean}`ξ`. -/
noncomputable def convErr (ξ : ℝ) (n : ℕ) : ℝ := ξ.convDen n * ξ - ξ.convNum n

theorem convErr_def (ξ : ℝ) (n : ℕ) : ξ.convErr n = ξ.convDen n * ξ - ξ.convNum n := (rfl)

/-- The error is linear in the coordinates of {name}`exists_eq_mul_convDen_add_mul_convDen`: if
$`(q, p) = a (q_n, p_n) + b (q_{n+1}, p_{n+1})`, then
$`q \xi - p = a (q_n \xi - p_n) + b (q_{n+1} \xi - p_{n+1})`.
-/
theorem mul_sub_eq_mul_convErr_add_mul_convErr {q p a b : ℤ}
    (hq : q = a * ξ.convDen n + b * ξ.convDen (n + 1))
    (hp : p = a * ξ.convNum n + b * ξ.convNum (n + 1)) :
    q * ξ - p = a * ξ.convErr n + b * ξ.convErr (n + 1) := by
  rw [convErr_def, convErr_def, hq, hp]
  push_cast
  ring

theorem convErr_eq_convDen_mul_sub_convergent (ξ : ℝ) (n : ℕ) :
    ξ.convErr n = ξ.convDen n * (ξ - ξ.convergent n) := by
  have hq := (cast_convDen_pos ξ n).ne'
  rw [convErr_def, convergent_eq_convNum_div_convDen]
  push_cast
  field_simp

/-- The zeroth error is the fractional part: $`q_0 \xi - p_0 = \xi - \lfloor\xi\rfloor`. -/
@[simp]
theorem convErr_zero (ξ : ℝ) : ξ.convErr 0 = Int.fract ξ := by
  simp [convErr_def, Int.self_sub_floor]

/-- The errors satisfy the same recurrence as the integer data:
$`q_{n+2} \xi - p_{n+2} = a_{n+2} (q_{n+1} \xi - p_{n+1}) + (q_n \xi - p_n)`. -/
theorem convErr_add_two {a : ℕ} (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    ξ.convErr (n + 2) = a * ξ.convErr (n + 1) + ξ.convErr n := by
  simp only [convErr_def, convDen_add_two ha, convNum_add_two ha]
  push_cast
  ring

/-- The determinant identity for the errors:
$`(q_n \xi - p_n) q_{n+1} - (q_{n+1} \xi - p_{n+1}) q_n = (-1)^n`. -/
theorem convErr_mul_convDen_succ_sub_convErr_succ_mul_convDen (h : ¬(of ξ).TerminatedAt n) :
    ξ.convErr n * ξ.convDen (n + 1) - ξ.convErr (n + 1) * ξ.convDen n = (-1) ^ n := by
  have hdet : (ξ.convNum n * ξ.convDen (n + 1) - ξ.convNum (n + 1) * ξ.convDen n : ℝ) =
      (-1) ^ (n + 1) := by
    exact_mod_cast convNum_mul_convDen_succ_sub_convNum_succ_mul_convDen h
  rw [convErr_def, convErr_def]
  linear_combination -hdet

/-- Before termination, the error $`q_n \xi - p_n` is nonzero and has the sign of $`(-1)^n`. -/
theorem neg_one_pow_mul_convErr_pos (h : ¬(of ξ).TerminatedAt n) :
    0 < (-1) ^ n * ξ.convErr n := by
  rw [convErr_eq_convDen_mul_sub_convergent, mul_left_comm]
  exact mul_pos (cast_convDen_pos ξ n) (neg_one_pow_mul_sub_convergent_pos ξ h)

/-- The error $`q_n \xi - p_n` vanishes once the expansion has terminated. -/
theorem convErr_eq_zero_of_terminatedAt (h : (of ξ).TerminatedAt n) : ξ.convErr n = 0 := by
  rw [convErr_eq_convDen_mul_sub_convergent, convergent_eq_self_of_terminatedAt h, sub_self,
    mul_zero]

/-- The error vanishes exactly when the expansion has terminated. -/
theorem convErr_eq_zero_iff : ξ.convErr n = 0 ↔ (of ξ).TerminatedAt n :=
  ⟨fun h ↦ by_contra fun ht ↦ (neg_one_pow_mul_convErr_pos ht).ne' (by rw [h, mul_zero]),
    convErr_eq_zero_of_terminatedAt⟩

theorem convErr_ne_zero (h : ¬(of ξ).TerminatedAt n) : ξ.convErr n ≠ 0 :=
  mt convErr_eq_zero_iff.1 h

theorem abs_convErr_pos (h : ¬(of ξ).TerminatedAt n) : 0 < |ξ.convErr n| :=
  abs_pos.2 (convErr_ne_zero h)

/-- The error $`q_n \xi - p_n` has sign $`(-1)^n` or vanishes. -/
theorem neg_one_pow_mul_convErr_nonneg (ξ : ℝ) (n : ℕ) : 0 ≤ (-1) ^ n * ξ.convErr n := by
  by_cases h : (of ξ).TerminatedAt n
  · rw [convErr_eq_zero_of_terminatedAt h, mul_zero]
  · exact (neg_one_pow_mul_convErr_pos h).le

/-- The absolute error is $`(-1)^n (q_n \xi - p_n)`; this holds after termination too, where both
sides vanish. -/
theorem abs_convErr (ξ : ℝ) (n : ℕ) : |ξ.convErr n| = (-1) ^ n * ξ.convErr n := by
  rw [← abs_of_nonneg (neg_one_pow_mul_convErr_nonneg ξ n), abs_mul, abs_neg_one_pow, one_mul]

/-- *Alternation of the convergents.* Before termination, the error $`q_n \xi - p_n` is positive
exactly for even {lean}`n`: the even convergents lie below {lean}`ξ` and the odd ones above. -/
theorem convErr_pos_iff (h : ¬(of ξ).TerminatedAt n) : 0 < ξ.convErr n ↔ Even n := by
  have hpos := neg_one_pow_mul_convErr_pos h
  rcases n.even_or_odd with he | ho
  · rw [he.neg_one_pow, one_mul] at hpos
    exact iff_of_true hpos he
  · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hpos
    exact iff_of_false hpos.not_gt (Nat.not_even_iff_odd.2 ho)

/-- Before termination, the error $`q_n \xi - p_n` is negative exactly for odd {lean}`n`. -/
theorem convErr_neg_iff (h : ¬(of ξ).TerminatedAt n) : ξ.convErr n < 0 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← convErr_pos_iff h]
  exact ⟨fun h' ↦ h'.not_gt, fun h' ↦ (not_lt.1 h').lt_of_ne (convErr_ne_zero h)⟩

/-- $`|q_n \xi - p_n| q_{n+1} + |q_{n+1} \xi - p_{n+1}| q_n = 1`, as long as the expansion has not
terminated at {lean}`n`. -/
theorem abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen
    (h : ¬(of ξ).TerminatedAt n) :
    |ξ.convErr n| * ξ.convDen (n + 1) + |ξ.convErr (n + 1)| * ξ.convDen n = 1 := by
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [abs_convErr, abs_convErr, pow_succ]
  linear_combination (-1) ^ n * convErr_mul_convDen_succ_sub_convErr_succ_mul_convDen h + hsq

/-- $`|q_n \xi - p_n| < 1 / q_{n+1}`, as long as the expansion has not terminated at $`n + 1`. -/
theorem abs_convErr_lt_inv_convDen_succ (h : ¬(of ξ).TerminatedAt (n + 1)) :
    |ξ.convErr n| < 1 / ξ.convDen (n + 1) := by
  have key := abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen
    (mt (terminated_stable n.le_succ) h)
  have hpos : 0 < |ξ.convErr (n + 1)| * ξ.convDen n :=
    mul_pos (abs_convErr_pos h) (cast_convDen_pos ξ n)
  rw [lt_div_iff₀ (cast_convDen_pos ξ (n + 1))]
  linarith

/-- $`|q_n \xi - p_n| \le 1 / q_{n+1}` for every real number. The inequality is strict as long as
the expansion has not terminated at $`n + 1`, by {name}`Real.abs_convErr_lt_inv_convDen_succ`. -/
theorem abs_convErr_le_inv_convDen_succ (ξ : ℝ) (n : ℕ) :
    |ξ.convErr n| ≤ 1 / ξ.convDen (n + 1) := by
  have hq := cast_convDen_pos ξ n
  have h := abs_sub_convergent_le ξ n
  simp only [← convDen_def] at h
  rw [convErr_eq_convDen_mul_sub_convergent, abs_mul, abs_of_pos hq]
  calc ξ.convDen n * |ξ - ξ.convergent n|
      ≤ ξ.convDen n * (1 / (ξ.convDen n * ξ.convDen (n + 1))) := by gcongr
    _ = 1 / ξ.convDen (n + 1) := by field_simp

/-- $`|q_n \xi - p_n| = a_{n+2} |q_{n+1} \xi - p_{n+1}| + |q_{n+2} \xi - p_{n+2}|`, where $`a_{n+2}`
is the partial denominator {lean}`(of ξ).partDens.get? (n + 1)`. -/
theorem abs_convErr_eq_mul_abs_convErr_succ_add {a : ℕ}
    (ha : (of ξ).partDens.get? (n + 1) = some (a : ℝ)) :
    |ξ.convErr n| = a * |ξ.convErr (n + 1)| + |ξ.convErr (n + 2)| := by
  rw [abs_convErr, abs_convErr, abs_convErr, convErr_add_two ha]
  ring

/-- The errors strictly decrease in absolute value, $`|q_{n+1} \xi - p_{n+1}| < |q_n \xi - p_n|`, as
long as the expansion has not terminated at {lean}`n`. -/
theorem abs_convErr_succ_lt (h : ¬(of ξ).TerminatedAt n) :
    |ξ.convErr (n + 1)| < |ξ.convErr n| := by
  have hn := abs_convErr_pos h
  by_cases h₁ : (of ξ).TerminatedAt (n + 1)
  · rwa [convErr_eq_zero_iff.2 h₁, abs_zero]
  obtain ⟨a, ha⟩ := exists_nat_partDens_get?_eq h₁
  have hn₁ := abs_convErr_pos h₁
  rw [abs_convErr_eq_mul_abs_convErr_succ_add ha]
  by_cases h₂ : (of ξ).TerminatedAt (n + 2)
  · -- The last partial denominator is at least `2`.
    have ha₂ : (2 : ℝ) ≤ a := two_le_of_partDen_of_terminatedAt_succ ha h₂
    rw [convErr_eq_zero_iff.2 h₂, abs_zero, add_zero]
    nlinarith
  · have ha₁ : (1 : ℝ) ≤ a := of_one_le_get?_partDen ha
    nlinarith [abs_convErr_pos h₂]

/-- The errors of the convergents of an irrational number strictly decrease in absolute value. -/
theorem strictAnti_abs_convErr (hξ : Irrational ξ) : StrictAnti fun n ↦ |ξ.convErr n| :=
  strictAnti_nat_of_succ_lt fun n ↦ abs_convErr_succ_lt (hξ.not_of_terminatedAt n)

end Real
