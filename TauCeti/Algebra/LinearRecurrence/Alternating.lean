/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.LinearRecurrence.Monotone
import scripts.DocRoles

set_option doc.verso true

/-!
# The alternating rank-two recurrence

For integers $`b` and $`c`, {forward_lean}`TauCeti.rankTwoDenom b c x₀ x₁` is the sequence with
initial values $`x_0`, $`x_1` satisfying

{forward_lean (ns := TauCeti)}`fun (b c : ℤ) (d : ℕ → ℤ) (n : ℕ) => d (n + 2) = (if Even n then b else c) * d (n + 1) - d n`,

which alternates the multipliers $`b` and $`c`. Along alternating mutations in two directions of a
cluster seed whose exchange matrix has entries $`b` and $`-c` (up to sign), the two coordinates of
the denominator vectors follow this recurrence. Stepping by four gives the constant-coefficient
recurrence $`d(n + 4) = (b \cdot c - 2) \cdot d(n + 2) - d(n)`, so for $`4 \le b \cdot c` the
results of {module}`TauCeti.Algebra.LinearRecurrence.Monotone` apply to the even and odd
subsequences.

## Main results

* {forward}`TauCeti.rankTwoDenom_add_four`: the four-step constant-coefficient recurrence.
* {forward}`TauCeti.eq_rankTwoDenom`: every solution of the alternating recurrence is
  {forward (full := TauCeti.rankTwoDenom)}`rankTwoDenom`.
* {forward}`TauCeti.rankTwoDenom_first_pos` and {forward}`TauCeti.rankTwoDenom_second_nonneg`:
  positivity of the solutions starting from $`(1, c)` and from $`(0, 1)` when $`4 \le b \cdot c`.
* {forward}`TauCeti.strictMono_rankTwoDenom_second_odd`: the odd terms of the solution starting from
  $`(0, 1)` are strictly increasing when $`4 \le b \cdot c`.

## References

* S. Fomin and A. Zelevinsky, _Cluster algebras II: Finite type classification_,
  Inventiones Mathematicae 154 (2003), §5.
-/

public section

namespace TauCeti

/-- The integer recurrence
$`d_{n+2} = (\text{if } \operatorname{Even}(n) \text{ then } b \text{ else } c) \cdot d_{n+1} - d_n`
governing the denominator vectors along alternating mutations in two directions. -/
def rankTwoDenom (b c x₀ x₁ : ℤ) : ℕ → ℤ
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
    (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n

@[simp]
theorem rankTwoDenom_zero (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 0 = x₀ :=
  (rfl)

@[simp]
theorem rankTwoDenom_one (b c x₀ x₁ : ℤ) : rankTwoDenom b c x₀ x₁ 1 = x₁ :=
  (rfl)

@[simp]
theorem rankTwoDenom_add_two (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 2) =
      (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n :=
  (rfl)

/-- Stepping by four turns the alternating recurrence into a constant-coefficient linear
recurrence with multiplier $`b \cdot c - 2`. -/
theorem rankTwoDenom_add_four (b c x₀ x₁ : ℤ) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 4) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (n + 2) - rankTwoDenom b c x₀ x₁ n := by
  by_cases h : Even n <;> simp [rankTwoDenom_add_two, Nat.even_add_one, h] <;> ring

/-- A sequence with the initial values {lean}`x₀`, {lean}`x₁` satisfying the alternating recurrence
is {lean}`rankTwoDenom b c x₀ x₁`. -/
theorem eq_rankTwoDenom {b c x₀ x₁ : ℤ} {f : ℕ → ℤ} (h0 : f 0 = x₀) (h1 : f 1 = x₁)
    (hrec : ∀ n, f (n + 2) = (if Even n then b else c) * f (n + 1) - f n) :
    f = rankTwoDenom b c x₀ x₁ := by
  have key (n : ℕ) :
      f n = rankTwoDenom b c x₀ x₁ n ∧ f (n + 1) = rankTwoDenom b c x₀ x₁ (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [hrec, ih.1, ih.2, rankTwoDenom_add_two]⟩
  exact funext fun n ↦ (key n).1

/-- When $`1 \le c` and $`4 \le b \cdot c`, the first coordinate of the rank-two denominator
recurrence stays strictly positive. -/
theorem rankTwoDenom_first_pos {b c : ℤ} (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ) :
    0 < rankTwoDenom b c 1 c n := by
  have _hb : 1 ≤ b := by nlinarith
  have h2 : rankTwoDenom b c 1 c 2 = b * c - 1 := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 1 c 3 = c * (b * c - 1) - c := by
    simp [rankTwoDenom, Nat.not_even_one]
  have heven := nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 1 c (2 * m))
    (by omega) zero_le_one (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; nlinarith)
    fun m ↦ rankTwoDenom_add_four b c 1 c (2 * m)
  have hodd := nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 1 c (2 * m + 1))
    (by omega) (by simp; omega)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; nlinarith)
    fun m ↦ rankTwoDenom_add_four b c 1 c (2 * m + 1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact zero_lt_one.trans_le
      ((monotone_nat_of_le_succ fun m ↦ (heven m).2) (Nat.zero_le m))
  · exact (show (0 : ℤ) < c by omega).trans_le
      ((monotone_nat_of_le_succ fun m ↦ (hodd m).2) (Nat.zero_le m))

/-- When $`4 \le b \cdot c`, the odd subsequence of the second denominator coordinate is strictly
increasing. -/
theorem strictMono_rankTwoDenom_second_odd {b c : ℤ} (hbc : 4 ≤ b * c) :
    StrictMono fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1) := by
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  have hstep := nonneg_and_lt_succ_of_linearRec₂
    (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
    (k := b * c - 2) (by omega) (by simp)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
    fun m ↦ rankTwoDenom_add_four b c 0 1 (2 * m + 1)
  exact strictMono_nat_of_lt_succ fun m ↦ (hstep m).2

/-- When $`1 \le b` and $`4 \le b \cdot c`, the second coordinate of the rank-two denominator
recurrence stays nonnegative. -/
theorem rankTwoDenom_second_nonneg {b c : ℤ} (hb : 1 ≤ b) (hbc : 4 ≤ b * c)
    (n : ℕ) : 0 ≤ rankTwoDenom b c 0 1 n := by
  have h2 : rankTwoDenom b c 0 1 2 = b := by
    simp [rankTwoDenom]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; omega)
      (fun m ↦ rankTwoDenom_add_four b c 0 1 (2 * m)) m).1
  · exact zero_le_one.trans
      ((strictMono_rankTwoDenom_second_odd hbc).monotone (Nat.zero_le m))

end TauCeti
