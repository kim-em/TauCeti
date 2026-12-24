/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Recurrences of the Catalan numbers

Mathlib defines {name}`catalan` by the convolution recurrence and proves
{forward_lean}`(n + 1) * catalan n = Nat.centralBinom n`. Combined with the ratio recurrence of the
central binomial coefficients, this gives the first-order recurrence
{forward_lean}`(n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n`. This is the form in which
Catalan numbers arise as solutions of linear moment recurrences, such as the even moments of the
semicircle law.

The signed Catalan numbers $`(-1)^k C_k` satisfy the Catalan recurrence up to a sign:
$`\sum_{i \le k} (-1)^i C_i (-1)^{k-i} C_{k-i} = (-1)^k C_{k+1}`. This is the recurrence satisfied
by the Möbius function $`\mu(\hat{0}, \hat{1})` of the lattice of noncrossing partitions.

## Main results

* {forward}`Nat.catalan_le_four_pow` — the exponential bound $`C_n \le 4^n`.
* {forward}`Nat.add_two_mul_catalan_succ` — the first-order recurrence
  $`(n + 2) C_{n+1} = 2 (2n + 1) C_n`.
* {forward}`Nat.catalan_pos`, {forward}`Nat.catalan_lt_catalan_succ`,
  {forward}`Nat.catalan_succ_lt_four_mul`, {forward}`Nat.monotone_catalan`,
  {forward}`Nat.self_le_catalan` — growth of the Catalan numbers read off from the first-order
  recurrence: $`0 < C_n`, $`C_n < C_{n+1} < 4 C_n` for $`0 < n`, and $`n \le C_n`.
* {forward}`Nat.catalan_four` — the value $`C_4 = 14`.
* {forward}`Nat.catalan_add_mul_prod_range` — the iterated recurrence in a field:
  $`C_{\alpha + j} (\alpha + 1) \cdots (\alpha + j + 1) = \binom{2\alpha}{\alpha} \cdot 4^j \cdot (\alpha + 1/2) \cdots (\alpha + j - 1/2)`.
* {forward}`Nat.mul_add_one_le_centralBinom_iff` — $`n (r + 1) \le \binom{2r}{r} \iff n \le C_r`.
* {forward}`TauCeti.sum_range_neg_one_pow_mul_catalan` — the convolution of the signed Catalan
  numbers.
-/

public section

namespace Nat

/-- The Catalan numbers have exponential growth bounded by $`4^n`. -/
theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  calc
    catalan n ≤ n.centralBinom := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.div_le_self _ _
    _ ≤ 4 ^ n := centralBinom_le_four_pow n

/-- The first-order recurrence $`(n + 2) C_{n+1} = 2 (2n + 1) C_n` of the Catalan numbers. -/
theorem add_two_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.eq_of_mul_eq_mul_left n.succ_pos
  calc
    (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (n + 1).centralBinom := by
      rw [← succ_mul_catalan_eq_centralBinom]
    _ = 2 * (2 * n + 1) * n.centralBinom := Nat.succ_mul_centralBinom_succ n
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
      rw [← succ_mul_catalan_eq_centralBinom]
      ring

/-- The fourth Catalan number: $`C_4 = 14`. -/
theorem catalan_four : catalan 4 = 14 := by
  have h : 5 * catalan 4 = 70 := by simpa [catalan_three] using add_two_mul_catalan_succ 3
  omega

/-- The Catalan numbers are positive. -/
theorem catalan_pos (n : ℕ) : 0 < catalan n :=
  Nat.pos_of_ne_zero fun h => centralBinom_ne_zero n <| by
    rw [← succ_mul_catalan_eq_centralBinom, h, mul_zero]

/-- From index one on, the Catalan numbers increase strictly: $`C_n < C_{n+1}` for $`0 < n`. -/
theorem catalan_lt_catalan_succ {n : ℕ} (hn : 0 < n) : catalan n < catalan (n + 1) := by
  have h := add_two_mul_catalan_succ n
  have hc := catalan_pos n
  nlinarith

/-- Consecutive Catalan numbers grow by a factor less than four: $`C_{n+1} < 4 C_n`. -/
theorem catalan_succ_lt_four_mul (n : ℕ) : catalan (n + 1) < 4 * catalan n := by
  have h := add_two_mul_catalan_succ n
  have hc := catalan_pos n
  nlinarith

/-- The Catalan numbers are monotone; $`C_0 = C_1 = 1` is the only repetition. -/
theorem monotone_catalan : Monotone catalan := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [catalan_zero, catalan_one]
  · exact (catalan_lt_catalan_succ hn).le

/-- The Catalan numbers dominate their index: $`n \le C_n`. -/
theorem self_le_catalan (n : ℕ) : n ≤ catalan n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [catalan_one]
    · exact ih.trans_lt (catalan_lt_catalan_succ hn)

/-- The inequality $`n (r + 1) \le \binom{2r}{r}` says exactly that $`n \le C_r`, by
$`(r + 1) C_r = \binom{2r}{r}`. -/
theorem mul_add_one_le_centralBinom_iff {n r : ℕ} :
    n * (r + 1) ≤ r.centralBinom ↔ n ≤ catalan r := by
  rw [← succ_mul_catalan_eq_centralBinom, mul_comm (r + 1)]
  exact Nat.mul_le_mul_right_iff r.succ_pos

/-- The first-order recurrence iterated {lean}`j` times, in a field:
$`C_{\alpha + j} (\alpha + 1) \cdots (\alpha + j + 1)` is
$`\binom{2\alpha}{\alpha} \cdot 4^j \cdot (\alpha + 1/2) \cdots (\alpha + j - 1/2)`. -/
theorem catalan_add_mul_prod_range {K : Type*} [Field K] [NeZero (2 : K)] (α j : ℕ) :
    (catalan (α + j) : K) * ∏ m ∈ Finset.range (j + 1), ((α : K) + ((m : K) + 1)) =
      α.centralBinom * 4 ^ j * ∏ m ∈ Finset.range j, ((α : K) + ((m : K) + 1 / 2)) := by
  have hrec (k : ℕ) : ((k : K) + 2) * catalan (k + 1) = 4 * ((k : K) + 1 / 2) * catalan k := by
    have h := congrArg (Nat.cast : ℕ → K) (add_two_mul_catalan_succ k)
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    push_cast at h
    linear_combination h - 2 * catalan k * h2
  have h := TauCeti.prod_range_mul_eq_prod_range_mul (a := fun k : ℕ ↦ (k : K) + 2)
    (b := fun k : ℕ ↦ 4 * ((k : K) + 1 / 2)) (t := fun k ↦ (catalan k : K)) hrec α j
  have hA : ∏ i ∈ Finset.range j, ((↑(α + i) : K) + 2) =
      ∏ m ∈ Finset.range j, ((α : K) + ((↑(m + 1) : K) + 1)) :=
    Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
  have hB : ∏ i ∈ Finset.range j, 4 * ((↑(α + i) : K) + 1 / 2) =
      4 ^ j * ∏ m ∈ Finset.range j, ((α : K) + ((m : K) + 1 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)
  rw [hA, hB] at h
  rw [Finset.prod_range_succ', ← succ_mul_catalan_eq_centralBinom, Nat.cast_mul, Nat.cast_succ,
    Nat.cast_zero]
  linear_combination ((α : K) + 1) * h

end Nat

open Finset

namespace TauCeti

/-- The convolution of the signed Catalan numbers:
$`\sum_{i \le k} (-1)^i C_i (-1)^{k-i} C_{k-i} = (-1)^k C_{k+1}`. -/
theorem sum_range_neg_one_pow_mul_catalan {R : Type*} [CommRing R] (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : R) ^ i * catalan i * ((-1) ^ (k - i) * catalan (k - i)) =
      (-1) ^ k * catalan (k + 1) := by
  rw [catalan_succ, ← sum_range fun i => catalan i * catalan (k - i), Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_add, Nat.add_sub_cancel_left]
  push_cast
  ring

end TauCeti
