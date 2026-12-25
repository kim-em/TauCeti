/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.SmoothNumbers.MaxPrimeFac
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth-number counting function

For real numbers $`x` and $`y`, the smooth-number counting function $`\Psi(x, y)` is the number of
positive integers $`n \le x` all of whose prime factors are at most $`y`. It is the function whose
size, for $`y = x^{1 / u}`, is described by the Dickman function.

Mathlib's {forward_lean}`Nat.smoothNumbersUpTo N k` is the finite set of positive integers
$`n \le N` all of whose prime factors are _strictly_ less than $`k`. The inclusive condition
$`p \le y` on a prime $`p` is $`p < \lfloor y\rfloor_+ + 1`, so $`\Psi(x, y)` is defined as the
cardinality of {forward_lean}`Nat.smoothNumbersUpTo ⌊(x : ℝ)⌋₊ (⌊(y : ℝ)⌋₊ + 1)`. For instance
$`\Psi(5, 5) = 5`, while {lean}`Nat.smoothNumbersUpTo 5 5` has only the four elements $`1, 2, 3, 4`.

## Main definitions

* {forward_lean}`TauCeti.smoothCount x y`: the smooth-number counting function $`\Psi(x, y)`.

## Main results

* {forward}`TauCeti.smoothCount_eq_card_filter`: $`\Psi(x, y)` counts the $`n` in
  $`[1, \lfloor x\rfloor_+]` all of whose prime factors $`p` satisfy $`(p : \mathbb{R}) \le y`.
* {forward}`TauCeti.smoothCount_mono`: $`\Psi` is nondecreasing in each of its two arguments.
* {forward}`TauCeti.smoothCount_le_natFloor`: $`\Psi(x, y) \le \lfloor x\rfloor_+`.
* {forward}`TauCeti.smoothCount_eq_natFloor`: $`\Psi(x, y) = \lfloor x\rfloor_+` when $`x \le y`.
* {forward}`TauCeti.smoothCount_pos`: $`0 < \Psi(x, y)` exactly when $`1 \le x`, since $`1` is
  always counted.
* {forward}`TauCeti.smoothCount_add_sum_smoothCount_div`: sorting the integers up to $`x` by their
  largest prime factor gives $`\Psi(x, y) + \sum_{y < p \le x} \Psi(x / p, p) = \lfloor x\rfloor_+`,
  the sum being over primes.

## References

* A. Hildebrand, G. Tenenbaum, _Integers without large prime factors_, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484.
-/

public section

open Finset

namespace TauCeti

/-- The smooth-number counting function $`\Psi(x, y)`: the number of positive integers $`n \le x`
all of whose prime factors are at most {lean}`y`. The cutoff passed to {name}`Nat.smoothNumbersUpTo`
is $`\lfloor y\rfloor_+ + 1` because that set requires the prime factors to be strictly less than
its cutoff. -/
noncomputable def smoothCount (x y : ℝ) : ℕ :=
  #(Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1))

/-- The defining formula: $`\Psi(x, y)` is the cardinality of
{lean}`Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)`. -/
theorem smoothCount_def (x y : ℝ) :
    smoothCount x y = #(Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)) :=
  (rfl)

/-- A natural number lies in {lean}`Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)` exactly when it lies in
$`[1, \lfloor x\rfloor_+]` and each of its prime factors $`p` satisfies $`(p : \mathbb{R}) \le y`.
-/
theorem mem_smoothNumbersUpTo_natFloor_iff {x y : ℝ} {n : ℕ} :
    n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1) ↔
      n ∈ Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  have key : ∀ p ∈ n.primeFactors, (p ∈ (⌊y⌋₊ + 1).primesBelow ↔ (p : ℝ) ≤ y) := fun p hp ↦ by
    have hp' := Nat.prime_of_mem_primeFactors hp
    simp [Nat.mem_primesBelow, Nat.le_floor_iff' hp'.ne_zero, hp']
  rw [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers_iff_primeFactors_subset, subset_iff,
    mem_Icc, forall₂_congr key, Nat.one_le_iff_ne_zero]
  tauto

/-- $`\Psi(x, y)` is the number of $`n` in $`[1, \lfloor x\rfloor_+]` all of whose prime factors
$`p` satisfy $`(p : \mathbb{R}) \le y`. -/
theorem smoothCount_eq_card_filter (x y : ℝ) :
    smoothCount x y = #{n ∈ Icc 1 ⌊x⌋₊ | ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ y} := by
  rw [smoothCount_def]
  congr 1
  ext n
  rw [mem_smoothNumbersUpTo_natFloor_iff, mem_filter]

/-- Only the integer part of the first argument of $`\Psi` matters. -/
@[simp]
theorem smoothCount_natFloor_left (x y : ℝ) : smoothCount (⌊x⌋₊ : ℝ) y = smoothCount x y := by
  rw [smoothCount_def, smoothCount_def, Nat.floor_natCast]

/-- Only the integer part of the second argument of $`\Psi` matters. -/
@[simp]
theorem smoothCount_natFloor_right (x y : ℝ) : smoothCount x (⌊y⌋₊ : ℝ) = smoothCount x y := by
  rw [smoothCount_def, smoothCount_def, Nat.floor_natCast]

/-- At natural-number arguments, $`\Psi(N, k)` is the cardinality of
{lean}`Nat.smoothNumbersUpTo N (k + 1)`. -/
theorem smoothCount_natCast (N k : ℕ) :
    smoothCount (N : ℝ) (k : ℝ) = #(Nat.smoothNumbersUpTo N (k + 1)) := by
  rw [smoothCount_def, Nat.floor_natCast, Nat.floor_natCast]

/-- $`\Psi` is nondecreasing in each of its two arguments. -/
@[gcongr]
theorem smoothCount_mono {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    smoothCount x₁ y₁ ≤ smoothCount x₂ y₂ := by
  rw [smoothCount_def, smoothCount_def]
  refine card_le_card fun n hn ↦ ?_
  rw [Nat.mem_smoothNumbersUpTo] at hn ⊢
  exact ⟨hn.1.trans (Nat.floor_mono hx),
    Nat.smoothNumbers_mono (by gcongr) hn.2⟩

/-- At most $`\lfloor x\rfloor_+` positive integers are counted by $`\Psi(x, y)`. -/
theorem smoothCount_le_natFloor (x y : ℝ) : smoothCount x y ≤ ⌊x⌋₊ := by
  rw [smoothCount_def]
  have := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card ⌊x⌋₊ (⌊y⌋₊ + 1)
  omega

/-- If $`x \le y`, every positive integer $`n \le x` is counted: $`\Psi(x, y) = \lfloor x\rfloor_+`.
-/
theorem smoothCount_eq_natFloor {x y : ℝ} (h : x ≤ y) : smoothCount x y = ⌊x⌋₊ := by
  rw [smoothCount_eq_card_filter, filter_true_of_mem, Nat.card_Icc, Nat.add_sub_cancel]
  intro n hn p hp
  obtain ⟨hn₁, hn⟩ := mem_Icc.1 hn
  calc (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primeFactors hp
    _ ≤ x := (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.1 hn₁)).1 hn
    _ ≤ y := h

/-- $`\Psi(x, y)` is positive exactly when $`1 \le x`: the integer $`1` has no prime factors, so it
is counted for every {lean}`y`. -/
@[simp]
theorem smoothCount_pos {x y : ℝ} : 0 < smoothCount x y ↔ 1 ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    have := smoothCount_le_natFloor x y
    rw [Nat.floor_eq_zero.2 (not_le.1 hx)] at this
    omega
  · rw [smoothCount_def]
    exact card_pos.2 ⟨1, Nat.mem_smoothNumbersUpTo.2
      ⟨Nat.le_floor (by simpa using h), Nat.mem_smoothNumbers.2 ⟨one_ne_zero, by simp⟩⟩⟩

/-- $`\Psi(x, y)` vanishes exactly when $`x < 1`. -/
@[simp]
theorem smoothCount_eq_zero_iff {x y : ℝ} : smoothCount x y = 0 ↔ x < 1 := by
  rw [← not_le, ← smoothCount_pos (y := y), Nat.pos_iff_ne_zero, not_not]

/-- *Decomposition by the largest prime factor.* For all real {lean}`x` and {lean}`y`,
$`\Psi(x, y) + \sum_{y < p \le x} \Psi(x / p, p) = \lfloor x\rfloor_+`, the sum being over the
primes $`p` with $`\lfloor y\rfloor_+ < p \le \lfloor x\rfloor_+`: every positive integer up to
{lean}`x` is either {lean}`y`-smooth or is $`p \cdot m` for its largest prime factor $`p > y` and a
$`p`-smooth integer $`m \le x / p`. -/
theorem smoothCount_add_sum_smoothCount_div (x y : ℝ) :
    smoothCount x y + ∑ p ∈ Ioc ⌊y⌋₊ ⌊x⌋₊ with p.Prime, smoothCount (x / p) p = ⌊x⌋₊ := by
  have h := Nat.smoothNumbersUpTo_card_add_sum ⌊x⌋₊ ⌊y⌋₊
  simpa only [smoothCount_def, Nat.floor_div_natCast, Nat.floor_natCast] using h

/-! ### Examples -/

example : smoothCount 0 2 = 0 := smoothCount_eq_zero_iff.2 one_pos

example : smoothCount 10 2 = 4 := by
  rw [show (10 : ℝ) = (10 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num, smoothCount_natCast]
  decide +kernel

example : smoothCount 10 3 = 7 := by
  rw [show (10 : ℝ) = (10 : ℕ) by norm_num, show (3 : ℝ) = (3 : ℕ) by norm_num, smoothCount_natCast]
  decide +kernel

example : smoothCount 5 5 = 5 := by simpa using smoothCount_eq_natFloor (le_refl (5 : ℝ))

example : #(Nat.smoothNumbersUpTo 5 5) = 4 := by decide +kernel

/-- Of the ten integers up to `10`, four are powers of `2`; the others have largest prime factor
`3` (namely `3, 6, 9`), `5` (namely `5, 10`) or `7`. -/
example :
    smoothCount 10 2 + ∑ p ∈ (Ioc 2 10 : Finset ℕ) with p.Prime, smoothCount (10 / p) p = 10 := by
  simpa using smoothCount_add_sum_smoothCount_div 10 2

end TauCeti
