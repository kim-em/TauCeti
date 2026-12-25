/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Primorial
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of {lean}`bernoulli 12` and denominators of Bernoulli numbers

Mathlib records {lean}`bernoulli 0` through {lean}`bernoulli 6` in
{module}`Mathlib.NumberTheory.Bernoulli`. This file evaluates $`B_{12} = -691 / 2730`, which is used
to compute the positive-degree $`q`-expansion coefficients of the normalised weight-$`12` Eisenstein
series $`E_{12}`.

It also clears the denominators of $`B_0, \ldots, B_k` with the primorial
$`P_{k+1} = \operatorname{primorial}(k + 1)`, the product of the primes $`\le k + 1`, through
Mathlib's theorem of von Staudt and Clausen ({name}`Bernoulli.vonStaudt_clausen`).

## Main results

* {forward}`TauCeti.bernoulli_twelve`: {lean}`bernoulli 12 = -691 / 2730`.
* {forward}`TauCeti.exists_intCast_eq_primorial_mul_bernoulli`: for $`i \le k`, $`P_{k+1} B_i` is an
  integer.

## Provenance

{forward}`TauCeti.exists_intCast_eq_primorial_mul_bernoulli` is adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cyclotomic/Voronoi.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cyclotomic/Voronoi.lean),
declaration New.OddPart.exists\_intCast\_eq\_factorial\_mul\_bernoulli. There the denominators are
cleared with $`(k + 1)!`; here they are cleared with the primorial, through von Staudt–Clausen.
-/

public section

namespace TauCeti

/- `bernoulli` is computed through `bernoulli'`, which is defined by well-founded recursion, so
neither `norm_num` nor elaborator-side `decide` can evaluate it; the kernel can. -/

/-- The twelfth Bernoulli number $`B_{12} = -691 / 2730`. -/
@[simp]
theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by decide +kernel

open Finset Nat in
/-- *Denominators of Bernoulli numbers.* For $`i \le k`, the product {lean}`primorial (k + 1)` of
the primes $`\le k + 1` times the Bernoulli number $`B_i` is an integer. This is the theorem of von
Staudt and Clausen, together with $`B_1 = -1 / 2` and $`B_i = 0` for odd $`i \ge 3`. -/
theorem exists_intCast_eq_primorial_mul_bernoulli {i k : ℕ} (hi : i ≤ k) :
    ∃ z : ℤ, (z : ℚ) = primorial (k + 1) * bernoulli i := by
  obtain _ | _ | i := i
  · exact ⟨primorial (k + 1), by simp⟩
  · obtain ⟨c, hc⟩ : 2 ∣ primorial (k + 1) := Nat.prime_two.dvd_primorial_iff.2 (by omega)
    exact ⟨-c, by rw [hc, bernoulli_one]; push_cast; ring⟩
  rcases Nat.even_or_odd (i + 2) with ⟨m, hm⟩ | ho
  swap
  · exact ⟨0, by rw [bernoulli_eq_zero_of_odd ho (by omega)]; simp⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set S := (range (2 * m + 2)).filter fun p ↦ p.Prime ∧ (p - 1) ∣ 2 * m
  -- every prime of the von Staudt–Clausen sum is at most `2 m + 1 = i + 3 ≤ k + 1`
  have hS (p : ℕ) (hp : p ∈ S) : p ∣ primorial (k + 1) := by
    simp only [S, mem_filter, mem_range] at hp
    exact hp.2.1.dvd_primorial_iff.2 (by omega)
  refine ⟨primorial (k + 1) * z - ∑ p ∈ S, (primorial (k + 1) / p : ℕ), ?_⟩
  have hp (p : ℕ) (hp : p ∈ S) :
      ((primorial (k + 1) / p : ℕ) : ℚ) = primorial (k + 1) * (1 / p) := by
    rw [Nat.cast_div (hS p hp)]
    · ring
    · simp only [S, mem_filter] at hp
      exact_mod_cast hp.2.1.ne_zero
  have hb : bernoulli (i + 1 + 1) = bernoulli (2 * m) := by rw [two_mul, ← hm]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_sum, sum_congr rfl hp, ← mul_sum]
  linear_combination (primorial (k + 1) : ℚ) * (hz - hb)

end TauCeti
