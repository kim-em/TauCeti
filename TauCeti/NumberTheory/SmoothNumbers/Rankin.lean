/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.Analysis.Normed.Group.SummableNormInvRpow
import TauCeti.NumberTheory.SmoothNumbers.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rankin's upper bound for the number of smooth integers

Rankin's trick bounds the number $`\Psi(x, y)` of $`y`-smooth positive integers up to $`x` by a
finite Euler product: for every real $`x \ge 0` and every $`\sigma > 0`,

  $`\Psi(x, y) \le x^{\sigma} \cdot \prod_{p \le y} (1 - p^{-\sigma})^{-1}`.

The exponent $`\sigma` is a free parameter, and the bound is valid for every $`\sigma > 0`, with no
condition $`\sigma > 1`, because only the finitely many primes $`p \le y` occur (the Euler product
is {name}`TauCeti.hasSum_rpow_neg_smoothNumbers`).

For $`0 \le x < 1` the count $`\Psi(x, y)` is zero and the bound says nothing. For $`x > 1`,
decreasing $`\sigma` makes $`x^{\sigma}` smaller and every factor of the product larger, so to use
the bound one chooses $`\sigma` to balance the two. At $`\sigma = 1` the right side is
$`x \prod_{p \le y} (1 - 1 / p)^{-1} \ge x`, which is no better than $`\Psi(x, y) \le x`; for
$`x > 1` the bound only helps for $`\sigma < 1`. For $`y > 1` and $`\sigma = 1 - c / \log y` with a
constant $`0 < c < \log y`, so that $`0 < \sigma < 1`, one has $`p^{-\sigma} \le e^c / p` for all
primes $`p \le y`; if moreover $`c < \log 2`, then $`e^c / p < 1` for every prime and each factor of
the product is at most $`(1 - e^c / p)^{-1}`, while $`x^{\sigma} = x \exp(-c \log x / \log y)` for
$`x > 1` gains a factor exponentially small in $`\log x / \log y`.

## Main results

* {forward}`Nat.smoothNumbersUpTo_card_le_rpow_mul_prod`: Rankin's bound for
  {forward_lean}`Nat.smoothNumbersUpTo N k`, at natural cutoffs.
* {forward}`TauCeti.smoothCount_le_rpow_mul_prod`: Rankin's bound for $`\Psi(x, y)`, at real
  cutoffs.

## References

* A. Hildebrand, G. Tenenbaum, _Integers without large prime factors_, J. Théor. Nombres
  Bordeaux 5 (1993), 411–484, equation (1.3).
-/

public section

open Finset

/-- *Rankin's bound at natural cutoffs.* For $`\sigma > 0`, the number of positive integers up to
{lean}`N` all of whose prime factors are less than {lean}`k` is at most
$`N^{\sigma} \cdot \prod_{p < k} (1 - p^{-\sigma})^{-1}`. -/
theorem Nat.smoothNumbersUpTo_card_le_rpow_mul_prod (N k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (#(Nat.smoothNumbersUpTo N k) : ℝ) ≤
      (N : ℝ) ^ σ * ∏ p ∈ k.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hmem : ∀ n ∈ Nat.smoothNumbersUpTo N k, n ∈ k.smoothNumbers :=
    fun n hn ↦ (Nat.mem_smoothNumbersUpTo.1 hn).2
  have hfun : (fun n : k.smoothNumbers ↦ ‖((n : ℕ) : ℝ)‖⁻¹ ^ σ) =
      fun n : k.smoothNumbers ↦ ((n : ℕ) : ℝ) ^ (-σ) := funext fun n ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_neg_eq_inv_rpow]
  have hsum := TauCeti.hasSum_rpow_neg_smoothNumbers hσ k
  -- Count the smooth numbers up to `N` inside the convergent series over all smooth numbers.
  have h := Summable.card_le_rpow_mul_tsum (a := fun n : k.smoothNumbers ↦ ((n : ℕ) : ℝ))
    (τ := σ) (by rw [hfun]; exact hsum.summable) hσ.le N.cast_nonneg
    (s := (Nat.smoothNumbersUpTo N k).subtype (· ∈ k.smoothNumbers)) fun n hn ↦
      ⟨Nat.cast_ne_zero.2 (Nat.ne_zero_of_mem_smoothNumbers n.property), by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.2 (Nat.mem_smoothNumbersUpTo.1 (mem_subtype.1 hn)).1⟩
  rwa [hfun, hsum.tsum_eq, ← card_map (Function.Embedding.subtype _),
    subtype_map_of_mem hmem] at h

namespace TauCeti

/-- *Rankin's bound.* For $`x \ge 0` and $`\sigma > 0`, the number $`\Psi(x, y)` of {lean}`y`-smooth
positive integers up to {lean}`x` is at most
$`x^{\sigma} \cdot \prod_{p \le y} (1 - p^{-\sigma})^{-1}`, the product being over the primes
$`p < \lfloor y\rfloor_+ + 1`. -/
theorem smoothCount_le_rpow_mul_prod {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 < σ) (y : ℝ) :
    (smoothCount x y : ℝ) ≤
      x ^ σ * ∏ p ∈ (⌊y⌋₊ + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rw [smoothCount_def]
  exact (Nat.smoothNumbersUpTo_card_le_rpow_mul_prod ⌊x⌋₊ (⌊y⌋₊ + 1) hσ).trans
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx) hσ.le)
      ((hasSum_rpow_neg_smoothNumbers hσ (⌊y⌋₊ + 1)).nonneg
        fun n : (⌊y⌋₊ + 1).smoothNumbers ↦ Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) _))

end TauCeti
