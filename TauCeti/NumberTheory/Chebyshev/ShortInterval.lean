/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.PrimeCounting
import scripts.DocRoles

set_option doc.verso true

/-!
# Chebyshev's functions on a short interval

For real $`x` and $`y \ge 0`, the mass $`\theta(x + y) - \theta(x)` of the primes in $`(x, x + y]`
is at most $`\log (x + y)` times their number $`\pi(x + y) - \pi(x)`, and the von Mangoldt mass
$`\psi(x + y) - \psi(x)` is at most this bound for the primes plus the contribution
$`\psi(x + y) - \theta(x + y) = O(\sqrt{x + y})` of the proper prime powers up to $`x + y`. These
reduce an upper bound for $`\psi` or $`\theta` on an interval to a count of its primes.

## Main results

* {forward}`Chebyshev.theta_add_sub_theta_le_log_mul`:
  $`\theta(x + y) - \theta(x) \le \log (x + y) (\pi(x + y) - \pi(x))` for $`y \ge 0`.
* {forward}`Chebyshev.exists_psi_add_sub_psi_le`:
  $`\psi(x + y) - \psi(x) \le \log (x + y) (\pi(x + y) - \pi(x)) + C \sqrt{x + y}` for $`y \ge 0`,
  with an absolute constant $`C`.
-/

public section

open Finset Real
open scoped Chebyshev

namespace Chebyshev

/-- For $`y \ge 0`, the sum of $`\log p` over the primes in $`(x, x + y]` is at most
{lean}`log (x + y)` times their number:
$`\theta(x + y) - \theta(x) \le \log (x + y) (\pi(x + y) - \pi(x))`. -/
theorem theta_add_sub_theta_le_log_mul (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    θ (x + y) - θ x ≤
      log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) := by
  have hxy : x ≤ x + y := le_add_of_nonneg_right hy
  have hθ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun p : ℕ ↦ log p) hxy
  have hπ := Nat.sum_primesLE_floor_eq_add_filter_gt (fun _ : ℕ ↦ (1 : ℝ)) hxy
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting] at hπ
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, hθ, add_sub_cancel_left, hπ,
    add_sub_cancel_left]
  calc ∑ p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log p
      ≤ ∑ _p ∈ (Nat.primesLE ⌊x + y⌋₊).filter (fun p : ℕ ↦ x < (p : ℝ)), log (x + y) :=
        sum_le_sum fun p hp ↦ by
          obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.1 (mem_filter.1 hp).1
          exact log_le_log (Nat.cast_pos.2 hpp.pos) ((Nat.le_floor_iff' hpp.ne_zero).1 hpN)
    _ = log (x + y) * #((Nat.primesLE ⌊x + y⌋₊).filter fun p : ℕ ↦ x < (p : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]

/-- *The von Mangoldt mass of an interval.* There is an absolute constant $`C \ge 0` such that for
every real $`x` and every $`y \ge 0`,
$`\psi(x + y) - \psi(x) \le \log (x + y) (\pi(x + y) - \pi(x)) + C \sqrt{x + y}`. -/
theorem exists_psi_add_sub_psi_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 0 ≤ y →
      ψ (x + y) - ψ x ≤
        log (x + y) * ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) +
          C * √(x + y) := by
  -- The primes of `(x, x + y]` contribute at most `log (x + y)` each, and the proper prime
  -- powers up to `x + y` contribute `ψ(x + y) - θ(x + y) = O(√(x + y))`.
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun x y hy ↦ ?_⟩
  have h1 := theta_add_sub_theta_le_log_mul x hy
  have h2 := (hC (x + y)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (sqrt_nonneg (x + y)))
  linarith [theta_le_psi x]

end Chebyshev
