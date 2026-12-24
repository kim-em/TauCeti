/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Increments damped by a factor and forced by a summable sequence

Let $`x` be a sequence in a seminormed group whose increments $`\delta k = x (k + 1) - x k` obey

  $`\|\delta (k + 1)\| \le q \|\delta k\| + B \varphi k \|x (k + 1)\|`

with $`q, B \ge 0` and a nonnegative summable forcing $`\varphi`. The forcing term depends on $`x`
itself, so a bound on the increments needs a bound on $`x` and conversely. This file closes the loop
by strong induction: if $`\|\delta 0\| \le D \varphi 0`, $`\|x 0\| + D \sum \varphi \le M` and
$`(q D + B M) \varphi k \le D \varphi (k + 1)`, then every increment satisfies
$`\|\delta k\| \le D \varphi k`; the induction carries the bound $`\|x (k + 1)\| \le M` along.

Such recursions arise from the increments of the quotient $`v / u` of an exact solution $`v` and an
approximate solution $`u` of a second-order linear difference equation.

## Main results

* {forward}`TauCeti.norm_sub_le_mul_of_norm_sub_add_two_le`: the increment bound
  $`\|\delta k\| \le D \varphi k`.
-/

public section

open Finset

namespace TauCeti

/-- *Increments forced by a summable sequence.* Let the increments of a sequence {lean}`x` in a
seminormed group satisfy
$`\|x (k + 2) - x (k + 1)\| \le q \|x (k + 1) - x k\| + B \varphi k \|x (k + 1)\|`, where
$`\varphi \ge 0` is summable and $`q, B \ge 0`. If $`\|x 1 - x 0\| \le D \varphi 0` for some
$`D \ge 0`, $`\|x 0\| + D \sum \varphi \le M` and $`(q D + B M) \varphi k \le D \varphi (k + 1)` for
every {lean}`k`, then $`\|x (k + 1) - x k\| \le D \varphi k` for every {lean}`k`. -/
theorem norm_sub_le_mul_of_norm_sub_add_two_le {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {φ : ℕ → ℝ} {q B D M : ℝ}
    (hx : ∀ k, ‖x (k + 2) - x (k + 1)‖ ≤ q * ‖x (k + 1) - x k‖ + B * φ k * ‖x (k + 1)‖)
    (hφ0 : ∀ k, 0 ≤ φ k) (hφ : Summable φ) (hq : 0 ≤ q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h0 : ‖x 1 - x 0‖ ≤ D * φ 0) (hM : ‖x 0‖ + D * ∑' k, φ k ≤ M)
    (hstep : ∀ k, (q * D + B * M) * φ k ≤ D * φ (k + 1)) (k : ℕ) :
    ‖x (k + 1) - x k‖ ≤ D * φ k := by
  -- strong induction: the bound up to `k` makes `‖x (k + 1)‖ ≤ M`
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · exact h0
  have hxk : ‖x (k + 1)‖ ≤ M := by
    -- the path from `x 0` to `x (k + 1)` has length at most `D ∑_{j ≤ k} φ j`
    have hpath := dist_le_range_sum_of_dist_le (f := x) (d := fun j ↦ D * φ j) (k + 1)
      fun {j} hj ↦ by rw [dist_comm, dist_eq_norm]; exact ih j hj
    calc ‖x (k + 1)‖ ≤ ‖x 0‖ + dist (x 0) (x (k + 1)) := by
          rw [dist_comm, dist_eq_norm]
          exact norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖x 0‖ + D * ∑' j, φ j := by
          rw [← mul_sum] at hpath
          gcongr
          exact hpath.trans (mul_le_mul_of_nonneg_left (hφ.sum_le_tsum _ fun j _ ↦ hφ0 j) hD)
      _ ≤ M := hM
  calc ‖x (k + 1 + 1) - x (k + 1)‖ ≤ q * ‖x (k + 1) - x k‖ + B * φ k * ‖x (k + 1)‖ := hx k
    _ ≤ q * (D * φ k) + B * φ k * M := by
        gcongr
        · exact ih k (by omega)
        · exact mul_nonneg hB (hφ0 k)
    _ = (q * D + B * M) * φ k := by ring
    _ ≤ D * φ (k + 1) := hstep k

end TauCeti
