/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# When $`a e^t` lies below one

For $`a > 0`, the product $`a e^t` is below one exactly when $`t < -\log a`. This is the domain
condition for power series in $`a e^t` with radius of convergence one, such as moment-generating
functions obtained from probability-generating functions.

If $`C \ge 0` and $`\log x \le C^2`, then $`x \exp (-C \sqrt{\log x}) \le 1`: for $`x > 1` the
exponent $`\log x - C \sqrt{\log x}` is nonpositive because $`\sqrt{\log x} \le C`, and for
$`x \le 1` the exponential factor is at most $`1`. Bounds of the form $`N \exp (-C \sqrt{\log N})`
appear in Behrend-type constructions, where this lemma disposes of the range of $`N` in which they
are trivial.

## Main results

* {forward}`Real.mul_exp_lt_one_iff`: $`a \cdot \exp t < 1 \leftrightarrow t < -\log a` for
  $`0 < a`.
* {forward}`Real.mul_exp_neg_mul_sqrt_log_le_one`: $`x \cdot \exp (-C \cdot \sqrt{\log x}) \le 1`
  when $`0 \le C` and $`\log x \le C^2`.
-/

public section

namespace Real

/-- For $`a > 0`, the product {lean}`a * exp t` is below one exactly when $`t < -\log a`. -/
theorem mul_exp_lt_one_iff {a t : ℝ} (ha : 0 < a) : a * exp t < 1 ↔ t < -log a := by
  rw [← log_inv, lt_log_iff_exp_lt (inv_pos.mpr ha), ← one_div, lt_div_iff₀' ha]

/-- If $`0 \le C` and {lean}`log x ≤ C ^ 2`, then {lean}`x * exp (-C * √(log x)) ≤ 1`. -/
theorem mul_exp_neg_mul_sqrt_log_le_one {C x : ℝ} (hC : 0 ≤ C) (hx : log x ≤ C ^ 2) :
    x * exp (-C * √(log x)) ≤ 1 := by
  rcases le_or_gt x 1 with h1 | h1
  · have he : exp (-C * √(log x)) ≤ 1 :=
      exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hC) (sqrt_nonneg _))
    nlinarith [exp_pos (-C * √(log x))]
  have hL : 0 ≤ log x := log_nonneg h1.le
  have hs : √(log x) ≤ C := by
    simpa only [sqrt_sq hC] using sqrt_le_sqrt hx
  nth_rw 1 [← exp_log (zero_lt_one.trans h1)]
  rw [← exp_add, exp_le_one_iff]
  nlinarith [sq_sqrt hL, sqrt_nonneg (log x)]

end Real
