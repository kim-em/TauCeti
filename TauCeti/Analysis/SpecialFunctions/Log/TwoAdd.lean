/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic scales $`\log (x + 2)` and $`(1 + r) \log (2 + r)`

For $`x \ge 0`, $`\log (x + 2) \ge \log 2`, and shifting $`x` by at most $`2` at most doubles
$`\log (x + 2)`, since $`x + 4 \le (x + 2)^2`. This lets a logarithmic scale $`\log (|t| + 2)` in a
height $`t` absorb a bounded change of height.

For $`r \ge 0`, both $`\log (2 + r)` and $`(1 + r) \log (2 + r)` are at least $`1 / 2`. These lower
bounds let a constant be absorbed into a multiple of the scale $`(1 + r) \log (2 + r)` that
measures order-one growth of entire functions: a factor $`D \ge 0` in front of
$`\exp (C (1 + r) \log (2 + r))` costs only $`2 D` in the constant.

## Main results

* {forward}`Real.log_two_le_log_add_two`: $`\log 2 \le \log (x + 2)` for $`0 \le x`.
* {forward}`Real.log_add_two_le_two_mul_log_add_two`: $`\log (y + 2) \le 2 \log (x + 2)` for
  $`0 \le x` and $`0 \le y \le x + 2`.
* {forward}`Real.one_half_le_log_two_add`: $`1 / 2 \le \log (2 + r)` for $`0 \le r`, and
  {forward}`Real.one_half_le_log_add_two`, the same bound for the height scale $`\log (x + 2)`.
* {forward}`Real.one_half_le_log_of_two_le`: $`1 / 2 \le \log x` for $`2 \le x`.
* {forward}`Real.one_half_le_one_add_mul_log_two_add`: $`1 / 2 \le (1 + r) \cdot \log (2 + r)` for
  $`0 \le r`.
* {forward}`Real.one_add_le_exp_one_add_mul_log_two_add`:
  $`1 + r \le \exp ((1 + r) \cdot \log (2 + r))` for $`0 \le r`.
* {forward}`Real.mul_exp_mul_one_add_mul_log_two_add_le`: absorption of a nonnegative factor into
  the exponent.
* {forward}`Real.exp_mul_one_add_mul_log_two_add_le_of_le`: $`\exp (C (1 + r) \log (2 + r))` is
  monotone in $`C`.
-/

public section

namespace Real

/-- For nonnegative {lean}`x`, {lean}`log 2 ≤ log (x + 2)`. -/
theorem log_two_le_log_add_two {x : ℝ} (hx : 0 ≤ x) : log 2 ≤ log (x + 2) :=
  log_le_log two_pos (by linarith)

/-- A shift by at most $`2` at most doubles $`\log (\cdot + 2)`: for $`0 \le x` and
$`0 \le y \le x + 2`, $`\log (y + 2) \le 2 \log (x + 2)`, since $`y + 2 \le x + 4 \le (x + 2)^2`. -/
theorem log_add_two_le_two_mul_log_add_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x + 2) : log (y + 2) ≤ 2 * log (x + 2) := by
  calc log (y + 2) ≤ log ((x + 2) ^ 2) := log_le_log (by linarith) (by nlinarith)
    _ = 2 * log (x + 2) := by rw [log_pow, Nat.cast_ofNat]

/-- For nonnegative {lean}`r`, the logarithm {lean}`log (2 + r)` is at least $`1 / 2`. -/
theorem one_half_le_log_two_add {r : ℝ} (hr : 0 ≤ r) : (1 / 2 : ℝ) ≤ log (2 + r) := by
  have h2 : (1 / 2 : ℝ) ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num
  exact h2.trans (log_le_log (by norm_num) (by linarith))

/-- For nonnegative {lean}`x`, the height scale {lean}`log (x + 2)` is at least $`1 / 2`. -/
theorem one_half_le_log_add_two {x : ℝ} (hx : 0 ≤ x) : (1 / 2 : ℝ) ≤ log (x + 2) := by
  rw [add_comm]
  exact one_half_le_log_two_add hx

/-- For $`2 \le x`, the logarithm {lean}`log x` is at least $`1 / 2`. -/
theorem one_half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ log x := by
  have h := one_half_le_log_add_two (sub_nonneg.2 hx)
  rwa [sub_add_cancel] at h

/-- For nonnegative {lean}`r`, the growth scale {lean}`(1 + r) * log (2 + r)` is at least $`1 / 2`.
-/
theorem one_half_le_one_add_mul_log_two_add {r : ℝ} (hr : 0 ≤ r) :
    (1 / 2 : ℝ) ≤ (1 + r) * log (2 + r) := by
  have hL := one_half_le_log_two_add hr
  nlinarith

/-- For $`0 \le r`, $`1 + r` is dominated by {lean}`exp ((1 + r) * log (2 + r))` with unit constant.
-/
theorem one_add_le_exp_one_add_mul_log_two_add {r : ℝ} (hr : 0 ≤ r) :
    1 + r ≤ exp ((1 + r) * log (2 + r)) := by
  have hpos : 0 < 2 + r := by linarith
  calc
    1 + r ≤ 2 + r := by linarith
    _ = exp (log (2 + r)) := (exp_log hpos).symm
    _ ≤ exp ((1 + r) * log (2 + r)) :=
      exp_le_exp.mpr (le_mul_of_one_le_left (log_nonneg (by linarith)) (by linarith))

/-- A nonnegative factor {lean}`D` in front of $`\exp (C (1 + r) \log (2 + r))` is absorbed by
enlarging the constant to $`C + 2 D`. -/
theorem mul_exp_mul_one_add_mul_log_two_add_le {C D r : ℝ} (hD : 0 ≤ D) (hr : 0 ≤ r) :
    D * exp (C * (1 + r) * log (2 + r)) ≤ exp ((C + 2 * D) * (1 + r) * log (2 + r)) := by
  have hW := one_half_le_one_add_mul_log_two_add hr
  calc
    D * exp (C * (1 + r) * log (2 + r)) ≤ exp D * exp (C * (1 + r) * log (2 + r)) := by
      gcongr
      linarith [add_one_le_exp D]
    _ = exp (D + C * (1 + r) * log (2 + r)) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith)

/-- For $`r \ge 0`, the scale $`\exp (C (1 + r) \log (2 + r))` is monotone in the constant $`C`. -/
theorem exp_mul_one_add_mul_log_two_add_le_of_le {A B r : ℝ} (hAB : A ≤ B) (hr : 0 ≤ r) :
    exp (A * (1 + r) * log (2 + r)) ≤ exp (B * (1 + r) * log (2 + r)) := by
  have hL := one_half_le_log_two_add hr
  refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact mul_le_mul_of_nonneg_right hAB (by linarith)

end Real
