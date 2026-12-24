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
# Bringing a nonnegative number below a threshold by the time $`\log (1 + a / \delta)`

For $`\delta > 0`, the factor $`\exp (-\log (1 + a / \delta)) = \delta / (\delta + a)` (for
$`a \ge 0`) brings $`a` strictly below $`\delta`. So $`T = \log (1 + a / \delta)` is a time
$`T \ge 0`, continuous in $`a`, with $`e^{-T} a < \delta`: the canonical choice when a vector of
norm $`a` is to be brought into the ball of radius $`\delta` by a contraction at unit exponential
rate, such as the flow of a pseudo-gradient along a stable subspace.

## Main results

* {forward}`Real.exp_neg_log_one_add_div_mul_lt`: $`\exp (-\log (1 + a / \delta)) \cdot a < \delta`.
-/

public section

namespace Real

/-- For $`\delta > 0`, the factor {lean}`exp (-log (1 + a / δ))` brings {lean}`a` strictly below
{lean}`δ`. -/
theorem exp_neg_log_one_add_div_mul_lt {δ a : ℝ} (hδ : 0 < δ) :
    exp (-log (1 + a / δ)) * a < δ := by
  rcases lt_or_ge a 0 with ha | ha
  · exact (mul_neg_of_pos_of_neg (exp_pos _) ha).trans hδ
  have h1 : 0 < 1 + a / δ := by positivity
  rw [exp_neg, exp_log h1, inv_mul_lt_iff₀ h1, add_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
  linarith

end Real
