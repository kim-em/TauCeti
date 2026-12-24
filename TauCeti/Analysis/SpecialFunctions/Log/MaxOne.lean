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
# Nonnegativity of the logarithm of a lower-truncated number

The logarithm of {forward_lean}`max 1 x` is nonnegative for every real $`x`. It absorbs constant
terms in estimates of the form {forward_lean (ns := Real)}`C * (1 + log (max 1 |b|))`.

## Main results

* {forward}`Real.log_max_one_nonneg`: $`0 \le \log (\max 1 x)`.
-/

public section

namespace Real

/-- The logarithm of {lean}`max 1 x` is nonnegative for every real {lean}`x`. -/
@[simp] theorem log_max_one_nonneg (x : ℝ) : 0 ≤ log (max 1 x) :=
  log_nonneg (le_max_left _ _)

end Real
