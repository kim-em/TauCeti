/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithm of $`\pi`

* {forward}`Real.log_pi_pos`: $`\log \pi` is positive, since $`\pi \ge 2 > 1`.
-/

public section

namespace Real

/-- {lean}`log π` is positive. -/
theorem log_pi_pos : 0 < log π := log_pos (by linarith [two_le_pi])

end Real
