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
# The integer floor of the natural logarithm

For $`t > 0`, the integer floor $`\lfloor\log t\rfloor` is the index $`n` of the interval
$`[e^n, e^{n + 1})` containing $`t`. The intervals $`[e^n, e^{n + 1})`, $`n \in \mathbb{Z}`,
therefore partition $`(0, \infty)`, and $`\lfloor\log t\rfloor` is the corresponding index function.
This is the base $`e` analogue of
{name (scope := "TauCeti.Analysis.SpecialFunctions.Log.Base")}`Real.natFloor_logb_eq_iff_mem_Ico` in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Log.Base`.

## Main results

* {forward}`Real.floor_log_eq_iff_mem_Ico`:
  $`\lfloor\log t\rfloor = n \leftrightarrow t \in [e^n, e^{n + 1})` for $`0 < t`.
-/

public section

namespace Real

/-- For $`t > 0`, $`\lfloor\log t\rfloor` is the index of the interval $`[e^n, e^{n + 1})`
containing {lean}`t`. -/
theorem floor_log_eq_iff_mem_Ico {t : ℝ} (ht : 0 < t) (n : ℤ) :
    ⌊log t⌋ = n ↔ t ∈ Set.Ico (exp n) (exp (n + 1)) := by
  rw [Int.floor_eq_iff, le_log_iff_exp_le ht, log_lt_iff_lt_exp ht, Set.mem_Ico]

end Real
