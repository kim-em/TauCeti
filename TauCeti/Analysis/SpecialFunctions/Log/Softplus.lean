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
# Exponential-sum reformulation of the softplus epigraph

The scalar softplus epigraph inequality {forward_lean (ns := Real)}`log (1 + exp x) ≤ t` is
equivalent to the shifted exponential-sum bound $`\exp (x - t) + \exp (-t) \le 1`. Multiplying
$`1 + \exp x \le \exp t` by the positive factor $`\exp (-t)` gives an equivalent convex inequality
in two exponential terms, which directly feeds the two-cone representation of softplus and its
positive-scale perspective.

## Main results

* {forward}`Real.log_one_add_exp_le_iff`:
  {forward_lean (ns := Real)}`log (1 + exp x) ≤ t ↔ exp (x - t) + exp (-t) ≤ 1`.
-/

public section

namespace Real

/-- The softplus epigraph inequality {lean}`log (1 + exp x) ≤ t` is equivalent to the shifted
exponential-sum bound {lean}`exp (x - t) + exp (-t) ≤ 1`. -/
theorem log_one_add_exp_le_iff {x t : ℝ} :
    log (1 + exp x) ≤ t ↔ exp (x - t) + exp (-t) ≤ 1 := by
  have hdiv : exp (x - t) + exp (-t) = (1 + exp x) / exp t := by
    simp [exp_sub, exp_neg, add_div, add_comm]
  rw [log_le_iff_le_exp (add_pos zero_lt_one (exp_pos x)), hdiv, div_le_one (exp_pos t)]

end Real
