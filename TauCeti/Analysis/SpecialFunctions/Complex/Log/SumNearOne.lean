/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of principal logarithms of numbers near $`1`

Mathlib's {name}`Complex.norm_log_one_add_half_le_self` bounds a single principal logarithm,
$`\|\log (1 + z)\| \le 3/2 \|z\|` for $`\|z\| \le 1/2`. Summed over a finite family $`u` of complex
numbers with $`\|u_k - 1\| \le 1/2`, it bounds $`\sum_k \log u_k`, a logarithm of $`\prod_k u_k`, by
$`3/2 \sum_k \|u_k - 1\|`. This is the estimate that places an $`m`-th root
$`\exp((\sum_k \log u_k) / m)` of such a product near $`1`.

## Main results

* {forward}`Complex.norm_sum_log_le_sum_norm_sub_one`: if $`\|u_k - 1\| \le 1/2` for $`k \in s`,
  then $`\|\sum_{k \in s} \log u_k\| \le 3/2 \sum_{k \in s} \|u_k - 1\|`.
-/

public section

open Finset

namespace Complex

/-- *The sum of the principal logarithms of numbers near $`1`.* If $`\|u_k - 1\| \le 1/2` for every
$`k \in s`, then $`\|\sum_{k \in s} \log u_k\| \le 3/2 \sum_{k \in s} \|u_k - 1\|`. This sums
{name}`Complex.norm_log_one_add_half_le_self` over {lean}`s`. -/
theorem norm_sum_log_le_sum_norm_sub_one {ι : Type*} {s : Finset ι} {u : ι → ℂ}
    (hu : ∀ k ∈ s, ‖u k - 1‖ ≤ 1 / 2) :
    ‖∑ k ∈ s, log (u k)‖ ≤ 3 / 2 * ∑ k ∈ s, ‖u k - 1‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  simpa using norm_log_one_add_half_le_self (hu k hk)

end Complex
