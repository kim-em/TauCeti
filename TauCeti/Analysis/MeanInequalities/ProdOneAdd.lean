/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.MeanInequalities
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of $`1 + r(i)` with a bounded sum

If the reals $`r i \ge -1`, $`i \in s`, sum to at most $`x`, then
$`\prod_{i \in s} (1 + r(i)) \le (1 + x / \# s)^{\# s}`. This is the inequality of arithmetic and
geometric means ({name}`Real.prod_le_sum_div_card_pow`) for the nonnegative numbers $`1 + r(i)`,
whose mean is at most $`1 + x / \# s`.

In optimal stopping the $`r(i)` are the odds $`p(i) / (1 - p(i))` of independent events: then
$`\prod_{i \in s} (1 + r(i))` is the reciprocal of the probability that none of the events occurs,
and odds summing to at most $`1` give $`(n / (n + 1))^n \le \prod_{i \in s} (1 - p(i))` with
$`n = \# s`.

## Main results

* {forward}`Real.prod_one_add_le_one_add_div_card_pow`:
  $`\prod_{i \in s} (1 + r(i)) \le (1 + x / \# s)^{\# s}` when every $`r i \ge -1` and
  $`\sum_{i \in s} r(i) \le x`.
-/

public section

open Finset

namespace Real

/-- *The arithmetic–geometric mean inequality for $`1 + r(i)`.* If $`-1 \le r i` for $`i \in s` and
{lean}`∑ i ∈ s, r i ≤ x`, then {lean}`∏ i ∈ s, (1 + r i) ≤ (1 + x / #s) ^ #s`. -/
theorem prod_one_add_le_one_add_div_card_pow {ι : Type*} {s : Finset ι} {r : ι → ℝ} {x : ℝ}
    (hr : ∀ i ∈ s, -1 ≤ r i) (hx : ∑ i ∈ s, r i ≤ x) :
    ∏ i ∈ s, (1 + r i) ≤ (1 + x / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h0 (i : ι) (hi : i ∈ s) : 0 ≤ 1 + r i := by linarith [hr i hi]
  refine (prod_le_sum_div_card_pow s _ h0).trans (pow_le_pow_left₀
    (div_nonneg (sum_nonneg h0) hc.le) ?_ _)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_div, div_self hc.ne']
  gcongr

end Real
