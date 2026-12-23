/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import TauCeti.Analysis.Meromorphic.Counting.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed-ball zero counts and logarithmic counting increments

{forward}`TauCeti.zeroCount_mul_log_le_logCounting_sub` bounds {name}`TauCeti.zeroCount` in the
closed ball of radius $`r`, weighted by {forward_lean}`Real.log (R / r)`, by the increment of the
Nevanlinna zero-counting function {name}`ValueDistribution.logCounting` of $`f` at the value $`0`
between radii $`0 < r \le R`. This converts bounds on the logarithmic counting increment into bounds
on the number of zeros when $`r < R`.

See Calegari, Dimitrov, and Tang, _The unbounded denominators conjecture_, §6.1.1.
-/

public section

open Function MeromorphicOn Set

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The zero count in {lean}`Metric.closedBall 0 r`, weighted by {lean}`Real.log (R / r)`, is
bounded by the increment of {lean}`ValueDistribution.logCounting f 0` between radii $`0 < r \le R`.
Both counts use the same totalized divisor, so no meromorphicity hypothesis is needed. -/
theorem zeroCount_mul_log_le_logCounting_sub (f : 𝕜 → E) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    (zeroCount f Set.univ (Metric.closedBall 0 r) : ℝ) * Real.log (R / r) ≤
      ValueDistribution.logCounting f 0 R - ValueDistribution.logCounting f 0 r := by
  classical
  have hfin : (Metric.closedBall (0 : 𝕜) r ∩
      support (fun z ↦ ((divisor f univ)⁺ z : ℝ))).Finite :=
    ((locallyFinsupp.locallyFiniteSupport (divisor f univ)⁺).finite_inter_support_of_isCompact
      (isCompact_closedBall 0 r)).subset <|
        inter_subset_inter_right _ (support_comp_subset Int.cast_zero _)
  have hs : ∀ z ∈ hfin.toFinset, ‖z‖ ≤ r := fun z hz ↦
    mem_closedBall_zero_iff.mp (hfin.mem_toFinset.mp hz).1
  rw [zeroCount_eq_finsum_posPart, finsum_mem_eq_sum _ hfin, ValueDistribution.logCounting_zero]
  exact locallyFinsuppWithin.sum_mul_log_le_logCounting_sub
    (fun z _ ↦ by simp only [locallyFinsuppWithin.posPart_apply, posPart_nonneg]) hr hrR _ hs

end TauCeti
