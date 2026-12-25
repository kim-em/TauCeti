/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import scripts.DocRoles

set_option doc.verso true

/-!
# Superlevel sets and small values of $`L^p` functions

For $`f \in L^p` with $`0 < p < \infty`, valued in a normed lattice such as $`\mathbb{R}`, every
superlevel set $`\{\varepsilon < f\}` with $`\varepsilon > 0` has finite measure
({forward}`MeasureTheory.MemLp.measure_gt_lt_top`). This is the non-quantitative Markov inequality
{name}`MeasureTheory.MemLp.meas_ge_lt_top'` stated for the superlevel sets of $`f` itself, as
Mathlib's
{name (scope := "Mathlib.MeasureTheory.Function.L1Space.Integrable")}`MeasureTheory.Integrable.measure_gt_lt_top`
does for $`p = 1`.

If $`f \in L^p` with $`0 < p < \infty` takes values in a seminormed additive group and $`s` has
infinite measure, then for every $`\varepsilon > 0` there is an $`x \in s` with
$`\|f x\| < \varepsilon`. The set need not be measurable
({forward}`MeasureTheory.MemLp.exists_mem_norm_lt_of_measure_eq_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- If $`f \in L^p` with $`0 < p < \infty`, then for any $`\varepsilon > 0` the set
{lean}`{x | ε < f x}` has finite measure. -/
theorem MemLp.measure_gt_lt_top {α β : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] [AddLeftMono β] {f : α → β}
    (hf : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {ε : β} (hε : 0 < ε) :
    μ {x | ε < f x} < ∞ :=
  lt_of_le_of_lt (measure_mono fun x (hx : ε < f x) ↦ ENNReal.coe_le_coe.2 <|
      norm_le_norm_of_abs_le_abs <| (abs_of_nonneg hε.le).symm ▸ hx.le.trans (le_abs_self (f x)))
    (hf.meas_ge_lt_top' hp_ne_zero hp_ne_top (ε := ‖ε‖₊) (by simpa using hε.ne'))

/-- On a set of infinite measure, an $`L^p` function with finite positive exponent takes values
of arbitrarily small norm. The set need not be measurable. -/
theorem MemLp.exists_mem_norm_lt_of_measure_eq_top {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {s : Set α} (hs : μ s = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ s, ‖f x‖ < ε := by
  have hfin := hf.meas_ge_lt_top'_eNorm hp₀ hp (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε).ne' (by simp)
  by_contra! h
  apply (measure_mono (t := {x | ENNReal.ofReal ε ≤ ‖f x‖ₑ}) ?_ |>.trans_lt hfin).ne hs
  intro x hx
  simpa only [Set.mem_ofPred_eq, ofReal_norm] using ENNReal.ofReal_le_ofReal (h x hx)

end MeasureTheory
