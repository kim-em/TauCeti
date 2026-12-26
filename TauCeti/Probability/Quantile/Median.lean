/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import scripts.DocRoles

set_option doc.verso true

/-!
# Medians of a real law

A _median_ of a probability measure $`\mu` on $`\mathbb{R}` is a point $`m` such that each of the
closed rays $`\operatorname{Iic}(m) = (-\infty, m]` and $`\operatorname{Ici}(m) = [m, \infty)`
carries at least half of the mass. Medians always exist, but they need not be unique: if the
cumulative distribution function is constant equal to $`1 / 2` on an interval, every point of the
closed interval is a median, as for a fair coin on $`\{0, 1\}`.

More generally, for a level $`0 < t < 1`, the points $`x` with $`t \le \mu(\operatorname{Iic}(x))`
and $`1 - t \le \mu(\operatorname{Ici}(x))` form exactly the closed interval between the lower
quantile $`\operatorname{quantile}_\mu(t)` and the upper quantile
$`\operatorname{upperQuantile}_\mu(t)`. At $`t = 1 / 2` this identifies the set of medians: the
quantile at level $`1 / 2` is the least median and the upper quantile is the greatest. None of these
statements assumes the law to be atomless.

## Main definitions

* {forward}`MeasureTheory.Measure.IsMedian` — at least half of the mass lies on each side of a
  point.

## Main statements

* {forward}`MeasureTheory.Measure.IsMedian.measureReal_Ioi_le` and
  {forward}`MeasureTheory.Measure.IsMedian.measureReal_Iio_le` — at most half of the mass lies
  strictly on either side of a median of a probability measure;
* {forward}`MeasureTheory.Measure.setOf_isMedian_eq_Icc` — the medians form the closed interval
  between the lower and upper quantile at level $`1 / 2`;
* {forward}`MeasureTheory.Measure.isMedian_quantile_half` — the quantile at level $`1 / 2` is a
  median;
* {forward}`MeasureTheory.Measure.isLeast_setOf_isMedian` and
  {forward}`MeasureTheory.Measure.isGreatest_setOf_isMedian` — the lower and upper quantile at level
  $`1 / 2` are the least and the greatest median.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {m : ℝ}

/-- A point {lean}`m` is a *median* of a measure {lean}`μ` on $`\mathbb{R}` if
{lean}`2⁻¹ ≤ μ.real (Iic m)` and {lean}`2⁻¹ ≤ μ.real (Ici m)`. For a probability measure, this says
that each closed ray carries at least half of the total mass. Medians then exist but need not be
unique. -/
def IsMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
  2⁻¹ ≤ μ.real (Iic m) ∧ 2⁻¹ ≤ μ.real (Ici m)

/-- Unfolding lemma for {name}`MeasureTheory.Measure.IsMedian`, whose body is not exposed. -/
theorem isMedian_iff : μ.IsMedian m ↔ 2⁻¹ ≤ μ.real (Iic m) ∧ 2⁻¹ ≤ μ.real (Ici m) :=
  Iff.rfl

/-- At most half of the mass of a probability measure on $`\mathbb{R}` lies strictly above a median.
-/
theorem IsMedian.measureReal_Ioi_le [IsProbabilityMeasure μ] (h : μ.IsMedian m) :
    μ.real (Ioi m) ≤ 2⁻¹ := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith [(isMedian_iff.1 h).1]

/-- At most half of the mass of a probability measure on $`\mathbb{R}` lies strictly below a median.
-/
theorem IsMedian.measureReal_Iio_le [IsProbabilityMeasure μ] (h : μ.IsMedian m) :
    μ.real (Iio m) ≤ 2⁻¹ := by
  rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici]
  linarith [(isMedian_iff.1 h).2]

/-- The medians of a probability measure on $`\mathbb{R}` are exactly the points between its lower
and upper quantile at level $`1 / 2`. -/
theorem isMedian_iff_mem_Icc [IsProbabilityMeasure μ] :
    μ.IsMedian m ↔ m ∈ Icc (μ.quantile 2⁻¹) (μ.upperQuantile 2⁻¹) := by
  rw [mem_Icc_quantile_upperQuantile_iff (by norm_num) (by norm_num), isMedian_iff]
  norm_num

/-- The set of medians of a probability measure on $`\mathbb{R}` is the closed interval between its
lower and upper quantile at level $`1 / 2`. -/
theorem setOf_isMedian_eq_Icc [IsProbabilityMeasure μ] :
    {m | μ.IsMedian m} = Icc (μ.quantile 2⁻¹) (μ.upperQuantile 2⁻¹) :=
  Set.ext fun _ ↦ isMedian_iff_mem_Icc

/-- *The quantile at level $`1 / 2` is a median.* This holds for every probability measure on
$`\mathbb{R}`, including laws with atoms. -/
@[simp]
theorem isMedian_quantile_half (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.IsMedian (μ.quantile 2⁻¹) :=
  isMedian_iff_mem_Icc.2
    ⟨le_rfl, quantile_le_upperQuantile μ (by norm_num) (by norm_num)⟩

/-- The upper quantile at level $`1 / 2` is a median. -/
@[simp]
theorem isMedian_upperQuantile_half (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.IsMedian (μ.upperQuantile 2⁻¹) :=
  isMedian_iff_mem_Icc.2
    ⟨quantile_le_upperQuantile μ (by norm_num) (by norm_num), le_rfl⟩

/-- The quantile at level $`1 / 2` is the least median of a probability measure on $`\mathbb{R}`. -/
theorem isLeast_setOf_isMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsLeast {m | μ.IsMedian m} (μ.quantile 2⁻¹) := by
  rw [setOf_isMedian_eq_Icc]
  exact isLeast_Icc (quantile_le_upperQuantile μ (by norm_num) (by norm_num))

/-- The upper quantile at level $`1 / 2` is the greatest median of a probability measure on
$`\mathbb{R}`. -/
theorem isGreatest_setOf_isMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsGreatest {m | μ.IsMedian m} (μ.upperQuantile 2⁻¹) := by
  rw [setOf_isMedian_eq_Icc]
  exact isGreatest_Icc (quantile_le_upperQuantile μ (by norm_num) (by norm_num))

end MeasureTheory.Measure
