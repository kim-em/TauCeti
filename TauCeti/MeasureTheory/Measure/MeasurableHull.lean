/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Measurable hulls inside a measurable set

A subset $`A` of a measurable set $`\Omega` lies in a measurable subset of $`\Omega` of the same
measure: intersect Mathlib's measurable hull $`\operatorname{toMeasurable}(\mu, A)` with $`\Omega`.

A measurable hull of $`A` for a sum $`\mu + \nu` of measures with $`(\mu + \nu) A` finite is a
measurable hull for each summand.

## Main results

* {forward}`MeasureTheory.exists_measurableSet_subset_measure_eq`: the measurable hull of $`A`
  inside $`\Omega`.
* {forward}`MeasureTheory.Measure.measure_toMeasurable_add_left`,
  {forward}`MeasureTheory.Measure.measure_toMeasurable_add_right`: a measurable hull for
  $`\mu + \nu` has the $`\mu`-measure and the $`\nu`-measure of the set.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}

/-- A subset {lean}`A` of a measurable set {lean}`Ω` lies in a measurable subset of {lean}`Ω` of the
same measure. -/
theorem exists_measurableSet_subset_measure_eq {A : Set E} (hΩ : MeasurableSet Ω) (hA : A ⊆ Ω) :
    ∃ A', A ⊆ A' ∧ A' ⊆ Ω ∧ MeasurableSet A' ∧ μ A' = μ A :=
  ⟨toMeasurable μ A ∩ Ω, subset_inter (subset_toMeasurable μ A) hA, inter_subset_right,
    (measurableSet_toMeasurable μ A).inter hΩ,
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A))
      (measure_mono (subset_inter (subset_toMeasurable μ A) hA))⟩

namespace Measure

variable {ν : Measure E} {s : Set E}

/-- If $`(\mu + \nu) s` is finite, the measurable hull of {lean}`s` for $`\mu + \nu` has the same
{lean}`μ`-measure as {lean}`s`. -/
theorem measure_toMeasurable_add_left (hs : (μ + ν) s ≠ ∞) :
    μ (toMeasurable (μ + ν) s) = μ s := by
  simpa using measure_toMeasurable_add_inter_left MeasurableSet.univ hs

/-- If $`(\mu + \nu) s` is finite, the measurable hull of {lean}`s` for $`\mu + \nu` has the same
{lean}`ν`-measure as {lean}`s`. -/
theorem measure_toMeasurable_add_right (hs : (μ + ν) s ≠ ∞) :
    ν (toMeasurable (μ + ν) s) = ν s := by
  simpa using measure_toMeasurable_add_inter_right MeasurableSet.univ hs

end Measure

end MeasureTheory
