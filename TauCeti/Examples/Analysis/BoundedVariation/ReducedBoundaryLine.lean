/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced boundary of two intervals

A worked example of the reduced boundary on the line. In $`\mathbb{R}`, let
$`s = (0, 1) \cup (2, 3)`
({forward (full := TauCeti.Examples.ReducedBoundaryLine.twoIntervals)}`twoIntervals`). The reduced
boundary of $`s` is {lean}`({0, 1, 2, 3} : Set ℝ)`
({forward (full := TauCeti.Examples.ReducedBoundaryLine.reducedBoundary_twoIntervals)}`reducedBoundary_twoIntervals`),
each of these points is a unit atom of the perimeter measure $`|D\chi_s|`
({forward (full := TauCeti.Examples.ReducedBoundaryLine.variationMeasure_singleton_twoIntervals)}`variationMeasure_singleton_twoIntervals`),
and $`|D\chi_s|` has total mass $`4`
({forward (full := TauCeti.Examples.ReducedBoundaryLine.variationMeasure_univ_twoIntervals)}`variationMeasure_univ_twoIntervals`),
the number of these points, as $`H^0` is counting measure. Indeed $`|D\chi_s|` is counting measure
on {lean}`({0, 1, 2, 3} : Set ℝ)`
({forward (full := TauCeti.Examples.ReducedBoundaryLine.variationMeasure_twoIntervals)}`variationMeasure_twoIntervals`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti.Examples.ReducedBoundaryLine

/-- The set $`(0, 1) \cup (2, 3)`. -/
def twoIntervals : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

/-- {name}`twoIntervals` is $`(0, 1) \cup (2, 3)`. -/
theorem twoIntervals_def : twoIntervals = Ioo 0 1 ∪ Ioo 2 3 :=
  (rfl)

/-- {name}`twoIntervals` is measurable. -/
theorem measurableSet_twoIntervals : MeasurableSet twoIntervals :=
  measurableSet_Ioo.union measurableSet_Ioo

/-- The two intervals have the essential boundary {lean}`({0, 1, 2, 3} : Set ℝ)`. -/
theorem essentialBoundary_twoIntervals :
    essentialBoundary volume twoIntervals = {0, 1, 2, 3} :=
  Real.essentialBoundary_Ioo_union_Ioo zero_lt_one one_lt_two (by norm_num)

/-- The two intervals have perimeter $`4`. -/
theorem perimeter_twoIntervals : perimeter volume ⊤ twoIntervals = 4 := by
  rw [Real.perimeter_eq_encard_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet,
    essentialBoundary_twoIntervals, Opens.coe_top, inter_univ,
    encard_insert_of_notMem (by norm_num), encard_insert_of_notMem (by norm_num),
    encard_pair (by norm_num)]
  norm_num

/-- The two intervals have locally finite perimeter in $`\mathbb{R}`. -/
private theorem locallyFinite_perimeter_twoIntervals :
    ∀ K, IsCompact K → K ⊆ (⊤ : Opens ℝ) → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U twoIntervals ≠ ⊤ :=
  fun K _ _ ↦ ⟨⊤, by rw [Opens.coe_top]; exact subset_univ K,
    by rw [perimeter_twoIntervals]; exact ENNReal.ofNat_ne_top⟩

/-- *The reduced boundary of $`(0, 1) \cup (2, 3)` is {lean}`({0, 1, 2, 3} : Set ℝ)`.* -/
theorem reducedBoundary_twoIntervals :
    reducedBoundary volume ⊤ twoIntervals = {0, 1, 2, 3} := by
  rw [Real.reducedBoundary_eq_essentialBoundary_inter measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals, essentialBoundary_twoIntervals, Opens.coe_top,
    inter_univ]

/-- Each point of the reduced boundary of $`(0, 1) \cup (2, 3)` is a unit atom of its perimeter
measure. -/
theorem variationMeasure_singleton_twoIntervals {x : ℝ} (hx : x ∈ ({0, 1, 2, 3} : Set ℝ)) :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) {⟨x, Opens.mem_top x⟩} = 1 :=
  Real.variationMeasure_singleton_eq_one measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals (essentialBoundary_twoIntervals ▸ hx) (Opens.mem_top x)

/-- *The perimeter measure of $`(0, 1) \cup (2, 3)` has total mass $`4`.* -/
theorem variationMeasure_univ_twoIntervals :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) univ = 4 := by
  have h := Real.variationMeasure_preimage_eq_encard
    measurableSet_twoIntervals.nullMeasurableSet locallyFinite_perimeter_twoIntervals le_rfl
  rwa [← Real.perimeter_eq_encard_essentialBoundary_inter
    measurableSet_twoIntervals.nullMeasurableSet, perimeter_twoIntervals, Opens.coe_top,
    preimage_univ] at h

/-- *The perimeter measure of $`(0, 1) \cup (2, 3)` is counting measure on
{lean}`({0, 1, 2, 3} : Set ℝ)`.* -/
theorem variationMeasure_twoIntervals :
    variationMeasure volume ⊤ (twoIntervals.indicator 1) =
      Measure.count.restrict (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' {0, 1, 2, 3}) := by
  rw [Real.variationMeasure_eq_count_restrict measurableSet_twoIntervals.nullMeasurableSet
    locallyFinite_perimeter_twoIntervals, essentialBoundary_twoIntervals]

end TauCeti.Examples.ReducedBoundaryLine
