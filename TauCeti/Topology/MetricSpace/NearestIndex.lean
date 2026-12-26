/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a nearest point among finitely many

For finitely many points $`\theta i` of a pseudometric space, indexed by a nonempty linear order,
{forward}`TauCeti.nearestIndex` applied to θ and y is the least index of a nearest point to $`y`:
ties between equally near points are broken by the order of the index type.

## Main definitions

* {forward}`TauCeti.nearestIndex` applied to θ and y: the least index $`i` with
  $`\operatorname{dist}(y, \theta(i)) \le \operatorname{dist}(y, \theta(j))` for all $`j`.

## Main results

* {forward}`TauCeti.nearestIndex_eq_iff`, {forward}`TauCeti.isLeast_nearestIndex`: the
  characterization as the least index of a nearest point.
* {forward}`TauCeti.dist_nearestIndex_le`: the selected point minimizes the distance to $`y`.
* {forward}`TauCeti.dist_nearestIndex_le_two_mul`: the selected point lies within twice the distance
  from $`y` to any $`\theta j` of $`\theta j`.

Its measurability is
{name (scope := "TauCeti.MeasureTheory.MeasurableSpace.Metric")}`TauCeti.measurable_nearestIndex`,
in {module -checked}`TauCeti.MeasureTheory.MeasurableSpace.Metric`.
-/

public section

namespace TauCeti

section NearestIndex

variable {ι Y : Type*} [PseudoMetricSpace Y] [Fintype ι] [Nonempty ι] [LinearOrder ι]

open scoped Classical in
/-- The index of a nearest point to {lean}`y` among the $`\theta i`: the least $`i`, for the linear
order of {lean}`ι`, such that
$`\operatorname{dist}(y, \theta(i)) \le \operatorname{dist}(y, \theta(j))` for every $`j`. -/
noncomputable def nearestIndex (θ : ι → Y) (y : Y) : ι :=
  (Finset.univ.filter fun i ↦ ∀ j, dist y (θ i) ≤ dist y (θ j)).min' <| by
    obtain ⟨i, hi⟩ := Finite.exists_min (fun i ↦ dist y (θ i))
    exact ⟨i, by simpa using hi⟩

/-- {lean}`nearestIndex θ y = i` exactly when {lean}`θ i` is a nearest point to {lean}`y` and every
index of a nearest point is at least {lean}`i`. -/
theorem nearestIndex_eq_iff {θ : ι → Y} {y : Y} {i : ι} :
    nearestIndex θ y = i ↔ (∀ j, dist y (θ i) ≤ dist y (θ j)) ∧
      ∀ j, (∀ k, dist y (θ j) ≤ dist y (θ k)) → i ≤ j := by
  simp [nearestIndex, Finset.min'_eq_iff]

/-- {lean}`nearestIndex θ y` is the least index of a nearest point to {lean}`y`. -/
theorem isLeast_nearestIndex (θ : ι → Y) (y : Y) :
    IsLeast {i | ∀ j, dist y (θ i) ≤ dist y (θ j)} (nearestIndex θ y) :=
  nearestIndex_eq_iff.1 rfl

/-- {lean}`θ (nearestIndex θ y)` is a nearest point to {lean}`y`. -/
@[simp]
theorem dist_nearestIndex_le (θ : ι → Y) (y : Y) (j : ι) :
    dist y (θ (nearestIndex θ y)) ≤ dist y (θ j) :=
  (nearestIndex_eq_iff.1 rfl).1 j

/-- The nearest point to {lean}`y` is within twice the distance from {lean}`y` to {lean}`θ j` of
{lean}`θ j`. -/
theorem dist_nearestIndex_le_two_mul (θ : ι → Y) (y : Y) (j : ι) :
    dist (θ (nearestIndex θ y)) (θ j) ≤ 2 * dist y (θ j) := by
  calc dist (θ (nearestIndex θ y)) (θ j) ≤ dist y (θ (nearestIndex θ y)) + dist y (θ j) :=
        dist_triangle_left _ _ _
    _ ≤ 2 * dist y (θ j) := by linarith [dist_nearestIndex_le θ y j]

end NearestIndex

end TauCeti
