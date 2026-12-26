/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation
import scripts.DocRoles

set_option doc.verso true

/-!
# One-way analysis of variance: the sum-of-squares decomposition

In a one-way layout, a map $`g : \iota \to G` assigns a group to each observation of a finite type
$`\iota`, and $`y : \iota \to K` gives the observed values. Groups may be empty. The total sum of
squares about the grand mean splits into a part between the groups and a part within the groups.

## Main definitions

* {forward}`TauCeti.groupMean` of $`g`, $`y` and $`j`: the mean of the $`y(i)` with $`g(i) = j`. It
  is $`0` for an empty group.
* {forward}`TauCeti.withinSS` of $`g` and $`y`: the within-group sum of squares
  $`\sum_i (y(i) - \operatorname{groupMean}(g, y, g(i)))^2`.
* {forward}`TauCeti.betweenSS` of $`g` and $`y`: the between-group sum of squares
  $`\sum_i (\operatorname{groupMean}(g, y, g(i)) - \bar{y})^2`, with
  $`\bar{y} = (\sum_l y(l)) / \operatorname{card}(\iota)` the grand mean.

## Main statements

* {forward}`TauCeti.sum_sq_sub_eq_sum_sq_groupMean_sub_add_withinSS`: over a field of characteristic
  zero,
  $`\sum_i (y(i) - c)^2 = \sum_i (\operatorname{groupMean}(g, y, g(i)) - c)^2 + \operatorname{withinSS}(g, y)`
  for each $`c`.
* {forward}`TauCeti.sum_sq_sub_mean_eq_betweenSS_add_withinSS`: the case $`c = \bar{y}`,
  $`\sum_i (y(i) - \bar{y})^2 = \operatorname{betweenSS}(g, y) + \operatorname{withinSS}(g, y)`.
* {forward}`TauCeti.betweenSS_eq_sum_image`: $`\operatorname{betweenSS}(g, y)` is the sum of
  $`n_j \cdot (\operatorname{groupMean}(g, y, j) - \bar{y})^2` over the nonempty groups $`j`, with
  $`n_j` the size of group $`j`.
* {forward}`TauCeti.withinSS_eq_sum_image`: $`\operatorname{withinSS}(g, y)` is the sum over the
  nonempty groups of the squared deviations from the group mean.
* {forward}`TauCeti.groupMean_comp_eq_fiberAverage`: over $`\mathbb{R}`,
  $`\operatorname{groupMean}(g, y) \circ g` is the fibre average {name}`Function.fiberAverage` of
  $`g` and $`y`.
-/

public section

open Finset

namespace TauCeti

variable {ι G K : Type*} [Fintype ι] [DecidableEq G]

section DivisionSemiring

variable [DivisionSemiring K]

/-- The mean $`(\sum_{g(i) = j} y(i)) / \#\{i \mid g(i) = j\}` of the observations $`y(i)` in group
{lean}`j` of the one-way layout {lean}`g`. It is $`0` when no observation is in group {lean}`j`. -/
def groupMean (g : ι → G) (y : ι → K) (j : G) : K :=
  (∑ i with g i = j, y i) / #{i | g i = j}

/-- The defining formula of the group mean. -/
theorem groupMean_def (g : ι → G) (y : ι → K) (j : G) :
    groupMean g y j = (∑ i with g i = j, y i) / #{i | g i = j} := by
  rw [groupMean]

/-- The group means of the zero observation vector are zero. -/
@[simp]
theorem groupMean_zero (g : ι → G) (j : G) : groupMean g (0 : ι → K) j = 0 := by
  simp [groupMean_def]

/-- The mean of an empty group is zero. -/
theorem groupMean_eq_zero_of_forall_ne {g : ι → G} (y : ι → K) {j : G} (h : ∀ i, g i ≠ j) :
    groupMean g y j = 0 := by
  rw [groupMean_def, filter_false_of_mem fun i _ ↦ h i, sum_empty, zero_div]

end DivisionSemiring

section DivisionRing

variable [DivisionRing K]

/-- The within-group sum of squares {lean}`∑ i, (y i - groupMean g y (g i)) ^ 2` of the one-way
layout {lean}`g`. -/
def withinSS (g : ι → G) (y : ι → K) : K :=
  ∑ i, (y i - groupMean g y (g i)) ^ 2

/-- The defining formula of the within-group sum of squares. -/
theorem withinSS_def (g : ι → G) (y : ι → K) :
    withinSS g y = ∑ i, (y i - groupMean g y (g i)) ^ 2 := by
  rw [withinSS]

/-- The between-group sum of squares $`\sum_i (\operatorname{groupMean}(g, y, g(i)) - \bar{y})^2` of
the one-way layout {lean}`g`, with $`\bar{y} = (\sum_l y(l)) / \operatorname{card}(\iota)` the grand
mean. -/
def betweenSS (g : ι → G) (y : ι → K) : K :=
  ∑ i, (groupMean g y (g i) - (∑ l, y l) / Fintype.card ι) ^ 2

/-- The defining formula of the between-group sum of squares. -/
theorem betweenSS_def (g : ι → G) (y : ι → K) :
    betweenSS g y = ∑ i, (groupMean g y (g i) - (∑ l, y l) / Fintype.card ι) ^ 2 := by
  rw [betweenSS]

/-- The within-group sum of squares of the zero observation vector is zero. -/
@[simp]
theorem withinSS_zero (g : ι → G) : withinSS g (0 : ι → K) = 0 := by
  simp [withinSS_def]

/-- The between-group sum of squares of the zero observation vector is zero. -/
@[simp]
theorem betweenSS_zero (g : ι → G) : betweenSS g (0 : ι → K) = 0 := by
  simp [betweenSS_def]

/-- The within-group sum of squares, group by group: the sum over the nonempty groups $`j` of the
squared deviations of the observations in group $`j` from their mean. -/
theorem withinSS_eq_sum_image (g : ι → G) (y : ι → K) :
    withinSS g y = ∑ j ∈ univ.image g, ∑ i with g i = j, (y i - groupMean g y j) ^ 2 := by
  rw [withinSS_def, ← sum_fiberwise_of_maps_to fun i _ ↦ mem_image_of_mem g (mem_univ i)]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i hi ↦ ?_
  rw [(mem_filter.1 hi).2]

/-- The between-group sum of squares is
$`\sum_j n_j (\operatorname{groupMean}(g, y, j) - \bar{y})^2` over the nonempty groups $`j`, with
$`n_j = \#\{i \mid g(i) = j\}` the size of group $`j` and $`\bar{y}` the grand mean. -/
theorem betweenSS_eq_sum_image (g : ι → G) (y : ι → K) :
    betweenSS g y = ∑ j ∈ univ.image g,
      #{i | g i = j} * (groupMean g y j - (∑ l, y l) / Fintype.card ι) ^ 2 := by
  rw [betweenSS_def, sum_comp (fun j ↦ (groupMean g y j - (∑ l, y l) / Fintype.card ι) ^ 2) g]
  simp only [nsmul_eq_mul]

end DivisionRing

/-- The sum of squared deviations from any centre {lean}`c` splits at the group means, over a field
of characteristic zero: {lean}`∑ i, (y i - c) ^ 2` is {lean}`∑ i, (groupMean g y (g i) - c) ^ 2`
plus the within-group sum of squares. -/
theorem sum_sq_sub_eq_sum_sq_groupMean_sub_add_withinSS [Field K] [CharZero K] (g : ι → G)
    (y : ι → K) (c : K) :
    ∑ i, (y i - c) ^ 2 = ∑ i, (groupMean g y (g i) - c) ^ 2 + withinSS g y := by
  rw [sum_comp (fun j ↦ (groupMean g y j - c) ^ 2) g, withinSS_eq_sum_image, ← sum_add_distrib]
  refine (sum_fiberwise_of_maps_to (fun i _ ↦ mem_image_of_mem g (mem_univ i)) _).symm.trans
    (sum_congr rfl fun j _ ↦ ?_)
  -- In group `j`, split the squared deviations from `c` at the group mean.
  rw [sum_sq_sub_mean, ← groupMean_def, sub_sq_comm c, nsmul_eq_mul, add_comm]

/-- The one-way analysis of variance decomposition: over a field of characteristic zero, the total
sum of squares $`\sum_i (y(i) - \bar{y})^2` about the grand mean
$`\bar{y} = (\sum_l y(l)) / \operatorname{card}(\iota)` is the between-group sum of squares plus the
within-group sum of squares. -/
theorem sum_sq_sub_mean_eq_betweenSS_add_withinSS [Field K] [CharZero K] (g : ι → G)
    (y : ι → K) :
    ∑ i, (y i - (∑ l, y l) / Fintype.card ι) ^ 2 = betweenSS g y + withinSS g y := by
  rw [betweenSS_def]
  exact sum_sq_sub_eq_sum_sq_groupMean_sub_add_withinSS g y _

/-- Over $`\mathbb{R}`, the group mean read at the group of each observation is the fibre average of
the observations over the fibres of {lean}`g`. -/
theorem groupMean_comp_eq_fiberAverage (g : ι → G) (y : ι → ℝ) :
    groupMean g y ∘ g = Function.fiberAverage g y := by
  funext i
  rw [Function.comp_apply, groupMean_def, Function.fiberAverage_def, smul_eq_mul, div_eq_inv_mul]

end TauCeti
