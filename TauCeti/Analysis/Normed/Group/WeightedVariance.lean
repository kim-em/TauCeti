/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted variance decomposition in $`\mathbb{R}\ge0\infty`

For nonnegative real weights $`w(i)` summing to $`1` and real points $`b(i)` with weighted mean
$`m = \sum_i w(i) \cdot b(i)`, the weighted variance decomposition {name}`Finset.sum_mul_sub_sq_eq`
holds with squared extended norms in $`\mathbb{R}\ge0\infty`:

$`\sum_i w(i) \cdot \|a - b(i)\|_e^2 = \|a - m\|_e^2 + \sum_i w(i) \cdot \|m - b(i)\|_e^2`.

This is the form in which the identity enters lower Lebesgue integrals, for example when it is
applied pointwise to quantile functions to describe quadratic Wasserstein barycenters on the real
line.

## Main results

* {forward}`Finset.sum_mul_enorm_sub_sq_eq`: the weighted variance decomposition in
  $`\mathbb{R}\ge0\infty`.
-/

public section

open scoped ENNReal NNReal

namespace Finset

/-- *The weighted variance decomposition in $`\mathbb{R}\ge0\infty`.* If the nonnegative weights
$`w(i)` sum to $`1` over {lean}`s`, then for every real {lean}`a` the weighted sum
{lean}`∑ i ∈ s, w i * ‖a - b i‖ₑ ^ 2` equals
$`\|a - m\|_e^2 + \sum_{i \in s} w(i) \cdot \|m - b(i)\|_e^2`, where
$`m = \sum_{i \in s} w(i) \cdot b(i)` is the weighted mean of the $`b(i)`. -/
theorem sum_mul_enorm_sub_sq_eq {ι : Type*} (s : Finset ι) {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (a : ℝ) (b : ι → ℝ) :
    ∑ i ∈ s, (w i : ℝ≥0∞) * ‖a - b i‖ₑ ^ 2 =
      ‖a - ∑ i ∈ s, (w i : ℝ) * b i‖ₑ ^ 2 +
        ∑ i ∈ s, (w i : ℝ≥0∞) * ‖∑ j ∈ s, (w j : ℝ) * b j - b i‖ₑ ^ 2 := by
  have hmul (c : ℝ≥0) (r : ℝ) : (c : ℝ≥0∞) * ‖r‖ₑ ^ 2 = ENNReal.ofReal (c * r ^ 2) := by
    rw [Real.enorm_sq_eq_ofReal_sq, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg]
  simp only [hmul]
  simp only [Real.enorm_sq_eq_ofReal_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
    ← ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun i _ ↦ by positivity),
    sum_mul_sub_sq_eq s (w := fun i ↦ (w i : ℝ)) (by exact_mod_cast hw)]

end Finset
