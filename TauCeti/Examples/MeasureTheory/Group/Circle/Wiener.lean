/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Circle.Wiener
import TauCeti.MeasureTheory.Group.Circle

set_option doc.verso true

/-!
# Checks for Wiener's lemma on the circle

Checks for {name}`MeasureTheory.Measure.tendsto_average_norm_integral_pow_sq`: for a finite measure
$`\sigma` on the circle with moments $`\hat{\sigma}(n) = \int z^n \, d\sigma(z)`,
$`N^{-1} \sum_{n < N} |\hat{\sigma}(n)|^2 \to \sum'_{z} \sigma(\{z\})^2`.

* $`\sigma = \delta_1 + \delta_{-1}`: $`\hat{\sigma}(n) = 1 + (-1)^n`, so $`|\hat{\sigma}(n)|^2` is
  $`4` for even $`n` and $`0` for odd $`n`, and the Cesàro means of $`|\hat{\sigma}|^2` tend to
  $`2 = 1^2 + 1^2`.
* The twisted means $`N^{-1} \sum_{n < N} (-1)^n \hat{\sigma}(n)` recover the mass $`1` of $`\sigma`
  at $`-1`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory
open scoped Topology

namespace TauCeti.Examples.CircleWiener

/-- The measure $`\delta_1 + \delta_{-1}` on the circle. -/
def twoAtoms : Measure Circle := Measure.dirac 1 + Measure.dirac (-1)

/-- The measure $`\delta_1 + \delta_{-1}` is finite. -/
instance isFiniteMeasure_twoAtoms : IsFiniteMeasure twoAtoms := by
  unfold twoAtoms
  infer_instance

/-- The moments of $`\delta_1 + \delta_{-1}` are $`\hat{\sigma}(n) = 1 + (-1)^n`. -/
theorem integral_pow_twoAtoms (n : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂twoAtoms = 1 + (-1) ^ n := by
  rw [twoAtoms, integral_add_measure ((Measure.dirac 1).integrable_coe_pow n)
    ((Measure.dirac (-1)).integrable_coe_pow n), integral_dirac, integral_dirac]
  simp

/-- The mass of $`\delta_1 + \delta_{-1}` at a point {lean}`z` of the circle. -/
theorem twoAtoms_real_singleton (z : Circle) :
    twoAtoms.real {z} = ({z} : Set Circle).indicator 1 1 + ({z} : Set Circle).indicator 1 (-1) := by
  rw [twoAtoms, measureReal_add_apply, Measure.dirac_real_apply, Measure.dirac_real_apply]

/-- The mass of $`\delta_1 + \delta_{-1}` at $`1` is $`1`. -/
theorem twoAtoms_real_singleton_one : twoAtoms.real {1} = 1 := by
  simp [twoAtoms_real_singleton, Circle.neg_ne_self 1]

/-- The mass of $`\delta_1 + \delta_{-1}` at $`-1` is $`1`. -/
theorem twoAtoms_real_singleton_neg_one : twoAtoms.real {-1} = 1 := by
  simp [twoAtoms_real_singleton, (Circle.neg_ne_self 1).symm]

/-- The measure $`\delta_1 + \delta_{-1}` has no mass off $`\{1, -1\}`. -/
theorem twoAtoms_real_singleton_of_ne {z : Circle} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    twoAtoms.real {z} = 0 := by
  simp [twoAtoms_real_singleton, Ne.symm h1, Ne.symm h2]

/-- For $`\sigma = \delta_1 + \delta_{-1}` the Cesàro means of $`|\hat{\sigma}(n)|^2` tend to
$`2 = 1^2 + 1^2`.
-/
theorem tendsto_average_norm_integral_pow_sq_twoAtoms :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖∫ z : Circle, (z : ℂ) ^ n ∂twoAtoms‖ ^ 2)
      atTop (𝓝 2) := by
  classical
  convert twoAtoms.tendsto_average_norm_integral_pow_sq using 2
  rw [tsum_eq_sum (s := {1, -1}) fun z hz ↦ ?_, sum_pair (Circle.neg_ne_self 1).symm,
    twoAtoms_real_singleton_one, twoAtoms_real_singleton_neg_one]
  · norm_num
  · simp only [mem_insert, mem_singleton, not_or] at hz
    simp [twoAtoms_real_singleton_of_ne hz.1 hz.2]

/-- For $`\sigma = \delta_1 + \delta_{-1}` the twisted means
$`N^{-1} \sum_{n < N} (-1)^n \hat{\sigma}(n)` tend to the mass $`1` of $`\sigma` at $`-1`. -/
theorem tendsto_average_neg_one_pow_mul_integral_pow_twoAtoms :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ range N, (-1) ^ n * (1 + (-1) ^ n)) atTop (𝓝 1) := by
  convert twoAtoms.tendsto_average_conj_pow_mul_integral_pow (-1) using 3 with N
  · simp [integral_pow_twoAtoms]
  · simp [twoAtoms_real_singleton_neg_one]

end TauCeti.Examples.CircleWiener
