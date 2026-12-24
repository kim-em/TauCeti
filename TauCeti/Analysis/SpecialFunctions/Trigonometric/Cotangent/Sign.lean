/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Sign and monotonicity of the real cotangent on $`(0, \pi)`

On $`(0, \pi)` the sine is positive, so the cotangent $`\cos x / \sin x` has the sign of the cosine:
it is positive on $`(0, \pi/2)` ({forward}`Real.cot_pos_iff_of_mem_Ioo`) and negative on
$`(\pi/2, \pi)` ({forward}`Real.cot_neg_iff_of_mem_Ioo`). Moreover {name}`Real.cot` is strictly
decreasing on $`(0, \pi)` ({forward}`Real.strictAntiOn_cot`), and
{forward_lean (ns := Real)}`2 ≤ cot u + cot v` for positive $`u, v` with $`u + v \le \pi / 2`
({forward}`Real.two_le_cot_add_cot`). In particular $`0 < \operatorname{cot}(1) < 1`
({forward}`Real.cot_one_pos`, {forward}`Real.cot_one_lt_one`), since $`\pi/4 < 1 < \pi/2`. At
$`\pi/3` the cotangent is $`\sqrt{3}/3` ({forward}`Real.cot_pi_div_three`), the counterpart of
Mathlib's {name}`Real.tan_pi_div_three`.
-/

public section

open Set

namespace Real

/-- On $`(0, \pi)`, {lean}`cot x > 0` iff $`x < \pi/2`. -/
theorem cot_pos_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < cot x ↔ x < π / 2 := by
  rw [cot_eq_cos_div_sin, div_pos_iff_of_pos_right (sin_pos_of_mem_Ioo hx)]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonpos_of_pi_div_two_le_of_le hx' ?_).not_gt h,
    fun h ↦ cos_pos_of_mem_Ioo ⟨by linarith [hx.1], h⟩⟩
  linarith [hx.2, pi_pos]

/-- On $`(0, \pi)`, {lean}`cot x < 0` iff $`\pi/2 < x`. -/
theorem cot_neg_iff_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : cot x < 0 ↔ π / 2 < x := by
  rw [cot_eq_cos_div_sin, div_lt_iff₀ (sin_pos_of_mem_Ioo hx), zero_mul]
  refine ⟨fun h ↦ not_le.1 fun hx' ↦ (cos_nonneg_of_mem_Icc ⟨?_, hx'⟩).not_gt h,
    fun h ↦ cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hx.2, pi_pos])⟩
  linarith [hx.1, pi_pos]

/-- {lean}`cot 1 > 0`, since $`1 < \pi/2`. -/
theorem cot_one_pos : 0 < cot 1 :=
  (cot_pos_iff_of_mem_Ioo ⟨one_pos, by linarith [two_le_pi]⟩).2 (by linarith [pi_gt_three])

/-- {lean}`cot 1 < 1`, since $`\pi/4 < 1`. -/
theorem cot_one_lt_one : cot 1 < 1 := by
  rw [cot_eq_cos_div_sin, div_lt_one (sin_pos_of_pos_of_lt_pi one_pos (by linarith [two_le_pi])),
    ← sin_pi_div_two_sub]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [two_le_pi]) (by linarith [two_le_pi])
    (by linarith [pi_lt_four])

/-- {lean}`cot (π/3) = √3/3`, the counterpart of Mathlib's {name}`Real.tan_pi_div_three`. -/
@[simp]
theorem cot_pi_div_three : cot (π / 3) = √3 / 3 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_three, sin_pi_div_three,
    div_div_div_cancel_right₀ two_ne_zero, sqrt_div_self']

/-- {name}`Real.cot` is strictly antitone on $`(0, \pi)`. -/
theorem strictAntiOn_cot : StrictAntiOn cot (Ioo 0 π) := fun x hx y hy hxy ↦ by
  have h := strictMonoOn_tan ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : π / 2 - y < π / 2 - x)
  rwa [tan_pi_div_two_sub, tan_pi_div_two_sub, tan_inv_eq_cot, tan_inv_eq_cot] at h

/-- For positive $`u, v` with $`u + v \le \pi / 2`, we have {lean}`2 ≤ cot u + cot v`. -/
theorem two_le_cot_add_cot {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ π / 2) :
    2 ≤ cot u + cot v := by
  have hsu : 0 < sin u := sin_pos_of_mem_Ioo ⟨hu, by linarith [pi_pos]⟩
  have hcu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  -- `cot v ≥ cot (π / 2 - u) = sin u / cos u` and `cot u + sin u / cos u = 2 / sin (2 * u) ≥ 2`.
  have hv' : sin u / cos u ≤ cot v := by
    rw [← cos_pi_div_two_sub u, ← sin_pi_div_two_sub u, ← cot_eq_cos_div_sin]
    exact strictAntiOn_cot.antitoneOn ⟨hv, by linarith [pi_pos]⟩
      ⟨by linarith, by linarith [pi_pos]⟩ (by linarith)
  have hsum : 2 ≤ cot u + sin u / cos u := by
    rw [cot_eq_cos_div_sin, div_add_div _ _ hsu.ne' hcu.ne', ← sq, ← sq, cos_sq_add_sin_sq,
      le_div_iff₀ (mul_pos hsu hcu)]
    nlinarith [sin_two_mul u, sin_le_one (2 * u)]
  linarith

end Real
