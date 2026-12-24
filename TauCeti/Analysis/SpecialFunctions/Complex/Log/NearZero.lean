/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex logarithm near zero

The principal logarithm has real part {forward_lean (ns := Complex)}`Real.log ‖(z : ℂ)‖` and
imaginary part $`\arg z \in (-\pi, \pi]`, so
{forward_lean (ns := Complex)}`‖log z‖ ≤ |Real.log ‖z‖| + π` everywhere. Combined with the real
limit $`t \log t \to 0` as $`t \to 0`, this shows that $`z \log z \to 0` as $`z \to 0` in
$`\mathbb{C}`, from every direction, including along the branch cut. This is the estimate that makes
a logarithmic singularity $`\log z \cdot f(z)` negligible when $`f(z) = O(z)` near $`0` (for
instance when $`f` is differentiable at $`0` with
{forward_lean (ns := Complex)}`(f : ℂ → ℂ) 0 = 0`).

## Main results

* {forward}`Complex.norm_log_le_abs_log_norm_add_pi`:
  {forward_lean (ns := Complex)}`‖log z‖ ≤ |Real.log ‖z‖| + π`.
* {forward}`Complex.tendsto_mul_log_nhds_zero`: $`z \log z \to 0` as $`z \to 0`.
-/

public section

open Filter Topology

namespace Complex

/-- The principal logarithm is bounded in norm by the absolute value of its real part
{lean}`Real.log ‖z‖` plus $`\pi`, the largest possible absolute value of its imaginary part
{lean}`arg z`. -/
theorem norm_log_le_abs_log_norm_add_pi (z : ℂ) : ‖log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h := norm_le_abs_re_add_abs_im (log z)
  rw [log_re, log_im] at h
  linarith [abs_arg_le_pi z]

/-- The product $`z \log z` of a complex number with its principal logarithm tends to $`0` as
$`z \to 0` (its value at $`0` is $`0`, since {lean}`log 0 = 0`). -/
theorem tendsto_mul_log_nhds_zero : Tendsto (fun z : ℂ ↦ z * log z) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ :=
    ((Real.continuous_mul_log.comp continuous_norm).abs).add (continuous_const.mul continuous_norm)
  have hlim := hcont.tendsto 0
  simp only [norm_zero, zero_mul, abs_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero_norm (fun z ↦ ?_) hlim
  rw [norm_mul, abs_mul, abs_norm, mul_comm Real.pi, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_log_le_abs_log_norm_add_pi z) (norm_nonneg z)

end Complex
