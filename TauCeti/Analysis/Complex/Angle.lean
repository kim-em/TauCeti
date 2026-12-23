/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle between $`a` and $`a \cdot w`, and a rotation identity

For a nonzero complex number $`a`, the unoriented angle between $`a` and $`a \cdot w` is
$`\arccos(\operatorname{Re}(w) / |w|)` ({forward}`Complex.angle_self_mul_right`); for $`w` in the
open upper half-plane this is the argument of $`w`. The file also records two rotation identities
for $`\exp(-\theta(I))`: the rotation of a real multiple of $`\exp(\theta(I))`
({forward}`Complex.im_exp_neg_mul_mul_ofReal_mul_exp`), and the height of a horizontal step
({forward}`Complex.im_exp_neg_mul_mul_sub`).

## Main results

* {forward}`Complex.angle_self_mul_right`:
  {forward_lean (ns := Complex)}`InnerProductGeometry.angle (a : ℂ) (a * w) = Real.arccos ((w : ℂ).re / ‖w‖)`
  for $`a \ne 0`.
* {forward}`Complex.angle_ofReal_of_im_pos`: the angle from an upper-half-plane point to a positive
  real number equals the argument of the point.
* {forward}`Complex.im_exp_neg_mul_mul_ofReal_mul_exp`:
  {forward_lean (ns := Complex)}`(Complex.exp (-(θ : ℝ) * Complex.I) * ((r : ℝ) * Complex.exp ((θ : ℝ) * Complex.I))).im = 0`.
* {forward}`Complex.im_exp_neg_mul_mul_sub`: the height of a horizontal step $`y - x`
  ({forward_lean (ns := Complex)}`(x : ℂ).im = (y : ℂ).im`) rotated by $`\exp (-\theta \cdot I)` is
  its signed length {forward_lean (ns := Complex)}`((y : ℂ) - x).re` times $`\sin (-\theta)`.
-/

public section

namespace Complex

/-- For $`a \ne 0`, the angle between {lean}`a` and $`a \cdot w` is
$`\arccos(\operatorname{Re}(w) / |w|)`; for {lean}`w` in the upper half-plane this is the argument
of {lean}`w`. -/
theorem angle_self_mul_right {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    InnerProductGeometry.angle a (a * w) = Real.arccos (w.re / ‖w‖) := by
  simpa [InnerProductGeometry.angle] using angle_mul_left ha 1 w

/-- In the open upper half-plane, the unoriented angle to a positive real number equals the
argument. -/
theorem angle_ofReal_of_im_pos {z : ℂ} {r : ℝ} (hz : 0 < z.im) (hr : 0 < r) :
    InnerProductGeometry.angle z (r : ℂ) = z.arg := by
  have hz₀ : z ≠ 0 := fun h ↦ hz.ne' ((congrArg Complex.im h).trans zero_im)
  rw [angle_eq_abs_arg hz₀ (ofReal_ne_zero.mpr hr.ne'), arg_div_ofReal _ hr,
    abs_of_nonneg (arg_nonneg_iff.mpr hz.le)]

/-- Rotating a real multiple of $`\exp(\theta(I))` by $`\exp(-\theta(I))` gives a real number. -/
theorem im_exp_neg_mul_mul_ofReal_mul_exp (θ r : ℝ) :
    (Complex.exp (-θ * Complex.I) * ((r : ℂ) * Complex.exp (θ * Complex.I))).im = 0 := by
  rw [mul_left_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one,
    Complex.ofReal_im]

/-- *A horizontal step, rotated by $`-\theta`, has height $`r \cdot \sin (-\theta)`.* If {lean}`x`
and {lean}`y` have the same imaginary part, then after multiplying $`y - x` by {lean}`exp (-θ * I)`
its imaginary part is the signed length {lean}`(y - x).re` times {lean}`sin (-θ)`. -/
lemma im_exp_neg_mul_mul_sub (θ : ℝ) {x y : ℂ} (hxy : x.im = y.im) :
    (Complex.exp (-θ * Complex.I) * (y - x)).im = (y - x).re * Real.sin (-θ) := by
  have hu : (Complex.exp (-θ * Complex.I)).im = Real.sin (-θ) := by
    have h := Complex.exp_ofReal_mul_I_im (-θ)
    push_cast at h
    exact h
  simp only [Complex.mul_im, Complex.sub_im, hxy, hu, sub_self, mul_zero, zero_add]
  ring

end Complex
