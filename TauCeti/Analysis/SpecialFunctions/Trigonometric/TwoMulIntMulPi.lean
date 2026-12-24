/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\sin` and $`\cos` shifted by integer multiples of $`\pi`, and at half-odd multiples of $`\pi`

Mathlib's
{name (scope := "Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex")}`Real.cos_eq_cos_iff`
describes the solutions of $`\cos x = \cos y` in the form $`y = 2 k \pi + x` or $`y = 2 k \pi - x`
with $`k : \mathbb{Z}`, while its periodicity lemmas ({name}`Real.sin_add_int_mul_two_pi`,
{name}`Real.sin_int_mul_two_pi_sub`, …) are stated for $`k (2\pi)`. This file records $`\sin` and
$`\cos` at $`2 k \pi \pm x` in the former shape, as simp lemmas. Shifting by an integer multiple of
$`\pi` only changes the sign of the sine, so $`|\sin (x + k \pi)| = |\sin x|` (used for DLMF 2.1.6);
that identity follows the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean. Likewise, at a multiple $`y` of $`\pi`,
where $`\sin y = 0`, $`\cos (x - y) = \cos x \cos y`. Finally, $`\cos (k \pi) = (-1)^k` holds for
the complex cosine as for the real one, and at the half-odd multiples $`(k + 1/2)\pi` of $`\pi`,
$`\cos ((k + 1/2)\pi) = 0` and $`\sin ((k + 1/2)\pi) = (-1)^k`.

## Main results

* {forward}`Real.sin_two_mul_int_mul_pi_add`: $`\sin(2 k \pi + x) = \sin x`.
* {forward}`Real.sin_two_mul_int_mul_pi_sub`: $`\sin(2 k \pi - x) = -\sin x`.
* {forward}`Real.cos_two_mul_int_mul_pi_add`: $`\cos(2 k \pi + x) = \cos x`.
* {forward}`Real.cos_two_mul_int_mul_pi_sub`: $`\cos(2 k \pi - x) = \cos x`.
* {forward}`Real.abs_sin_add_int_mul_pi`: $`|\sin (x + k \pi)| = |\sin x|`.
* {forward}`Real.cos_sub_of_sin_eq_zero`: $`\cos (x - y) = \cos x \cos y` at a multiple $`y` of
  $`\pi`.
* {forward}`Complex.cos_int_mul_pi`: $`\cos (k \pi) = (-1)^k` for complex $`\cos`.
* {forward}`Complex.cos_intCast_add_one_half_mul_pi`,
  {forward}`Complex.sin_intCast_add_one_half_mul_pi`: $`\cos ((k + 1/2)\pi) = 0` and
  $`\sin ((k + 1/2)\pi) = (-1)^k` for complex $`\cos` and $`\sin`.
-/

public section

namespace Real

/-- $`\sin(2 k \pi + x) = \sin x` for an integer {lean}`k`. -/
@[simp]
theorem sin_two_mul_int_mul_pi_add (k : ℤ) (x : ℝ) : sin (2 * k * π + x) = sin x := by
  rw [show 2 * k * π + x = x + k * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- $`\sin(2 k \pi - x) = -\sin x` for an integer {lean}`k`. -/
@[simp]
theorem sin_two_mul_int_mul_pi_sub (k : ℤ) (x : ℝ) : sin (2 * k * π - x) = -sin x := by
  rw [show 2 * k * π - x = k * (2 * π) - x by ring, sin_int_mul_two_pi_sub]

/-- $`\cos(2 k \pi + x) = \cos x` for an integer {lean}`k`. -/
@[simp]
theorem cos_two_mul_int_mul_pi_add (k : ℤ) (x : ℝ) : cos (2 * k * π + x) = cos x := by
  rw [show 2 * k * π + x = x + k * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- $`\cos(2 k \pi - x) = \cos x` for an integer {lean}`k`. -/
@[simp]
theorem cos_two_mul_int_mul_pi_sub (k : ℤ) (x : ℝ) : cos (2 * k * π - x) = cos x := by
  rw [show 2 * k * π - x = k * (2 * π) - x by ring, cos_int_mul_two_pi_sub]

/-- $`|\sin (x + n \pi)| = |\sin x|` for every real {lean}`x` and integer {lean}`n`: shifting by
$`n \pi` only changes the sign of the sine (Mathlib's {name}`Real.sin_add_int_mul_pi`). -/
@[simp]
theorem abs_sin_add_int_mul_pi (x : ℝ) (n : ℤ) : |sin (x + n * π)| = |sin x| := by
  simp [sin_add_int_mul_pi, abs_mul]

/-- At a multiple {lean}`y` of $`\pi`, where {lean}`sin y = 0`, $`\cos (x - y) = \cos x \cos y`:
shifting by {lean}`y` keeps or flips the sign of the cosine according to $`\cos y = \pm1`. -/
theorem cos_sub_of_sin_eq_zero {y : ℝ} (hy : sin y = 0) (x : ℝ) : cos (x - y) = cos x * cos y := by
  rw [cos_sub, hy, mul_zero, add_zero]

end Real

namespace Complex

open scoped Real

/-- $`\cos (n \pi) = (-1)^n` for an integer {lean}`n`, the complex form of Mathlib's
{name}`Real.cos_int_mul_pi`. -/
theorem cos_int_mul_pi (n : ℤ) : cos (n * π) = (-1) ^ n := by
  simpa using congrArg ((↑) : ℝ → ℂ) (Real.cos_int_mul_pi n)

/-- $`\cos ((k + 1/2) \pi) = 0` for an integer {lean}`k`. -/
theorem cos_intCast_add_one_half_mul_pi (k : ℤ) : cos (((k : ℂ) + 1 / 2) * π) = 0 := by
  rw [add_mul, one_div_mul_eq_div, cos_add_pi_div_two, sin_int_mul_pi, neg_zero]

/-- $`\sin ((k + 1/2) \pi) = (-1)^k` for an integer {lean}`k`. -/
theorem sin_intCast_add_one_half_mul_pi (k : ℤ) : sin (((k : ℂ) + 1 / 2) * π) = (-1) ^ k := by
  rw [add_mul, one_div_mul_eq_div, sin_add_pi_div_two, cos_int_mul_pi]

end Complex
