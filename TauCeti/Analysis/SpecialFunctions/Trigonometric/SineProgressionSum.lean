/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of sines over arithmetic progressions of step two

This file records the product form of the sum of $`\sin((d + 2j + 1)x)` over $`j < n`:
$`\sin x \cdot \sum_{j < n} \sin((d + 2j + 1)x) = \sin(nx) \cdot \sin((n + d)x)`.
Dividing by $`\sin x^2`, it is the Clebsch–Gordan product rule
$`U(n - 1) \cdot U(n + d - 1) = \sum_{j < n} U(d + 2j)` for the functions
$`U_m(x) = \sin((m + 1)x) / \sin x`, the Chebyshev polynomials of the second kind at $`\cos x`.

## Main statements

* {forward}`Real.sin_mul_sum_sin_add_two_mul`: the identity above, a consequence of Mathlib's
  {name}`Real.sin_mul_sum_sin`.
-/

public section

namespace Real

/-- $`\sin x \cdot \sum_{j < n} \sin((d + 2j + 1)x) = \sin(nx) \cdot \sin((n + d)x)`. -/
theorem sin_mul_sum_sin_add_two_mul (x : ℝ) (d n : ℕ) :
    sin x * ∑ j ∈ Finset.range n, sin ((((d + 2 * j : ℕ) : ℝ) + 1) * x) =
      sin ((n : ℝ) * x) * sin (((n + d : ℕ) : ℝ) * x) := by
  have h := sin_mul_sum_sin n (2 * x) (((d : ℝ) + 1) * x)
  rw [mul_div_cancel_left₀ x two_ne_zero] at h
  convert h using 3
  · congr 1
    push_cast
    ring
  · ring
  · push_cast
    ring

end Real
