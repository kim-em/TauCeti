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
# The functions $`\cos(2\pi x)` and $`\sin(2\pi x)`

The functions $`x \mapsto \cos(2\pi x)` and $`x \mapsto \sin(2\pi x)` have period one. The cosine is
positive for $`x` within a quarter of an integer and negative for $`x` within a quarter of an
integer plus one half. This file records the two quarter-period sign facts on the period
$`(-1/4, 3/4)`, together with the period-one shifts, in the form $`\cos (2 \cdot \pi \cdot x)` and
$`\sin (2 \cdot \pi \cdot x)` in which the functions appear for graphs, heights and Fourier modes on
$`\mathbb{R} / \mathbb{Z}`.

## Main results

* {forward}`TauCeti.cos_two_pi_mul_pos_of_mem_Ioo`: $`0 < \cos(2\pi x)` for $`-1/4 < x < 1/4`.
* {forward}`TauCeti.cos_two_pi_mul_neg_of_mem_Ioo`: $`\cos(2\pi x) < 0` for $`1/4 < x < 3/4`.
* {forward}`TauCeti.cos_two_pi_mul_add_one`: $`\cos(2\pi (x + 1)) = \cos(2\pi x)`.
* {forward}`TauCeti.sin_two_pi_mul_add_one`: $`\sin(2\pi (x + 1)) = \sin(2\pi x)`.
* {forward}`TauCeti.cos_two_pi_mul_intCast_mul_add_one`: $`\cos(2\pi m (x + 1)) = \cos(2\pi m x)`
  for an integer frequency $`m`.
* {forward}`TauCeti.sin_two_pi_mul_intCast_mul_add_one`: $`\sin(2\pi m (x + 1)) = \sin(2\pi m x)`
  for an integer frequency $`m`.
-/

public section

open Real

namespace TauCeti

/-- For $`-1/4 < x < 1/4`, the cosine of $`2\pi x` is positive. -/
theorem cos_two_pi_mul_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    0 < cos (2 * π * x) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩

/-- For $`1/4 < x < 3/4`, the cosine of $`2\pi x` is negative. -/
theorem cos_two_pi_mul_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) :
    cos (2 * π * x) < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])

/-- The function $`x \mapsto \cos(2\pi x)` has period one. -/
theorem cos_two_pi_mul_add_one (x : ℝ) : cos (2 * π * (x + 1)) = cos (2 * π * x) := by
  rw [mul_add, mul_one, cos_add_two_pi]

/-- The function $`x \mapsto \sin(2\pi x)` has period one. -/
theorem sin_two_pi_mul_add_one (x : ℝ) : sin (2 * π * (x + 1)) = sin (2 * π * x) := by
  rw [mul_add, mul_one, sin_add_two_pi]

/-- For an integer {lean}`m`, the function $`x \mapsto \cos(2\pi m x)` has period one. -/
theorem cos_two_pi_mul_intCast_mul_add_one (m : ℤ) (x : ℝ) :
    cos (2 * π * m * (x + 1)) = cos (2 * π * m * x) := by
  rw [show 2 * π * m * (x + 1) = 2 * π * m * x + m * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- For an integer {lean}`m`, the function $`x \mapsto \sin(2\pi m x)` has period one. -/
theorem sin_two_pi_mul_intCast_mul_add_one (m : ℤ) (x : ℝ) :
    sin (2 * π * m * (x + 1)) = sin (2 * π * m * x) := by
  rw [show 2 * π * m * (x + 1) = 2 * π * m * x + m * (2 * π) by ring, sin_add_int_mul_two_pi]

end TauCeti
