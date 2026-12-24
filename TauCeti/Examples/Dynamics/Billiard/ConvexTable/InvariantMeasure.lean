/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.InvariantMeasure

set_option doc.verso true

/-!
# The billiard map off the phase cylinder: checks

Checks for the values of {name}`TauCeti.ConvexTable.billiardMap` off the phase cylinder
$`A = \operatorname{AddCircle}(\ell) \times (0, \pi)`, which
{name}`TauCeti.ConvexTable.measurable_billiardMap` handles and the phase measure does not charge, on
the unit circle, where $`T(s, \delta) = (s + 2\delta, \delta)` on $`A`:

* the state $`(0, 5\pi/2)` lies in none of the pieces $`\delta \in (\pi, 2\pi) \cup \{0\}`,
  $`\delta \equiv \pi` modulo $`2\pi`; the map sends it to $`(\pi, \pi/2)`, the image of
  $`(0, \pi/2)`;
* for $`\delta = 3\pi/2` the direction points out of the disc and the exit parameter is $`s`.

The junk value $`0` of the exit parameter at $`\delta = \pi` is checked, for every table, in
{module -checked}`TauCeti.Examples.Dynamics.Billiard.ConvexTable.ClosedCylinder`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableInvariantMeasure

/-- The unit circle has positive perimeter $`2\pi`. -/
instance instFactPosTwoPiMulOne : Fact (0 < 2 * Real.pi * 1) := ⟨by positivity⟩

/-- On the unit circle the state `(0, 5π/2)` goes to `(π, π/2)`, the image of `(0, π/2)`. -/
example : (circle 1).billiardLift (0, 5 * Real.pi / 2) = (Real.pi, Real.pi / 2) := by
  have h := (circle 1).billiardLift_add_int_mul_two_pi 0 (Real.pi / 2) 1
  rw [show Real.pi / 2 + ((1 : ℤ) : ℝ) * (2 * Real.pi) = 5 * Real.pi / 2 by push_cast; ring] at h
  rw [h, billiardLift_circle 1 0 ⟨by positivity, by linarith [Real.pi_pos]⟩]
  ext <;> ring

/-- On the unit circle, the direction at the angle `3π/2` points out of the disc and the exit
parameter is `s`. -/
example (s : ℝ) : ((circle 1).billiardLift (s, 3 * Real.pi / 2)).1 = s := by
  refine (circle 1).billiardLift_fst_of_sin_neg ?_
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

end TauCeti.Examples.ConvexTableInvariantMeasure
