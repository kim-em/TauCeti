/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.NegCosCoordinates
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

set_option doc.verso true

/-!
# The billiard map in the coordinates $`(s, y)`: checks

Checks for {name}`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftNegCos` on the circle
{name}`TauCeti.ConvexTable.circle` $`R` of radius $`R`, whose lift is
$`F(s, \delta) = (s + 2R\delta, \delta)` on the open strip:

* the lift of the circle in the coordinates $`(s, y)`, $`y = -\cos \delta`, is a monotone twist map
  of the open strip $`\mathbb{R} \times (-1, 1)` with period $`2\pi R`;
* in these coordinates it is $`(s, y) \mapsto (s + 2R \arccos(-y), y)`;
* its twist is $`\partial s_1/\partial y = 2R/\sqrt{1 - y^2} = 2R/\sin \delta`, while
  $`\partial s_1/\partial\delta = 2R`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable
open scoped ContDiff

namespace TauCeti.Examples.ConvexTableNegCosCoordinates

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The billiard lift of the circle in the coordinates `(s, y)` is a monotone twist map of the
open strip `ℝ × (−1, 1)`. -/
example :
    IsMonotoneTwistMap (2 * Real.pi * R) (Ioo (-1) 1)
      ((circle R).billiardLiftNegCos (n := ∞) (by simp)) :=
  (circle R).isMonotoneTwistMap_billiardLiftNegCos le_top _

/-- In the coordinates $`(s, y)` the billiard lift of the circle is
$`(s, y) \mapsto (s + 2R \arccos(-y), y)`. -/
theorem billiardLiftNegCos_circle (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    (circle R).billiardLiftNegCos (n := ∞) (by simp) (s, y) =
      (s + 2 * R * Real.arccos (-y), y) := by
  rw [← negCosPartialHomeomorph_target] at hy
  have hδ : Real.arccos (-y) ∈ Ioo 0 Real.pi := by
    simpa only [negCosPartialHomeomorph_symm_apply, negCosPartialHomeomorph_source] using
      negCosPartialHomeomorph.map_target hy
  have hc : -Real.cos (Real.arccos (-y)) = y := by
    simpa only [negCosPartialHomeomorph_symm_apply, negCosPartialHomeomorph_apply] using
      negCosPartialHomeomorph.right_inv hy
  rw [billiardLiftNegCos_apply, billiardLift_circle R s hδ, hc]

/-- On the circle, `∂s₁/∂y = 2R/√(1 − y²)`. -/
example (s : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt (fun y' => ((circle R).billiardLiftNegCos (n := ∞) (by simp) (s, y')).1)
      (2 * R / √(1 - y ^ 2)) y := by
  have h : (fun y' => s + 2 * R * Real.arccos (-y')) =ᶠ[nhds y]
      fun y' => ((circle R).billiardLiftNegCos (n := ∞) (by simp) (s, y')).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    rw [billiardLiftNegCos_circle R s hy']
  refine HasDerivAt.congr_of_eventuallyEq ?_ h.symm
  have ha := (Real.hasDerivAt_arccos (x := -y) (by linarith [hy.2]) (by linarith [hy.1])).comp y
    (hasDerivAt_neg y)
  refine ((ha.const_mul (2 * R)).const_add s).congr_deriv ?_
  simp only [neg_sq]
  ring

/-- At `y = −cos δ`, `√(1 − y²) = sin δ`, so on the circle `∂s₁/∂y = 2R/sin δ`, while
`∂s₁/∂δ = 2R`. -/
example {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    2 * R / √(1 - (-Real.cos δ) ^ 2) = 2 * R / Real.sin δ := by
  rw [neg_sq, ← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hδ.1.le hδ.2.le)]

end TauCeti.Examples.ConvexTableNegCosCoordinates
