/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexBetween
import scripts.DocRoles

set_option doc.verso true

/-!
# Point reflections and the exterior sphere condition for a ball

The point reflection of $`c` through $`\xi` is
{lean}`∀ {V : Type} [AddCommGroup V] [Module ℝ V] (ξ c : V), Equiv.pointReflection ξ c = (2 : ℝ) • ξ - c`;
in particular the reflection of the origin through $`\xi` is $`2 \xi`
({forward}`Equiv.pointReflection_zero_right`).

In a metric affine space over a strictly convex real normed space (for instance a real inner product
space), a ball $`\operatorname{ball}(c, r)` satisfies the *exterior sphere condition* at each point
$`\xi \in \operatorname{sphere}(c, r)`, with the pole $`2 \xi - c`: the closed ball of radius $`r`
about this pole meets the closed ball $`\operatorname{closedBall}(c, r)` only at $`\xi`. Mathlib's
{name}`dist_left_pointReflection` puts $`\xi` at distance $`\operatorname{dist} \xi c` from the
pole, and every other point of $`\operatorname{closedBall}(c, r)` is strictly farther from it.

## Main declarations

* {forward}`Equiv.pointReflection_zero_right`: the reflection of $`0` through $`\xi` is
  $`2 \cdot \xi`.
* {forward}`TauCeti.lt_dist_pointReflection`: every point $`x \ne \xi` with
  $`\operatorname{dist} x c \le \operatorname{dist} \xi c` is farther than
  $`\operatorname{dist} \xi c` from $`\operatorname{pointReflection}(\xi, c)`.
* {forward}`TauCeti.dist_lt_dist_pointReflection`: for $`\xi \in \operatorname{sphere}(c, r)`, every
  point $`x \ne \xi` of $`\operatorname{closure}(\operatorname{ball}(c, r))` is farther from
  $`\operatorname{pointReflection}(\xi, c)` than $`\xi` is.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 2.8 (the exterior sphere condition).
-/

public section

open Metric

/-- The reflection of the origin through {lean}`x` is $`2 \cdot x`. -/
theorem Equiv.pointReflection_zero_right {R G : Type*} [Semiring R] [AddCommGroup G] [Module R G]
    (x : G) : Equiv.pointReflection x (0 : G) = (2 : R) • x := by
  rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, sub_zero, two_smul]

namespace TauCeti

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {c ξ x : P}

/-- *The exterior sphere condition for a ball.* Every point $`x \ne \xi` at distance at most
{lean}`dist ξ c` from {lean}`c` is farther than {lean}`dist ξ c` from the reflection $`2 \xi - c` of
{lean}`c` through {lean}`ξ`. Indeed, {lean}`c` is at distance $`2 \operatorname{dist} \xi c` from
the reflection, so by the triangle inequality {lean}`x` is at distance at least {lean}`dist ξ c`
from it, and equality would make {lean}`x` the midpoint {lean}`ξ` of {lean}`c` and the reflection,
by strict convexity. -/
theorem lt_dist_pointReflection (hx : dist x c ≤ dist ξ c) (hxξ : x ≠ ξ) :
    dist ξ c < dist x (Equiv.pointReflection ξ c) := by
  have hcp : dist c (Equiv.pointReflection ξ c) = 2 * dist ξ c := by
    rw [dist_right_pointReflection ℝ, Real.norm_two]
  have htri := dist_triangle c x (Equiv.pointReflection ξ c)
  rw [dist_comm c x] at htri
  by_contra! h
  refine hxξ ((eq_midpoint_of_dist_eq_half ?_ ?_).trans (midpoint_pointReflection_right ξ c))
  · rw [hcp, dist_comm]
    linarith
  · rw [hcp]
    linarith

/-- *The exterior sphere condition for a ball*, in the form taken by the exterior sphere barriers:
for {lean}`ξ` on {lean}`sphere c r`, every point $`x \ne \xi` of {lean}`closure (ball c r)` is
farther from the reflection $`2 \xi - c` of {lean}`c` through {lean}`ξ` than {lean}`ξ` is. -/
theorem dist_lt_dist_pointReflection {r : ℝ} (hξ : ξ ∈ sphere c r) :
    ∀ x ∈ closure (ball c r), x ≠ ξ →
      dist ξ (Equiv.pointReflection ξ c) < dist x (Equiv.pointReflection ξ c) := by
  intro x hx hxξ
  rw [mem_sphere] at hξ
  rw [dist_left_pointReflection]
  refine lt_dist_pointReflection ?_ hxξ
  rw [hξ]
  exact closure_ball_subset_closedBall hx

end TauCeti
