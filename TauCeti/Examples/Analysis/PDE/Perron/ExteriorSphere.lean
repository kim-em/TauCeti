/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.PointReflection
public import TauCeti.Analysis.PDE.Perron.Barrier
import Mathlib.Analysis.InnerProductSpace.Convex
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior sphere barriers on the unit disk and the unit ball of $`\mathbb{R}^3`

Let $`\xi` be a point of the unit sphere of a real inner product space and put $`y = 2 \xi`. The
closed ball of radius $`1` about $`y` touches the closed unit ball only at $`\xi`:
$`\|\xi - y\| = 1`, while $`\|x - y\| > 1` for every other $`x` with $`\|x\| \le 1`
({forward}`TauCeti.Examples.ExteriorSphereBarrier.one_lt_norm_sub_two_smul`). So the unit ball
satisfies the exterior sphere condition at $`\xi` with the pole $`y` (the case $`c = 0`, $`r = 1` of
{name}`TauCeti.dist_lt_dist_pointReflection`), and the exterior sphere barriers of
{module}`TauCeti.Analysis.PDE.Perron.Barrier` apply.

* *In the plane.* The barrier is $`w(x) = \log \|x - 2 \xi\|`
  ({forward}`TauCeti.Examples.ExteriorSphereBarrier.isBarrier_log_norm_sub_two_smul`): it is
  harmonic in the disk, zero at $`\xi`, positive at every other point of the closed disk, and equal
  to $`\log 2` at the origin.
* *In $`\mathbb{R}^3`.* With the Newtonian kernel $`\Phi(x) = 1 / (4\pi \|x\|)`, the barrier is
  $`\Phi(\xi - y) - \Phi(x - y) = (1 - 1 / \|x - 2 \xi\|) / (4\pi)`
  ({forward}`TauCeti.Examples.ExteriorSphereBarrier.isBarrier_newtonianKernel_three_sub_two_smul_sub`),
  again zero at $`\xi` and positive elsewhere on the closed ball. The sign-reversed function
  $`\Phi(x - y) - \Phi(\xi - y)` is negative there, so it is not a barrier
  ({forward (full := TauCeti.Examples.ExteriorSphereBarrier.not_isBarrier_newtonianKernel_three_sub_two_smul_sub_rev)}`not_isBarrier_newtonianKernel_three_sub_two_smul_sub_rev`,
  in the same namespace): $`\Phi` decreases with the distance to the pole while $`\log` increases,
  which is why the planar and the three-dimensional formulas subtract in opposite orders.

## Main declarations

All declarations are in the namespace {forward}`TauCeti.Examples.ExteriorSphereBarrier`.

* {forward (full := TauCeti.Examples.ExteriorSphereBarrier.one_lt_norm_sub_two_smul)}`one_lt_norm_sub_two_smul`:
  the exterior sphere condition at $`\xi` with the pole $`2 \xi`.
* {forward (full := TauCeti.Examples.ExteriorSphereBarrier.isBarrier_log_norm_sub_two_smul)}`isBarrier_log_norm_sub_two_smul`,
  {forward (full := TauCeti.Examples.ExteriorSphereBarrier.harmonicOnNhd_log_norm_sub_two_smul)}`harmonicOnNhd_log_norm_sub_two_smul`
  and
  {forward (full := TauCeti.Examples.ExteriorSphereBarrier.log_norm_zero_sub_two_smul)}`log_norm_zero_sub_two_smul`:
  the planar barrier, its harmonicity and its value $`\log 2` at the origin.
* {forward (full := TauCeti.Examples.ExteriorSphereBarrier.newtonianKernel_three_sub_two_smul_sub)}`newtonianKernel_three_sub_two_smul_sub`,
  {forward (full := TauCeti.Examples.ExteriorSphereBarrier.isBarrier_newtonianKernel_three_sub_two_smul_sub)}`isBarrier_newtonianKernel_three_sub_two_smul_sub`:
  the barrier $`\Phi(\xi - 2 \xi) - \Phi(x - 2 \xi)` in $`\mathbb{R}^3` and its closed form.
* {forward (full := TauCeti.Examples.ExteriorSphereBarrier.newtonianKernel_three_sub_two_smul_lt)}`newtonianKernel_three_sub_two_smul_lt`
  and
  {forward (full := TauCeti.Examples.ExteriorSphereBarrier.not_isBarrier_newtonianKernel_three_sub_two_smul_sub_rev)}`not_isBarrier_newtonianKernel_three_sub_two_smul_sub_rev`:
  $`\Phi(x - 2 \xi) < \Phi(\xi - 2 \xi)` away from $`\xi`, so the sign-reversed function
  $`\Phi(x - 2 \xi) - \Phi(\xi - 2 \xi)` is negative and is not a barrier.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 2.8 (barriers and the exterior sphere condition).
-/

public section

namespace TauCeti.Examples.ExteriorSphereBarrier

open InnerProductSpace Metric Set

open scoped RealInnerProductSpace

/-! ### The exterior sphere condition at a point of the unit sphere -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ξ x : E}

/-- The point {lean}`ξ` of the unit sphere is at distance $`1` from the pole $`2 \xi`. -/
private theorem norm_sub_two_smul_self (hξ : ‖ξ‖ = 1) : ‖ξ - (2 : ℝ) • ξ‖ = 1 := by
  rw [← dist_eq_norm, ← Equiv.pointReflection_zero_right, dist_left_pointReflection,
    dist_zero_right, hξ]

/-- *The exterior sphere condition for the unit ball.* For {lean}`ξ` on the unit sphere, every point
$`x \ne \xi` of the closed unit ball is farther than $`1` from $`2 \xi`: the case $`c = 0` of
{name}`TauCeti.lt_dist_pointReflection`. -/
theorem one_lt_norm_sub_two_smul (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1) (hxξ : x ≠ ξ) :
    1 < ‖x - (2 : ℝ) • ξ‖ := by
  have h := lt_dist_pointReflection (c := 0) (by rwa [dist_zero_right, dist_zero_right, hξ]) hxξ
  rwa [Equiv.pointReflection_zero_right (R := ℝ), dist_zero_right, hξ, dist_eq_norm] at h

/-- For {lean}`ξ` on the unit sphere, every point $`x \ne \xi` of the closure of the unit ball is
farther from $`2 \xi` than {lean}`ξ` is: the hypothesis of the exterior sphere barriers. -/
theorem dist_lt_dist_two_smul (hξ : ‖ξ‖ = 1) :
    ∀ x ∈ closure (ball (0 : E) 1), x ≠ ξ → dist ξ ((2 : ℝ) • ξ) < dist x ((2 : ℝ) • ξ) := by
  rw [← Equiv.pointReflection_zero_right]
  exact dist_lt_dist_pointReflection (by rwa [mem_sphere_zero_iff_norm])

/-- For {lean}`ξ` on the unit sphere, $`\xi \ne 2 \xi`. -/
private theorem ne_two_smul_self (hξ : ‖ξ‖ = 1) : ξ ≠ (2 : ℝ) • ξ := by
  intro h
  have := norm_sub_two_smul_self hξ
  rw [← h, sub_self, norm_zero] at this
  exact zero_ne_one this

/-- The planar barrier $`\log \|x - 2 \xi\|` takes the value $`\log 2` at the centre of the disk. -/
theorem log_norm_zero_sub_two_smul (hξ : ‖ξ‖ = 1) :
    Real.log ‖(0 : E) - (2 : ℝ) • ξ‖ = Real.log 2 := by
  rw [zero_sub, norm_neg, norm_smul, hξ]
  norm_num

end Geometry

/-! ### The planar barrier -/

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ξ : E}

/-- *The planar exterior sphere barrier on the unit disk.* In a two-dimensional space, for {lean}`ξ`
on the unit circle, $`w(x) = \log \|x - 2 \xi\|` is a barrier at {lean}`ξ` relative to the unit
disk: it is superharmonic in the disk, continuous on the closed disk, zero at {lean}`ξ` and positive
at every other point of the closed disk. -/
theorem isBarrier_log_norm_sub_two_smul [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℝ E = 2) (hξ : ‖ξ‖ = 1) :
    IsBarrier (ball (0 : E) 1) ξ fun x ↦ Real.log ‖x - (2 : ℝ) • ξ‖ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have h := isBarrier_log_norm_sub hE (ne_two_smul_self hξ) (dist_lt_dist_two_smul hξ)
  simpa [norm_sub_two_smul_self hξ] using h

/-- The planar barrier $`\log \|x - 2 \xi\|` is harmonic in the unit disk, whose closure misses its
pole $`2 \xi`. -/
theorem harmonicOnNhd_log_norm_sub_two_smul (hE : Module.finrank ℝ E = 2) (hξ : ‖ξ‖ = 1) :
    HarmonicOnNhd (fun x ↦ Real.log ‖x - (2 : ℝ) • ξ‖) (ball (0 : E) 1) := by
  refine (harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE _).mono fun x hx hx2 ↦ ?_
  rw [mem_singleton_iff] at hx2
  rw [mem_ball_zero_iff, hx2, norm_smul, hξ] at hx
  norm_num at hx

end Plane

/-! ### The barrier in $`\mathbb{R}^3` and its sign -/

section Three

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

variable {ξ : E₃}

/-- *The closed form of the barrier in $`\mathbb{R}^3`.* For {lean}`ξ` on the unit sphere and the
Newtonian kernel $`\Phi(x) = 1 / (4\pi \|x\|)`,
$`\Phi(\xi - 2 \xi) - \Phi(x - 2 \xi) = (1 - 1 / \|x - 2 \xi\|) / (4\pi)`. -/
theorem newtonianKernel_three_sub_two_smul_sub (hξ : ‖ξ‖ = 1) (x : E₃) :
    newtonianKernel 3 (ξ - (2 : ℝ) • ξ) - newtonianKernel 3 (x - (2 : ℝ) • ξ) =
      (4 * Real.pi)⁻¹ * (1 - ‖x - (2 : ℝ) • ξ‖⁻¹) := by
  rw [newtonianKernel_three, newtonianKernel_three, norm_sub_two_smul_self hξ, mul_one,
    mul_inv]
  ring

/-- *The exterior sphere barrier on the unit ball of $`\mathbb{R}^3`.* For {lean}`ξ` on the unit
sphere, $`x \mapsto \Phi(\xi - 2 \xi) - \Phi(x - 2 \xi) = (1 - 1 / \|x - 2 \xi\|) / (4\pi)` is a
barrier at {lean}`ξ` relative to the unit ball: it is superharmonic in the ball, continuous on the
closed ball, zero at {lean}`ξ` and positive at every other point of the closed ball. -/
theorem isBarrier_newtonianKernel_three_sub_two_smul_sub (hξ : ‖ξ‖ = 1) :
    IsBarrier (ball (0 : E₃) 1) ξ
      fun x ↦ newtonianKernel 3 (ξ - (2 : ℝ) • ξ) - newtonianKernel 3 (x - (2 : ℝ) • ξ) :=
  isBarrier_newtonianKernel_sub (by norm_num) (ne_two_smul_self hξ) (dist_lt_dist_two_smul hξ)

/-- *The sign-reversed function is negative.* For {lean}`ξ` on the unit sphere and every point
$`x \ne \xi` of the closed unit ball of $`\mathbb{R}^3`, $`\Phi(x - 2 \xi) < \Phi(\xi - 2 \xi)`, so
$`\Phi(x - 2 \xi) - \Phi(\xi - 2 \xi)` is negative: {lean}`x` is farther from the pole than
{lean}`ξ` and the Newtonian kernel decreases with the distance to its pole. -/
theorem newtonianKernel_three_sub_two_smul_lt (hξ : ‖ξ‖ = 1) {x : E₃}
    (hx : x ∈ closure (ball (0 : E₃) 1)) (hxξ : x ≠ ξ) :
    newtonianKernel 3 (x - (2 : ℝ) • ξ) < newtonianKernel 3 (ξ - (2 : ℝ) • ξ) :=
  sub_pos.1 ((isBarrier_newtonianKernel_three_sub_two_smul_sub hξ).pos x hx hxξ)

/-- *The sign-reversed function is not a barrier.* For {lean}`ξ` on the unit sphere of
$`\mathbb{R}^3`, the function $`x \mapsto \Phi(x - 2 \xi) - \Phi(\xi - 2 \xi)` is not a barrier at
{lean}`ξ` relative to the unit ball: it is negative at the origin, where a barrier is positive. -/
theorem not_isBarrier_newtonianKernel_three_sub_two_smul_sub_rev (hξ : ‖ξ‖ = 1) :
    ¬ IsBarrier (ball (0 : E₃) 1) ξ
      fun x ↦ newtonianKernel 3 (x - (2 : ℝ) • ξ) - newtonianKernel 3 (ξ - (2 : ℝ) • ξ) := by
  intro h
  have h0 : (0 : E₃) ∈ closure (ball (0 : E₃) 1) := subset_closure (mem_ball_self one_pos)
  have hne : (0 : E₃) ≠ ξ := by
    rintro rfl
    simp at hξ
  exact (h.pos 0 h0 hne).not_gt (sub_neg.2 (newtonianKernel_three_sub_two_smul_lt hξ h0 hne))

end Three

end TauCeti.Examples.ExteriorSphereBarrier
