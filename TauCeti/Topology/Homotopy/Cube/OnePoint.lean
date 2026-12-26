/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Compactification.OnePoint.UnitBall
public import TauCeti.Topology.Homotopy.Cube.Radius
import scripts.DocRoles

set_option doc.verso true

/-!
# Collapsing the boundary of the cube

For a nonempty finite $`N`, the cube $`I^N` with its boundary {forward_lean}`Cube.boundary N`
collapsed to a point is the one-point compactification of $`N \to \mathbb{R}`: the cube is the
closed unit ball of the sup norm ({name}`TauCeti.cubeHomeomorphClosedBall`), and the closed unit
ball with its boundary sphere collapsed is $`\operatorname{OnePoint}(N \to \mathbb{R})`
({name}`TauCeti.unitBallToOnePoint`). Together with the homeomorphism of
$`\operatorname{OnePoint}(N \to \mathbb{R})` with a sphere, this realizes the sphere $`S^n` as the
quotient $`I^n / \partial I^n` for $`n \ge 1`. The collapse map itself is defined for every $`N`;
for empty $`N` the cube is a point and the collapse is not surjective.

## Main declarations

* {forward}`TauCeti.cubeToOnePoint`: the continuous collapse from $`I^N` to
  {forward_lean (ns := TauCeti)}`OnePoint (N → ℝ)`.
* {forward}`TauCeti.cubeToOnePoint_eq_infty_iff`: it sends exactly the boundary of the cube to
  $`\infty`.
* {forward}`TauCeti.cubeToOnePoint_surjective`: it is surjective when $`N` is nonempty.
* {forward}`TauCeti.eq_or_mem_boundary_of_cubeToOnePoint_eq`: its fibres off $`\infty` are single
  points.
-/

public section

noncomputable section

open Metric OnePoint Set Topology Topology.Homotopy
open scoped unitInterval

namespace TauCeti

variable (N : Type*) [Fintype N]

/-- The map from the cube $`I^N` collapsing its boundary to $`\infty` in {lean}`OnePoint (N → ℝ)`:
the cube is the closed unit ball of the sup norm on $`N \to \mathbb{R}`, collapsed by
{name}`TauCeti.unitBallToOnePoint`. -/
def cubeToOnePoint : C((N → I), OnePoint (N → ℝ)) where
  toFun z := unitBallToOnePoint (cubeHomeomorphClosedBall N z : N → ℝ)
  continuous_toFun :=
    continuous_unitBallToOnePoint.comp
      (continuous_subtypeVal.comp (cubeHomeomorphClosedBall N).continuous)

variable {N}

/-- The collapse of the cube is the collapse {name}`unitBallToOnePoint` of the closed unit ball,
applied to the image of the cube point in the ball. -/
theorem cubeToOnePoint_apply (z : N → I) :
    cubeToOnePoint N z = unitBallToOnePoint (cubeHomeomorphClosedBall N z : N → ℝ) := by
  rw [cubeToOnePoint]
  -- unfolding the bundled map leaves exactly the displayed composite
  rfl

/-- The collapse of the cube sends a point to $`\infty` exactly when it lies on the boundary. -/
@[simp]
theorem cubeToOnePoint_eq_infty_iff (z : N → I) :
    cubeToOnePoint N z = ∞ ↔ z ∈ Cube.boundary N := by
  rw [← norm_cubeHomeomorphClosedBall_eq_one_iff]
  rw [cubeToOnePoint_apply, unitBallToOnePoint_apply_eq_infty_iff]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 (cubeHomeomorphClosedBall N z).property) h,
    fun h => h.ge⟩

/-- The collapse of the cube is surjective when the cube has positive dimension. -/
theorem cubeToOnePoint_surjective [Nonempty N] : Function.Surjective (cubeToOnePoint N) := by
  intro y
  obtain ⟨x, hx, rfl⟩ := image_unitBallToOnePoint_closedBall.ge (mem_univ y)
  exact ⟨(cubeHomeomorphClosedBall N).symm ⟨x, hx⟩, by
    rw [cubeToOnePoint_apply, Homeomorph.apply_symm_apply]⟩

/-- Two points with the same image under the collapse of the cube are equal or both on the
boundary. -/
theorem eq_or_mem_boundary_of_cubeToOnePoint_eq {z z' : N → I}
    (h : cubeToOnePoint N z = cubeToOnePoint N z') :
    z = z' ∨ (z ∈ Cube.boundary N ∧ z' ∈ Cube.boundary N) := by
  by_cases hz : z ∈ Cube.boundary N
  · exact Or.inr ⟨hz, (cubeToOnePoint_eq_infty_iff z').1
      (h.symm.trans ((cubeToOnePoint_eq_infty_iff z).2 hz))⟩
  · refine Or.inl ?_
    have hz' : z' ∉ Cube.boundary N := fun hz' =>
      hz ((cubeToOnePoint_eq_infty_iff z).1
        (h.trans ((cubeToOnePoint_eq_infty_iff z').2 hz')))
    have hlt (w : N → I) (hw : w ∉ Cube.boundary N) :
        ‖(cubeHomeomorphClosedBall N w : N → ℝ)‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 (cubeHomeomorphClosedBall N w).property)
        fun h1 => hw ((norm_cubeHomeomorphClosedBall_eq_one_iff w).1 h1)
    rw [cubeToOnePoint_apply, cubeToOnePoint_apply] at h
    have hs (w : N → I) (hw : w ∉ Cube.boundary N) :
        (cubeHomeomorphClosedBall N w : N → ℝ) ∈ (unitBallToOnePoint (E := N → ℝ)).source := by
      rw [unitBallToOnePoint_source]
      exact mem_ball_zero_iff.2 (hlt w hw)
    exact (cubeHomeomorphClosedBall N).injective
      (Subtype.ext (unitBallToOnePoint.injOn (hs z hz) (hs z' hz') h))

end TauCeti
