/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Displacement of isometries of ultrametric spaces

An isometry $`f` of an ultrametric space moves a point $`y` at most as far as the larger of the
displacement $`\operatorname{dist}(f(x), x)` of any other point $`x` and the distance
$`\operatorname{dist}(x, y)`: by the strong triangle inequality through $`f(x)` and $`x`, since
$`\operatorname{dist}(f(y), f(x)) = \operatorname{dist}(y, x)`. In particular an isometry fixing
$`x` moves every point of a ball around $`x` by at most the radius. For a Galois group acting
isometrically on a valued field, this says that an element close to $`\alpha` has conjugates as
close to it as those of $`\alpha` are to $`\alpha`, up to their distance.

## Main results

* {forward}`Isometry.dist_apply_le_max`:
  $`\operatorname{dist}(f(y), y) \le \max(\operatorname{dist}(f(x), x), \operatorname{dist}(x, y))`
  for an isometry $`f` of an ultrametric space.
-/

public section

/-- *Displacement under an ultrametric isometry.* An isometry {lean}`f` of an ultrametric space
moves {lean}`y` at most as far as the larger of the displacement of {lean}`x` and the distance from
{lean}`x` to {lean}`y`. -/
theorem Isometry.dist_apply_le_max {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {f : X → X} (hf : Isometry f) (x y : X) : dist (f y) y ≤ max (dist (f x) x) (dist x y) :=
  calc dist (f y) y ≤ max (dist (f y) (f x)) (max (dist (f x) x) (dist x y)) :=
        (dist_triangle_max _ _ _).trans (max_le_max le_rfl (dist_triangle_max _ _ _))
    _ = max (dist (f x) x) (dist x y) := by
        rw [hf.dist_eq, dist_comm y x, max_left_comm, max_self]
