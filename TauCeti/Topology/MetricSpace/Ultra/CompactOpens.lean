/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Sets.Compacts
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed balls of a proper ultrametric space as compact open sets

In a proper ultrametric space, such as $`\mathbb{Q}_p` or any nonarchimedean local field, a closed
ball {name}`Metric.closedBall` $`x` $`r` of nonzero radius is compact (the space is proper) and open
(the space is ultrametric). This file packages it as an element
{forward}`TopologicalSpace.CompactOpens.closedBall` of {name}`TopologicalSpace.CompactOpens` $`X`,
the form in which compact open sets enter indicator functions and Schwartz–Bruhat spaces; for
instance $`\operatorname{closedBall}(0, 1)` in $`\mathbb{Q}_p` is $`\mathbb{Z}_p`.
-/

public noncomputable section

namespace TopologicalSpace.CompactOpens

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [IsUltrametricDist X]

/-- In a proper ultrametric space, the closed ball {lean}`Metric.closedBall x r` of nonzero radius
as a compact open set. -/
def closedBall (x : X) {r : ℝ} (hr : r ≠ 0) : CompactOpens X :=
  ⟨⟨Metric.closedBall x r, isCompact_closedBall x r⟩, IsUltrametricDist.isOpen_closedBall x hr⟩

/-- The underlying set of {lean}`TopologicalSpace.CompactOpens.closedBall x hr` is
{lean}`Metric.closedBall x r`.
-/
@[simp, norm_cast]
theorem coe_closedBall (x : X) {r : ℝ} (hr : r ≠ 0) :
    (closedBall x hr : Set X) = Metric.closedBall x r :=
  (rfl)

/-- Membership in {lean}`TopologicalSpace.CompactOpens.closedBall x hr` reduces to
{lean}`dist y x ≤ r`. -/
@[simp]
theorem mem_closedBall {x y : X} {r : ℝ} {hr : r ≠ 0} :
    y ∈ closedBall x hr ↔ dist y x ≤ r :=
  Metric.mem_closedBall

end TopologicalSpace.CompactOpens
