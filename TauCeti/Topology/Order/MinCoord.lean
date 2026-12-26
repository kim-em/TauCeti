/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Lattice
public import TauCeti.Order.MinCoord

set_option doc.verso true

/-!
# Continuity of the smallest and the largest coordinate

For a nonempty finite type $`\iota` and a linear order $`\alpha` with closed order relation, the
smallest and the largest coordinate {name}`TauCeti.minCoord`, {name}`TauCeti.maxCoord`, as functions
$`(\iota \to \alpha) \to \alpha`, are continuous.
-/

public section

open Finset

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α]

/-- The smallest coordinate is continuous, for a linear order with closed order relation. -/
@[fun_prop]
theorem continuous_minCoord : Continuous (minCoord : (ι → α) → α) := by
  rw [funext minCoord_def]
  exact Continuous.finset_inf'_apply univ_nonempty fun i _ ↦ continuous_apply i

/-- The largest coordinate is continuous, for a linear order with closed order relation. -/
@[fun_prop]
theorem continuous_maxCoord : Continuous (maxCoord : (ι → α) → α) := by
  rw [funext maxCoord_def]
  exact Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ continuous_apply i

end TauCeti
