/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts of the trivial vector bundle

The trivial bundle {forward_lean}`Bundle.Trivial B F` has the single global trivialization
{name}`Bundle.Trivial.trivialization` of $`B` and $`F`, which is its preferred chart
{name}`trivializationAt` at every point. So that chart reads every fibre identically
({forward}`Bundle.Trivial.continuousLinearMapAt_trivializationAt_apply`), the form in which it
appears when the coordinates of a section of a bundle of forms or maps with values in a trivial
bundle are computed.
-/

public section

open Bundle

namespace Bundle.Trivial

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The chart of the trivial bundle at any point reads every fibre identically. -/
theorem continuousLinearMapAt_trivializationAt_apply (x₀ x : B) (z : F) :
    (trivializationAt F (Trivial B F) x₀).continuousLinearMapAt 𝕜 x z = z :=
  -- `trivializationAt` of the trivial bundle is `Bundle.Trivial.trivialization` by definition.
  ContinuousLinearMap.ext_iff.mp (continuousLinearMapAt_trivialization 𝕜 B F x) z

end Bundle.Trivial
