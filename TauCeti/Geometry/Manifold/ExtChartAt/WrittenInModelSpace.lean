/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate representatives of maps into a normed space

For a map into a normed space $`F`, with the model $`\mathcal{I}(\mathbb{k}, F)` on the target, the
representative in the preferred extended charts is the map read in the source chart
({forward}`TauCeti.writtenInExtChartAt_modelWithCornersSelf`).
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 E F H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}

/-- For a map into a normed space, the chart representative is the map read in the source
chart. -/
theorem writtenInExtChartAt_modelWithCornersSelf (u : M → F) (x : M) :
    writtenInExtChartAt I 𝓘(𝕜, F) x u = u ∘ (extChartAt I x).symm := by
  ext y
  simp [writtenInExtChartAt]

end TauCeti
