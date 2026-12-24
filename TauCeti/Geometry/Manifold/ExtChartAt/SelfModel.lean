/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Extended charts of a manifold modelled on its model space

For a manifold modelled on a normed space $`E` itself, with the model with corners
$`\mathcal{I}(\mathbb{k}, E)`, the preferred extended chart at a point is the preferred chart, as a
partial equivalence ({forward}`TauCeti.extChartAt_modelWithCornersSelf_eq`). This complements
{name}`TauCeti.extChartAt_model_symm_eq_chartAt_symm` and
{name}`TauCeti.extChartAt_model_apply_eq_chartAt_apply`, which compare the underlying functions.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 E N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace N] [ChartedSpace E N]

/-- On a manifold modelled on its model space, the preferred extended chart is the preferred chart,
as a partial equivalence. -/
theorem extChartAt_modelWithCornersSelf_eq (x : N) :
    extChartAt 𝓘(𝕜, E) x = (chartAt E x).toPartialEquiv :=
  PartialEquiv.ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

end TauCeti
