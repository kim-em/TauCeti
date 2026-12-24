/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the model space along a homeomorphism

Following every chart of a charted space $`M` on $`H` with an open partial homeomorphism $`e` (an
{name}`OpenPartialHomeomorph` from $`H` to $`H'`) defined on all of $`H`, such as an open embedding,
gives charts of $`M` on $`H'` ({forward}`OpenPartialHomeomorph.chartedSpaceComp`), whose chart at a
point is the chart of $`M` followed by $`e`
({forward}`OpenPartialHomeomorph.chartAt_chartedSpaceComp`); its atlas consists of the charts of
$`M` followed by $`e` ({forward}`OpenPartialHomeomorph.atlas_chartedSpaceComp`).

The case of a homeomorphism $`\Phi` (a {name}`Homeomorph` from $`H` to $`H'`) is
{forward}`Homeomorph.chartedSpaceComp`, with {forward}`Homeomorph.chartAt_chartedSpaceComp` and
{forward}`Homeomorph.atlas_chartedSpaceComp`; {forward}`Homeomorph.chartedSpaceComp_def` identifies
it with the general construction.
-/

public section

open Set
open scoped Manifold

variable {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']

namespace OpenPartialHomeomorph

/-- The charts of {lean}`M` modelled on {lean}`H'` obtained by following each chart of {lean}`M`
with an open partial homeomorphism {lean}`e` of models defined on all of {lean}`H`: the composite
charts {name}`ChartedSpace.comp` applied to {lean}`H'`, {lean}`H` and {lean}`M`, where {lean}`H`
carries the single chart {lean}`e`. -/
@[instance_reducible]
def chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H' M :=
  letI := e.singletonChartedSpace he
  ChartedSpace.comp H' H M

/-- The chart of {lean}`e.chartedSpaceComp he M` at {lean}`x` is the chart of {lean}`M` at {lean}`x`
followed by {lean}`e`. -/
theorem chartAt_chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    @chartAt H' _ M _ (e.chartedSpaceComp he M) x = chartAt H x ≫ₕ e := by
  rw [chartedSpaceComp, chartAt_comp, singletonChartedSpace_chartAt_eq]

/-- The atlas of {lean}`e.chartedSpaceComp he M` consists of the charts of {lean}`M` followed by
{lean}`e`. -/
theorem atlas_chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    @atlas H' _ M _ (e.chartedSpaceComp he M) = (· ≫ₕ e) '' atlas H M := by
  rw [chartedSpaceComp]
  -- `ChartedSpace.comp` stores its atlas as `image2 trans (atlas H M) (atlas H' H)`, and the
  -- atlas of the single chart `e` is that chart alone; both are fields, not rewrite targets.
  change image2 OpenPartialHomeomorph.trans (atlas H M) {e} = _
  exact image2_singleton_right

end OpenPartialHomeomorph

namespace Homeomorph

/-- The charts of {lean}`M` modelled on {lean}`H'` obtained by following each chart of {lean}`M`
with a homeomorphism of models {lean}`Φ`: the composite charts {name}`ChartedSpace.comp` applied to
{lean}`H'`, {lean}`H` and {lean}`M`, where {lean}`H` carries the single chart {lean}`Φ`. -/
@[instance_reducible]
def chartedSpaceComp (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    ChartedSpace H' M :=
  Φ.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M

/-- The charts {lean}`Φ.chartedSpaceComp M` are the change of model along the open partial
homeomorphism {lean}`Φ.toOpenPartialHomeomorph`, which is defined on all of {lean}`H`. -/
theorem chartedSpaceComp_def (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Φ.chartedSpaceComp M = Φ.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M := by
  rw [chartedSpaceComp]

/-- The chart of {lean}`Φ.chartedSpaceComp M` at {lean}`x` is the chart of {lean}`M` at {lean}`x`
followed by {lean}`Φ`. -/
theorem chartAt_chartedSpaceComp (Φ : H ≃ₜ H') {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) :
    @chartAt H' _ M _ (Φ.chartedSpaceComp M) x = chartAt H x ≫ₕ Φ.toOpenPartialHomeomorph :=
  Φ.toOpenPartialHomeomorph.chartAt_chartedSpaceComp _ x

/-- The atlas of {lean}`Φ.chartedSpaceComp M` consists of the charts of {lean}`M` followed by
{lean}`Φ`. -/
theorem atlas_chartedSpaceComp (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    @atlas H' _ M _ (Φ.chartedSpaceComp M) = (· ≫ₕ Φ.toOpenPartialHomeomorph) '' atlas H M :=
  Φ.toOpenPartialHomeomorph.atlas_chartedSpaceComp _ M

end Homeomorph
