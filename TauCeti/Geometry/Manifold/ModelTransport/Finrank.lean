/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Recharting a topological manifold between finite-dimensional model spaces of equal dimension

Any two finite-dimensional Hausdorff topological vector spaces $`E` and $`E'` of equal dimension
over a complete nontrivially normed field $`\mathbb{k}` (in possibly different universes) are
related by {name}`ContinuousLinearEquiv.ofFinrankEq`. Postcomposing charts with that continuous
linear equivalence ({name}`Homeomorph.chartedSpaceComp`) transports a {name}`ChartedSpace`
structure with model $`E` on $`M` to one with model $`E'` on $`M`
({forward}`ChartedSpace.ofFinrankEq`),
allowing topological-manifold theorems proved with $`E` and $`M` in a common universe to be
transferred to arbitrary model-space universes.

## Main definitions and results

* {forward}`ChartedSpace.ofFinrankEq`: rechart $`M` from $`E` to $`E'` when
  $`\operatorname{finrank}(\mathbb{k}, E) = \operatorname{finrank}(\mathbb{k}, E')`.
* {forward}`ChartedSpace.chartAt_ofFinrankEq` and {forward}`ChartedSpace.atlas_ofFinrankEq`: the
  preferred charts and atlas of {forward}`ChartedSpace.ofFinrankEq`.
-/

public section

noncomputable section

open scoped Manifold

namespace ChartedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  {E' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
  [ContinuousSMul 𝕜 E'] [T2Space E'] [FiniteDimensional 𝕜 E']

/-- Transport a {lean}`ChartedSpace E M` structure to {lean}`ChartedSpace E' M` along
{name}`ContinuousLinearEquiv.ofFinrankEq` when {lean}`E` and {lean}`E'` have the same finite
dimension over {lean}`𝕜`. -/
@[instance_reducible]
def ofFinrankEq (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') : ChartedSpace E' M :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.chartedSpaceComp M

/-- The preferred chart at {lean}`x` in {lean}`ChartedSpace.ofFinrankEq M h` is {lean}`chartAt E x`
postcomposed with {lean}`ContinuousLinearEquiv.ofFinrankEq h`. -/
theorem chartAt_ofFinrankEq {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : M) :
    (letI := ofFinrankEq M h; chartAt E' x) =
      chartAt E x ≫ₕ
        (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.toOpenPartialHomeomorph :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.chartAt_chartedSpaceComp x

/-- The atlas of {lean}`ChartedSpace.ofFinrankEq M h` consists of the charts of {lean}`M`
postcomposed with {lean}`ContinuousLinearEquiv.ofFinrankEq h`. -/
theorem atlas_ofFinrankEq (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    (letI := ofFinrankEq M h; atlas E' M) =
      (· ≫ₕ (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.toOpenPartialHomeomorph) ''
        atlas E M :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.atlas_chartedSpaceComp M

end ChartedSpace
