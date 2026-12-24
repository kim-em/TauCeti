/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Chart
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The manifold structure of collar coordinates

The collar charts of {module}`TauCeti.Geometry.Manifold.Boundary.Collar.Chart` express a manifold
modeled on the Euclidean half-space in tangential and inward-normal coordinates. This file proves
that those charts have $`C^k` transition maps. Consequently, the charted space
{name}`TauCeti.collarChartedSpace` of $`n` and $`M` is a manifold modeled on the product model
{name}`ModelWithCorners.prod` of $`\mathcal{R}(n)` and $`\mathcal{R}_\partial(1)` whenever the
original half-space charted space is a $`C^k` manifold.

This is the local product-manifold step towards the collar-neighbourhood theorem. It is deliberately
not the global collar theorem: a collar chart still has an arbitrary open target in the product
model, not a target of the form $`V \times [0, \varepsilon)`. The global step must shrink and patch
these local product coordinates along the entire boundary.

The collar charts follow every ambient chart with the inverse collar identification
({name}`TauCeti.collarChartedSpace_eq_chartedSpaceComp`), which is a $`C^k` diffeomorphism from the
half-space onto the product model for every $`k`, so the result is an instance of
{name}`Diffeomorph.isManifold_chartedSpaceComp`.

## Main result

* {forward}`TauCeti.isManifold_collarChartedSpace`: the collar charted space is a $`C^k` manifold
  over the product model.

## References

* M. Hirsch, _Differential Topology_, Springer GTM 33 (1976), Theorem 6.1.
* J. Lee, _Introduction to Smooth Manifolds_, Springer GTM 218, 2nd ed. (2013), Theorem 9.25.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The collar charts make a $`C^k` manifold atlas for the product model {lean}`(𝓡 n).prod (𝓡∂ 1)`.
This is the given half-space manifold structure expressed in tangential and inward-normal
coordinates.

The charted-space argument is explicit in the conclusion because {lean}`M` already has its original
half-space charted-space instance. A consumer can install the result locally with
{tactic}`letI := collarChartedSpace n M` followed by
{tactic}`letI := isManifold_collarChartedSpace`. -/
theorem isManifold_collarChartedSpace [IsManifold (𝓡∂ (n + 1)) k M] :
    @IsManifold ℝ _ _ _ _ _ _ ((𝓡 n).prod (𝓡∂ 1)) k M _
      (collarChartedSpace n M) := by
  rw [collarChartedSpace_eq_chartedSpaceComp]
  have h := (EuclideanHalfSpace.collarModelDiffeomorph n k).symm.isManifold_chartedSpaceComp M
  rwa [(EuclideanHalfSpace.collarModelDiffeomorph n k).symm_toHomeomorph,
    EuclideanHalfSpace.toHomeomorph_collarModelDiffeomorph,
    ← (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm_toHomeomorph] at h

end TauCeti
