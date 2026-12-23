/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basis
public import TauCeti.Analysis.Normed.Module.Bases.Approximation
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

set_option doc.verso true

/-!
# Metric approximation of sequence spaces

The spaces $`\mathcal{l}^p(\iota, \mathbb{k})` for $`1 \le p < \infty` and $`C_0(\iota, \mathbb{k})`
for discrete $`\iota` have the metric approximation property. Their canonical unconditional bases
have contractive finite projections, so pointwise coordinate expansion gives uniform approximation
on compact sets. The statements allow arbitrary index types and do not require completeness of the
field.

## References

* R. E. Megginson, _An Introduction to Banach Space Theory_, Section 3.4.
* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, Chapter 1.
-/

public section

open scoped lp ZeroAtInfty ENNReal

namespace TauCeti

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Every scalar {name}`lp` space with $`1 \le p < \infty` has the metric approximation property. -/
theorem hasMetricApproximationProperty_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasMetricApproximationProperty 𝕜 ℓ^p(ι, 𝕜) := by
  classical
  exact (lp.unconditionalBasis hp).hasMetricApproximationProperty
    (lp.norm_unconditionalBasis_proj_le hp)

/-- The space of scalar families vanishing at infinity on a discrete index type has the
metric approximation property. -/
theorem hasMetricApproximationProperty_zeroAtInfty [TopologicalSpace ι] [DiscreteTopology ι] :
    HasMetricApproximationProperty 𝕜 C₀(ι, 𝕜) := by
  classical
  exact ZeroAtInftyContinuousMap.unconditionalBasis.hasMetricApproximationProperty
    ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le

end TauCeti
