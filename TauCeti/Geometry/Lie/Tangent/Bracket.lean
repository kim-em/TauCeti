/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuous Lie bracket on a finite-dimensional tangent Lie algebra

For a Lie group $`G` modelled on a finite-dimensional normed space $`E` over a complete nontrivially
normed field $`\mathbb{k}`, the Lie bracket on {name}`GroupLieAlgebra` of $`I` and $`G` is a
continuous $`\mathbb{k}`-bilinear map
$`\mathfrak{g} \to_{L[\mathbb{k}]} \mathfrak{g} \to_{L[\mathbb{k}]} \mathfrak{g}` on
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)`
({forward}`GroupLieAlgebra.bracketCLM`), built from {name}`LieAlgebra.ad` via Mathlib's
{name}`LinearMap.toContinuousBilinearMap`. Since {name}`GroupLieAlgebra` of $`I` and $`G` is
definitionally the model space $`E`, curvature and form-valued bracket constructions (such as
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature")}`TauCeti.gaugeCurvature`)
can use the canonical Lie bracket directly.

## Main definitions

* {forward}`GroupLieAlgebra.bracketCLM`: the Lie bracket of a finite-dimensional Lie group as a
  continuous bilinear map on {name}`GroupLieAlgebra` of $`I` and $`G`.

## Main results

* {forward}`GroupLieAlgebra.bracketCLM_apply`:
  $`\operatorname{bracketCLM}(I, G)(\xi, \eta) = [\xi, \eta]`.

## References

* {module}`Mathlib.Geometry.Manifold.GroupLieAlgebra`, for the Lie algebra structure on
  {name}`GroupLieAlgebra` of $`I` and $`G`.
-/

public section

noncomputable section

open scoped Manifold

-- Needed for `LieRing (Module.End 𝕜 (GroupLieAlgebra I G))` in `LieAlgebra.ad`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace GroupLieAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

/-- The Lie bracket of a finite-dimensional Lie group {lean}`G` as a continuous bilinear map on
{lean}`GroupLieAlgebra I G`. -/
-- Use the model-space type so differential forms share its normed-space instances directly.
def bracketCLM :
    E →L[𝕜] E →L[𝕜] E :=
  letI : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  (LieAlgebra.ad 𝕜 (GroupLieAlgebra I G)).toLinearMap.toContinuousBilinearMap

/-- {name}`GroupLieAlgebra.bracketCLM` evaluates to the Lie bracket on {lean}`GroupLieAlgebra I G`.
-/
@[simp]
theorem bracketCLM_apply (ξ η : GroupLieAlgebra I G) :
    bracketCLM I G ξ η = ⁅ξ, η⁆ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [bracketCLM]
  exact (LinearMap.toContinuousBilinearMap_apply
    (LieAlgebra.ad 𝕜 (GroupLieAlgebra I G)).toLinearMap ξ η).trans
      (LieAlgebra.ad_apply 𝕜 (GroupLieAlgebra I G) ξ η)

end GroupLieAlgebra
