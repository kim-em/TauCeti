/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Orientation.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The orientation of the interior

An orientation $`o` of a manifold with corners $`M`, modelled on $`I`, restricts to the interior
{name}`ModelWithCorners.interior` of $`I` on $`M`, a manifold without boundary with its charts in
$`E` ({name}`ModelWithCorners.instChartedSpaceInterior`):
{forward}`TauCeti.Manifold.Orientation.interior` of $`o` is the pullback of $`o` along the
inclusion, a local diffeomorphism ({name}`ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior`).

## Main definitions

* {forward}`TauCeti.Manifold.Orientation.interior`: the orientation of the interior induced by $`o`.

## Main results

* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_interior`: the inclusion of the
  interior preserves orientations from {forward}`TauCeti.Manifold.Orientation.interior` of $`o` to
  $`o`, which determines {forward}`TauCeti.Manifold.Orientation.interior` of $`o`.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι]

/-- The orientation of the interior of {lean}`M`, with its charts in {lean}`E`, induced by an
orientation {lean}`o` of {lean}`M`: the pullback of {lean}`o` along the inclusion. -/
noncomputable def interior (o : Orientation I M ι) : Orientation 𝓘(ℝ, E) (I.interior M) ι :=
  o.pullback I.contMDiff_subtypeVal_interior
    (fun x ↦ (I.isLocalDiffeomorph_subtypeVal_interior (n := 1) x).isInvertible_mfderiv
      one_ne_zero) o.card_eq

/-- The inclusion of the interior preserves orientations from {lean}`o.interior` to {lean}`o`. -/
theorem isOrientationPreservingAt_interior (o : Orientation I M ι) (x : I.interior M) :
    IsOrientationPreservingAt o.interior o Subtype.val x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

end TauCeti.Manifold.Orientation
