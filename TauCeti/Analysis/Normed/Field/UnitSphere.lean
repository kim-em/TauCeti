/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

set_option doc.verso true

/-!
# The inclusion of the unit sphere as a continuous monoid homomorphism

Mathlib makes the unit sphere $`\operatorname{sphere}(0 : \mathbb{k}, 1)` of a seminormed ring with
multiplicative norm a submonoid ({name}`Submonoid.unitSphere`), and for a normed division ring a
topological group ({name}`Metric.sphere.instIsTopologicalGroup`) mapping into the units of
$`\mathbb{k}` ({name}`unitSphereToUnits`). This file records its inclusion into $`\mathbb{k}` itself
as a continuous monoid homomorphism, so that a continuous homomorphism into the unit sphere, for
example one obtained from a universal property of profinite groups, can be read as a continuous
homomorphism into $`\mathbb{k}`.

## Main definitions

* {forward}`TauCeti.ContinuousMonoidHom.unitSphereSubtype` (applied to $`\Bbbk`): the inclusion a
  continuous monoid homomorphism from $`\operatorname{sphere}(0, 1) \subseteq \Bbbk` to $`\Bbbk`.
-/

public section

open Metric

namespace TauCeti.ContinuousMonoidHom

variable (𝕜 : Type*) [SeminormedRing 𝕜] [NormMulClass 𝕜] [NormOneClass 𝕜]

/-- The inclusion of the unit sphere of a seminormed ring with multiplicative norm, as a
continuous monoid homomorphism. -/
def unitSphereSubtype : sphere (0 : 𝕜) 1 →ₜ* 𝕜 where
  __ := (Submonoid.unitSphere 𝕜).subtype
  continuous_toFun := continuous_subtypeVal

@[simp]
theorem unitSphereSubtype_apply (x : sphere (0 : 𝕜) 1) : unitSphereSubtype 𝕜 x = (x : 𝕜) :=
  (rfl)

end TauCeti.ContinuousMonoidHom
