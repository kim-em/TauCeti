/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Diffeology.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard manifold diffeology on the unit circle

This file equips {name}`Circle` (the unit sphere in $`\mathbb{C}`, modelled as a smooth 1-manifold
on {lean}`EuclideanSpace ℝ (Fin 1)`) with its canonical manifold diffeology
({forward (full := TauCeti.Diffeology.instDiffeologicalSpaceCircle)}`instDiffeologicalSpaceCircle`),
registers {forward_lean (ns := TauCeti.Diffeology)}`IsContMDiffCompatible`
({forward (full := TauCeti.Diffeology.instIsContMDiffCompatibleCircle)}`instIsContMDiffCompatibleCircle`),
and records diffeological smoothness of {lean}`Circle.exp : ℝ → Circle`
({forward (full := TauCeti.Diffeology.dSmooth_circleExp)}`dSmooth_circleExp`).

## References

* P. Iglesias-Zemmour, _Diffeology_, Mathematical Surveys and Monographs *185*, American
  Mathematical Society (2013), §4.3.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

/-- The standard manifold diffeology on the unit circle {name}`Circle` in $`\mathbb{C}`. -/
instance instDiffeologicalSpaceCircle : DiffeologicalSpace Circle :=
  manifoldDiffeology (𝔼¹) Circle

/-- {name}`Circle` with {name}`instDiffeologicalSpaceCircle` is compatible with its standard
manifold structure modelled on $`\mathbb{E}^1`. -/
instance instIsContMDiffCompatibleCircle : IsContMDiffCompatible (𝔼¹) Circle :=
  inferInstanceAs (@IsContMDiffCompatible (𝔼¹) _ _ Circle _ _ (manifoldDiffeology (𝔼¹) Circle))

/-- The exponential map {lean}`Circle.exp : ℝ → Circle` is diffeologically smooth. -/
@[fun_prop]
theorem dSmooth_circleExp : _root_.Diffeology.DSmooth Circle.exp :=
  contMDiff_circleExp.dSmooth

end TauCeti.Diffeology
