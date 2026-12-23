/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Prime
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of the projective Weierstrass model

For a Weierstrass curve $`W` over an integral domain $`R`, the projective Weierstrass model
{name}`WeierstrassCurve.projModel` of $`W` is an integral scheme. No ellipticity hypothesis is
needed; in particular the projective model of an elliptic curve over a field is integral.

Over an arbitrary commutative ring $`R`, the structure morphism
{name}`WeierstrassCurve.projModelOver` of $`W` is therefore geometrically integral: its base change
along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, for a field $`K`, is the
projective model of $`W` over $`K`.

## Main results

* {forward}`WeierstrassCurve.isIntegral_projModel`: over an integral domain, the projective
  Weierstrass model is an integral scheme.
* {forward}`WeierstrassCurve.geometricallyIntegral_projModelOver`: over any commutative ring, the
  structure morphism of the projective Weierstrass model is geometrically integral.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.1.

## Provenance

Both results draw on AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3]; the files named below lie in
[projects/ModularCurves/ModularCurves/EllipticCurve/](https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve).

AINTLIB states integrality of the projective model only over a field (the source's integrality lemma
for the projective model in [PointsDictionary.lean][PointsDictionary] and its universe-polymorphic
variant in [GroupLawAxioms.lean][GroupLawAxioms]). Over an integral domain,
{forward (full := WeierstrassCurve.isIntegral_projModel)}`isIntegral_projModel` is assembled from
the two inputs adapted from AINTLIB, {name}`WeierstrassCurve.Projective.instIsDomainCoordinateRing`
and {name}`AlgebraicGeometry.Proj.isIntegral_of_isDomain`.

{forward (full := WeierstrassCurve.geometricallyIntegral_projModelOver)}`geometricallyIntegral_projModelOver`
is adapted from the source's geometric-integrality lemma for the universal curve's structure
morphism in [PointsDictionary.lean][PointsDictionary] and its universe-polymorphic counterpart the
corresponding lemma in [GroupLawAxioms.lean][GroupLawAxioms], which treat only the universal
Weierstrass curve over $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6][\Delta^{-1}]`. Here the same fibrewise
argument applies to every Weierstrass curve over every commutative ring.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[PointsDictionary]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/PointsDictionary.lean
[GroupLawAxioms]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawAxioms.lean
-/

public section

open AlgebraicGeometry

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] (W' : Projective R)

private theorem irrelevant_ne_bot [Nontrivial R] : HomogeneousIdeal.irrelevant W'.grading ≠ ⊥ :=
  -- the irrelevant ideal contains `Y`, which is nonzero since it is `1` at the point `[0 : 1 : 0]`
  mt HomogeneousIdeal.toIdeal_eq_bot.mpr <| (Submodule.ne_bot_iff _).mpr
    ⟨W'.coord 1, HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (W'.coord_mem_grading 1),
      ne_zero_of_map (f := W'.evalZero) (by simp)⟩

end WeierstrassCurve.Projective

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- Over an integral domain, the projective Weierstrass model is an integral scheme; in particular
the projective model of any Weierstrass curve over a field, elliptic or not, is integral. Here
{name (full := AlgebraicGeometry.IsIntegral)}`IsIntegral` is the scheme property
{name}`AlgebraicGeometry.IsIntegral`, not
{name (scope := "Mathlib.AlgebraicGeometry.EllipticCurve.Reduction")}`WeierstrassCurve.IsIntegral`
(integrality of the coefficients over a subring). -/
instance isIntegral_projModel [IsDomain R] : AlgebraicGeometry.IsIntegral W.projModel :=
  Proj.isIntegral_of_isDomain _ W.toProjective.irrelevant_ne_bot

/-- The structure morphism of the projective Weierstrass model over any commutative ring is
geometrically integral: its base change along
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, for a field $`K`, is the projective
Weierstrass model of {lean}`W` over $`K`, which is an integral scheme. No ellipticity hypothesis is
needed. -/
instance geometricallyIntegral_projModelOver : GeometricallyIntegral W.projModelOver :=
  ⟨geometrically_iff_of_commRing.mpr fun K _ _ _ _ _ h ↦
    .of_isIso ((W.isPullback_projModelBaseChange (algebraMap R K)).isoIsPullback _ _ h).hom⟩

/-- The inherited structure morphism
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} R` is geometrically integral. -/
instance geometricallyIntegral_over_projModel :
    GeometricallyIntegral (W.projModel ↘ Spec (.of R)) := by
  rw [W.over_projModel]
  infer_instance

end WeierstrassCurve
