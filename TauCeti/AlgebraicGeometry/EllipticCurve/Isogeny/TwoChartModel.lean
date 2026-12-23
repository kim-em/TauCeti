/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Restrict
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogenies as morphisms of the curves of their function fields

Let $`W_1` and $`W_2` be affine Weierstrass curves over a field $`F`. The function field $`F(W_i)`
is an algebraic function field over $`F` in which the coordinate $`x` is transcendental, so it has a
two-chart model $`X_i`, a regular proper curve over $`F`, glued from the normalizations of $`F[x]`
and $`F[x^{-1}]` in $`F(W_i)`. Its codimension-one points are the places of $`F(W_i)`, and the point
$`O_i` of the place at infinity of $`W_i` is the point at infinity.

Every $`F`-embedding $`\sigma : F(W_2) \to F(W_1)` induces a dominant $`F`-morphism
$`X_1 \longrightarrow X_2` whose pullback of rational functions is $`\sigma`, and a dominant
$`F`-morphism $`X_1 \longrightarrow X_2` is determined by its pullback of rational functions
({name}`TauCeti.AlgebraicGeometry.twoChartModel.eq_homOfAlgHom_iff`). This file proves that *the
morphism induced by $`\sigma` sends $`O_1` to $`O_2` exactly when the coordinate pullback restricted
from $`\sigma` maps infinity to infinity*, that is, exactly when $`\sigma` is the function-field
pullback of an isogeny $`W_1 \to W_2` ({name}`TauCeti.Isogeny.fieldPullback_unique`). The morphism
acts on points by restricting places along $`\sigma`
({name}`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom_equivPlace_symm_eq_iff`), so it sends
$`O_1` to $`O_2` exactly when the place at infinity of $`W_1` restricts to the place at infinity of
$`W_2`, which is the place-level form of pointedness
({name}`TauCeti.CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace`). Thus, among the
morphisms of curves $`X_1 \longrightarrow X_2` induced by embeddings of function fields, the ones
preserving the points at infinity are exactly those induced by isogenies.

No ellipticity is assumed: the statements hold for every affine Weierstrass curve over a field.

## Main results

* {forward}`TauCeti.CoordinatePullback.mapsInfinity_iff_homOfAlgHom_equivPlace_symm_infinity`: the
  coordinate pullback restricted from $`\sigma` maps infinity to infinity exactly when the morphism
  of two-chart models induced by $`\sigma` sends $`O_1` to $`O_2`.
* {forward}`TauCeti.Isogeny.homOfAlgHom_fieldPullback_equivPlace_symm_infinity`: the morphism of
  two-chart models induced by an isogeny sends $`O_1` to $`O_2`.

## References

* J. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., GTM 106, Springer, 2009,
  Section II.2 and Definition III.4.1.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open _root_.WeierstrassCurve.Affine TauCeti.AlgebraicGeometry

namespace TauCeti

universe u

variable {F : Type u} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

namespace CoordinatePullback

/-- *Pointedness is preservation of the points at infinity of the two-chart models.* For an
embedding $`\sigma : F(W_2) \to F(W_1)`, the coordinate pullback restricted from {lean}`σ` maps
infinity to infinity exactly when the morphism of two-chart models induced by {lean}`σ`, built from
the coordinates $`x`, sends the point at infinity of {lean}`W₁` to the point at infinity of
{lean}`W₂`. -/
theorem mapsInfinity_iff_homOfAlgHom_equivPlace_symm_infinity
    (σ : W₂.FunctionField →ₐ[F] W₁.FunctionField) :
    MapsInfinity (σ.comp (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField)) ↔
      twoChartModel.homOfAlgHom W₂.isFunctionField W₁.isFunctionField
          (transcendental_genericX W₂).ne_zero (transcendental_genericX W₁).ne_zero
          (transcendental_genericX W₂) (transcendental_genericX W₁) σ
          ((twoChartModel.equivPlace (transcendental_genericX W₁)).symm (Place.infinity W₁) :
            twoChartModel W₁.isFunctionField (transcendental_genericX W₁).ne_zero) =
        ((twoChartModel.equivPlace (transcendental_genericX W₂)).symm (Place.infinity W₂) :
          twoChartModel W₂.isFunctionField (transcendental_genericX W₂).ne_zero) := by
  -- View `F(W₁)` as an algebraic extension of `F(W₂)` through `σ`.
  let : Algebra W₂.FunctionField W₁.FunctionField := σ.toRingHom.toAlgebra
  have : IsScalarTower F W₂.FunctionField W₁.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (σ.commutes c).symm
  have : Algebra.IsAlgebraic W₂.FunctionField W₁.FunctionField :=
    W₂.isFunctionField.isAlgebraic_of_isFunctionField W₁.isFunctionField
  have hσ : IsScalarTower.toAlgHom F W₂.FunctionField W₁.FunctionField = σ :=
    AlgHom.ext fun z ↦ by simp [RingHom.algebraMap_toAlgebra]
  rw [mapsInfinity_iff_isEquiv_comap_infinityPlace, ← hσ,
    twoChartModel.homOfAlgHom_equivPlace_symm_eq_iff, Place.restrict_eq_iff_isEquiv_comap,
    Place.valuation_infinity, Place.valuation_infinity, AlgHom.toRingHom_eq_coe,
    IsScalarTower.coe_toAlgHom]

end CoordinatePullback

namespace Isogeny

/-- *An isogeny preserves the points at infinity of the two-chart models*: the morphism of two-chart
models induced by the function-field pullback of an isogeny $`W_1 \to W_2` sends the point at
infinity of {lean}`W₁` to the point at infinity of {lean}`W₂`. -/
theorem homOfAlgHom_fieldPullback_equivPlace_symm_infinity (φ : Isogeny W₁ W₂) :
    twoChartModel.homOfAlgHom W₂.isFunctionField W₁.isFunctionField
        (transcendental_genericX W₂).ne_zero (transcendental_genericX W₁).ne_zero
        (transcendental_genericX W₂) (transcendental_genericX W₁) φ.fieldPullback
        ((twoChartModel.equivPlace (transcendental_genericX W₁)).symm (Place.infinity W₁) :
          twoChartModel W₁.isFunctionField (transcendental_genericX W₁).ne_zero) =
      ((twoChartModel.equivPlace (transcendental_genericX W₂)).symm (Place.infinity W₂) :
        twoChartModel W₂.isFunctionField (transcendental_genericX W₂).ne_zero) := by
  refine (CoordinatePullback.mapsInfinity_iff_homOfAlgHom_equivPlace_symm_infinity _).mp ?_
  rw [show φ.fieldPullback.comp (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) =
    φ.pullback from AlgHom.ext fun c ↦ fieldPullback_algebraMap φ c]
  exact φ.mapsInfinity

end Isogeny

end TauCeti
