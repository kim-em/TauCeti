/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric integrality of elliptic curves over a scheme

Let $`E` be an elliptic curve over a scheme $`S`
({forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom S`). This file shows that its structure
morphism {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.structureMap`, from the carrier of
$`E` to $`S`, is geometrically integral
({forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.geometricallyIntegral_structureMap`).

Over an affine open neighbourhood $`U` of any point of $`S`, $`E` is isomorphic over
$`U \cong \operatorname{Spec} \Gamma(S, U)` to the projective Weierstrass model
({name}`WeierstrassCurve.projModel`) of an elliptic Weierstrass curve $`W` over $`\Gamma(S, U)`,
whose structure morphism is geometrically integral by
{name}`WeierstrassCurve.geometricallyIntegral_projModelOver`. Since
{name (full := AlgebraicGeometry.GeometricallyIntegral)}`GeometricallyIntegral` is Zariski-local on
the target, geometric integrality passes to
{forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.structureMap` of $`E` globally. Over a field
$`K`, it follows that {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.carrier` of $`E` is an
integral scheme.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.geometricallyIntegral_toBase`: the
  structure morphism of a pointed Weierstrass chart is geometrically integral.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.geometricallyIntegral` and
  {forward}`TauCeti.AlgebraicGeometry.IsLocallyWeierstrass.geometricallyIntegral`: any morphism
  admitting a pointed Weierstrass atlas (equivalently, satisfying the local Weierstrass model
  condition) is geometrically integral.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.geometricallyIntegral_structureMap`: the
  structure morphism of an elliptic curve over a scheme is geometrically integral.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isIntegral_carrier`: an elliptic curve over
  $`\operatorname{Spec} K` for a field $`K` has an integral underlying scheme.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.1.
* P. Deligne and M. Rapoport, _Les schémas de modules de courbes elliptiques_, II.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedWeierstrassChart

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-- On a pointed Weierstrass chart {lean}`c`, the structure morphism
{lean}`c.toBase : c.pullbackCarrier ⟶ c.base` is geometrically integral. -/
instance geometricallyIntegral_toBase (c : PointedWeierstrassChart π zero) :
    GeometricallyIntegral c.toBase := by
  have h : c.toBase = c.modelIso.hom ≫ c.equation.projModelOver ≫ c.baseIso.inv := by
    rw [← Category.assoc, c.modelIso_over, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral,
    MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral]
  infer_instance

end PointedWeierstrassChart

/-- A morphism with a pointed Weierstrass atlas is geometrically integral. -/
theorem PointedWeierstrassAtlas.geometricallyIntegral {X S : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    (A : PointedWeierstrassAtlas π zero) : GeometricallyIntegral π :=
  A.of_projModelOver @GeometricallyIntegral fun _ ↦ inferInstance

/-- *Morphisms locally modelled on Weierstrass curves are geometrically integral.* -/
theorem IsLocallyWeierstrass.geometricallyIntegral {X S : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    {hzero : zero ≫ π = 𝟙 S} (h : IsLocallyWeierstrass π zero hzero) :
    GeometricallyIntegral π :=
  ((nonempty_pointedWeierstrassAtlas_iff hzero).mpr h).elim
    PointedWeierstrassAtlas.geometricallyIntegral

namespace EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- *The structure morphism of an elliptic curve over a scheme is geometrically integral.* -/
instance geometricallyIntegral_structureMap : GeometricallyIntegral E.structureMap :=
  E.localModel.elim PointedWeierstrassAtlas.geometricallyIntegral

/-- *An elliptic curve over a field is an integral scheme.* -/
instance isIntegral_carrier {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K))) :
    AlgebraicGeometry.IsIntegral E.carrier :=
  GeometricallyIntegral.isIntegral_of_subsingleton E.structureMap

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
