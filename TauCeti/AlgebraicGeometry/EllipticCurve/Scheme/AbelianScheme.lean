/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The abelian scheme of an elliptic Weierstrass curve

Let $`W` be an elliptic Weierstrass curve over a commutative ring $`R`, that is, one whose
discriminant is a unit of $`R`. Its projective model
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} R` is proper
({name}`WeierstrassCurve.isProper_projModelOver`), smooth
({name}`WeierstrassCurve.smooth_projModelOver`), geometrically integral
({name}`WeierstrassCurve.geometricallyIntegral_projModelOver`) and a group scheme under the
Bosma–Lenstra addition morphism ({name}`WeierstrassCurve.grpObjProjModel`). It is therefore an
abelian scheme over $`\operatorname{Spec} R`, {forward}`WeierstrassCurve.toAbelianScheme` of $`W`,
whose zero section is $`[0 : 1 : 0]`.

Extending the coefficients of $`W` along a ring homomorphism $`f` from $`R` to $`R'` corresponds to
base change of this abelian scheme along $`\operatorname{Spec} f`
({forward}`WeierstrassCurve.toAbelianSchemeBaseChangeIso`). Over a field, the abelian scheme of $`W`
is the abelian variety {name}`WeierstrassCurve.toAbelianVariety` of $`W`
({forward}`WeierstrassCurve.toAbelianSchemeIsoOfAbelianVariety`).

In particular, an elliptic Weierstrass curve over the fraction field $`K` of a ring $`R` whose
equation has coefficients in $`R` and discriminant a unit of $`R` extends to an abelian scheme over
$`\operatorname{Spec} R`; this is the input for good reduction of elliptic curves in the sense of
abelian schemes.

## Main definitions

* {forward}`WeierstrassCurve.toAbelianScheme` $`W`: the projective model of an elliptic Weierstrass
  curve $`W` over $`R`, as an abelian scheme over $`\operatorname{Spec} R`.
* {forward}`WeierstrassCurve.toAbelianSchemeBaseChangeIso` $`W` $`f`: the isomorphism of abelian
  schemes over $`\operatorname{Spec} R'` between {forward}`WeierstrassCurve.toAbelianScheme` of
  {name}`WeierstrassCurve.map` of $`W` along $`f` and the base change of
  {forward}`WeierstrassCurve.toAbelianScheme` of $`W` along $`\operatorname{Spec} f`.
* {forward}`WeierstrassCurve.toAbelianSchemeIsoOfAbelianVariety` $`V`: over a field $`K`, the
  isomorphism of abelian schemes over $`\operatorname{Spec} K` between
  {forward}`WeierstrassCurve.toAbelianScheme` of $`V` and the abelian scheme of the abelian variety
  {name}`WeierstrassCurve.toAbelianVariety` of $`V`.

## Main results

* {forward}`WeierstrassCurve.toAbelianScheme_toOver`: the underlying scheme over
  $`\operatorname{Spec} R` is the projective model of $`W`.
* {forward}`WeierstrassCurve.toOverHom_toAbelianSchemeBaseChangeIso_hom`: the base change
  isomorphism of abelian schemes is the base change isomorphism
  {name (full := WeierstrassCurve.projModelOverBaseChangeIso)}`projModelOverBaseChangeIso` of
  projective models.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.1–2.2.
* P. Deligne and M. Rapoport, _Les schémas de modules de courbes elliptiques_, II.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- *The abelian scheme of an elliptic Weierstrass curve.* For an elliptic Weierstrass curve
{lean}`W` over a commutative ring {lean}`R`, the projective model
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} R`, with the group law
{name}`grpObjProjModel`, is a proper smooth group scheme with geometrically connected fibres over
$`\operatorname{Spec} R`. -/
-- The body is exposed, as for the adapters `AbelianScheme.ofAbelianVariety` and
-- `AbelianScheme.baseChange`, so that the underlying group scheme is definitionally the projective
-- model with its group law.
@[expose] noncomputable def toAbelianScheme : AbelianScheme (Spec (.of R)) where
  toOver := Over.mk W.projModelOver
  grpObj := W.grpObjProjModel
  isProper := W.isProper_projModelOver
  smooth := W.smooth_projModelOver
  geometricallyConnected := inferInstanceAs (GeometricallyConnected W.projModelOver)

/-- The group scheme underlying the abelian scheme of {lean}`W` is the projective model of {lean}`W`
over $`\operatorname{Spec} R`. -/
@[simp]
theorem toAbelianScheme_toOver : W.toAbelianScheme.toOver = Over.mk W.projModelOver :=
  (rfl)

/-- The scheme underlying the abelian scheme of {lean}`W` is the projective model of {lean}`W`. -/
@[simp]
theorem toAbelianScheme_toScheme : W.toAbelianScheme.toScheme = W.projModel :=
  (rfl)

/-- The group object underlying the abelian scheme of {lean}`W` is the projective model with its
group law {name}`grpObjProjModel`. -/
theorem grpMk_toAbelianScheme_toOver :
    Grp.mk W.toAbelianScheme.toOver = Grp.mk (Over.mk W.projModelOver) :=
  (rfl)

/-- The zero section of the abelian scheme of {lean}`W` is the point $`[0 : 1 : 0]`. -/
@[simp]
theorem zeroSection_toAbelianScheme : W.toAbelianScheme.zeroSection = W.projModelZero :=
  (rfl)

section BaseChange

open scoped CategoryTheory.Obj

variable {R' : Type u} [CommRing R'] (f : R →+* R')

/-- *The abelian scheme of an elliptic curve commutes with base change.* For a ring homomorphism
{lean}`f : R →+* R'`, the abelian scheme over $`\operatorname{Spec} R'` of {lean}`W.map f` is
isomorphic to the base change of the abelian scheme of {lean}`W` along $`\operatorname{Spec} f`. Its
underlying isomorphism over $`\operatorname{Spec} R'` is the base change isomorphism
{name}`projModelOverBaseChangeIso` of projective models
({forward}`WeierstrassCurve.toOverHom_toAbelianSchemeBaseChangeIso_hom`). -/
noncomputable def toAbelianSchemeBaseChangeIso :
    (W.map f).toAbelianScheme ≅ W.toAbelianScheme.baseChange (Spec.map (CommRingCat.ofHom f)) :=
  -- The group laws `isoMk` expects are those of the abelian schemes, which agree with the ones in
  -- the `IsMonHom` instance only after unfolding, so the instance is passed as a term.
  @AbelianScheme.isoMk _ _ _ (W.projModelOverBaseChangeIso f)
    (W.isMonHom_projModelOverBaseChangeIso_hom f)

/-- The isomorphism over $`\operatorname{Spec} R'` underlying {name}`toAbelianSchemeBaseChangeIso`
is the base change isomorphism {name}`projModelOverBaseChangeIso` of projective models. -/
@[simp]
theorem toOverHom_toAbelianSchemeBaseChangeIso_hom :
    AbelianScheme.toOverHom (W.toAbelianSchemeBaseChangeIso f).hom =
      (W.projModelOverBaseChangeIso f).hom :=
  @AbelianScheme.toOverHom_isoMk_hom _ _ _ _ (W.isMonHom_projModelOverBaseChangeIso_hom f)

/-- The inverse of {name}`toAbelianSchemeBaseChangeIso` is, over $`\operatorname{Spec} R'`, the
inverse of the base change isomorphism {name}`projModelOverBaseChangeIso` of projective models. -/
@[simp]
theorem toOverHom_toAbelianSchemeBaseChangeIso_inv :
    AbelianScheme.toOverHom (W.toAbelianSchemeBaseChangeIso f).inv =
      (W.projModelOverBaseChangeIso f).inv :=
  @AbelianScheme.toOverHom_isoMk_inv _ _ _ _ (W.isMonHom_projModelOverBaseChangeIso_hom f)

end BaseChange

section Field

variable {K : Type u} [Field K] (V : WeierstrassCurve K) [V.IsElliptic]

/-- *Over a field, the abelian scheme of an elliptic curve is its abelian variety.* For an elliptic
Weierstrass curve {lean}`V` over a field {lean}`K`, the abelian scheme {lean}`V.toAbelianScheme`
over $`\operatorname{Spec} K` is isomorphic to the abelian scheme of the abelian variety
{lean}`V.toAbelianVariety`. Its underlying isomorphism over $`\operatorname{Spec} K` is the identity
of the projective model of {lean}`V`
({forward}`WeierstrassCurve.toOverHom_toAbelianSchemeIsoOfAbelianVariety_hom`). -/
noncomputable def toAbelianSchemeIsoOfAbelianVariety :
    V.toAbelianScheme ≅ AbelianScheme.ofAbelianVariety V.toAbelianVariety :=
  -- As for `toAbelianSchemeBaseChangeIso`, the `IsMonHom` instance is passed as a term.
  @AbelianScheme.isoMk _ _ _ (eqToIso V.toAbelianVariety_toOver.symm)
    V.isMonHom_eqToHom_toAbelianVariety_toOver_symm

/-- The isomorphism over $`\operatorname{Spec} K` underlying
{name}`toAbelianSchemeIsoOfAbelianVariety` is the transport isomorphism of
{name}`toAbelianVariety_toOver`. -/
@[simp]
theorem toOverHom_toAbelianSchemeIsoOfAbelianVariety_hom :
    AbelianScheme.toOverHom V.toAbelianSchemeIsoOfAbelianVariety.hom =
      eqToHom V.toAbelianVariety_toOver.symm :=
  @AbelianScheme.toOverHom_isoMk_hom _ _ _ _ V.isMonHom_eqToHom_toAbelianVariety_toOver_symm

/-- The inverse of {name}`toAbelianSchemeIsoOfAbelianVariety` is, over $`\operatorname{Spec} K`, the
transport isomorphism of {name}`toAbelianVariety_toOver`. -/
@[simp]
theorem toOverHom_toAbelianSchemeIsoOfAbelianVariety_inv :
    AbelianScheme.toOverHom V.toAbelianSchemeIsoOfAbelianVariety.inv =
      eqToHom V.toAbelianVariety_toOver :=
  @AbelianScheme.toOverHom_isoMk_inv _ _ _ _ V.isMonHom_eqToHom_toAbelianVariety_toOver_symm

end Field

end WeierstrassCurve
