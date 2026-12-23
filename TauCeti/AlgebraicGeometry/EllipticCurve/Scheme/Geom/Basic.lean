/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic curves over a scheme

An elliptic curve over a scheme $`S` is recorded here as a geometric object: a smooth proper
morphism $`X \longrightarrow S` of relative dimension one with a section, which Zariski-locally on
$`S` is the projective Weierstrass model {name}`WeierstrassCurve.projModel` of an elliptic
Weierstrass curve, compatibly with the structure morphisms and with the zero section $`[0 : 1 : 0]`.

The local-model condition is given in two forms. A pointed Weierstrass chart of
$`\pi : X \longrightarrow S` pointed by $`\operatorname{zero} : S \longrightarrow X` consists of an
open immersion {forward_lean (ns := TauCeti.AlgebraicGeometry.PointedWeierstrassChart)}`base ⟶ S`
from a scheme isomorphic to $`\operatorname{Spec} R`, an elliptic Weierstrass curve $`W` over $`R`,
a pullback square of $`\pi` along the open immersion, and an isomorphism of its apex with
$`\operatorname{projModel}(W)` over $`\operatorname{Spec} R` carrying the section induced by
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` to the zero section; a
pointed Weierstrass atlas is a family of charts whose images cover $`S`. The predicate
{forward (full := TauCeti.AlgebraicGeometry.IsLocallyWeierstrass)}`IsLocallyWeierstrass` states the
condition pointwise instead, on affine opens $`U` of $`S` with Weierstrass curves over
$`\Gamma(S, U)` and the chosen pullback of $`\pi` along $`U \longrightarrow S`. The two forms agree:
{forward (full := TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_iff)}`nonempty_pointedWeierstrassAtlas_iff`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart`: a pointed Weierstrass chart of
  $`\pi` with section {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ofAffineOpen`: the pointed Weierstrass
  chart on an affine open of the base given by the data of the local-model condition there.
* {forward_lean}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.restrict c V`: the restriction of
  a chart to an affine open $`V` of its base, with equation the coefficient extension of the
  equation of $`c` to $`\Gamma(\operatorname{base}, V)`; its base is included in that of $`c` by
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.restrictι)}`restrictι`.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pullbackCarrierMap`: the morphism
  between the restrictions of the curve to the bases of two charts induced by a morphism of bases
  over $`S`, a base change square
  ({forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isPullback_pullbackCarrierMap)}`isPullback_pullbackCarrierMap`);
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.projModelMap)}`projModelMap`
  is the same morphism between the projective models of the equations of the two charts.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.chartPoint` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.modelPoint`: the sections of the
  restriction of the curve to the base of a chart, and of the projective model of its equation,
  induced by a section of the curve.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas`: a family of pointed Weierstrass
  charts whose images cover the base.
* {forward}`TauCeti.AlgebraicGeometry.IsLocallyWeierstrass`: every point of the base has an
  affine open neighbourhood over which $`\pi` is the projective model of an elliptic Weierstrass
  curve, compatibly with the section.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom S`: an elliptic curve over $`S`, a
  morphism to $`S` with a map from $`S` admitting a pointed Weierstrass atlas.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isLocallyWeierstrass_iff`: the local-model condition in terms
  of affine opens, Weierstrass curves and isomorphisms with projective models.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.isLocallyWeierstrass`: a pointed
  Weierstrass atlas gives the local-model condition.
* {forward}`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_iff`: a pointed Weierstrass
  atlas exists if and only if the local-model condition holds.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.of_projModelOver`: a property of
  morphisms that is Zariski-local on the target and holds for projective Weierstrass models holds
  for a morphism with a pointed Weierstrass atlas; hence such a morphism is proper and smooth of
  relative dimension one, and its point is a section
  ({forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.isProper)}`PointedWeierstrassAtlas.isProper`,
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.smoothOfRelativeDimension)}`PointedWeierstrassAtlas.smoothOfRelativeDimension`,
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas.zero_comp)}`PointedWeierstrassAtlas.zero_comp`).
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.smooth`,
  {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.proper)}`EllipticCurveGeom.proper`
  and
  {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_comp)}`EllipticCurveGeom.zero_comp`:
  the structure morphism of an elliptic curve is smooth of relative dimension one and proper, and
  the zero section is a section of it.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isLocallyWeierstrass`: an elliptic curve
  over $`S` satisfies the local-model condition.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isClosed_setOf_left_apply_eq_zero`: for any
  over-morphism into an elliptic curve, meeting its zero section is a closed condition.

## Implementation notes

The coefficient ring of a chart is only isomorphic to the ring of sections over the image of its
base. Comparing a chart with the local-model condition therefore moves its Weierstrass curve along a
ring isomorphism $`\varphi` with {name}`WeierstrassCurve.map`, and identifies
$`\operatorname{projModel}(\operatorname{map}(W, \varphi))` with $`\operatorname{projModel}(W)` by
{name}`WeierstrassCurve.projModelMapIso`, the base change morphism along $`\varphi`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.2.
* P. Deligne and M. Rapoport, _Les schémas de modules de courbes elliptiques_, II.1.

## Provenance

{forward (full := TauCeti.AlgebraicGeometry.IsLocallyWeierstrass)}`IsLocallyWeierstrass` and
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`EllipticCurveGeom` are adapted from
AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], file
[projects/ModularCurves/ModularCurves/EllipticCurve/Basic.lean][Basic], declarations
ModularCurves.LocallyWeierstrass and ModularCurves.EllipticCurveGeom. Here the projective model is
{name}`WeierstrassCurve.projModel`, and the local model of
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`EllipticCurveGeom` is a nonempty
pointed Weierstrass atlas, which is equivalent to
{forward (full := TauCeti.AlgebraicGeometry.IsLocallyWeierstrass)}`IsLocallyWeierstrass` by
{forward (full := TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_iff)}`nonempty_pointedWeierstrassAtlas_iff`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[Basic]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/Basic.lean
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Pointed Weierstrass charts and atlases -/

/-- A *pointed Weierstrass chart* of a morphism $`\pi : X \longrightarrow S` pointed by
{lean}`zero : S ⟶ X`: an open immersion
$`\operatorname{baseMap} : \operatorname{base} \longrightarrow S` from a scheme
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.base)}`base` isomorphic to
$`\operatorname{Spec}(\operatorname{ring})` (Spec of
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ring)}`ring`), an elliptic
Weierstrass curve
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.equation)}`equation` over
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ring)}`ring`, a pullback square
of {lean}`π` along
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseMap)}`baseMap` with apex
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pullbackCarrier)}`pullbackCarrier`,
and an isomorphism
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.modelIso)}`modelIso` of
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pullbackCarrier)}`pullbackCarrier`
with the projective model of
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.equation)}`equation`, lying over
$`\operatorname{Spec}(\operatorname{ring})` and carrying the section
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pulledZero)}`pulledZero` induced
by {lean}`zero` to the zero section $`[0 : 1 : 0]`. A chart presents {lean}`X` over the open
subscheme of {lean}`S` that is the image of
{forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseMap)}`baseMap`, and its
fields make {lean}`zero` a section of {lean}`π` over that image. -/
structure PointedWeierstrassChart {S X : Scheme.{u}} (π : X ⟶ S) (zero : S ⟶ X) where
  /-- The base of the chart. -/
  base : Scheme.{u}
  /-- The inclusion of the base of the chart into {lean}`S`. -/
  baseMap : base ⟶ S
  /-- The base of the chart is an open subscheme of {lean}`S`. -/
  baseMap_open : IsOpenImmersion baseMap
  /-- The coefficient ring of the chart. -/
  ring : CommRingCat.{u}
  /-- An isomorphism of the base of the chart with the spectrum of its coefficient ring. -/
  baseIso : base ≅ Spec ring
  /-- The Weierstrass equation of the chart. -/
  equation : WeierstrassCurve ring
  /-- The Weierstrass equation of the chart is elliptic. -/
  equation_elliptic : equation.IsElliptic
  /-- The restriction of {lean}`X` to the base of the chart. -/
  pullbackCarrier : Scheme.{u}
  /-- The inclusion of the restriction into {lean}`X`, the base change of
  {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseMap)}`baseMap` along
  {lean}`π`. -/
  toTotal : pullbackCarrier ⟶ X
  /-- The structure morphism of the restriction. -/
  toBase : pullbackCarrier ⟶ base
  /-- The restriction is the pullback of {lean}`π` along
  {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseMap)}`baseMap`. -/
  isPullback : IsPullback toTotal toBase π baseMap
  /-- An isomorphism of the restriction with the projective model of the equation. -/
  modelIso : pullbackCarrier ≅ equation.projModel
  /-- The isomorphism with the projective model lies over
  $`\operatorname{Spec}(\operatorname{ring})`. -/
  modelIso_over : modelIso.hom ≫ equation.projModelOver = toBase ≫ baseIso.hom
  /-- The section of the restriction induced by {lean}`zero`. -/
  pulledZero : base ⟶ pullbackCarrier
  /-- {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pulledZero)}`pulledZero` is a
  section of the structure morphism of the restriction. -/
  pulledZero_toBase : pulledZero ≫ toBase = 𝟙 base
  /-- {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pulledZero)}`pulledZero`
  lifts the restriction $`\operatorname{zero} \circ \operatorname{baseMap}` of {lean}`zero` along
  {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toTotal)}`toTotal`. -/
  pulledZero_toTotal : pulledZero ≫ toTotal = baseMap ≫ zero
  /-- The isomorphism with the projective model carries
  {name (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.pulledZero)}`pulledZero` to the
  zero section. -/
  modelIso_zero : pulledZero ≫ modelIso.hom = baseIso.hom ≫ equation.projModelZero

attribute [instance] PointedWeierstrassChart.baseMap_open PointedWeierstrassChart.equation_elliptic

attribute [reassoc (attr := simp)] PointedWeierstrassChart.modelIso_over
  PointedWeierstrassChart.pulledZero_toBase PointedWeierstrassChart.pulledZero_toTotal
  PointedWeierstrassChart.modelIso_zero

/-- On the base of a pointed Weierstrass chart, {lean}`zero` is a section of {lean}`π`. -/
@[reassoc (attr := simp)]
theorem PointedWeierstrassChart.baseMap_zero_comp {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    (c : PointedWeierstrassChart π zero) : c.baseMap ≫ zero ≫ π = c.baseMap := by
  rw [← c.pulledZero_toTotal_assoc, c.isPullback.w, c.pulledZero_toBase_assoc]

/-- A *pointed Weierstrass atlas* of a morphism $`\pi : X \longrightarrow S` pointed by
{lean}`zero : S ⟶ X`: a family of pointed Weierstrass charts whose images cover {lean}`S`. The
images are open, so an atlas exhibits {lean}`π` Zariski-locally on {lean}`S` as the projective model
of an elliptic Weierstrass curve with {lean}`zero` as its zero section. -/
structure PointedWeierstrassAtlas {S X : Scheme.{u}} (π : X ⟶ S) (zero : S ⟶ X) where
  /-- The index type of the charts. -/
  index : Type u
  /-- The charts. -/
  chart : index → PointedWeierstrassChart π zero
  /-- The images of the charts cover {lean}`S`. -/
  covers : ∀ s : S, ∃ i : index, ∃ x : (chart i).base, (chart i).baseMap.base x = s

/-- *The local-model condition* for a morphism $`\pi : X \longrightarrow S` with a section
{lean}`zero`: every point of {lean}`S` has an affine open neighbourhood $`U` with an elliptic
Weierstrass curve $`W` over $`\Gamma(S, U)` and an isomorphism of the restriction
$`\operatorname{pullback}(\pi, \iota_U)` of {lean}`X` to $`U` with the projective model of $`W`,
lying over $`U \cong \operatorname{Spec} \Gamma(S, U)` and carrying the section induced by
{lean}`zero` to the zero section of the model. It holds if and only if a
{name}`PointedWeierstrassAtlas` exists: {forward}`nonempty_pointedWeierstrassAtlas_iff`. -/
def IsLocallyWeierstrass {X S : Scheme.{u}} (π : X ⟶ S) (zero : S ⟶ X)
    (hzero : zero ≫ π = 𝟙 S) : Prop :=
  ∀ s : S, ∃ (U : S.affineOpens) (_ : s ∈ U.val) (W : WeierstrassCurve Γ(S, U.val)),
    W.IsElliptic ∧
      ∃ e : pullback π U.val.ι ≅ W.projModel,
        e.hom ≫ W.projModelOver = pullback.snd π U.val.ι ≫ U.property.isoSpec.hom ∧
        (U.property.isoSpec.inv ≫ pullback.lift (U.val.ι ≫ zero) (𝟙 _)
            (by rw [Category.assoc, hzero, Category.comp_id, Category.id_comp])) ≫ e.hom =
          W.projModelZero

/-- The local-model condition {lean}`IsLocallyWeierstrass π zero hzero` holds if and only if every
point of {lean}`S` has an affine open neighbourhood $`U` with an elliptic Weierstrass curve $`W`
over $`\Gamma(S, U)` and an isomorphism of $`\operatorname{pullback}(\pi, \iota_U)` with the
projective model of $`W`, lying over $`U \cong \operatorname{Spec} \Gamma(S, U)` and carrying the
section induced by {lean}`zero` to the zero section of the model. -/
theorem isLocallyWeierstrass_iff {X S : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    (hzero : zero ≫ π = 𝟙 S) :
    IsLocallyWeierstrass π zero hzero ↔
      ∀ s : S, ∃ (U : S.affineOpens) (_ : s ∈ U.val) (W : WeierstrassCurve Γ(S, U.val)),
        W.IsElliptic ∧
          ∃ e : pullback π U.val.ι ≅ W.projModel,
            e.hom ≫ W.projModelOver = pullback.snd π U.val.ι ≫ U.property.isoSpec.hom ∧
            (U.property.isoSpec.inv ≫ pullback.lift (U.val.ι ≫ zero) (𝟙 _)
                (by rw [Category.assoc, hzero, Category.comp_id, Category.id_comp])) ≫ e.hom =
              W.projModelZero :=
  Iff.rfl

namespace PointedWeierstrassChart

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-- The base of a pointed Weierstrass chart is affine: it is isomorphic to
$`\operatorname{Spec}(\operatorname{ring})`. -/
instance isAffine_base (c : PointedWeierstrassChart π zero) : IsAffine c.base :=
  .of_isIso c.baseIso.hom

section Range

variable (c : PointedWeierstrassChart π zero)

-- `Spec` of the sections over the image `U` of the chart is `Spec ring`, through `U ≅ base`.
private noncomputable def rangeSpecIso : Spec Γ(S, c.baseMap.opensRange) ≅ Spec c.ring :=
  (isAffineOpen_opensRange c.baseMap).isoSpec.symm ≪≫ c.baseMap.isoOpensRange.symm ≪≫ c.baseIso

-- The ring isomorphism whose `Spec` is `rangeSpecIso`. Without `(Y := .op _)` the unifier cannot
-- match `Spec c.ring` with `Scheme.Spec.obj ?Y`.
private noncomputable def rangeRingEquiv : c.ring ≃+* Γ(S, c.baseMap.opensRange) :=
  (Spec.fullyFaithful.preimageIso (Y := .op _) c.rangeSpecIso).unop.commRingCatIsoToRingEquiv

-- `Spec` of the inverse of `rangeRingEquiv` is the inverse of `rangeSpecIso`; `(X := .op _)` is
-- needed for the same reason as in `rangeRingEquiv`.
private theorem specMap_rangeRingEquiv_symm :
    Spec.map (CommRingCat.ofHom (c.rangeRingEquiv.symm : Γ(S, _) →+* c.ring)) =
      c.rangeSpecIso.inv :=
  Spec.fullyFaithful.map_preimage (X := .op _) _

private theorem isPullback_opensRange :
    IsPullback c.toTotal (c.toBase ≫ c.baseMap.isoOpensRange.hom) π c.baseMap.opensRange.ι := by
  apply c.isPullback.of_iso (.refl _) (.refl _) c.baseMap.isoOpensRange (.refl _) <;> simp

-- The restriction of `X` to the image of the chart is the projective model of the transported
-- equation.
private noncomputable def rangeModelIso : pullback π c.baseMap.opensRange.ι ≅
    (c.equation.map (c.rangeRingEquiv : c.ring →+* Γ(S, c.baseMap.opensRange))).projModel :=
  c.isPullback_opensRange.isoPullback.symm ≪≫ c.modelIso ≪≫ (c.equation.projModelMapIso _).symm

private theorem rangeModelIso_hom_projModelOver :
    c.rangeModelIso.hom ≫
        (c.equation.map (c.rangeRingEquiv : c.ring →+* Γ(S, c.baseMap.opensRange))).projModelOver =
      pullback.snd π c.baseMap.opensRange.ι ≫ (isAffineOpen_opensRange c.baseMap).isoSpec.hom := by
  -- precomposed with `isoPullback`, this is `modelIso_over` read through `rangeSpecIso`
  rw [← cancel_epi c.isPullback_opensRange.isoPullback.hom]
  simp [rangeModelIso, specMap_rangeRingEquiv_symm, rangeSpecIso]

private theorem lift_rangeModelIso_hom (hzero : zero ≫ π = 𝟙 S) :
    ((isAffineOpen_opensRange c.baseMap).isoSpec.inv ≫
        pullback.lift (c.baseMap.opensRange.ι ≫ zero) (𝟙 _) (by simp [hzero])) ≫
        c.rangeModelIso.hom =
      (c.equation.map
        (c.rangeRingEquiv : c.ring →+* Γ(S, c.baseMap.opensRange))).projModelZero := by
  -- the section induced by `zero` is `pulledZero`, along `isoOpensRange` and `isoPullback`
  have hL : pullback.lift (c.baseMap.opensRange.ι ≫ zero) (𝟙 _) (by simp [hzero]) =
      c.baseMap.isoOpensRange.inv ≫ c.pulledZero ≫ c.isPullback_opensRange.isoPullback.hom :=
    pullback.hom_ext (by simp) (by simp)
  -- then `modelIso_zero` and the inverse of `projModelMapIso` conclude, through `rangeSpecIso`
  simp [hL, rangeModelIso, specMap_rangeRingEquiv_symm, rangeSpecIso]

end Range

/-- The pointed Weierstrass chart on an affine open {lean}`U` of {lean}`S` given by an elliptic
Weierstrass curve {lean}`W` over $`\Gamma(S, U)` and an isomorphism {lean}`e` of the chosen pullback
$`\operatorname{pullback}(\pi, \iota_U)` with the projective model of {lean}`W`, lying over
$`U \cong \operatorname{Spec} \Gamma(S, U)` and carrying the section induced by {lean}`zero` to the
zero section. Its base is {lean}`U`, its coefficient ring is $`\Gamma(S, U)` and its section is
{lean}`pullback.lift (f := π) (g := U.val.ι) (U.val.ι ≫ zero) (𝟙 _)`. -/
noncomputable def ofAffineOpen (hzero : zero ≫ π = 𝟙 S) (U : S.affineOpens)
    (W : WeierstrassCurve Γ(S, U.val)) (hW : W.IsElliptic) (e : pullback π U.val.ι ≅ W.projModel)
    (hover : e.hom ≫ W.projModelOver = pullback.snd π U.val.ι ≫ U.property.isoSpec.hom)
    (hzero' : (U.property.isoSpec.inv ≫ pullback.lift (U.val.ι ≫ zero) (𝟙 _) (by simp
        [hzero])) ≫ e.hom =
      W.projModelZero) : PointedWeierstrassChart π zero where
  base := U.val
  baseMap := U.val.ι
  baseMap_open := inferInstance
  ring := Γ(S, U.val)
  baseIso := U.property.isoSpec
  equation := W
  equation_elliptic := hW
  pullbackCarrier := pullback π U.val.ι
  toTotal := pullback.fst π U.val.ι
  toBase := pullback.snd π U.val.ι
  isPullback := .of_hasPullback π U.val.ι
  modelIso := e
  modelIso_over := hover
  pulledZero := pullback.lift (U.val.ι ≫ zero) (𝟙 _) (by simp [hzero])
  pulledZero_toBase := pullback.lift_snd _ _ _
  pulledZero_toTotal := pullback.lift_fst _ _ _
  modelIso_zero := by simp [← hzero']

section Restrict

variable (c : PointedWeierstrassChart π zero) (V : c.base.affineOpens)

-- The ring homomorphism whose `Spec` is the inclusion of `V` into the base of the chart, read
-- through `V ≅ Spec Γ(base, V)` and `base ≅ Spec ring`.
private noncomputable def restrictRingHom : c.ring ⟶ Γ(c.base, V.val) :=
  Spec.preimage (V.property.isoSpec.inv ≫ V.val.ι ≫ c.baseIso.hom)

private theorem specMap_restrictRingHom :
    Spec.map (c.restrictRingHom V) = V.property.isoSpec.inv ≫ V.val.ι ≫ c.baseIso.hom :=
  Spec.map_preimage _

-- Over `V`, the chart is the base change of the projective model along
-- `Spec Γ(base, V) ⟶ Spec ring`.
private theorem isPullback_restrict :
    IsPullback (pullback.fst c.toBase V.val.ι ≫ c.modelIso.hom)
      (pullback.snd c.toBase V.val.ι ≫ V.property.isoSpec.hom) c.equation.projModelOver
      (Spec.map (CommRingCat.ofHom (c.restrictRingHom V).hom)) := by
  refine (IsPullback.of_hasPullback c.toBase V.val.ι).of_iso (.refl _) c.modelIso V.property.isoSpec
    c.baseIso ?_ ?_ ?_ ?_ <;> simp [specMap_restrictRingHom]

-- Over `V`, the chart is the projective model of the coefficient extension of its equation.
private noncomputable def restrictModelIso :
    pullback c.toBase V.val.ι ≅ (c.equation.map (c.restrictRingHom V).hom).projModel :=
  (c.isPullback_restrict V).isoIsPullback _ _ (c.equation.isPullback_projModelBaseChange _)

private theorem restrictModelIso_hom_projModelOver :
    (c.restrictModelIso V).hom ≫ (c.equation.map (c.restrictRingHom V).hom).projModelOver =
      pullback.snd c.toBase V.val.ι ≫ V.property.isoSpec.hom :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

private theorem restrictModelIso_hom_projModelBaseChange :
    (c.restrictModelIso V).hom ≫ c.equation.projModelBaseChange (c.restrictRingHom V).hom =
      pullback.fst c.toBase V.val.ι ≫ c.modelIso.hom :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The *restriction* of a pointed Weierstrass chart {lean}`c` to an affine open {lean}`V` of its
base: the chart with base {lean}`V`, coefficient ring $`\Gamma(\operatorname{base}, V)` and, as
equation, the coefficient extension of the equation of {lean}`c` along
$`\operatorname{ring} \longrightarrow \Gamma(\operatorname{base}, V)`. Its base is included in that
of {lean}`c` by {forward}`restrictι`. -/
noncomputable def restrict : PointedWeierstrassChart π zero where
  base := V.val
  baseMap := V.val.ι ≫ c.baseMap
  baseMap_open := inferInstance
  ring := Γ(c.base, V.val)
  baseIso := V.property.isoSpec
  equation := c.equation.map (c.restrictRingHom V).hom
  equation_elliptic := inferInstance
  pullbackCarrier := pullback c.toBase V.val.ι
  toTotal := pullback.fst c.toBase V.val.ι ≫ c.toTotal
  toBase := pullback.snd c.toBase V.val.ι
  isPullback := (IsPullback.of_hasPullback c.toBase V.val.ι).paste_horiz c.isPullback
  modelIso := c.restrictModelIso V
  modelIso_over := c.restrictModelIso_hom_projModelOver V
  pulledZero := pullback.lift (V.val.ι ≫ c.pulledZero) (𝟙 _) (by simp)
  pulledZero_toBase := pullback.lift_snd _ _ _
  pulledZero_toTotal := by simp
  modelIso_zero := by
    -- compare the two sides through the base change square of the projective model
    refine (c.equation.isPullback_projModelBaseChange _).hom_ext ?_ ?_
    · simp [restrictModelIso_hom_projModelBaseChange,
        WeierstrassCurve.projModelZero_projModelBaseChange, specMap_restrictRingHom]
    · -- `𝟙 (Spec Γ(base, V))` is stated with `CommRingCat.of`, out of reach of `comp_id`
      simp only [Category.assoc, restrictModelIso_hom_projModelOver, pullback.lift_snd_assoc,
        Category.id_comp, WeierstrassCurve.projModelZero_projModelOver]
      exact (Category.comp_id _).symm

/-- The inclusion of the base of the restriction {lean}`c.restrict V` into the base of {lean}`c`, an
open immersion with image {lean}`V` ({forward}`opensRange_restrictι`). -/
noncomputable def restrictι : (c.restrict V).base ⟶ c.base :=
  V.val.ι

instance : IsOpenImmersion (c.restrictι V) :=
  inferInstanceAs (IsOpenImmersion V.val.ι)

/-- The base of the restriction {lean}`c.restrict V` lies over the base of {lean}`c`. -/
@[reassoc (attr := simp)]
theorem restrictι_baseMap : c.restrictι V ≫ c.baseMap = (c.restrict V).baseMap :=
  (rfl)

/-- The image of the base of the restriction {lean}`c.restrict V` in the base of {lean}`c` is
{lean}`V`. -/
@[simp]
theorem opensRange_restrictι : (c.restrictι V).opensRange = V.val :=
  V.val.opensRange_ι

/-- The image of the base of the restriction {lean}`c.restrict V` in the base of {lean}`c` is
{lean}`V`, as a set of points. -/
@[simp]
theorem range_restrictι : Set.range (c.restrictι V) = V.val :=
  V.val.range_ι

end Restrict

section Map

variable {k c : PointedWeierstrassChart π zero} {h : k.base ⟶ c.base}

/-- The morphism from the restriction of the curve to the base of a chart {lean}`k` to its
restriction to the base of a chart {lean}`c`, induced by a morphism {lean}`h` of bases over
{lean}`S`. -/
noncomputable def pullbackCarrierMap (hh : h ≫ c.baseMap = k.baseMap) :
    k.pullbackCarrier ⟶ c.pullbackCarrier :=
  c.isPullback.lift k.toTotal (k.toBase ≫ h) (by rw [Category.assoc, hh, k.isPullback.w])

variable (hh : h ≫ c.baseMap = k.baseMap)

/-- The morphism {name}`pullbackCarrierMap` lies over the inclusions into the curve. -/
@[reassoc (attr := simp)]
theorem pullbackCarrierMap_toTotal : pullbackCarrierMap hh ≫ c.toTotal = k.toTotal :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism {name}`pullbackCarrierMap` lies over the morphism of bases. -/
@[reassoc (attr := simp)]
theorem pullbackCarrierMap_toBase : pullbackCarrierMap hh ≫ c.toBase = k.toBase ≫ h :=
  IsPullback.lift_snd _ _ _ _

/-- The restriction of the curve to the base of {lean}`k` is the base change along {lean}`h` of its
restriction to the base of {lean}`c`. -/
theorem isPullback_pullbackCarrierMap : IsPullback (pullbackCarrierMap hh) k.toBase c.toBase h :=
  .of_right (by simpa [hh] using k.isPullback) (pullbackCarrierMap_toBase hh) c.isPullback

/-- The morphism {name}`pullbackCarrierMap` carries the section induced by the zero section to the
section induced by the zero section. -/
@[reassoc (attr := simp)]
theorem pulledZero_pullbackCarrierMap : k.pulledZero ≫ pullbackCarrierMap hh = h ≫ c.pulledZero :=
  c.isPullback.hom_ext (by simp [reassoc_of% hh]) (by simp)

/-- The morphism between the projective models of the equations of two charts {lean}`k` and
{lean}`c` induced by a morphism {lean}`h` of bases over {lean}`S`: {lean}`pullbackCarrierMap hh`,
read through the isomorphisms of the restrictions of the curve with the projective models
({forward}`modelIso_hom_projModelMap`). It lies over the composite of
{lean}`k.baseIso.inv : Spec k.ring ⟶ k.base`, {lean}`h : k.base ⟶ c.base` and
{lean}`c.baseIso.hom : c.base ⟶ Spec c.ring`, as a base change square
({forward}`isPullback_projModelMap`), and carries the zero section to the zero section
({forward}`projModelZero_projModelMap`). -/
noncomputable def projModelMap : k.equation.projModel ⟶ c.equation.projModel :=
  k.modelIso.inv ≫ pullbackCarrierMap hh ≫ c.modelIso.hom

/-- Through the isomorphisms with the projective models, {lean}`projModelMap hh` is
{lean}`pullbackCarrierMap hh`. -/
@[reassoc (attr := simp)]
theorem modelIso_hom_projModelMap :
    k.modelIso.hom ≫ projModelMap hh = pullbackCarrierMap hh ≫ c.modelIso.hom := by
  simp [projModelMap]

/-- The projective model of the equation of {lean}`k` is the base change of that of {lean}`c` along
the composite of {lean}`k.baseIso.inv : Spec k.ring ⟶ k.base`, {lean}`h : k.base ⟶ c.base` and
{lean}`c.baseIso.hom : c.base ⟶ Spec c.ring`, through {lean}`projModelMap hh`. -/
theorem isPullback_projModelMap : IsPullback (projModelMap hh) k.equation.projModelOver
    c.equation.projModelOver (k.baseIso.inv ≫ h ≫ c.baseIso.hom) :=
  (isPullback_pullbackCarrierMap hh).of_iso k.modelIso c.modelIso k.baseIso c.baseIso
    (by simp) k.modelIso_over.symm c.modelIso_over.symm (by simp)

/-- The morphism {lean}`projModelMap hh` carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem projModelZero_projModelMap : k.equation.projModelZero ≫ projModelMap hh =
    (k.baseIso.inv ≫ h ≫ c.baseIso.hom) ≫ c.equation.projModelZero := by
  rw [← cancel_epi k.baseIso.hom, ← k.modelIso_zero_assoc]
  simp

end Map

/-! ### Sections on a chart -/

section Point

variable (c : PointedWeierstrassChart π zero) {P : S ⟶ X} (hP : P ≫ π = 𝟙 S)

/-- The section of the restriction of {lean}`X` to the base of a chart {lean}`c` induced by a
section {lean}`P` of {lean}`π`. -/
noncomputable def chartPoint : c.base ⟶ c.pullbackCarrier :=
  c.isPullback.lift (c.baseMap ≫ P) (𝟙 _) (by simp [hP])

/-- The section {name}`chartPoint` lies over the restriction of {lean}`P` to the base of the chart.
-/
@[reassoc (attr := simp)]
theorem chartPoint_toTotal : c.chartPoint hP ≫ c.toTotal = c.baseMap ≫ P :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism {name}`chartPoint` is a section of the restriction of {lean}`π`. -/
@[reassoc (attr := simp)]
theorem chartPoint_toBase : c.chartPoint hP ≫ c.toBase = 𝟙 _ :=
  IsPullback.lift_snd _ _ _ _

/-- The section induced by {lean}`zero` on a chart is the section {name}`pulledZero` of the chart.
-/
@[simp]
theorem chartPoint_zero (hzero : zero ≫ π = 𝟙 S) : c.chartPoint hzero = c.pulledZero :=
  c.isPullback.hom_ext (by simp) (by simp)

/-- The section of the projective model of the equation of a chart {lean}`c` induced by a section
{lean}`P` of {lean}`π`: the section {name}`chartPoint` read through {lean}`Spec c.ring ≅ c.base` and
the isomorphism {name}`modelIso` with the projective model. -/
noncomputable def modelPoint : Spec c.ring ⟶ c.equation.projModel :=
  c.baseIso.inv ≫ c.chartPoint hP ≫ c.modelIso.hom

/-- The model point is {name}`chartPoint`, read through {name}`baseIso` and {name}`modelIso`. -/
theorem modelPoint_def : c.modelPoint hP = c.baseIso.inv ≫ c.chartPoint hP ≫ c.modelIso.hom :=
  (rfl)

/-- Through the isomorphisms {name}`baseIso` and {name}`modelIso`, {name}`modelPoint` is
{name}`chartPoint`. -/
@[reassoc]
theorem chartPoint_modelIso_hom :
    c.chartPoint hP ≫ c.modelIso.hom = c.baseIso.hom ≫ c.modelPoint hP := by
  simp [modelPoint]

/-- The model point of a section is a section of the projective model. -/
@[reassoc (attr := simp)]
theorem modelPoint_projModelOver : c.modelPoint hP ≫ c.equation.projModelOver = 𝟙 _ := by
  simp [modelPoint]

/-- The model point of a section {lean}`P`, carried back to {lean}`X`, is the restriction of
{lean}`P` to the base of the chart. -/
@[reassoc (attr := simp)]
theorem modelPoint_modelIso_inv_toTotal :
    c.modelPoint hP ≫ c.modelIso.inv ≫ c.toTotal = (c.baseIso.inv ≫ c.baseMap) ≫ P := by
  simp [modelPoint]

/-- The projective model of the equation of a chart, mapped to {lean}`X` through {name}`modelIso`
and {name}`toTotal`, is the base change of {lean}`π` along the composite of
{lean}`c.baseIso.inv : Spec c.ring ⟶ c.base` and {lean}`c.baseMap : c.base ⟶ S`. -/
theorem isPullback_modelIso_inv_toTotal : IsPullback (c.modelIso.inv ≫ c.toTotal)
    c.equation.projModelOver π (c.baseIso.inv ≫ c.baseMap) :=
  c.isPullback.of_iso c.modelIso (.refl _) c.baseIso (.refl _) (by simp) c.modelIso_over.symm
    (by simp) (by simp)

/-- The zero section of the projective model, carried back to {lean}`X`, is the restriction of the
section {lean}`zero` to the base of the chart. -/
@[reassoc]
theorem projModelZero_modelIso_inv_toTotal :
    c.equation.projModelZero ≫ c.modelIso.inv ≫ c.toTotal =
      (c.baseIso.inv ≫ c.baseMap) ≫ zero := by
  rw [← cancel_epi c.baseIso.hom, ← c.modelIso_zero_assoc]
  simp

/-- The model point of the section {lean}`zero` is the zero section of the projective model. -/
@[simp]
theorem modelPoint_zero (hzero : zero ≫ π = 𝟙 S) :
    c.modelPoint hzero = c.equation.projModelZero := by
  simp [modelPoint, c.modelIso_zero]

/-- The model point of a section {lean}`Q` that differs from a section {lean}`P` at every point
differs from the model point of {lean}`P` at every point. -/
theorem modelPoint_apply_ne_modelPoint {Q : S ⟶ X} (hQ : Q ≫ π = 𝟙 S) (h : ∀ s, Q s ≠ P s)
    (s : Spec c.ring) : c.modelPoint hQ s ≠ c.modelPoint hP s := fun hs ↦
  h ((c.baseIso.inv ≫ c.baseMap) s) (by
    simpa only [← Scheme.Hom.comp_apply, modelPoint_modelIso_inv_toTotal] using
      congrArg (c.modelIso.inv ≫ c.toTotal) hs)

/-- The model point of a section {lean}`P` missing the section {lean}`zero` at every point misses
the zero section of the projective model at every point. -/
theorem modelPoint_apply_ne (h : ∀ s, P s ≠ zero s) (s : Spec c.ring) :
    c.modelPoint hP s ≠ c.equation.projModelZero s := fun hs ↦
  h ((c.baseIso.inv ≫ c.baseMap) s) (by
    simpa only [← Scheme.Hom.comp_apply, modelPoint_modelIso_inv_toTotal,
      projModelZero_modelIso_inv_toTotal] using congrArg (c.modelIso.inv ≫ c.toTotal) hs)

variable {c} in
/-- Model points are compatible with the morphisms {name}`projModelMap` between charts. -/
theorem modelPoint_projModelMap {k : PointedWeierstrassChart π zero} {h : k.base ⟶ c.base}
    (hh : h ≫ c.baseMap = k.baseMap) :
    k.modelPoint hP ≫ projModelMap hh = (k.baseIso.inv ≫ h ≫ c.baseIso.hom) ≫ c.modelPoint hP := by
  have : k.chartPoint hP ≫ pullbackCarrierMap hh = h ≫ c.chartPoint hP :=
    c.isPullback.hom_ext (by simp [reassoc_of% hh]) (by simp)
  simp [modelPoint, reassoc_of% this]

end Point

end PointedWeierstrassChart

/-- A morphism {lean}`π` with a section {lean}`zero` that admits a pointed Weierstrass atlas
satisfies the local-model condition {lean}`IsLocallyWeierstrass π zero hzero`. The converse also
holds: {forward}`nonempty_pointedWeierstrassAtlas_iff`. -/
theorem PointedWeierstrassAtlas.isLocallyWeierstrass {X S : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    (hzero : zero ≫ π = 𝟙 S) (A : PointedWeierstrassAtlas π zero) :
    IsLocallyWeierstrass π zero hzero := (isLocallyWeierstrass_iff hzero).mpr fun s ↦ by
  obtain ⟨i, x, rfl⟩ := A.covers s
  -- `U` is the image of the chart, and the equation moves to `Γ(S, U)` along `ring ≅ Γ(S, U)`
  exact ⟨⟨_, isAffineOpen_opensRange (A.chart i).baseMap⟩, ⟨x, rfl⟩, _, inferInstance,
    (A.chart i).rangeModelIso, (A.chart i).rangeModelIso_hom_projModelOver,
    (A.chart i).lift_rangeModelIso_hom hzero⟩

/-- A morphism with a section admits a pointed Weierstrass atlas if and only if it satisfies the
local-model condition {name}`IsLocallyWeierstrass`. -/
theorem nonempty_pointedWeierstrassAtlas_iff {X S : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}
    (hzero : zero ≫ π = 𝟙 S) :
    Nonempty (PointedWeierstrassAtlas π zero) ↔ IsLocallyWeierstrass π zero hzero := by
  refine ⟨fun ⟨A⟩ ↦ A.isLocallyWeierstrass hzero, fun h ↦ ?_⟩
  choose U hU W hW e hover hzero' using (isLocallyWeierstrass_iff hzero).mp h
  exact ⟨{
    index := S
    chart s := .ofAffineOpen hzero (U s) (W s) (hW s) (e s) (hover s) (hzero' s)
    covers s := ⟨s, ⟨s, hU s⟩, rfl⟩ }⟩

namespace PointedWeierstrassAtlas

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-- The bases of the charts of an atlas, as an open cover of {lean}`S`. -/
@[expose, simps! I₀]
noncomputable def openCover (A : PointedWeierstrassAtlas π zero) : S.OpenCover :=
  .mkOfCovers A.index (fun i ↦ (A.chart i).base) (fun i ↦ (A.chart i).baseMap) A.covers

-- `openCover_X` and `openCover_f` are stated for an index of the cover rather than of the atlas,
-- so that they apply to the goals produced by `Scheme.Cover.hom_ext` and similar lemmas.

/-- The scheme of {lean}`A.openCover` at an index is the base of the corresponding chart. -/
@[simp]
theorem openCover_X (A : PointedWeierstrassAtlas π zero) (i : A.openCover.I₀) :
    A.openCover.X i = (A.chart i).base :=
  rfl

/-- The map of {lean}`A.openCover` at an index is the base map of the corresponding chart. -/
@[simp]
theorem openCover_f (A : PointedWeierstrassAtlas π zero) (i : A.openCover.I₀) :
    A.openCover.f i = (A.chart i).baseMap :=
  rfl

/-- A property of morphisms that is local on the target and holds for the projective models of the
equations of the charts of an atlas holds for {lean}`π`. -/
theorem of_projModelOver (A : PointedWeierstrassAtlas π zero) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P]
    (hP : ∀ i, P (A.chart i).equation.projModelOver) : P π := by
  refine IsZariskiLocalAtTarget.of_openCover A.openCover fun i ↦ ?_
  dsimp only [Scheme.Cover.pullbackHom, openCover_X, openCover_f]
  have hw : ((A.chart i).modelIso.inv ≫ (A.chart i).isPullback.isoPullback.hom) ≫
      pullback.snd π (A.chart i).baseMap =
        (A.chart i).equation.projModelOver ≫ (A.chart i).baseIso.inv := by
    rw [← cancel_epi (A.chart i).modelIso.hom]
    simp
  exact (P.arrow_mk_iso_iff (Arrow.isoMk ((A.chart i).modelIso.symm ≪≫
    (A.chart i).isPullback.isoPullback) (A.chart i).baseIso.symm hw)).mp (hP i)

/-- A morphism with a pointed Weierstrass atlas is proper. -/
theorem isProper (A : PointedWeierstrassAtlas π zero) : IsProper π :=
  A.of_projModelOver _ fun _ ↦ inferInstance

/-- A morphism with a pointed Weierstrass atlas is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension (A : PointedWeierstrassAtlas π zero) :
    SmoothOfRelativeDimension 1 π :=
  A.of_projModelOver _ fun _ ↦ inferInstance

/-- The point of a pointed Weierstrass atlas is a section. -/
theorem zero_comp (A : PointedWeierstrassAtlas π zero) : zero ≫ π = 𝟙 S :=
  A.openCover.hom_ext _ _ fun i ↦ by
    dsimp only [openCover_X, openCover_f]
    rw [(A.chart i).baseMap_zero_comp, Category.comp_id]

end PointedWeierstrassAtlas

/-! ### Elliptic curves over a scheme -/

/-- An *elliptic curve over a scheme* {lean}`S`, as a geometric object: a morphism
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.structureMap)}`structureMap` from
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.carrier)}`carrier` to {lean}`S` with a
map {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` from {lean}`S`, such
that {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.structureMap)}`structureMap` and
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` admit a pointed
Weierstrass atlas, so that Zariski-locally on {lean}`S` the curve is the projective model of an
elliptic Weierstrass curve with
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` the zero section
$`[0 : 1 : 0]`. The atlas appears under {name}`Nonempty`, so no local equation is part of the data.
It implies that
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.structureMap)}`structureMap` is smooth
of relative dimension one and proper and that
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` is a section of it
({forward}`EllipticCurveGeom.smooth`, {forward}`EllipticCurveGeom.proper`,
{forward}`EllipticCurveGeom.zero_comp`). -/
structure EllipticCurveGeom (S : Scheme.{u}) where
  /-- The total space. -/
  carrier : Scheme.{u}
  /-- The structure morphism. -/
  structureMap : carrier ⟶ S
  /-- The zero section. -/
  zero : S ⟶ carrier
  /-- A pointed Weierstrass atlas exists: Zariski-locally on {lean}`S`, the curve is the projective
  model of an elliptic Weierstrass curve, compatibly with the zero section. -/
  localModel : Nonempty (PointedWeierstrassAtlas structureMap zero)

namespace EllipticCurveGeom

/-- The zero section is a section of the structure morphism. -/
@[reassoc (attr := simp)]
theorem zero_comp {S : Scheme.{u}} (E : EllipticCurveGeom S) : E.zero ≫ E.structureMap = 𝟙 S :=
  E.localModel.elim PointedWeierstrassAtlas.zero_comp

/-- The structure morphism is smooth of relative dimension one. -/
instance smooth {S : Scheme.{u}} (E : EllipticCurveGeom S) :
    SmoothOfRelativeDimension 1 E.structureMap :=
  E.localModel.elim PointedWeierstrassAtlas.smoothOfRelativeDimension

/-- The structure morphism is proper. -/
instance proper {S : Scheme.{u}} (E : EllipticCurveGeom S) : IsProper E.structureMap :=
  E.localModel.elim PointedWeierstrassAtlas.isProper

/-- The zero section of an elliptic curve is a closed immersion, being a section of the separated
structure morphism. -/
instance isClosedImmersion_zero {S : Scheme.{u}} (E : EllipticCurveGeom S) :
    IsClosedImmersion E.zero := by
  have : IsClosedImmersion (E.zero ≫ E.structureMap) := by
    rw [E.zero_comp]
    infer_instance
  exact .of_comp E.zero E.structureMap

/-- A point {lean}`x` of {lean}`E` with values in a scheme {lean}`Z` over {lean}`S` takes a value in
the image of the zero section at a point {lean}`z` of {lean}`Z` exactly when it agrees there with
the zero section over the image of {lean}`z` in {lean}`S`. -/
theorem left_apply_mem_range_zero_iff {S : Scheme.{u}} {E : EllipticCurveGeom S} {Z : Over S}
    (x : Z ⟶ Over.mk E.structureMap) (z : Z.left) :
    x.left z ∈ Set.range E.zero ↔ x.left z = E.zero (Z.hom z) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨_, h.symm⟩⟩
  have hx : E.structureMap (x.left z) = Z.hom z := by
    rw [← Scheme.Hom.comp_apply]
    simpa using congr($(Over.w x) z)
  rw [← hx, ← hs, ← Scheme.Hom.comp_apply E.zero, E.zero_comp]
  rfl

/-- *Meeting the zero section is a closed condition.* For an over-morphism {lean}`x` from a scheme
{lean}`Z` over {lean}`S` to an elliptic curve {lean}`E`, the points of {lean}`Z` at which {lean}`x`
meets the zero section form a closed set: it is the preimage of the image of the zero section, a
closed immersion. -/
theorem isClosed_setOf_left_apply_eq_zero {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {Z : Over S} (x : Z ⟶ Over.mk E.structureMap) :
    IsClosed {z | x.left z = E.zero (Z.hom z)} := by
  convert E.zero.isClosedEmbedding.isClosed_range.preimage x.left.continuous using 1
  ext z
  exact (left_apply_mem_range_zero_iff x z).symm

/-- An elliptic curve over {lean}`S` satisfies the local-model condition
{name}`IsLocallyWeierstrass` for its structure morphism and zero section: the pointwise form of the
atlas condition {name}`localModel`. -/
theorem isLocallyWeierstrass {S : Scheme.{u}} (E : EllipticCurveGeom S) :
    IsLocallyWeierstrass E.structureMap E.zero E.zero_comp :=
  E.localModel.elim (PointedWeierstrassAtlas.isLocallyWeierstrass E.zero_comp)

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
