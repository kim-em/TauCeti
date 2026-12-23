/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of elliptic curves over a scheme

Let $`E` be an elliptic curve over a scheme $`S`, in the sense of
{forward_lean (ns := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`EllipticCurveGeom`, and
$`f : T \longrightarrow S` a morphism of schemes. The base change
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChange)}`EllipticCurveGeom.baseChange`
of $`E` along $`f` is the elliptic curve over $`T` whose total space is the pullback of the
structure morphism of $`E` along $`f`, with the second projection as structure morphism and the
section induced by $`f` composed with
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero)}`zero` of $`E` as zero section.
Smoothness of relative dimension one, properness and the local-model condition
{forward_lean (ns := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`IsLocallyWeierstrass` for a
morphism with a section are stable under base change.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChange E f`: the base change of an
  elliptic curve $`E` over $`S` along $`f : T \longrightarrow S`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeIso E f`: the identification
  of the total space of
  {forward_lean (ns := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`baseChange E f` with the
  pullback of {forward_lean (ns := TauCeti.AlgebraicGeometry.EllipticCurveGeom)}`structureMap E`
  along $`f`, compatible with the structure morphisms
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeIso_hom_snd)}`baseChangeIso_hom_snd`)
  and the zero sections
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_baseChangeIso_hom)}`zero_baseChangeIso_hom`).
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeMap` applied to $`E`, $`k` and
  $`hk`: the canonical morphism between base changes induced by a morphism $`k` of bases over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeLift` applied to $`hg₁`, $`hg₂`
  and $`hh`: for a base change square $`hg_1` of $`E` along $`u : T_1 \longrightarrow S`, a morphism
  from an elliptic curve $`E_2` to $`E` over $`v : T_2 \longrightarrow S` and
  $`h : T_2 \longrightarrow T_1` with $`h \gg u = v`, the induced morphism
  $`E_2 \longrightarrow E_1` over $`h`; it is a base change square when $`g_2` also exhibits a base
  change
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_baseChangeLift)}`isPullback_baseChangeLift`),
  and preserves zero sections when both $`g_1` and $`g_2` preserve them
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_baseChangeLift)}`zero_baseChangeLift`).
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.carrierMap` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.modelMap`, each applied to $`hg` and
  $`hh`: for a base change square $`hg`
  of a morphism with a section, and charts $`k` and $`c` of its two sides whose bases are related by
  a morphism over the base change, the induced morphism between the restrictions to the chart bases,
  and the same morphism between the projective models of their equations.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.IsLocallyWeierstrass.baseChange`: the local-model condition
  for a morphism with a section is stable under base change.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_baseChange`: the base change of
  $`E` along $`f` is a pullback of the structure morphism of $`E` along $`f`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeMap_id` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeMap_comp`: the canonical morphisms
  between base changes preserve identities and composition.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_baseChangeMap`: the canonical
  morphism between base changes forms a pullback square with the structure morphisms.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isPullback_modelMap` and
  {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.projModelZero_modelMap`: the morphism
  {forward (full := TauCeti.AlgebraicGeometry.PointedWeierstrassChart.modelMap)}`modelMap` applied
  to $`hg` and $`hh` is a base change square of projective models carrying the zero section to the
  zero section. Statements about the projective models of Weierstrass equations which are compatible
  with such squares therefore pass to elliptic curves along base change squares.
* {forward}`TauCeti.AlgebraicGeometry.PointedWeierstrassChart.modelPoint_modelMap_of_comp_eq`: if an
  endomorphism of $`X` over $`S` fixes a section, the induced endomorphism of the projective model
  of a chart fixes its model point.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_chart_comp_baseMap`: for elliptic
  curves over $`S` and $`S'` and a morphism $`f : S' \longrightarrow S`, the charts of the curve
  over $`S'` whose bases map over $`f` into bases of charts of the curve over $`S` cover $`S'`.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3].
{forward (full := TauCeti.AlgebraicGeometry.IsLocallyWeierstrass.baseChange)}`IsLocallyWeierstrass.baseChange`
is AINTLIB's lemma ModularCurves.LocallyWeierstrass.baseChange in
[projects/ModularCurves/ModularCurves/EllipticCurve/Basic.lean][Basic]; the fields of
{forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChange)}`EllipticCurveGeom.baseChange`
are those of AINTLIB's definition ModularCurves.EllipticCurve.baseChange in
[projects/ModularCurves/ModularCurves/EllipticCurve/GroupLaw.lean][GroupLaw], without the group
structure. AINTLIB's Weierstrass model over $`V` extends coefficients along an {name}`Algebra`
instance built from {forward_lean (ns := AlgebraicGeometry)}`Scheme.Hom.appLE g U V _`; here it is
{forward_lean (ns := AlgebraicGeometry)}`WeierstrassCurve.map (R := (S : Scheme).presheaf.obj (.op U)) W (Scheme.Hom.appLE (g : T ⟶ S) U V _).hom`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[Basic]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/Basic.lean
[GroupLaw]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/GroupLaw.lean
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### The local-model condition under base change -/

section IsLocallyWeierstrass

variable {X S T : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

-- Over an affine open `V ⊆ g⁻¹ U` of `T`, the coefficient extension of a Weierstrass model of `π`
-- over `U` along `g.appLE U V` is a Weierstrass model of the base change of `π` along `g`.
private theorem exists_iso_projModel_map_appLE (hzero : zero ≫ π = 𝟙 S) (g : T ⟶ S) {U : S.Opens}
    (hU : IsAffineOpen U) {V : T.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    {W : WeierstrassCurve Γ(S, U)} (e : pullback π U.ι ≅ W.projModel)
    (hover : e.hom ≫ W.projModelOver = pullback.snd π U.ι ≫ hU.isoSpec.hom)
    (hz : (hU.isoSpec.inv ≫ pullback.lift (U.ι ≫ zero) (𝟙 _) (by simp [hzero])) ≫ e.hom =
      W.projModelZero) :
    ∃ e' : pullback (pullback.snd π g) V.ι ≅ (W.map (g.appLE U V hVU).hom).projModel,
      e'.hom ≫ (W.map (g.appLE U V hVU).hom).projModelOver =
        pullback.snd (pullback.snd π g) V.ι ≫ hV.isoSpec.hom ∧
      (hV.isoSpec.inv ≫ pullback.lift (V.ι ≫ pullbackSection π g (g ≫ zero) (by simp [hzero])) (𝟙 _)
          (by simp)) ≫ e'.hom = (W.map (g.appLE U V hVU).hom).projModelZero := by
  -- the model over `U` is a pullback of `π` along `Spec Γ(S, U) ⟶ S`, so its coefficient
  -- extension is a pullback of `π` along `Spec Γ(T, V) ⟶ T ⟶ S`
  have hM : IsPullback (e.inv ≫ pullback.fst π U.ι) W.projModelOver π hU.fromSpec := by
    refine (IsPullback.of_hasPullback π U.ι).of_iso e (.refl _) hU.isoSpec (.refl _)
      ?_ hover.symm ?_ ?_ <;> simp
  have hR := (W.isPullback_projModelBaseChange (g.appLE U V hVU).hom).paste_horiz hM
  rw [CommRingCat.ofHom_hom, IsAffineOpen.SpecMap_appLE_fromSpec g hU hV] at hR
  -- and so is the restriction to `V` of the base change of `π` along `g`
  have hL : IsPullback (pullback.fst (pullback.snd π g) V.ι ≫ pullback.fst π g)
      (pullback.snd (pullback.snd π g) V.ι ≫ hV.isoSpec.hom) π (hV.fromSpec ≫ g) := by
    refine ((IsPullback.of_hasPullback _ _).paste_horiz (.of_hasPullback π g)).of_iso
      (.refl _) (.refl _) hV.isoSpec (.refl _) ?_ ?_ ?_ ?_ <;> simp
  -- the zero sections agree after composing with both projections of `hR`; on the second, both
  -- sides are the identity of `Spec Γ(T, V)`, on the right written via `CommRingCat.of`
  refine ⟨hL.isoIsPullback _ _ hR, hL.isoIsPullback_hom_snd _ _ hR, hR.hom_ext ?_ ?_⟩ <;>
    simp [W.projModelZero_projModelBaseChange_assoc, ← hz,
      IsAffineOpen.SpecMap_appLE_fromSpec_assoc g hU hV, CommRingCat.of_carrier]

/-- *The local-model condition is stable under base change*: if a morphism
$`\pi : X \longrightarrow S` with the section {lean}`zero` satisfies {name}`IsLocallyWeierstrass`,
then so does its base change {lean}`pullback.snd π g` along any $`g : T \longrightarrow S`, with the
section induced by {lean}`g ≫ zero`. -/
theorem IsLocallyWeierstrass.baseChange {hzero : zero ≫ π = 𝟙 S}
    (h : IsLocallyWeierstrass π zero hzero) (g : T ⟶ S) :
    IsLocallyWeierstrass (pullback.snd π g) (pullbackSection π g (g ≫ zero) (by simp [hzero]))
      (pullbackSection_snd _ _ _ _) := by
  refine (isLocallyWeierstrass_iff _).mpr fun t ↦ ?_
  obtain ⟨U, hgtU, W, hW, e, hover, hz⟩ := (isLocallyWeierstrass_iff hzero).mp h (g t)
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U.val) hgtU
  exact ⟨⟨V, hV⟩, htV, _, inferInstance,
    exists_iso_projModel_map_appLE hzero g U.property hV hVU e hover hz⟩

end IsLocallyWeierstrass

/-! ### Base change of elliptic curves -/

namespace EllipticCurveGeom

variable {S T : Scheme.{u}} (E : EllipticCurveGeom S) (f : T ⟶ S)

/-- The *base change* of an elliptic curve {lean}`E` over {lean}`S` along a morphism
$`f : T \longrightarrow S`: the total space is the pullback of {lean}`E.structureMap` along
{lean}`f`, the structure morphism is the second projection, and the zero section is the section
induced by {lean}`f ≫ E.zero` (see {forward}`baseChangeIso`). -/
noncomputable def baseChange : EllipticCurveGeom T where
  carrier := pullback E.structureMap f
  structureMap := pullback.snd E.structureMap f
  zero := pullbackSection E.structureMap f (f ≫ E.zero) (by simp)
  localModel := (nonempty_pointedWeierstrassAtlas_iff _).mpr (E.isLocallyWeierstrass.baseChange f)

/-- The isomorphism identifying the total space of {lean}`E.baseChange f` with the pullback of
{lean}`E.structureMap` along {lean}`f`. Under it, the structure morphism of {lean}`E.baseChange f`
is the second projection ({forward}`baseChangeIso_hom_snd`) and its zero section is the section
induced by {lean}`f ≫ E.zero` ({forward}`zero_baseChangeIso_hom`). -/
noncomputable def baseChangeIso : (E.baseChange f).carrier ≅ pullback E.structureMap f :=
  Iso.refl _

/-- Under {name}`baseChangeIso`, the structure morphism of {lean}`E.baseChange f` is the second
projection. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_hom_snd : (E.baseChangeIso f).hom ≫ pullback.snd E.structureMap f =
    (E.baseChange f).structureMap := by
  simp [baseChangeIso, baseChange]

/-- Under {name}`baseChangeIso`, the zero section of {lean}`E.baseChange f` is the section of the
pullback induced by {lean}`f ≫ E.zero`. -/
@[reassoc (attr := simp)]
theorem zero_baseChangeIso_hom : (E.baseChange f).zero ≫ (E.baseChangeIso f).hom =
    pullbackSection E.structureMap f (f ≫ E.zero) (by simp) := by
  simp [baseChangeIso, baseChange]

/-- The base change {lean}`E.baseChange f` is a pullback of the structure morphism of {lean}`E`
along {lean}`f`: the square formed by the projection
{lean}`(E.baseChangeIso f).hom ≫ pullback.fst _ _` to {lean}`E`, the two structure morphisms and
{lean}`f` is a pullback square. -/
theorem isPullback_baseChange :
    IsPullback ((E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f)
      (E.baseChange f).structureMap E.structureMap f :=
  (IsPullback.of_hasPullback _ _).of_iso (E.baseChangeIso f).symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simp [Iso.eq_inv_comp]) (by simp) (by simp)

variable {T' T'' : Scheme.{u}} {f : T ⟶ S} {f' : T' ⟶ S} {f'' : T'' ⟶ S}

/-- The canonical morphism between base changes of {lean}`E` induced by a morphism
$`k : T' \longrightarrow T` over {lean}`S`. On the pullback models it is the identity on
{lean}`E.carrier` and {lean}`k` on the bases. -/
noncomputable def baseChangeMap (k : T' ⟶ T) (hk : k ≫ f = f') :
    (E.baseChange f').carrier ⟶ (E.baseChange f).carrier :=
  (E.baseChangeIso f').hom ≫ pullback.mapSnd E.structureMap f f' k hk ≫
    (E.baseChangeIso f).inv

/-- On the pullback models, {name}`baseChangeMap` is {name}`pullback.mapSnd`: it is the identity on
the elliptic curve and the given morphism on the bases. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_baseChangeIso_hom (k : T' ⟶ T) (hk : k ≫ f = f') :
    E.baseChangeMap k hk ≫ (E.baseChangeIso f).hom =
      (E.baseChangeIso f').hom ≫ pullback.mapSnd E.structureMap f f' k hk := by
  simp [baseChangeMap]

/-- The canonical morphism between base changes lies over the given morphism of bases. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_structureMap (k : T' ⟶ T) (hk : k ≫ f = f') :
    E.baseChangeMap k hk ≫ (E.baseChange f).structureMap =
      (E.baseChange f').structureMap ≫ k := by
  rw [← E.baseChangeIso_hom_snd f, E.baseChangeMap_baseChangeIso_hom_assoc]
  simp

/-- The canonical morphism between base changes carries the pulled-back zero section to the
pulled-back zero section. -/
@[reassoc (attr := simp)]
theorem zero_baseChangeMap (k : T' ⟶ T) (hk : k ≫ f = f') :
    (E.baseChange f').zero ≫ E.baseChangeMap k hk = k ≫ (E.baseChange f).zero := by
  rw [← cancel_mono (E.baseChangeIso f).hom]
  subst f'
  simp only [Category.assoc, E.baseChangeMap_baseChangeIso_hom, E.zero_baseChangeIso_hom]
  exact pullbackSection_comp_mapSnd E.structureMap f (k ≫ f) k rfl (f ≫ E.zero) (by simp)

/-- Base change along the identity morphism induces the identity morphism of the base-changed
elliptic curve. -/
@[simp]
theorem baseChangeMap_id : E.baseChangeMap (f := f) (𝟙 T) (by simp) = 𝟙 _ := by
  simp [baseChangeMap]

/-- The canonical morphisms between base changes are compatible with composition of morphisms of
bases. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_comp (k : T' ⟶ T) (hk : k ≫ f = f') (l : T'' ⟶ T')
    (hl : l ≫ f' = f'') :
    E.baseChangeMap l hl ≫ E.baseChangeMap k hk =
      E.baseChangeMap (l ≫ k) (by rw [Category.assoc, hk, hl]) := by
  simp [baseChangeMap]

/-- The canonical morphism between base changes of {lean}`E` along $`k : T' \longrightarrow T` forms
a pullback square with the two structure morphisms and {lean}`k`. -/
theorem isPullback_baseChangeMap (k : T' ⟶ T) (hk : k ≫ f = f') :
    IsPullback (E.baseChangeMap k hk) (E.baseChange f').structureMap
      (E.baseChange f).structureMap k := by
  refine IsPullback.of_right ?_ (E.baseChangeMap_structureMap k hk) (E.isPullback_baseChange f)
  subst hk
  convert E.isPullback_baseChange (k ≫ f) using 1
  simp

section BaseChangeLift

variable {E} {T₁ T₂ : Scheme.{u}} {E₁ : EllipticCurveGeom T₁} {E₂ : EllipticCurveGeom T₂}
  {g₁ : E₁.carrier ⟶ E.carrier} {u : T₁ ⟶ S} (hg₁ : IsPullback g₁ E₁.structureMap E.structureMap u)
  {g₂ : E₂.carrier ⟶ E.carrier} {v : T₂ ⟶ S} {h : T₂ ⟶ T₁}

/-- Let $`g_1 : E_1 \longrightarrow E` exhibit the elliptic curve {lean}`E₁` over {lean}`T₁` as a
base change of {lean}`E` along $`u : T_1 \longrightarrow S`, and let $`g_2 : E_2 \longrightarrow E`
be a morphism from an elliptic curve {lean}`E₂` over {lean}`T₂` lying over
$`v : T_2 \longrightarrow S`. Given $`h : T_2 \longrightarrow T_1` with $`h \gg u = v`, this is the
induced morphism $`E_2 \longrightarrow E_1` lying over {lean}`h`, compatibly with {lean}`g₁` and
{lean}`g₂`. When {lean}`g₂` is also a base change square, so is this morphism
({forward}`isPullback_baseChangeLift`), and it preserves zero sections when {lean}`g₁` and
{lean}`g₂` do ({forward}`zero_baseChangeLift`). -/
noncomputable def baseChangeLift (hg₂ : CommSq g₂ E₂.structureMap E.structureMap v)
    (hh : h ≫ u = v) : E₂.carrier ⟶ E₁.carrier :=
  hg₁.lift g₂ (E₂.structureMap ≫ h) (by rw [Category.assoc, hh, hg₂.w])

/-- The morphism {lean}`baseChangeLift hg₁ hg₂ hh` is compatible with the morphisms {lean}`g₁` and
{lean}`g₂` to {lean}`E`. -/
@[reassoc (attr := simp)]
theorem baseChangeLift_fst (hg₂ : CommSq g₂ E₂.structureMap E.structureMap v) (hh : h ≫ u = v) :
    baseChangeLift hg₁ hg₂ hh ≫ g₁ = g₂ :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism {lean}`baseChangeLift hg₁ hg₂ hh` lies over the morphism {lean}`h` of bases. -/
@[reassoc (attr := simp)]
theorem baseChangeLift_structureMap (hg₂ : CommSq g₂ E₂.structureMap E.structureMap v)
    (hh : h ≫ u = v) : baseChangeLift hg₁ hg₂ hh ≫ E₁.structureMap = E₂.structureMap ≫ h :=
  IsPullback.lift_snd _ _ _ _

/-- If {lean}`g₂` exhibits {lean}`E₂` as a base change of {lean}`E`, then {name}`baseChangeLift`
exhibits {lean}`E₂` as the base change of {lean}`E₁` along {lean}`h`. -/
theorem isPullback_baseChangeLift (hg₂ : IsPullback g₂ E₂.structureMap E.structureMap v)
    (hh : h ≫ u = v) :
    IsPullback (baseChangeLift hg₁ hg₂.toCommSq hh) E₂.structureMap E₁.structureMap h :=
  .of_right (by rw [baseChangeLift_fst, hh]; exact hg₂) (baseChangeLift_structureMap _ _ _) hg₁

/-- If {lean}`g₁` and {lean}`g₂` carry the zero sections of {lean}`E₁` and {lean}`E₂` to that of
{lean}`E`, then {lean}`baseChangeLift hg₁ hg₂ hh` carries the zero section of {lean}`E₂` to that of
{lean}`E₁`. -/
@[reassoc]
theorem zero_baseChangeLift (hg₂ : CommSq g₂ E₂.structureMap E.structureMap v) (hh : h ≫ u = v)
    (h0₁ : E₁.zero ≫ g₁ = u ≫ E.zero) (h0₂ : E₂.zero ≫ g₂ = v ≫ E.zero) :
    E₂.zero ≫ baseChangeLift hg₁ hg₂ hh = h ≫ E₁.zero :=
  hg₁.hom_ext (by simp [h0₁, h0₂, reassoc_of% hh]) (by simp)

end BaseChangeLift

end EllipticCurveGeom

/-! ### Charts over a base change square -/

namespace PointedWeierstrassChart

variable {S X S' X' : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X} {π' : X' ⟶ S'} {zero' : S' ⟶ X'}
  {g : X' ⟶ X} {f : S' ⟶ S} (hg : IsPullback g π' π f)
  {k : PointedWeierstrassChart π' zero'} {c : PointedWeierstrassChart π zero} {h : k.base ⟶ c.base}
  (hh : h ≫ c.baseMap = k.baseMap ≫ f)

/-- Let $`g : X' \longrightarrow X` be the base change of $`\pi : X \longrightarrow S` along
$`f : S' \longrightarrow S`, and let {lean}`k` and {lean}`c` be pointed Weierstrass charts of
{lean}`π'` and {lean}`π` whose bases are related by {lean}`h : k.base ⟶ c.base` over {lean}`f`. This
is the morphism from the restriction of {lean}`X'` to the base of {lean}`k` to the restriction of
{lean}`X` to the base of {lean}`c` induced by {lean}`g`, lying over {lean}`h`. It generalizes
{name}`pullbackCarrierMap`, the case $`f = \mathbb{1}_S` and $`g = \mathbb{1}_X`. -/
noncomputable def carrierMap : k.pullbackCarrier ⟶ c.pullbackCarrier :=
  c.isPullback.lift (k.toTotal ≫ g) (k.toBase ≫ h) (by
    rw [Category.assoc, hg.w, reassoc_of% k.isPullback.w, Category.assoc, hh])

/-- The morphism {lean}`carrierMap hg hh` lies over {lean}`g`. -/
@[reassoc (attr := simp)]
theorem carrierMap_toTotal : carrierMap hg hh ≫ c.toTotal = k.toTotal ≫ g :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism {lean}`carrierMap hg hh` lies over the morphism {lean}`h` of bases. -/
@[reassoc (attr := simp)]
theorem carrierMap_toBase : carrierMap hg hh ≫ c.toBase = k.toBase ≫ h :=
  IsPullback.lift_snd _ _ _ _

/-- The restriction of {lean}`X'` to the base of {lean}`k` is the base change along {lean}`h` of the
restriction of {lean}`X` to the base of {lean}`c`, through {lean}`carrierMap hg hh`. -/
theorem isPullback_carrierMap : IsPullback (carrierMap hg hh) k.toBase c.toBase h :=
  .of_right (by rw [carrierMap_toTotal, hh]; exact k.isPullback.paste_horiz hg)
    (carrierMap_toBase hg hh) c.isPullback

/-- If {lean}`g` carries the section {lean}`zero'` to {lean}`zero`, then {lean}`carrierMap hg hh`
carries the section of {lean}`k` induced by {lean}`zero'` to the section of {lean}`c` induced by
{lean}`zero`. -/
@[reassoc]
theorem pulledZero_carrierMap (h0 : zero' ≫ g = f ≫ zero) :
    k.pulledZero ≫ carrierMap hg hh = h ≫ c.pulledZero :=
  c.isPullback.hom_ext (by simp [h0, reassoc_of% hh]) (by simp)

/-- The morphism {lean}`carrierMap hg hh` between the restrictions of {lean}`X'` and {lean}`X` to
the bases of {lean}`k` and {lean}`c`, read through the isomorphisms of these restrictions with the
projective models of the equations of {lean}`k` and {lean}`c` ({forward}`modelIso_hom_modelMap`). It
is a base change square of projective models ({forward}`isPullback_modelMap`) and, when {lean}`g`
preserves the sections, carries the zero section to the zero section
({forward}`projModelZero_modelMap`). -/
noncomputable def modelMap : k.equation.projModel ⟶ c.equation.projModel :=
  k.modelIso.inv ≫ carrierMap hg hh ≫ c.modelIso.hom

/-- Through the isomorphisms with the projective models, {lean}`modelMap hg hh` is
{lean}`carrierMap hg hh`. -/
@[reassoc]
theorem modelIso_hom_modelMap :
    k.modelIso.hom ≫ modelMap hg hh = carrierMap hg hh ≫ c.modelIso.hom := by
  simp [modelMap]

/-- The projective model of the equation of {lean}`k` is the base change of that of {lean}`c` along
{lean}`Spec k.ring ≅ k.base`, then {lean}`k.base ⟶ c.base` and {lean}`c.base ≅ Spec c.ring`, through
{lean}`modelMap hg hh`. -/
theorem isPullback_modelMap : IsPullback (modelMap hg hh) k.equation.projModelOver
    c.equation.projModelOver (k.baseIso.inv ≫ h ≫ c.baseIso.hom) :=
  (isPullback_carrierMap hg hh).of_iso k.modelIso c.modelIso k.baseIso c.baseIso
    (by simp [modelMap]) k.modelIso_over.symm c.modelIso_over.symm (by simp)

/-- If {lean}`g` carries the section {lean}`zero'` to {lean}`zero`, then {lean}`modelMap hg hh`
carries the zero section of the projective model of the equation of {lean}`k` to that of {lean}`c`.
-/
theorem projModelZero_modelMap (h0 : zero' ≫ g = f ≫ zero) :
    k.equation.projModelZero ≫ modelMap hg hh =
      (k.baseIso.inv ≫ h ≫ c.baseIso.hom) ≫ c.equation.projModelZero := by
  rw [← cancel_epi k.baseIso.hom, ← k.modelIso_zero_assoc]
  simp [modelMap, pulledZero_carrierMap_assoc hg hh h0]

variable (c) in
/-- If an endomorphism {lean}`σ` of {lean}`X` over {lean}`S`, cartesian over the identity, fixes a
section {lean}`P`, then the induced endomorphism of the projective model of the chart fixes the
model point of {lean}`P`. -/
theorem modelPoint_modelMap_of_comp_eq {P : S ⟶ X} (hP : P ≫ π = 𝟙 S) {σ : X ⟶ X}
    (hσ : IsPullback σ π π (𝟙 S)) (hσP : P ≫ σ = P) :
    c.modelPoint hP ≫ modelMap hσ (by simp : 𝟙 c.base ≫ c.baseMap = c.baseMap ≫ 𝟙 S) =
      c.modelPoint hP := by
  have : c.chartPoint hP ≫ carrierMap hσ (by simp : 𝟙 c.base ≫ c.baseMap = c.baseMap ≫ 𝟙 S) =
      c.chartPoint hP :=
    c.isPullback.hom_ext (by simp [hσP]) (by simp)
  simp only [modelPoint_def, Category.assoc, modelIso_hom_modelMap, reassoc_of% this]

end PointedWeierstrassChart

/-! ### Charts compatible with a morphism of bases -/

namespace EllipticCurveGeom

open PointedWeierstrassChart

variable {S S' : Scheme.{u}}

/-- *Charts compatible with a morphism of bases.* For elliptic curves {lean}`E` over {lean}`S` and
{lean}`E'` over {lean}`S'` and a morphism $`f : S' \longrightarrow S`, every point of {lean}`S'`
lies in the base of a pointed Weierstrass chart $`k` of {lean}`E'` whose base maps over {lean}`f`
into the base of a pointed Weierstrass chart $`c` of {lean}`E`. The chart $`k` can be taken to be
the restriction of any chart of {lean}`E'` around the point to an affine open. -/
theorem exists_chart_comp_baseMap (E : EllipticCurveGeom S) (E' : EllipticCurveGeom S')
    (f : S' ⟶ S) (s : S') :
    ∃ (k : PointedWeierstrassChart E'.structureMap E'.zero)
      (c : PointedWeierstrassChart E.structureMap E.zero) (h : k.base ⟶ c.base),
      h ≫ c.baseMap = k.baseMap ≫ f ∧ s ∈ Set.range k.baseMap := by
  obtain ⟨A⟩ := E'.localModel
  obtain ⟨B⟩ := E.localModel
  obtain ⟨i, a, ha⟩ := A.covers s
  obtain ⟨j, b, hb⟩ := B.covers (f s)
  let d := A.chart i
  let c := B.chart j
  -- an affine open `V` of the base of `d`, around `a`, mapping into the base of `c` under `f`
  have hmem : a ∈ d.baseMap ⁻¹ᵁ f ⁻¹ᵁ c.baseMap.opensRange := ⟨b, by rw [hb, ha]⟩
  obtain ⟨V, hV, haV, hVU⟩ := exists_isAffineOpen_mem_and_subset hmem
  have hk : Set.range ((d.restrict ⟨V, hV⟩).baseMap ≫ f) ⊆ Set.range c.baseMap := by
    rintro _ ⟨y, rfl⟩
    have hy : d.restrictι ⟨V, hV⟩ y ∈ V := (d.range_restrictι ⟨V, hV⟩).subset ⟨y, rfl⟩
    rw [← restrictι_baseMap, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact hVU hy
  obtain ⟨y, hy⟩ : a ∈ Set.range (d.restrictι ⟨V, hV⟩) := by
    rwa [range_restrictι]
  exact ⟨d.restrict ⟨V, hV⟩, c, IsOpenImmersion.lift c.baseMap _ hk, IsOpenImmersion.lift_fac _ _ _,
    y, by rw [← restrictι_baseMap, Scheme.Hom.comp_apply, hy, ha]⟩

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
