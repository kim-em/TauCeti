/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Sections

import TauCeti.AlgebraicGeometry.Gluing.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# The Grassmannian of a quasi-coherent sheaf over an arbitrary base

Let $`E` be a quasi-coherent $`\mathcal{O}_X`-module on a scheme $`X` and $`k` a natural number.
This file glues the Grassmannian schemes $`G(k, \Gamma(E, U))` over
$`\operatorname{Spec} \Gamma(X, U)`, for $`U` ranging over the affine opens of $`X`, into the
*relative Grassmannian* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannian` of $`E` and $`k`, a
scheme over $`X` whose part over each affine open $`U` is $`G(k, \Gamma(E, U))`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`).

The gluing uses all affine opens of $`X` at once, so no choice of cover or of trivialisations enters
the construction. For affine opens $`V \le U`, restriction of sections exhibits $`\Gamma(E, V)` as
the base change of $`\Gamma(E, U)` along $`\Gamma(X, U) \to \Gamma(X, V)`
({name}`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so the
Grassmannian of $`\Gamma(E, V)` is the fibre product
$`\operatorname{Spec} \Gamma(X, V) \times_{\operatorname{Spec} \Gamma(X, U)} G(k, \Gamma(E, U))`
({name}`IsBaseChange.isPullback_grassmannianSchemeHom`). These comparison morphisms
{forward}`AlgebraicGeometry.Scheme.Modules.grassmannianChartMap` compose, so they form a relative
gluing datum over the directed cover of $`X` by its affine opens
({name}`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), whose glued scheme is the relative
Grassmannian.

The construction applies to every quasi-coherent $`E`. For a finite locally free $`E` each
$`\Gamma(E, U)` is finite projective; the universal quotient over the glued scheme and its universal
property over arbitrary $`X`-schemes are not treated here.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianChartMap` of $`E`, $`k` and $`h`: for
  affine opens $`V \le U`, the morphism $`G(k, \Gamma(E, V)) \longrightarrow G(k, \Gamma(E, U))`
  over the restriction
  $`\operatorname{Spec} \Gamma(X, V) \longrightarrow \operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannian` of $`E` and $`k`: the relative
  Grassmannian.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianToBase` of $`E` and $`k`: its structure
  morphism to $`X`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianι` of $`E`, $`k` and $`U`: the inclusion of
  $`G(k, \Gamma(E, U))` as the part over the affine open $`U`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover` of $`E` and $`k`: its open cover
  by the $`G(k, \Gamma(E, U))`, locally directed along
  {forward (full := AlgebraicGeometry.Scheme.Modules.grassmannianChartMap)}`grassmannianChartMap`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianCocone` and
  {forward}`AlgebraicGeometry.Scheme.Modules.isColimitGrassmannianCocone` of $`E` and $`k`: the
  relative Grassmannian as the colimit of the $`G(k, \Gamma(E, U))`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianChartMap`: for affine opens
  $`V \le U`, $`G(k, \Gamma(E, V))` is the part of $`G(k, \Gamma(E, U))` over $`V`; in particular
  {forward (full := AlgebraicGeometry.Scheme.Modules.grassmannianChartMap)}`grassmannianChartMap` is
  an open immersion.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianChartMap_comp`: the comparison morphisms
  compose.
* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`: over an affine open
  $`U`, the relative Grassmannian is $`G(k, \Gamma(E, U))` over $`\operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.iSup_opensRange_grassmannianι_eq_top`: the parts over
  the affine opens cover the relative Grassmannian.
* {forward}`AlgebraicGeometry.Scheme.Hom.grassmannian_hom_ext_of_affinePairs`: for
  $`f : Y \longrightarrow X`, it suffices to test equality on the parts over affine opens of $`Y`
  mapping into affine opens of $`X`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannian_hom_ext`: morphisms out of the relative
  Grassmannian are determined by their restrictions to the parts over the affine opens.
* {forward}`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianι_top`: over an affine scheme $`X`,
  the part over $`\top` is the whole relative Grassmannian.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
* [The Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH), for relative
  gluing.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules)

variable [E.IsQuasicoherent] (k : ℕ)

/-- The Grassmannian $`G(k, \Gamma(E, U))` of the sections of {lean}`E` over an affine open
{lean}`U`, a scheme over {lean}`Spec Γ(X, U)`. -/
noncomputable abbrev grassmannianChart (U : X.affineOpens) : Scheme.{u} :=
  Module.Grassmannian.scheme Γ(X, U.val) Γ(E, U.val) k

variable {E} in
-- For affine opens `V ≤ U`, restriction of sections is a base change along restriction of
-- functions.
private lemma isBaseChange_restriction {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    IsBaseChange Γ(X, V.val) (E.sectionsRestrictionLinearMap h fun _ ↦ rfl) :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h _

/-- For affine opens $`V \le U`, the morphism
$`G(k, \Gamma(E, V)) \longrightarrow G(k, \Gamma(E, U))` over the restriction
{lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`: $`\Gamma(E, V)` is the base change of $`\Gamma(E, U)` along
restriction of functions, and this is {name}`IsBaseChange.grassmannianSchemeHom` for that base
change. It identifies $`G(k, \Gamma(E, V))` with the part of $`G(k, \Gamma(E, U))` over {lean}`V`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianChartMap`). -/
noncomputable def grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChart E k V ⟶ grassmannianChart E k U :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  (isBaseChange_restriction h).grassmannianSchemeHom k

/-- {name}`grassmannianChartMap` is {name}`IsBaseChange.grassmannianSchemeHom` for the base change
of sections along restriction of functions
({name}`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so
{name}`IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom` computes it on points. -/
theorem grassmannianChartMap_eq {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    grassmannianChartMap E k h =
      (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianSchemeHom k :=
  (rfl)

/-- {name}`grassmannianChartMap` lies over the restriction {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_toSpec {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k =
      Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k ≫
        Spec.map (X.presheaf.map (homOfLE h).op) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [grassmannianChartMap_eq, IsBaseChange.grassmannianSchemeHom_toSpec,
    algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]

/-- *The Grassmannian over a smaller affine open.* For affine opens $`V \le U`, the Grassmannian
$`G(k, \Gamma(E, V))` is the fibre product
$`\operatorname{Spec} \Gamma(X, V) \times_{\operatorname{Spec} \Gamma(X, U)} G(k, \Gamma(E, U))`,
with projections {name}`grassmannianChartMap` and the structure morphism. -/
theorem isPullback_grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsPullback (grassmannianChartMap E k h) (Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k)
      (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k)
      (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hres : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) Γ(X, V.val))) =
      Spec.map (X.presheaf.map (homOfLE h).op) := by
    rw [algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]
  rw [grassmannianChartMap_eq, ← hres]
  exact IsBaseChange.isPullback_grassmannianSchemeHom _ k

/-- For affine opens $`V \le U`, the comparison morphism
$`G(k, \Gamma(E, V)) \longrightarrow G(k, \Gamma(E, U))` is an open immersion, as the base change of
the open immersion {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
instance isOpenImmersion_grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsOpenImmersion (grassmannianChartMap E k h) :=
  haveI := U.property.isOpenImmersion_SpecMap_presheaf_map V.property (homOfLE h).op
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_grassmannianChartMap E k h).flip inferInstance

/-- *The comparison morphisms compose.* For affine opens $`W \le V \le U`, the morphisms
$`G(k, \Gamma(E, W)) \longrightarrow G(k, \Gamma(E, V)) \longrightarrow G(k, \Gamma(E, U))` compose
to the morphism for $`W \le U`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_comp {U V W : X.affineOpens} (hWV : W.val ≤ V.val)
    (hVU : V.val ≤ U.val) :
    grassmannianChartMap E k hWV ≫ grassmannianChartMap E k hVU =
      grassmannianChartMap E k (hWV.trans hVU) := by
  let _ := restrictionAlgebra hVU
  let _ := restrictionAlgebra hWV
  let _ := restrictionAlgebra (hWV.trans hVU)
  let _ := restrictionModule E hVU
  let _ := restrictionModule E hWV
  let _ := restrictionModule E (hWV.trans hVU)
  have _ := isScalarTower_restriction E hVU
  have _ := isScalarTower_restriction E hWV
  have _ := isScalarTower_restriction E (hWV.trans hVU)
  -- restriction of functions from `U` to `W` factors through `V`
  have hres (r : Γ(X, U.val)) :
      X.presheaf.map (homOfLE hWV).op (X.presheaf.map (homOfLE hVU).op r) =
        X.presheaf.map (homOfLE (hWV.trans hVU)).op r := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) Γ(X, W.val) := .of_algebraMap_eq fun r ↦ by
    rw [algebraMap_restrictionAlgebra hVU, algebraMap_restrictionAlgebra hWV,
      algebraMap_restrictionAlgebra (hWV.trans hVU), hres]
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) Γ(E, W.val) := .of_algebraMap_smul fun r m ↦ by
    rw [smul_restrictionModule E hWV, smul_restrictionModule E (hWV.trans hVU),
      algebraMap_restrictionAlgebra hVU, hres]
  have hf := isBaseChange_restriction (E := E) hVU
  have hg := isBaseChange_restriction (E := E) hWV
  rw [grassmannianChartMap_eq, grassmannianChartMap_eq, grassmannianChartMap_eq,
    IsBaseChange.grassmannianSchemeHom_comp hf hg]
  refine IsBaseChange.grassmannianSchemeHom_congr _ k _ (LinearMap.ext fun s ↦ ?_)
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
    sectionsRestrictionLinearMap_apply]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- For an affine open {lean}`U`, the comparison morphism of $`G(k, \Gamma(E, U))` with itself is
the identity. -/
@[simp]
theorem grassmannianChartMap_self (U : X.affineOpens) :
    grassmannianChartMap E k (le_refl U.val) = 𝟙 _ := by
  -- the morphism is an idempotent isomorphism, as the base change of the identity
  have : IsIso (Spec.map (X.presheaf.map (homOfLE (le_refl U.val)).op)) := by
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  have := (isPullback_grassmannianChartMap E k (le_refl U.val)).isIso_fst_of_isIso
  rw [← cancel_mono (grassmannianChartMap E k (le_refl U.val)), grassmannianChartMap_comp,
    Category.id_comp]

/-- The Grassmannians $`G(k, \Gamma(E, U))` of the sections of {lean}`E` over the affine opens $`U`
of {lean}`X`, as a functor on the directed cover of {lean}`X` by its affine opens. -/
noncomputable def grassmannianFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := grassmannianChart E k U
  map h := grassmannianChartMap E k (leOfHom h)
  map_id U := grassmannianChartMap_self E k U
  map_comp h h' := (grassmannianChartMap_comp E k (leOfHom h) (leOfHom h')).symm

/-- The value of {name}`grassmannianFunctor` at an affine open {lean}`U` is $`G(k, \Gamma(E, U))`.
-/
theorem grassmannianFunctor_obj (U : X.directedAffineCover.I₀) :
    (grassmannianFunctor E k).obj U = grassmannianChart E k U :=
  (rfl)

/-- The value of {name}`grassmannianFunctor` on $`V \le U` is {name}`grassmannianChartMap`, up to
the identification {name}`grassmannianFunctor_obj` of its values. -/
theorem grassmannianFunctor_map {U V : X.directedAffineCover.I₀} (h : U ⟶ V) :
    (grassmannianFunctor E k).map h = eqToHom (grassmannianFunctor_obj E k U) ≫
      grassmannianChartMap E k (leOfHom h) ≫ eqToHom (grassmannianFunctor_obj E k V).symm := by
  -- by definition `grassmannianFunctor` sends `h` to `grassmannianChartMap`, and the two
  -- `eqToHom` are identities because `grassmannianFunctor_obj` holds by definition
  change grassmannianChartMap E k (leOfHom h) = 𝟙 _ ≫ grassmannianChartMap E k (leOfHom h) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

-- The naturality square of the structure morphisms `G(k, Γ(E, U)) ⟶ U`.
private lemma grassmannianChartMap_toSpec_isoSpec_inv {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫
        U.property.isoSpec.inv =
      (Module.Grassmannian.toSpec Γ(X, V.val) Γ(E, V.val) k ≫ V.property.isoSpec.inv) ≫
        X.homOfLE h := by
  rw [grassmannianChartMap_toSpec_assoc,
    IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv U.property V.property h, Category.assoc]

-- The relative gluing datum of the Grassmannian: the Grassmannians `G(k, Γ(E, U))` over the
-- affine opens `U ≅ Spec Γ(X, U)` of `X`, with the comparison morphisms for `V ≤ U`, which identify
-- `G(k, Γ(E, V))` with the part of `G(k, Γ(E, U))` over `V`.
private noncomputable def grassmannianGluingData : X.directedAffineCover.RelativeGluingData where
  functor := grassmannianFunctor E k
  natTrans :=
    { app (U : X.affineOpens) :=
        Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.isoSpec.inv
      naturality _ _ h := grassmannianChartMap_toSpec_isoSpec_inv E k (leOfHom h) }
  equifibered V U h :=
    (isPullback_grassmannianChartMap E k (leOfHom h)).paste_vert
      (IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv U.property V.property (leOfHom h))

/-- The *relative Grassmannian* of a quasi-coherent $`\mathcal{O}_X`-module {lean}`E`: the scheme
over {lean}`X` glued from the Grassmannians $`G(k, \Gamma(E, U))` over the affine opens
$`U \cong \operatorname{Spec} \Gamma(X, U)` of {lean}`X`. Its part over an affine open $`U` is
$`G(k, \Gamma(E, U))`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`). -/
noncomputable def grassmannian : Scheme.{u} :=
  (grassmannianGluingData E k).glued

/-- The structure morphism of the relative Grassmannian to {lean}`X`. -/
noncomputable def grassmannianToBase : grassmannian E k ⟶ X :=
  (grassmannianGluingData E k).toBase

/-- The inclusion of the Grassmannian $`G(k, \Gamma(E, U))` of the sections over an affine open
{lean}`U` into the relative Grassmannian, as the part over {lean}`U`. -/
noncomputable def grassmannianι (U : X.affineOpens) :
    grassmannianChart E k U ⟶ grassmannian E k :=
  colimit.ι (grassmannianGluingData E k).functor U

/-- On the part over an affine open {lean}`U`, the structure morphism of the relative Grassmannian
is the structure morphism of $`G(k, \Gamma(E, U))` followed by
$`\operatorname{Spec} \Gamma(X, U) \cong U \longrightarrow X`. -/
@[reassoc (attr := simp)]
theorem grassmannianι_toBase (U : X.affineOpens) :
    grassmannianι E k U ≫ grassmannianToBase E k =
      Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.fromSpec := by
  exact ((grassmannianGluingData E k).ι_toBase U).trans (Category.assoc _ _ _)

/-- For affine opens $`V \le U`, the inclusion of the part over {lean}`V` factors through the
inclusion of the part over {lean}`U`. -/
@[reassoc (attr := simp)]
theorem grassmannianChartMap_grassmannianι {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ grassmannianι E k U = grassmannianι E k V :=
  colimit.w (grassmannianGluingData E k).functor (homOfLE h)

/-- The relative Grassmannian as the colimit of the Grassmannians $`G(k, \Gamma(E, U))` over the
affine opens $`U` of {lean}`X`: the colimit cocone of {name}`grassmannianFunctor`, with vertex
{lean}`grassmannian E k` ({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianCocone_pt`) and
legs {lean}`fun U => grassmannianι E k U`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianCocone_ι_app`).
-/
noncomputable def grassmannianCocone : Cocone (grassmannianFunctor E k) :=
  colimit.cocone (grassmannianGluingData E k).functor

/-- {name}`grassmannianCocone` is a colimit cocone: morphisms out of the relative Grassmannian are
determined by, and can be assembled from, compatible morphisms out of the $`G(k, \Gamma(E, U))`. -/
noncomputable def isColimitGrassmannianCocone : IsColimit (grassmannianCocone E k) :=
  colimit.isColimit (grassmannianGluingData E k).functor

/-- The vertex of {name}`grassmannianCocone` is the relative Grassmannian. -/
theorem grassmannianCocone_pt : (grassmannianCocone E k).pt = grassmannian E k :=
  (rfl)

/-- The legs of {name}`grassmannianCocone` are the inclusions {name}`grassmannianι`, up to the
identifications {name}`grassmannianFunctor_obj` and {name}`grassmannianCocone_pt`. -/
theorem grassmannianCocone_ι_app (U : X.directedAffineCover.I₀) :
    (grassmannianCocone E k).ι.app U = eqToHom (grassmannianFunctor_obj E k U) ≫
      grassmannianι E k U ≫ eqToHom (grassmannianCocone_pt E k).symm := by
  -- by definition the legs of the colimit cocone are the inclusions `grassmannianι`, and the two
  -- `eqToHom` are identities because both identifications hold by definition
  change grassmannianι E k U = 𝟙 _ ≫ grassmannianι E k U ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

variable {E k} in
/-- Two morphisms out of the relative Grassmannian agree as soon as they agree on the parts over
all affine opens. -/
theorem grassmannian_hom_ext {Y : Scheme.{u}} {f g : grassmannian E k ⟶ Y}
    (h : ∀ U : X.affineOpens, grassmannianι E k U ≫ f = grassmannianι E k U ≫ g) :
    f = g := by
  have := (isColimitGrassmannianCocone E k).hom_ext
    (f := eqToHom (grassmannianCocone_pt E k) ≫ f)
    (f' := eqToHom (grassmannianCocone_pt E k) ≫ g)
    fun U ↦ by simp [grassmannianCocone_ι_app, h U]
  rwa [cancel_epi] at this

/-- *The relative Grassmannian over an affine open.* For an affine open {lean}`U` of {lean}`X`, the
part of the relative Grassmannian over {lean}`U` is $`G(k, \Gamma(E, U))`: the square formed by the
inclusion of $`U \cong \operatorname{Spec} \Gamma(X, U)` and the structure morphisms is a pullback
square. -/
theorem isPullback_grassmannianι (U : X.affineOpens) :
    IsPullback (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k ≫ U.property.isoSpec.inv)
      (grassmannianι E k U) U.val.ι (grassmannianToBase E k) :=
  (grassmannianGluingData E k).isPullback_natTrans_ι_toBase U

/-- The inclusion {lean}`grassmannianι E k U` of the part of the relative Grassmannian over an
affine open {lean}`U` is an open immersion, as the base change of the open immersion
$`U \longrightarrow X`. -/
instance isOpenImmersion_grassmannianι (U : X.affineOpens) :
    IsOpenImmersion (grassmannianι E k U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_grassmannianι E k U)
    inferInstance

/-- The parts of the relative Grassmannian over the affine opens cover it. -/
theorem iSup_opensRange_grassmannianι_eq_top :
    ⨆ U : X.affineOpens, (grassmannianι E k U).opensRange = ⊤ :=
  (grassmannianGluingData E k).cover.iSup_opensRange

/-- The open cover of the relative Grassmannian by the Grassmannians $`G(k, \Gamma(E, U))` of the
sections over the affine opens $`U` of {lean}`X`, with members
{forward_lean}`grassmannianChart E k U`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_X`), inclusions
{lean}`fun U => grassmannianι E k U`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_f`), and transition maps
{name}`grassmannianChartMap`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianOpenCover_trans`). Data on the relative
Grassmannian, such as ideal sheaves, can be glued along it. -/
@[expose] noncomputable def grassmannianOpenCover : (grassmannian E k).OpenCover where
  I₀ := X.directedAffineCover.I₀
  X := grassmannianChart E k
  f := grassmannianι E k
  -- `I₀`, `X` and `f` are spelled out so that they compute for consumers; the covering property
  -- is that of Mathlib's cover of the glued scheme, read off the private gluing datum by a proof
  -- term, which is elaborated privately
  mem₀ := by exact (grassmannianGluingData E k).cover.mem₀

instance : Category (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Category X.directedAffineCover.I₀)

instance : Quiver.IsThin (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Quiver.IsThin X.directedAffineCover.I₀)

instance : Small.{u} (grassmannianOpenCover E k).I₀ :=
  inferInstanceAs (Small.{u} X.affineOpens)

noncomputable instance : (grassmannianOpenCover E k).LocallyDirected where
  trans h := grassmannianChartMap E k (leOfHom h)
  trans_id U := grassmannianChartMap_self E k U
  trans_comp h h' := (grassmannianChartMap_comp E k (leOfHom h) (leOfHom h')).symm
  w h := grassmannianChartMap_grassmannianι E k (leOfHom h)
  -- local directedness is that of Mathlib's cover of the glued scheme
  directed := by exact (grassmannianGluingData E k).cover.exists_lift_trans_eq
  property_trans h := isOpenImmersion_grassmannianChartMap E k (leOfHom h)

/-- The member of {name}`grassmannianOpenCover` at an affine open {lean}`U` is
$`G(k, \Gamma(E, U))`. -/
theorem grassmannianOpenCover_X (U : X.affineOpens) :
    (grassmannianOpenCover E k).X U = grassmannianChart E k U :=
  (rfl)

/-- The inclusion of the member of {name}`grassmannianOpenCover` at an affine open {lean}`U` is
{lean}`grassmannianι E k U`. -/
@[simp]
theorem grassmannianOpenCover_f (U : X.affineOpens) :
    (grassmannianOpenCover E k).f U = grassmannianι E k U :=
  (rfl)

/-- The transition map of {name}`grassmannianOpenCover` for affine opens $`V \le U` is
{name}`grassmannianChartMap`. -/
@[simp]
theorem grassmannianOpenCover_trans {U V : X.affineOpens} (h : V ⟶ U) :
    (grassmannianOpenCover E k).trans h = grassmannianChartMap E k (leOfHom h) :=
  (rfl)

/-- *The relative Grassmannian over an affine open*, with base {lean}`Spec Γ(X, U)`: the square
formed by {lean}`Spec Γ(X, U) ⟶ X` and the structure morphisms is a pullback square. -/
theorem isPullback_grassmannianι_fromSpec (U : X.affineOpens) :
    IsPullback (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k) (grassmannianι E k U)
      U.property.fromSpec (grassmannianToBase E k) :=
  (isPullback_grassmannianι E k U).of_iso (Iso.refl _) U.property.isoSpec (Iso.refl _) (Iso.refl _)
    (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (IsAffineOpen.isoSpec_hom_fromSpec _).symm)
    (by simp)

/-- Over an affine scheme {lean}`X`, the part of the relative Grassmannian over the affine open
$`\top` is all of it, because {lean}`Spec Γ(X, ⊤) ⟶ X` is an isomorphism. -/
instance isIso_grassmannianι_top [IsAffine X] :
    IsIso (grassmannianι E k ⟨⊤, isAffineOpen_top X⟩) := by
  have : IsIso (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  exact (isPullback_grassmannianι_fromSpec E k ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- For a morphism $`f : Y \longrightarrow X`, two maps out of the relative Grassmannian over
{lean}`Y` agree if they agree on the charts over affine opens $`V` contained in the preimage of some
affine open $`U` of {lean}`X`. -/
theorem grassmannian_hom_ext_of_affinePairs {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Y.Modules} [F.IsQuasicoherent] {d : ℕ}
    {Z : Scheme.{u}} {a b : F.grassmannian d ⟶ Z}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      F.grassmannianι d V ≫ a = F.grassmannianι d V ≫ b) : a = b :=
  (Modules.grassmannianGluingData F d).hom_ext_of_affinePairs f h

end AlgebraicGeometry.Scheme.Hom
