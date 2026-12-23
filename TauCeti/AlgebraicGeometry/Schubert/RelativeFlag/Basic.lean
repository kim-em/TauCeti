/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.BaseChange

import TauCeti.AlgebraicGeometry.Gluing.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag bundle of a quasi-coherent sheaf

Let $`E` be a quasi-coherent $`\mathcal{O}_X`-module on a scheme $`X` and
{forward_lean}`(q : Fin n → ℕ)` a list of quotient ranks. This file glues the flag schemes
{name}`TauCeti.AlgebraicGeometry.flagScheme` of the $`\Gamma(X, U)`-modules $`\Gamma(E, U)` with
ranks $`q` over $`\operatorname{Spec} \Gamma(X, U)`, for $`U` ranging over the affine opens of $`X`,
into the *flag bundle*
{forward}`AlgebraicGeometry.Scheme.Modules.flagBundle` of $`E` and $`q`, a scheme over $`X` whose
part over each affine open $`U` is the flag scheme of $`\Gamma(E, U)`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`). As for the flag
scheme of a module, $`q(i)` is the rank of the $`i`th quotient and the kernels increase with $`i`;
for $`E` finite locally free of rank $`N`, the kernels have ranks $`N - q(i)`. The construction
applies to every quasi-coherent $`E`. The universal flag over the flag bundle and its universal
property over arbitrary $`X`-schemes, by which EGA I 9.9 defines the flag bundle, are not treated
here.

The construction is that of the relative Grassmannian
{name}`AlgebraicGeometry.Scheme.Modules.grassmannian`. For affine opens $`V \le U`, restriction of
sections exhibits $`\Gamma(E, V)` as the base change of $`\Gamma(E, U)` along
$`\Gamma(X, U) \to \Gamma(X, V)`, so the flag scheme of $`\Gamma(E, V)` is the fibre product of
$`\operatorname{Spec} \Gamma(X, V)` with the flag scheme of $`\Gamma(E, U)` over
$`\operatorname{Spec} \Gamma(X, U)` ({name}`IsBaseChange.isPullback_flagSchemeHom`). These
comparison morphisms {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleChartMap` compose, so they
form a relative gluing datum over the directed cover of $`X` by all of its affine opens, and no
choice of cover or of trivialisations enters the construction. Over an affine scheme $`X` the flag
bundle is the flag scheme of $`\Gamma(E, \top)`
({forward}`AlgebraicGeometry.Scheme.Modules.isIso_flagBundleι_top`).

On each affine open, the projections of the flag scheme to the Grassmannians of its steps commute
with the comparison morphisms. They glue to the projections
{forward}`AlgebraicGeometry.Scheme.Modules.flagBundleπ` of the flag bundle to the relative
Grassmannians. For the empty list of ranks the flag bundle is $`X`, and for a single rank it is the
relative Grassmannian.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Modules.flagBundleChart E q U`: the flag scheme of
  $`\Gamma(E, U)` with quotient ranks $`q`, for an affine open $`U`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleChartMap` of $`E`, $`q` and $`h : V \le U`:
  for affine opens $`V \le U`, the morphism from the flag scheme of $`\Gamma(E, V)` to that of
  $`\Gamma(E, U)` over
  $`\operatorname{Spec} \Gamma(X, V) \longrightarrow \operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundle` of $`E` and $`q`: the flag bundle.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleToBase` of $`E` and $`q`: its structure
  morphism to $`X`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleι` of $`E`, $`q` and $`U`: the inclusion of
  the flag scheme of $`\Gamma(E, U)` as the part over the affine open $`U`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover` of $`E` and $`q`: the open cover
  by these parts, locally directed along
  {forward (full := AlgebraicGeometry.Scheme.Modules.flagBundleChartMap)}`flagBundleChartMap`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleπ` of $`E`, $`q` and $`i`: the projection to
  the relative Grassmannian $`\operatorname{grassmannian}(E, q(i))` of the $`i`th step.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleChartMap`: for affine opens
  $`V \le U`, the flag scheme of $`\Gamma(E, V)` is the part of the flag scheme of $`\Gamma(E, U)`
  over $`V`.
* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`: over an affine open
  $`U`, the flag bundle is the flag scheme of $`\Gamma(E, U)` over
  $`\operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleToBase_preimage`: the preimage of an affine
  open is the image of its chart.
* {forward}`AlgebraicGeometry.Scheme.Modules.isIso_flagBundleι_top`: over an affine scheme the part
  over $`\top` is the whole flag bundle.
* {forward}`AlgebraicGeometry.Scheme.Hom.flagBundle_hom_ext_of_affinePairs`: for
  $`f : Y \longrightarrow X`, it suffices to test equality on the parts over affine opens of $`Y`
  mapping into affine opens of $`X`.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundle_hom_ext` and
  {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleι_glueMorphismsOfLocallyDirected`: morphisms
  out of the flag bundle are determined by, and glued from, their restrictions to the parts over the
  affine opens.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleToBase_iff`: a property local on the target
  holds for $`\operatorname{flagBundle}(E, q) \longrightarrow X` exactly when it holds over every
  affine open.
* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleToBase_iff`: a square with the
  structure morphism as its left side is Cartesian exactly when it is Cartesian over every affine
  open.
* {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleπ`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleπ` and
  {forward}`AlgebraicGeometry.Scheme.Modules.flagBundleπ_toBase`: over an affine open $`U`, the
  projection is that of the flag scheme of $`\Gamma(E, U)`, and the projections lie over $`X`.
* {forward}`AlgebraicGeometry.Scheme.Modules.isIso_flagBundleToBase_empty` and
  {forward}`AlgebraicGeometry.Scheme.Modules.isIso_flagBundleπ_singleton`: the flag bundle of the
  empty list is $`X`, and that of a single rank is the relative Grassmannian.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.9, for
  flag bundles.
* [The Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH), for relative
  gluing.

## Source

The construction is adapted from his relative flag construction in Richard Eager's unpublished Lean
formalization of Grassmannians. The affine pullback criterion adapts the descent step of his
pullback lemma for flags in the gap atlas and follows
{name (scope := "TauCeti.AlgebraicGeometry.Grassmannian.Relative.BaseChange")}`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom`
for the comparison of the charts over affine opens with the pullbacks.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n : ℕ} (q : Fin n → ℕ)

/-- The flag scheme of the sections of {lean}`E` over an affine open {lean}`U`, with quotient ranks
{lean}`q`: a scheme over {lean}`Spec Γ(X, U)`. -/
noncomputable abbrev flagBundleChart (U : X.affineOpens) : Scheme.{u} :=
  (flagScheme Γ(X, U.val) Γ(E, U.val) q).left

/-- For affine opens $`V \le U`, the morphism from the flag scheme of $`\Gamma(E, V)` to the flag
scheme of $`\Gamma(E, U)` over the restriction {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`: $`\Gamma(E, V)`
is the base change of $`\Gamma(E, U)` along restriction of functions, and this is
{name}`IsBaseChange.flagSchemeHom` for that base change. It identifies the flag scheme of
$`\Gamma(E, V)` with the part of the flag scheme of $`\Gamma(E, U)` over {lean}`V`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleChartMap`). -/
noncomputable def flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChart E q V ⟶ flagBundleChart E q U :=
  letI := restrictionAlgebra h
  letI := restrictionModule E h
  haveI := isScalarTower_restriction E h
  (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl).flagSchemeHom q

/-- {name}`flagBundleChartMap` is {name}`IsBaseChange.flagSchemeHom` for the base change of sections
along restriction of functions
({name}`AlgebraicGeometry.Scheme.Modules.isBaseChange_sectionsRestrictionLinearMap`), so the lemmas
about {name}`IsBaseChange.flagSchemeHom` compute it. -/
theorem flagBundleChartMap_eq {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    flagBundleChartMap E q h =
      (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).flagSchemeHom q :=
  (rfl)

/-- *The flag scheme over a smaller affine open.* For affine opens $`V \le U`, the flag scheme of
$`\Gamma(E, V)` is the fibre product of {lean}`Spec Γ(X, V)` with the flag scheme of $`\Gamma(E, U)`
over {lean}`Spec Γ(X, U)`, with projections {name}`flagBundleChartMap` and the structure morphism.
-/
theorem isPullback_flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsPullback (flagBundleChartMap E q h) (flagScheme Γ(X, V.val) Γ(E, V.val) q).hom
      (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom (Spec.map (X.presheaf.map (homOfLE h).op)) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  have hres : Spec.algebraMap Γ(X, U.val) Γ(X, V.val) =
      Spec.map (X.presheaf.map (homOfLE h).op) := by
    rw [Spec.algebraMap, algebraMap_restrictionAlgebra, CommRingCat.ofHom_hom]
  rw [flagBundleChartMap_eq, ← hres]
  exact IsBaseChange.isPullback_flagSchemeHom _ q

/-- {name}`flagBundleChartMap` lies over the restriction {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_toSpec {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom =
      (flagScheme Γ(X, V.val) Γ(E, V.val) q).hom ≫ Spec.map (X.presheaf.map (homOfLE h).op) :=
  (isPullback_flagBundleChartMap E q h).w

/-- On the {lean}`i`th step, {name}`flagBundleChartMap` is the comparison morphism
{name}`grassmannianChartMap` of the Grassmannians of the sections. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_flagSchemeπ {U V : X.affineOpens} (h : V.val ≤ U.val) (i : Fin n) :
    flagBundleChartMap E q h ≫ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i =
      flagSchemeπ Γ(X, V.val) Γ(E, V.val) q i ≫ grassmannianChartMap E (q i) h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [flagBundleChartMap_eq, grassmannianChartMap_eq, IsBaseChange.flagSchemeHom_π]

/-- For affine opens $`V \le U`, {name}`flagBundleChartMap` is an open immersion, as the base change
of the open immersion {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
instance isOpenImmersion_flagBundleChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    IsOpenImmersion (flagBundleChartMap E q h) :=
  haveI := U.property.isOpenImmersion_SpecMap_presheaf_map V.property (homOfLE h).op
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_flagBundleChartMap E q h).flip inferInstance

/-- *The comparison morphisms compose.* For affine opens $`W \le V \le U`, the comparison morphisms
for $`W \le V` and $`V \le U` compose to the comparison morphism for $`W \le U`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_comp {U V W : X.affineOpens} (hWV : W.val ≤ V.val)
    (hVU : V.val ≤ U.val) :
    flagBundleChartMap E q hWV ≫ flagBundleChartMap E q hVU =
      flagBundleChartMap E q (hWV.trans hVU) := by
  apply flagScheme_hom_ext
  · rw [Category.assoc, flagBundleChartMap_toSpec, flagBundleChartMap_toSpec_assoc,
      flagBundleChartMap_toSpec, ← Spec.map_comp, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · intro i
    rw [Category.assoc, flagBundleChartMap_flagSchemeπ, flagBundleChartMap_flagSchemeπ_assoc,
      grassmannianChartMap_comp, flagBundleChartMap_flagSchemeπ]

/-- For an affine open {lean}`U`, the comparison morphism of the flag scheme of $`\Gamma(E, U)` with
itself is the identity. -/
@[simp]
theorem flagBundleChartMap_self (U : X.affineOpens) :
    flagBundleChartMap E q (le_refl U.val) = 𝟙 _ :=
  (cancel_mono_id (flagBundleChartMap E q (le_refl U.val))).mp
    (flagBundleChartMap_comp E q (le_refl U.val) (le_refl U.val))

-- Over a transition of the directed affine cover, the chart over the smaller open is the
-- pullback of the chart over the larger open.
private lemma isPullback_flagBundleChartMap_isoSpec_inv {U V : X.affineOpens} (h : V ⟶ U) :
    IsPullback (flagBundleChartMap E q (leOfHom h))
      ((flagScheme Γ(X, V.val) Γ(E, V.val) q).hom ≫ V.property.isoSpec.inv)
      ((flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv)
      (X.directedAffineCover.functorOfLocallyDirected.map h) := by
  have hmap : X.directedAffineCover.functorOfLocallyDirected.map h = X.homOfLE (leOfHom h) := by
    refine (Scheme.Cover.functorOfLocallyDirected_map X.directedAffineCover h).trans ?_
    exact (congrArg (fun f : V ⟶ U ↦ X.directedAffineCover.trans f) (homOfLE_leOfHom h)).symm.trans
      (Scheme.directedAffineCover_trans (leOfHom h))
  rw [hmap]
  exact (isPullback_flagBundleChartMap E q (leOfHom h)).paste_vert
    (IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv U.property V.property (leOfHom h))

-- The relative gluing datum of the flag bundle: the flag schemes of the sections over the affine
-- opens `U ≅ Spec Γ(X, U)` of `X`, with the comparison morphisms for `V ≤ U`, which identify the
-- flag scheme of `Γ(E, V)` with the part of the flag scheme of `Γ(E, U)` over `V`.
private noncomputable def flagBundleGluingData : X.directedAffineCover.RelativeGluingData where
  functor :=
    { obj U := flagBundleChart E q U
      map h := flagBundleChartMap E q (leOfHom h)
      map_id U := flagBundleChartMap_self E q U
      map_comp h h' := (flagBundleChartMap_comp E q (leOfHom h) (leOfHom h')).symm }
  natTrans :=
    { app (U : X.affineOpens) :=
        (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv
      naturality _ _ h := (isPullback_flagBundleChartMap_isoSpec_inv E q h).w }
  equifibered _ _ h := isPullback_flagBundleChartMap_isoSpec_inv E q h

/-- The *flag bundle* of a quasi-coherent $`\mathcal{O}_X`-module {lean}`E` with quotient ranks
{lean}`q`: the scheme over {lean}`X` glued from the flag schemes of the sections $`\Gamma(E, U)`
over the affine opens $`U \cong \operatorname{Spec} \Gamma(X, U)` of {lean}`X`. Its part over an
affine open $`U` is the flag scheme of $`\Gamma(E, U)`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_flagBundleι_fromSpec`). -/
noncomputable def flagBundle : Scheme.{u} :=
  (flagBundleGluingData E q).glued

/-- The structure morphism of the flag bundle to {lean}`X`. -/
noncomputable def flagBundleToBase : flagBundle E q ⟶ X :=
  (flagBundleGluingData E q).toBase

/-- The inclusion of the flag scheme of the sections over an affine open {lean}`U` into the flag
bundle, as the part over {lean}`U`. -/
noncomputable def flagBundleι (U : X.affineOpens) : flagBundleChart E q U ⟶ flagBundle E q :=
  colimit.ι (flagBundleGluingData E q).functor U

/-- For affine opens $`V \le U`, the inclusion of the part over {lean}`V` factors through the
inclusion of the part over {lean}`U`. -/
@[reassoc (attr := simp)]
theorem flagBundleChartMap_flagBundleι {U V : X.affineOpens} (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ flagBundleι E q U = flagBundleι E q V :=
  colimit.w (flagBundleGluingData E q).functor (homOfLE h)

/-- *The flag bundle over an affine open.* For an affine open {lean}`U` of {lean}`X`, the part of
the flag bundle over {lean}`U` is the flag scheme of $`\Gamma(E, U)`: the square formed by the
inclusion of $`U \cong \operatorname{Spec} \Gamma(X, U)` and the structure morphisms is a pullback
square. -/
theorem isPullback_flagBundleι (U : X.affineOpens) :
    IsPullback ((flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.isoSpec.inv)
      (flagBundleι E q U) U.val.ι (flagBundleToBase E q) :=
  (flagBundleGluingData E q).isPullback_natTrans_ι_toBase U

/-- The inclusion {lean}`flagBundleι E q U` of the part of the flag bundle over an affine open
{lean}`U` is an open immersion, as the base change of the open immersion $`U \longrightarrow X`. -/
instance isOpenImmersion_flagBundleι (U : X.affineOpens) :
    IsOpenImmersion (flagBundleι E q U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_flagBundleι E q U)
    inferInstance

/-- *The flag bundle over an affine open*, with base {lean}`Spec Γ(X, U)`: the square formed by
{lean}`Spec Γ(X, U) ⟶ X` and the structure morphisms is a pullback square. -/
theorem isPullback_flagBundleι_fromSpec (U : X.affineOpens) :
    IsPullback (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom (flagBundleι E q U) U.property.fromSpec
      (flagBundleToBase E q) :=
  (isPullback_flagBundleι E q U).of_iso (Iso.refl _) U.property.isoSpec (Iso.refl _) (Iso.refl _)
    (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id]; exact (IsAffineOpen.isoSpec_hom_fromSpec _).symm)
    (by simp)

/-- On the part over an affine open {lean}`U`, the structure morphism of the flag bundle is the
structure morphism of the flag scheme of $`\Gamma(E, U)` followed by {lean}`Spec Γ(X, U) ⟶ X`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_toBase (U : X.affineOpens) :
    flagBundleι E q U ≫ flagBundleToBase E q =
      (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom ≫ U.property.fromSpec :=
  (isPullback_flagBundleι_fromSpec E q U).w.symm

/-- The preimage of an affine open under the structure morphism is the image of the
corresponding chart. -/
theorem flagBundleToBase_preimage (U : X.affineOpens) :
    flagBundleToBase E q ⁻¹ᵁ U.val = (flagBundleι E q U).opensRange := by
  rw [← U.val.opensRange_ι, Scheme.preimage_opensRange_of_isPullback (isPullback_flagBundleι E q U)]

/-- Over an affine scheme {lean}`X`, the part of the flag bundle over the affine open $`\top` is all
of it, because {lean}`Spec Γ(X, ⊤) ⟶ X` is an isomorphism. -/
instance isIso_flagBundleι_top [IsAffine X] :
    IsIso (flagBundleι E q ⟨⊤, isAffineOpen_top X⟩) := by
  have : IsIso (isAffineOpen_top X).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  exact (isPullback_flagBundleι_fromSpec E q ⟨⊤, isAffineOpen_top X⟩).isIso_snd_of_isIso

/-- The open cover of the flag bundle by the flag schemes of the sections over the affine opens $`U`
of {lean}`X`, with members {forward_lean}`flagBundleChart E q U`
({forward}`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_X`), inclusions
{lean}`flagBundleι E q`
({forward}`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_f`) and transition maps
{name}`flagBundleChartMap` ({forward}`AlgebraicGeometry.Scheme.Modules.flagBundleOpenCover_trans`).
Morphisms out of the flag bundle are glued along it with
{name}`AlgebraicGeometry.Scheme.OpenCover.glueMorphismsOfLocallyDirected`
({forward}`AlgebraicGeometry.Scheme.Modules.flagBundleι_glueMorphismsOfLocallyDirected`). The
equality {lean}`⨆ U : X.affineOpens, (flagBundleι E q U).opensRange = ⊤` is
{lean}`(flagBundleOpenCover E q).iSup_opensRange`. -/
@[expose] noncomputable def flagBundleOpenCover : (flagBundle E q).OpenCover where
  I₀ := X.directedAffineCover.I₀
  X := flagBundleChart E q
  f := flagBundleι E q
  -- `I₀`, `X` and `f` are spelled out so that they compute for consumers; the covering property
  -- is that of Mathlib's cover of the glued scheme, read off the private gluing datum by a proof
  -- term, which is elaborated privately
  mem₀ := by exact (flagBundleGluingData E q).cover.mem₀

instance : Category (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Category X.directedAffineCover.I₀)

instance : Quiver.IsThin (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Quiver.IsThin X.directedAffineCover.I₀)

instance : Small.{u} (flagBundleOpenCover E q).I₀ :=
  inferInstanceAs (Small.{u} X.affineOpens)

noncomputable instance : (flagBundleOpenCover E q).LocallyDirected where
  trans h := flagBundleChartMap E q (leOfHom h)
  trans_id U := flagBundleChartMap_self E q U
  trans_comp h h' := (flagBundleChartMap_comp E q (leOfHom h) (leOfHom h')).symm
  w h := flagBundleChartMap_flagBundleι E q (leOfHom h)
  -- local directedness is that of Mathlib's cover of the glued scheme
  directed := by exact (flagBundleGluingData E q).cover.exists_lift_trans_eq
  property_trans h := isOpenImmersion_flagBundleChartMap E q (leOfHom h)

/-- The member of {name}`flagBundleOpenCover` at an affine open {lean}`U` is the flag scheme of
$`\Gamma(E, U)`. -/
theorem flagBundleOpenCover_X (U : X.affineOpens) :
    (flagBundleOpenCover E q).X U = flagBundleChart E q U :=
  (rfl)

/-- The inclusion of the member of {name}`flagBundleOpenCover` at an affine open {lean}`U` is
{lean}`flagBundleι E q U`. -/
@[simp]
theorem flagBundleOpenCover_f (U : X.affineOpens) :
    (flagBundleOpenCover E q).f U = flagBundleι E q U :=
  (rfl)

/-- The transition map of {name}`flagBundleOpenCover` for affine opens $`V \le U` is
{name}`flagBundleChartMap`. -/
@[simp]
theorem flagBundleOpenCover_trans {U V : X.affineOpens} (h : V ⟶ U) :
    (flagBundleOpenCover E q).trans h = flagBundleChartMap E q (leOfHom h) :=
  (rfl)

/-- *Gluing morphisms out of the flag bundle.* Morphisms {lean}`g U` out of the flag schemes of the
sections over the affine opens {lean}`U` that are compatible with the comparison morphisms
{name}`flagBundleChartMap` glue along {name}`flagBundleOpenCover` to a morphism out of the flag
bundle, which restricts to {lean}`g U` on the part over {lean}`U`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_glueMorphismsOfLocallyDirected {Y : Scheme.{u}}
    (g : ∀ U : X.affineOpens, flagBundleChart E q U ⟶ Y)
    (h : ∀ {U V : X.affineOpens} (hVU : V.val ≤ U.val), flagBundleChartMap E q hVU ≫ g U = g V)
    (U : X.affineOpens) :
    flagBundleι E q U ≫
        (flagBundleOpenCover E q).glueMorphismsOfLocallyDirected g (fun hVU ↦ h (leOfHom hVU)) =
      g U :=
  -- the members, inclusions and transition maps of `flagBundleOpenCover` are `flagBundleChart`,
  -- `flagBundleι` and `flagBundleChartMap`, by the definition of `flagBundleOpenCover`
  (flagBundleOpenCover E q).map_glueMorphismsOfLocallyDirected g _ U

variable {E q} in
/-- Two morphisms out of the flag bundle agree as soon as they agree on the parts over all affine
opens. -/
theorem flagBundle_hom_ext {Y : Scheme.{u}} {f g : flagBundle E q ⟶ Y}
    (h : ∀ U : X.affineOpens, flagBundleι E q U ≫ f = flagBundleι E q U ≫ g) : f = g :=
  -- the members of `flagBundleOpenCover` are included by `flagBundleι`, by the definition of
  -- `flagBundleOpenCover`
  (flagBundleOpenCover E q).hom_ext f g h

/-- *Locality on the base.* A property of morphisms local on the target holds for the structure
morphism {lean}`flagBundle E q ⟶ X` exactly when it holds for the structure morphisms of the flag
schemes of the sections over the affine opens $`U` of {lean}`X`. -/
theorem flagBundleToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P (flagBundleToBase E q) ↔
      ∀ U : X.affineOpens, P (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom := by
  refine ⟨fun h U ↦ ?_, fun h ↦ ?_⟩
  · have := U.property.isOpenImmersion_fromSpec
    exact IsZariskiLocalAtTarget.of_isPullback (isPullback_flagBundleι_fromSpec E q U).flip h
  -- `flagBundleToBase` is the structure morphism of the glued scheme, whose piece over `U` maps
  -- to `U` by the structure morphism of the flag scheme of `Γ(E, U)` followed by
  -- `Spec Γ(X, U) ≅ U`
  exact (flagBundleGluingData E q).toBase_mem P fun U ↦
    (P.cancel_right_of_respectsIso _ U.property.isoSpec.inv).mpr (h U)

variable {E q} in
/-- A square with the structure morphism of the flag bundle on the left is Cartesian if and only if
the corresponding square for the flag scheme of sections over every affine open is Cartesian. In
particular, this tests whether a flag bundle represents the pullback of a morphism {lean}`p` along a
family {lean}`f`. -/
theorem isPullback_flagBundleToBase_iff {Y Z : Scheme.{u}} {g : flagBundle E q ⟶ Y}
    {p : Y ⟶ Z} {f : X ⟶ Z} :
    IsPullback g (flagBundleToBase E q) p f ↔
      ∀ U : X.affineOpens, IsPullback (flagBundleι E q U ≫ g)
        (flagScheme Γ(X, U.val) Γ(E, U.val) q).hom p (U.property.fromSpec ≫ f) := by
  constructor
  · exact fun H U ↦ (isPullback_flagBundleι_fromSpec E q U).flip.paste_horiz H
  intro H
  let 𝒰 := AffineOpenCover.ofIsOpenCover _ (iSup_affineOpens_eq_top X) fun U ↦ U.property
  refine IsPullback.flip (Scheme.isPullback_of_openCover _ _ _ _ 𝒰.openCover fun U ↦ ?_)
  have hc := (isPullback_flagBundleι_fromSpec E q U).flip
  -- The cover uses the chosen pullback of the structure map along `Spec Γ(X, U) ⟶ X`.
  -- Identify it with the flag scheme of the sections using both projections.
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f, 𝒰, AffineOpenCover.openCover_f,
    AffineOpenCover.ofIsOpenCover_f]
  exact (H U).flip.of_iso hc.isoPullback (.refl _) (.refl _) (.refl _)
    ((Category.comp_id _).trans hc.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans (hc.isoPullback_hom_fst_assoc _).symm)
    (Category.id_comp _).symm (by simp)

/-- *The flag bundle of the empty list is the base.* For the empty list of ranks,
{lean}`flagBundle E q ⟶ X` is an isomorphism. -/
instance isIso_flagBundleToBase_empty (q : Fin 0 → ℕ) : IsIso (flagBundleToBase E q) :=
  (flagBundleToBase_iff E q (MorphismProperty.isomorphisms _)).mpr fun _ ↦
    (MorphismProperty.isomorphisms.iff _).mpr inferInstance

/-! ### Projections to the relative Grassmannians -/

-- On the flag schemes of the sections, the projections to the parts of the relative Grassmannian
-- of the `i`th step are compatible with the comparison morphisms.
private lemma flagBundleChartMap_flagSchemeπ_grassmannianι (i : Fin n) {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    flagBundleChartMap E q h ≫ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U =
      flagSchemeπ Γ(X, V.val) Γ(E, V.val) q i ≫ E.grassmannianι (q i) V := by
  rw [flagBundleChartMap_flagSchemeπ_assoc, grassmannianChartMap_grassmannianι]

/-- The projection of the flag bundle to the relative Grassmannian of its {lean}`i`th step. Over an
affine open $`U` it is the projection of the flag scheme of $`\Gamma(E, U)` to the Grassmannian of
$`\Gamma(E, U)` of quotients of rank {lean}`q i`
({forward}`AlgebraicGeometry.Scheme.Modules.flagBundleι_flagBundleπ`).
-/
noncomputable def flagBundleπ (i : Fin n) : flagBundle E q ⟶ E.grassmannian (q i) :=
  (flagBundleOpenCover E q).glueMorphismsOfLocallyDirected
    (fun U : X.affineOpens ↦ flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U)
    fun h ↦ flagBundleChartMap_flagSchemeπ_grassmannianι E q i (leOfHom h)

/-- Over an affine open {lean}`U`, the projection to the relative Grassmannian of the {lean}`i`th
step is the projection of the flag scheme of $`\Gamma(E, U)` to the Grassmannian of $`\Gamma(E, U)`.
-/
@[reassoc (attr := simp)]
theorem flagBundleι_flagBundleπ (U : X.affineOpens) (i : Fin n) :
    flagBundleι E q U ≫ flagBundleπ E q i =
      flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i ≫ E.grassmannianι (q i) U :=
  flagBundleι_glueMorphismsOfLocallyDirected E q _
    (flagBundleChartMap_flagSchemeπ_grassmannianι E q i) U

/-- The projections to the relative Grassmannians lie over {lean}`X`. -/
@[reassoc (attr := simp)]
theorem flagBundleπ_toBase (i : Fin n) :
    flagBundleπ E q i ≫ E.grassmannianToBase (q i) = flagBundleToBase E q :=
  flagBundle_hom_ext fun U ↦ by
    rw [flagBundleι_flagBundleπ_assoc, grassmannianι_toBase, flagSchemeπ_toSpec_assoc,
      flagBundleι_toBase]

/-- *The projection over an affine open.* For an affine open {lean}`U` of {lean}`X`, the part of the
flag bundle over the part of the relative Grassmannian of the {lean}`i`th step over {lean}`U` is the
flag scheme of $`\Gamma(E, U)`, mapping to the Grassmannian of $`\Gamma(E, U)` by
{name}`flagSchemeπ`. -/
theorem isPullback_flagBundleπ (U : X.affineOpens) (i : Fin n) :
    IsPullback (flagSchemeπ Γ(X, U.val) Γ(E, U.val) q i) (flagBundleι E q U)
      (E.grassmannianι (q i) U) (flagBundleπ E q i) := by
  have H := isPullback_flagBundleι E q U
  rw [← flagSchemeπ_toSpec_assoc Γ(X, U.val) Γ(E, U.val) q i, ← flagBundleπ_toBase E q i] at H
  exact IsPullback.of_right H (flagBundleι_flagBundleπ E q U i).symm
    (isPullback_grassmannianι E (q i) U)

/-- *The flag bundle of a single rank is the relative Grassmannian.* For a list of one quotient
rank, the projection to the relative Grassmannian of its step is an isomorphism. -/
instance isIso_flagBundleπ_singleton (q : Fin 1 → ℕ) : IsIso (flagBundleπ E q 0) :=
  (MorphismProperty.isomorphisms.iff _).mp <|
    -- the members of `grassmannianOpenCover` are included by `grassmannianι`, by the definition of
    -- `grassmannianOpenCover`
    (E.grassmannianOpenCover (q 0)).of_forall_isPullback (MorphismProperty.isomorphisms _)
      fun U ↦ ⟨_, _, _, (isPullback_flagBundleπ E q U 0).flip,
        (MorphismProperty.isomorphisms.iff _).mpr (isIso_flagSchemeπ_singleton _ _ q)⟩

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- For a morphism $`f : Y \longrightarrow X`, two maps out of the flag bundle over {lean}`Y` agree
if they agree on the charts over affine opens $`V` contained in the preimage of some affine
open $`U` of {lean}`X`. -/
theorem flagBundle_hom_ext_of_affinePairs {X Y : Scheme.{u}} (f : Y ⟶ X)
    {n : ℕ} {q : Fin n → ℕ} {F : Y.Modules} [F.IsQuasicoherent]
    {Z : Scheme.{u}} {a b : F.flagBundle q ⟶ Z}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      F.flagBundleι q V ≫ a = F.flagBundleι q V ≫ b) : a = b :=
  (Modules.flagBundleGluingData F q).hom_ext_of_affinePairs f h

end AlgebraicGeometry.Scheme.Hom
