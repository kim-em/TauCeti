/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Ideal.Pointwise
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Localization.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine schemes: the spectrum, fixed points, and actions on global sections

For an affine scheme $`X`, Mathlib's {name}`AlgebraicGeometry.Scheme.isoSpec` is the isomorphism
$`X \cong \operatorname{Spec} \Gamma(X, \top)`. This file computes the map of global sections of its
inverse: it is the inverse of Mathlib's {name}`AlgebraicGeometry.Scheme.ΓSpecIso`. It is the
scheme-level companion of Mathlib's {name}`AlgebraicGeometry.IsAffineOpen.isoSpec_inv_appTop` for an
affine open.

Through this isomorphism, the scheme-theoretic fixed locus of an endomorphism $`f` of $`X` is the
closed subscheme cut out by the elements $`f^*(a) - a` of $`\Gamma(X, \top)`. Hence these elements
generate the unit ideal exactly when $`f` fixes no point of $`X` with values in a nonempty scheme.
This is the form in which a free action of a finite group on an affine scheme enters the theory of
invariant quotients
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Free")}`TauCeti.AffineInvariantQuotient.etale_projection`),
once the group acts on $`\Gamma(X, \top)` by pullback along inverses
({forward}`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`).

Morphisms into an affine scheme, or more generally a quasi-affine one, are determined by their
effect on global sections. So if $`j : P \longrightarrow Q` induces an isomorphism on global
sections, as $`X \longrightarrow \operatorname{Spec} \Gamma(X, \top)` does, every morphism from $`P`
to an affine scheme extends uniquely along $`j`
({forward}`AlgebraicGeometry.Scheme.Hom.precompEquivOfIsIsoAppTop`). Hence, over an affine base
$`S`, base change along $`j : T \longrightarrow S` is bijective on morphisms $`Y \longrightarrow Y'`
into an affine $`Y'` whenever it does not change the global sections of $`Y`.

It also shows that for a compatible tower $`R \to B \hookrightarrow R_a`, localizing $`B` at $`a`
gives $`R_a`, so $`\operatorname{Spec} B \longrightarrow \operatorname{Spec} R` is an isomorphism
over the basic open $`D(a)`. The map from $`R` need not be injective. This is the local reason why
an affine blowup changes nothing away from its center.

A scheme $`V` affine over a quasi-compact open $`U` of $`\operatorname{Spec} R` is recovered from an
$`R`-algebra $`B` as the restriction of $`\operatorname{Spec} B` to $`U` once $`B` agrees with
$`\Gamma(V, \top)` on each basic open $`D(r)` of a cover of $`U`, that is, after inverting $`r`.
Unlike the pushout criterion, this asks for no description of $`\Gamma(V, \top)` in terms of
$`\Gamma(U, \top)` and $`B`. It identifies a finite étale cover of a punctured spectrum with the
restriction of an algebra built by formal glueing.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.precompEquivOfIsIsoAppTop`: for $`j : P \longrightarrow Q`
  inducing an isomorphism on global sections and an affine scheme $`Z`, precomposition with $`j` is
  a bijection $`(Q \longrightarrow Z) \simeq (P \longrightarrow Z)`; injectivity is
  {forward}`AlgebraicGeometry.Scheme.Hom.eq_of_comp_eq_of_mono_appTop`.
* {forward}`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`: a group acting on a scheme
  $`X` acts on $`\Gamma(X, \top)` by $`g \cdot a = (\sigma(g^{-1}))^*(a)`.
* {forward}`AlgebraicGeometry.Scheme.stalkFromSpecTopAlgEquiv`: for an affine scheme $`Z` and a
  prime ideal $`M` of $`\Gamma(Z, \top)`, the canonical $`\Gamma(Z, \top)`-algebra isomorphism
  between {name}`Localization.AtPrime` $`M` and the stalk at the point of $`Z` corresponding to
  $`M`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.isoSpec_inv_appTop`: the global sections of the inverse of
  {name}`AlgebraicGeometry.Scheme.isoSpec` are the inverse ({name}`CategoryTheory.Iso.inv`) of
  {name}`AlgebraicGeometry.Scheme.ΓSpecIso` at $`\Gamma(X, \top)`.
* {forward}`AlgebraicGeometry.ext_of_isQuasiAffine`,
  {forward}`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_and_appTop_eq`: morphisms into a
  quasi-affine scheme are determined by their effect on global sections, and for
  $`f : V \longrightarrow U` affine with $`U` quasi-affine, morphisms $`S \longrightarrow V` over
  $`U` are the ring maps $`\Gamma(V, \top) \longrightarrow \Gamma(S, \top)` compatible with the maps
  from $`\Gamma(U, \top)`.
* {forward}`AlgebraicGeometry.Scheme.stalkFromSpecTopAlgEquiv`: on an affine scheme $`Z`, the
  canonical $`\Gamma(Z, \top)`-algebra isomorphism between {name}`Localization.AtPrime` $`M` and the
  stalk at a prime $`M` of $`\Gamma(Z, \top)`.
* {forward}`AlgebraicGeometry.bijective_algebraMap_Spec_top`,
  {forward}`AlgebraicGeometry.Spec_map_algebraMap_Spec_top`: the structure map
  $`R \to \Gamma(\operatorname{Spec} R, \top)` is bijective, and $`\operatorname{Spec}` of it is the
  inclusion of the affine open $`\top`.
* {forward}`AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_SpecMap`: on an affine open $`U` of
  $`X`, a morphism $`X \longrightarrow \operatorname{Spec} R` restricted along
  $`\operatorname{Spec} \Gamma(X, U) \longrightarrow X` is the spectrum of the ring map
  $`R \to \Gamma(X, U)` it induces.
* {forward}`AlgebraicGeometry.IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map`: for affine opens
  $`V \le U`, restriction induces an open immersion
  $`\operatorname{Spec} \Gamma(X, V) \longrightarrow \operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv` and
  {forward}`AlgebraicGeometry.IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv`: for affine
  opens $`V \le U`, restriction
  $`\operatorname{Spec} \Gamma(X, V) \longrightarrow \operatorname{Spec} \Gamma(X, U)` corresponds
  to the inclusion $`V \longrightarrow U`.
* {forward}`AlgebraicGeometry.IsAffineOpen.exists_SpecMap_comp_fromSpec_eq`: a morphism
  $`\operatorname{Spec} R \longrightarrow X` with image in an affine open $`U` is the spectrum of a
  ring map $`\Gamma(X, U) \longrightarrow R` followed by
  $`\operatorname{Spec} \Gamma(X, U) \longrightarrow X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec`: a morphism
  $`f : Y \longrightarrow X` with image in an affine open $`U` is
  $`Y \longrightarrow \operatorname{Spec} \Gamma(Y, \top) \longrightarrow \operatorname{Spec} \Gamma(X, U) \longrightarrow X`,
  the middle map being induced by $`f`.
* {forward}`AlgebraicGeometry.Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE`: on an open $`U` of
  $`X`, the morphism $`U \longrightarrow \operatorname{Spec} \Gamma(X, U)` induces restriction of
  functions on the sections over opens of $`U`.
* {forward}`AlgebraicGeometry.Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE`: the map
  $`\Gamma(B, V) \longrightarrow \Gamma(U, T)` induced by the structure morphism of an open
  subscheme $`U` of $`Z` over an affine open $`V` of $`B` is
  {name}`AlgebraicGeometry.Scheme.Hom.appLE` of $`k` followed by restriction to $`T`.
* {forward}`AlgebraicGeometry.Scheme.ΓSpecIso_appIso_hom_map_eq_restrict`: for open immersions
  $`\iota : \operatorname{Spec} A \longrightarrow X` and
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`Spec.map φ`, reading a function on the image
  of $`\iota` in $`A` and mapping it along $`\varphi` is restricting it to the image of
  $`\operatorname{Spec} A'` and reading it in $`A'`.
* {forward}`AlgebraicGeometry.Scheme.ΓSpecIso_appIso_hom_appLE`: for an open immersion
  $`\iota : \operatorname{Spec} A \longrightarrow X` over $`\operatorname{Spec} R` given by
  $`\varphi : R \longrightarrow A`, a function pulled back from $`\operatorname{Spec} R` reads as
  its image under $`\varphi` in $`A`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isBasis_range_affineOpens_le_preimage`: for
  $`g : S' \longrightarrow S`, the affine opens of $`S'` lying over affine opens of $`S` form a
  basis.
* {forward}`CategoryTheory.IsPullback.isPullback_resLE_preimage`: in a cartesian square of schemes,
  the preimage of an affine open $`V` of $`Y'` lying over an affine open $`U` of $`Y` is the base
  change of the preimage of $`U` along
  $`\operatorname{Spec} \Gamma(Y', V) \longrightarrow \operatorname{Spec} \Gamma(Y, U)`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isBasis_range_preimage_affineOpens_of_isInducing`: for an
  inducing morphism, the preimages of affine opens in the target form a basis for the source.
* {forward}`AlgebraicGeometry.Scheme.toSpecΓ_apply_asIdeal_eq_smul`: for this action, the prime
  ideal of $`\Gamma(X, \top)` at the point $`\sigma g x` is the translate by $`g` of the prime ideal
  at $`x`.
* {forward}`AlgebraicGeometry.Scheme.Hom.span_range_appTop_sub_eq_top_iff`: for an endomorphism $`f`
  of an affine scheme, the elements $`f^*(a) - a` generate the unit ideal if and only if every point
  of $`X` fixed by $`f` has values in an empty scheme.
* {forward}`AlgebraicGeometry.isIso_SpecMap_morphismRestrict_basicOpen_iff`: a spectral map is an
  isomorphism over a basic open exactly when the corresponding localization map is bijective.
* {forward}`AlgebraicGeometry.isIso_SpecMap_morphismRestrict_basicOpen_of_injective`: for an
  $`R`-algebra $`B` embedded in a localization of $`R` away from $`a`, the morphism
  $`\operatorname{Spec} B \longrightarrow \operatorname{Spec} R` restricts to an isomorphism over
  $`D(a)`.
* {forward}`AlgebraicGeometry.IsAffineOpen.basicOpen_le_iSup_basicOpen_iff`: on an affine open, the
  basic open of $`f` is covered by those of a set $`s` iff $`f` is in the radical of the ideal
  spanned by $`s`;
  {forward}`AlgebraicGeometry.IsAffineOpen.mem_radical_span_setOf_basicOpen_mem_sieve` is the
  resulting statement for covering sieves of a basic open.
* {forward}`TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isIso_appTop`: over an affine
  base, base change along $`j : T \longrightarrow S` is a bijection on morphisms
  $`Y \longrightarrow Y'` into an affine $`Y'` when
  $`\Gamma(Y, \mathcal{O}) \to \Gamma(Y \times_S T, \mathcal{O})` is an isomorphism.
* {forward}`TauCeti.AlgebraicGeometry.Spec.exists_isIso_appTop_eq_comp_of_bijective`: when $`S` is
  recovered from its sections over an open $`W` of $`\operatorname{Spec} S`, the sections of a
  scheme identified with $`W` over $`\operatorname{Spec} R` are $`S`, compatibly with the maps from
  $`R`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_eq_basicOpen`: the functions on an
  open $`D(t)` of $`\operatorname{Spec} A` form the localization $`A_t`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_isPushout`: a scheme affine over a
  quasi-compact open $`U` of $`\operatorname{Spec} R` whose ring of functions is
  $`\Gamma(U, \top) \otimes_{R} B` is the restriction of $`\operatorname{Spec} B` to $`U`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_opensRange_eq`: for a
  quasi-compact quasi-separated scheme $`Y` over $`\operatorname{Spec} R`, the functions on the
  preimage of a basic open $`D(r)` are $`\Gamma(Y, \top)_r`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.isLocalization_away_pullback_fst_ι_basicOpen`: for a
  quasi-compact quasi-separated scheme $`V` over an open $`U` of $`\operatorname{Spec} R`, the
  functions on the part of $`V` over a basic open $`D(r)` are $`\Gamma(V, \top)_r`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_bijective_awayMap`: a scheme affine
  over a quasi-compact open $`U` of $`\operatorname{Spec} R`, covered by basic opens $`D(r)`, is the
  restriction of $`\operatorname{Spec} B` to $`U` once its ring of functions agrees with $`B` after
  inverting each $`r`.
* {forward}`TauCeti.AlgebraicGeometry.Spec.bijective_awayMap_appTop_pullback_fst_ι`: for a
  quasi-compact quasi-separated scheme $`Y` over $`\operatorname{Spec} R` and $`D(r)` inside a
  quasi-compact open $`U`, restriction of functions from $`Y` to its part over $`U` becomes
  bijective after inverting $`r`.
* {forward}`AlgebraicGeometry.Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le`: for a
  quasi-compact open $`W` of an affine scheme $`U` and a basic open $`D(b) \subseteq W`, restriction
  $`\Gamma(U) \to \Gamma(W)` becomes bijective after inverting $`b`.
* {forward}`TauCeti.AlgebraicGeometry.commSq_SpecMap_ofHom`: a commutative square of commutative
  rings gives a commutative square of their spectra.
* {forward}`TauCeti.AlgebraicGeometry.exists_affine_pair_comp_eq`: for a morphism
  $`f : T' \longrightarrow T` of affine $`S`-schemes, the affine $`S`-scheme
  $`\operatorname{Spec} (\Gamma(T', \mathcal{O}) \otimes_{\Gamma(T, \mathcal{O})} \Gamma(T', \mathcal{O}))`
  carries two maps to $`T'` that agree after composing with $`f` and induce the two tensor factor
  inclusions.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The point of an affine open corresponding to a prime of its sections lies in that open. -/
@[simp]
theorem IsAffineOpen.fromSpec_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U :=
  hU.range_fromSpec.le ⟨q, rfl⟩

/-- On an affine open {lean}`U`, the prime of $`\Gamma(X, U)` of a point
{forward_lean (ns := AlgebraicGeometry.IsAffineOpen)}`fromSpec q` is {lean}`q`. -/
@[simp]
theorem IsAffineOpen.primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) (hq : hU.fromSpec q ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hq⟩)

open IsLocalRing in
/-- Pulling the maximal ideal back to an affine open gives the prime ideal of the
image {lean}`l (closedPoint R)` of the closed point. -/
theorem IsAffineOpen.comap_maximalIdeal_germ_stalkClosedPointTo {Y : Scheme.{u}}
    {R : CommRingCat.{u}} [IsLocalRing R] (l : Spec R ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : l (closedPoint R) ∈ U) :
    (maximalIdeal R).comap (Y.presheaf.germ U _ hy ≫ Scheme.stalkClosedPointTo l).hom =
      (hU.primeIdealOf ⟨_, hy⟩).asIdeal := by
  let := Y.presheaf.algebra_section_stalk ⟨_, hy⟩
  have := hU.isLocalization_stalk ⟨_, hy⟩
  rw [CommRingCat.hom_comp, ← Ideal.comap_comap, maximalIdeal_comap]
  exact IsLocalization.AtPrime.under_maximalIdeal (Y.presheaf.stalk (l (closedPoint R))) _

/-- On an affine open, a germ is a fraction with denominator outside the point's prime. -/
theorem IsAffineOpen.exists_mul_germ_eq_germ
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {y : X} (hy : y ∈ U) (g : X.presheaf.stalk y) :
    ∃ x s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ∧
      IsUnit (X.presheaf.germ U y hy s) ∧
      g * X.presheaf.germ U y hy s = X.presheaf.germ U y hy x := by
  let _ := X.presheaf.algebra_section_stalk (U := U) ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨x, ⟨s, hs⟩⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl g
  refine ⟨x, s, hs, ?_, ?_⟩
  · simpa only [X.presheaf.stalk_open_algebraMap (U := U) ⟨y, hy⟩] using
      IsLocalization.map_units (X.presheaf.stalk y) ⟨s, hs⟩
  · simpa only [X.presheaf.stalk_open_algebraMap (U := U) ⟨y, hy⟩] using h

/-- The global sections of the inverse of {lean}`X ≅ Spec Γ(X, ⊤)`, for an affine scheme {lean}`X`.
-/
theorem Scheme.isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have h : X.isoSpec.inv.appTop ≫ X.isoSpec.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [← Iso.comp_hom_eq_id]
  simpa [Scheme.isoSpec] using h

/-- The morphism {lean}`X ⟶ Spec Γ(X, ⊤)` induces an isomorphism on global sections. -/
instance Scheme.isIso_toSpecΓ_appTop (X : Scheme.{u}) : IsIso X.toSpecΓ.appTop := by
  rw [Scheme.toSpecΓ_appTop]
  infer_instance

/-- A morphism $`f : X \longrightarrow Y` to an affine scheme factors as
$`X \longrightarrow \operatorname{Spec} \Gamma(X, \top) \longrightarrow \operatorname{Spec} \Gamma(Y, \top) \cong Y`,
the middle map being induced by {lean}`f` on global sections. -/
@[reassoc (attr := simp)]
theorem Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) :
    X.toSpecΓ ≫ Spec.map f.appTop ≫ Y.isoSpec.inv = f := by
  rw [← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- A ring map $`\varphi : R \longrightarrow \Gamma(Y, \top)` induces {lean}`g : Y ⟶ Spec R` exactly
when it is the pullback of global sections along {lean}`g`, identifying the global sections of
{lean}`Spec R` with {lean}`R`. -/
theorem Scheme.toSpecΓ_SpecMap_eq_iff {Y : Scheme} {R : CommRingCat} {φ : R ⟶ Γ(Y, ⊤)}
    {g : Y ⟶ Spec R} :
    Y.toSpecΓ ≫ Spec.map φ = g ↔ φ = (Scheme.ΓSpecIso R).inv ≫ g.appTop := by
  constructor
  · rintro rfl
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  · rintro rfl
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]

/-- If $`j : P \longrightarrow Q` induces a monomorphism on global sections, morphisms from
{lean}`Q` to an affine scheme are determined by their composites with {lean}`j`. -/
theorem Scheme.Hom.eq_of_comp_eq_of_mono_appTop {P Q Z : Scheme.{u}} [IsAffine Z] (j : P ⟶ Q)
    [Mono j.appTop] {a b : Q ⟶ Z} (h : j ≫ a = j ≫ b) : a = b :=
  ext_of_isAffine ((cancel_mono j.appTop).mp (by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]))

/-- If $`j : P \longrightarrow Q` induces an isomorphism on global sections, precomposition with
{lean}`j` is a bijection from morphisms $`Q \longrightarrow Z` to morphisms $`P \longrightarrow Z`,
for every affine scheme {lean}`Z`: every morphism from {lean}`P` to an affine scheme extends
uniquely along {lean}`j`. -/
noncomputable def Scheme.Hom.precompEquivOfIsIsoAppTop {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] : (Q ⟶ Z) ≃ (P ⟶ Z) := by
  have h (f : P ⟶ Z) :
      j ≫ (Q.toSpecΓ ≫ Spec.map (f.appTop ≫ inv j.appTop) ≫ Z.isoSpec.inv) = f := by
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv]
  exact
    { toFun := fun g ↦ j ≫ g
      invFun := fun f ↦ Q.toSpecΓ ≫ Spec.map (f.appTop ≫ inv j.appTop) ≫ Z.isoSpec.inv
      left_inv := fun g ↦ j.eq_of_comp_eq_of_mono_appTop (h (j ≫ g))
      right_inv := h }

@[simp]
theorem Scheme.Hom.precompEquivOfIsIsoAppTop_apply {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] (g : Q ⟶ Z) :
    j.precompEquivOfIsIsoAppTop Z g = j ≫ g :=
  (rfl)

/-- The extension of a morphism $`f : P \longrightarrow Z` along {lean}`j` restricts to {lean}`f`.
-/
@[reassoc (attr := simp)]
theorem Scheme.Hom.comp_precompEquivOfIsIsoAppTop_symm_apply {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] (f : P ⟶ Z) :
    j ≫ (j.precompEquivOfIsIsoAppTop Z).symm f = f :=
  (j.precompEquivOfIsIsoAppTop Z).apply_symm_apply f

/-- Morphisms into a quasi-affine scheme are determined by their effect on global sections. -/
theorem ext_of_isQuasiAffine {X Y : Scheme.{u}} [Y.IsQuasiAffine] {f g : X ⟶ Y}
    (e : f.appTop = g.appTop) : f = g := by
  rw [← cancel_mono Y.toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, e]

/-- Let $`f : V \longrightarrow U` be an affine morphism to a quasi-affine scheme and
$`s : S \longrightarrow U` a morphism. Every ring map
$`\psi : \Gamma(V, \top) \longrightarrow \Gamma(S, \top)` compatible with the maps from
$`\Gamma(U, \top)` is induced by a morphism $`S \longrightarrow V` over {lean}`U`, which is unique
by {name}`AlgebraicGeometry.ext_of_isQuasiAffine`. -/
theorem Scheme.Hom.exists_comp_eq_and_appTop_eq {V U S : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f]
    [U.IsQuasiAffine] (s : S ⟶ U) (ψ : Γ(V, ⊤) ⟶ Γ(S, ⊤)) (hψ : f.appTop ≫ ψ = s.appTop) :
    ∃ g : S ⟶ V, g ≫ f = s ∧ g.appTop = ψ := by
  have hpb := isPullback_toSpecΓ_toSpecΓ f
  have hw : s ≫ U.toSpecΓ = (S.toSpecΓ ≫ Spec.map ψ) ≫ Spec.map f.appTop := by
    rw [Category.assoc, ← Spec.map_comp, hψ, Scheme.toSpecΓ_naturality]
  obtain ⟨g, hgf, hg⟩ : ∃ g : S ⟶ V, g ≫ f = s ∧ g ≫ V.toSpecΓ = S.toSpecΓ ≫ Spec.map ψ :=
    ⟨hpb.lift s _ hw, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩
  refine ⟨g, hgf, ?_⟩
  -- Compare the maps on global sections of the two sides of `hg`.
  have h := congr(Scheme.Hom.appTop $hg)
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at h
  exact (cancel_epi _).mp h

/-- On an affine scheme {lean}`Z`, the stalk at {lean}`(isAffineOpen_top Z).fromSpec y` is a
$`\Gamma(Z, \top)`-algebra via the germ map on $`\top`. -/
noncomputable instance Scheme.algebraStalkFromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (y : PrimeSpectrum Γ(Z, ⊤)) :
    Algebra Γ(Z, ⊤) (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec y)) :=
  TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨(isAffineOpen_top Z).fromSpec y, trivial⟩

/-- The $`\Gamma(Z, \top)`-algebra map to the stalk at {lean}`(isAffineOpen_top Z).fromSpec y` is
{name}`TopCat.Presheaf.germ` on $`\top`. -/
@[simp] theorem Scheme.algebraMap_stalk_fromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (y : PrimeSpectrum Γ(Z, ⊤)) :
    algebraMap Γ(Z, ⊤) (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec y)) =
      (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec y) trivial).hom := rfl

/-- On an affine scheme {lean}`Z`, the stalk at the point of a prime {lean}`M` of $`\Gamma(Z, \top)`
is {lean}`Localization.AtPrime M`. -/
instance Scheme.isLocalization_stalk_fromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] :
    IsLocalization.AtPrime (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) M :=
  (isAffineOpen_top Z).isLocalization_stalk' ⟨M, hM⟩ trivial

/-- On an affine scheme {lean}`Z`, the canonical $`\Gamma(Z, \top)`-algebra isomorphism between
{lean}`Localization.AtPrime M` and the stalk at the point corresponding to a prime {lean}`M` of
$`\Gamma(Z, \top)`. -/
noncomputable def Scheme.stalkFromSpecTopAlgEquiv (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] :
    Localization.AtPrime M ≃ₐ[Γ(Z, ⊤)] Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) :=
  IsLocalization.algEquiv M.primeCompl _ _

/-- Evaluating {lean}`Z.stalkFromSpecTopAlgEquiv M` on
{lean}`algebraMap _ (Localization.AtPrime M) r` recovers the germ of {lean}`r`. -/
theorem Scheme.stalkFromSpecTopAlgEquiv_algebraMap (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) :
    Z.stalkFromSpecTopAlgEquiv M (algebraMap Γ(Z, ⊤) (Localization.AtPrime M) r) =
      Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial r :=
  (Z.stalkFromSpecTopAlgEquiv M).commutes r

/-- Evaluating {lean}`Z.stalkFromSpecTopAlgEquiv M` on {name (full := IsLocalization.mk')}`mk'` of
{lean}`r` and {lean}`s` produces {name (full := IsLocalization.mk')}`mk'` of {lean}`r` and {lean}`s`
in the stalk. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_mk' (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) (s : M.primeCompl) :
    Z.stalkFromSpecTopAlgEquiv M (IsLocalization.mk' (Localization.AtPrime M) r s) =
      IsLocalization.mk' (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) r s :=
  IsLocalization.algEquiv_mk' r s

/-- Evaluating {lean}`(Z.stalkFromSpecTopAlgEquiv M).symm` on
{name (full := IsLocalization.mk')}`mk'` of {lean}`r` and {lean}`s` in the stalk gives
{name (full := IsLocalization.mk')}`mk'` of {lean}`r` and {lean}`s`. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_symm_mk' (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) (s : M.primeCompl) :
    (Z.stalkFromSpecTopAlgEquiv M).symm
      (IsLocalization.mk' (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) r s) =
      IsLocalization.mk' (Localization.AtPrime M) r s :=
  IsLocalization.algEquiv_symm_mk' r s

/-- Evaluating {lean}`(Z.stalkFromSpecTopAlgEquiv M).symm` on $`\operatorname{germ}(r)` gives
{lean}`algebraMap _ (Localization.AtPrime M) r`. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_symm_germ (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) :
    (Z.stalkFromSpecTopAlgEquiv M).symm
      (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial r) =
      algebraMap Γ(Z, ⊤) (Localization.AtPrime M) r :=
  (Z.stalkFromSpecTopAlgEquiv M).symm.commutes r

/-- Extending an ideal of $`\Gamma(Z, \top)` via {name}`TopCat.Presheaf.germ` and
{lean}`(Z.stalkFromSpecTopAlgEquiv M).symm` gives its extension to {lean}`Localization.AtPrime M`.
-/
@[simp] theorem Scheme.map_germ_stalkFromSpecTopAlgEquiv_symm (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (𝔞 : Ideal Γ(Z, ⊤)) :
    (𝔞.map (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial).hom).map
      (Z.stalkFromSpecTopAlgEquiv M).symm = 𝔞.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) :=
  Ideal.map_map_algebraMap (Z.stalkFromSpecTopAlgEquiv M).symm 𝔞

/-- Transporting a stalkwise principal-and-annihilator equation on an affine scheme {lean}`Z` at
{lean}`M` to {lean}`Localization.AtPrime M`. -/
theorem Scheme.exists_map_atPrime_eq_span_singleton_and_annihilator (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] {𝔞 𝔟 : Ideal Γ(Z, ⊤)}
    {a : Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)}
    (h𝔞 : 𝔞.map (Z.presheaf.germ ⊤ _ trivial).hom = Ideal.span {a})
    (h𝔟 : 𝔟.map (Z.presheaf.germ ⊤ _ trivial).hom = (Ideal.span {a}).annihilator) :
    ∃ x : Localization.AtPrime M,
      𝔞.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) = Ideal.span {x} ∧
        𝔟.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) = (Ideal.span {x}).annihilator :=
  ⟨(Z.stalkFromSpecTopAlgEquiv M).symm a,
    (Z.stalkFromSpecTopAlgEquiv M).map_eq_span_singleton_and_annihilator h𝔞 h𝔟⟩

/-- Restricting a morphism over an affine open and composing with its map from the
spectrum recovers the original morphism on the preimage. -/
theorem Scheme.Hom.morphismRestrict_isoSpec_hom_fromSpec {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    ((f ∣_ U) ≫ hU.isoSpec.hom) ≫ hU.fromSpec = (f ⁻¹ᵁ U).ι ≫ f := by
  rw [Category.assoc, hU.isoSpec_hom_fromSpec, morphismRestrict_ι]

/-- On an affine open {lean}`U` of {lean}`X`, the morphism {lean}`f : X ⟶ Spec R` restricted along
{lean}`Spec Γ(X, U) ⟶ X` is the spectrum of the ring map $`R \to \Gamma(X, U)` induced by {lean}`f`.
-/
theorem IsAffineOpen.fromSpec_comp_eq_SpecMap {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- The structure map {lean}`R → Γ(Spec R, ⊤)` is the inverse of {lean}`Γ(Spec R, ⊤) ≅ R`. This is
Mathlib's {name}`Scheme.ΓSpecIso_inv`, whose right-hand side uses the algebra structure of the
structure sheaf rather than the one of {lean}`Γ(Spec R, ⊤)`, so it does not rewrite the statements
below. -/
private theorem algebraMap_Spec_top {R : CommRingCat.{u}} :
    algebraMap R Γ(Spec R, ⊤) = (Scheme.ΓSpecIso R).inv.hom := by
  simp only [IsAffineOpen.algebraMap_Spec_obj, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- The structure map {lean}`R → Γ(Spec R, ⊤)` is bijective. -/
theorem bijective_algebraMap_Spec_top {R : CommRingCat.{u}} :
    Function.Bijective (algebraMap R Γ(Spec R, ⊤)) := by
  rw [algebraMap_Spec_top]
  exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv

/-- {lean}`Spec Γ(Spec R, ⊤) ⟶ Spec R` induced by {lean}`R → Γ(Spec R, ⊤)` is the inclusion of the
affine open $`\top`. -/
theorem Spec_map_algebraMap_Spec_top {R : CommRingCat.{u}} :
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(Spec R, ⊤))) =
      (isAffineOpen_top (Spec R)).fromSpec := by
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, algebraMap_Spec_top,
    CommRingCat.ofHom_hom]

/-- Pointwise form of {name}`AlgebraicGeometry.IsAffineOpen.map_fromSpec`: for affine opens
$`V \le U`, the point of {lean}`Spec Γ(X, U)` induced by restriction from a point {lean}`p` of
{lean}`Spec Γ(X, V)` is the same point of {lean}`X` as {lean}`p`. -/
theorem IsAffineOpen.map_fromSpec_apply {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) (p : Spec Γ(X, V)) :
    hU.fromSpec (Spec.map (X.presheaf.map f) p) = hV.fromSpec p := by
  rw [← Scheme.Hom.comp_apply, IsAffineOpen.map_fromSpec]

/-- For affine opens $`V \le U`, restriction of sections induces an open immersion
{lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
theorem IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) :
    IsOpenImmersion (Spec.map (X.presheaf.map f)) := by
  have : IsOpenImmersion (Spec.map (X.presheaf.map f) ≫ hU.fromSpec) := by
    rw [IsAffineOpen.map_fromSpec _ hV]
    infer_instance
  exact IsOpenImmersion.of_comp _ hU.fromSpec

/-- On affine opens $`V \le U` of a scheme, the isomorphisms
$`U \cong \operatorname{Spec} \Gamma(X, U)` and $`V \cong \operatorname{Spec} \Gamma(X, V)` carry
the restriction {lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)` to the inclusion $`V \longrightarrow U`. -/
theorem IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ X.homOfLE h := by
  rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
    IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι]
  exact IsAffineOpen.map_fromSpec hU hV (homOfLE h).op

/-- On affine opens $`V \le U` of a scheme, the square relating the restriction
{lean}`Spec Γ(X, V) ⟶ Spec Γ(X, U)` to the inclusion $`V \longrightarrow U` through
$`U \cong \operatorname{Spec} \Gamma(X, U)` and $`V \cong \operatorname{Spec} \Gamma(X, V)` is a
pullback square, as its vertical sides are isomorphisms. -/
theorem IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv {X : Scheme.{u}}
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    CategoryTheory.IsPullback (Spec.map (X.presheaf.map (homOfLE h).op)) hV.isoSpec.inv
      hU.isoSpec.inv (X.homOfLE h) :=
  CategoryTheory.IsPullback.of_vert_isIso ⟨hU.SpecMap_presheaf_map_comp_isoSpec_inv hV h⟩

/-- A morphism {lean}`f : Spec R ⟶ X` whose image lies in an affine open {lean}`U` of {lean}`X` is
the spectrum of a ring map $`\Gamma(X, U) \longrightarrow R` followed by {lean}`Spec Γ(X, U) ⟶ X`.
-/
theorem IsAffineOpen.exists_SpecMap_comp_fromSpec_eq {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (hf : Set.range f ⊆ U) :
    ∃ φ : Γ(X, U) ⟶ R, Spec.map φ ≫ hU.fromSpec = f := by
  have hle : (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ U := fun x _ ↦ hf ⟨x, rfl⟩
  refine ⟨f.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso R).hom, ?_⟩
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _) hle,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

/-- The coordinate ring isomorphism induced by an open immersion from {lean}`Spec R` to {lean}`X`,
from the sections over its image to {lean}`R`. -/
noncomputable def Scheme.Hom.specChartRingHom {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] : Γ(X, f.opensRange) ⟶ R :=
  Spec.preimage (f.isoOpensRange ≪≫ (isAffineOpen_opensRange f).isoSpec).hom

/-- In the coordinates of its image, an affine open immersion is the spectrum of
{name (full := AlgebraicGeometry.Scheme.Hom.specChartRingHom)}`specChartRingHom` followed by the
canonical inclusion. -/
theorem Scheme.Hom.specChartRingHom_fromSpec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] :
    Spec.map f.specChartRingHom ≫ (isAffineOpen_opensRange f).fromSpec = f := by
  rw [specChartRingHom, Spec.map_preimage, Iso.trans_hom,
    Category.assoc, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]

/-- An affine open immersion identifies its coordinate ring with the sections over its image. -/
instance Scheme.Hom.isIso_specChartRingHom {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] : IsIso f.specChartRingHom := by
  have : IsIso (Scheme.Spec.map f.specChartRingHom.op) := by
    rw [Scheme.Spec_map, Quiver.Hom.unop_op, specChartRingHom, Spec.map_preimage]
    infer_instance
  have : IsIso f.specChartRingHom.op := isIso_of_reflects_iso _ Scheme.Spec
  exact isIso_of_op _

/-- If $`f : Y \longrightarrow X` maps all of {lean}`Y` into an affine open {lean}`U`, then
{lean}`f` is recovered from its ring map $`\Gamma(X, U) \longrightarrow \Gamma(Y, \top)` via
$`Y \longrightarrow \operatorname{Spec} \Gamma(Y, \top) \longrightarrow \operatorname{Spec} \Gamma(X, U) \cong U \longrightarrow X`.
-/
theorem Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    Y.toSpecΓ ≫ Spec.map (f.appLE U ⊤ e) ≫ hU.fromSpec = f := by
  -- Precompose with `⊤ ≅ Y`, where `toSpecΓ` becomes `Scheme.Opens.toSpecΓ` of the open `⊤`;
  -- then `toSpecΓ ≫ Spec.map (appLE)` is `resLE ≫ toSpecΓ` and `toSpecΓ ≫ fromSpec` is `ι`.
  rw [← cancel_epi Y.topIso.hom, Scheme.topIso_hom, ← Category.assoc, ← Scheme.Opens.toSpecΓ_top,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_fromSpec,
    Scheme.Hom.resLE_comp_ι]

/-- For an open {lean}`U` of {lean}`X`, the map
$`\Gamma(X, U) \cong \Gamma(\operatorname{Spec} \Gamma(X, U), \top) \longrightarrow \Gamma(U, T)`
induced on the sections over an open {lean}`T` of {lean}`U` by the canonical morphism
$`U \longrightarrow \operatorname{Spec} \Gamma(X, U)` is restriction of functions from {lean}`U` to
{lean}`T`. -/
theorem Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE {X : Scheme.{u}} (U : X.Opens)
    (T : U.toScheme.Opens) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ U.toSpecΓ.appLE ⊤ T le_top = U.ι.appLE U T (by simp) := by
  rw [← Scheme.Hom.appLE_map U.toSpecΓ le_top (homOfLE (le_top : T ≤ ⊤)).op,
    ← Scheme.Hom.appLE_map U.ι (by simp) (homOfLE (le_top : T ≤ ⊤)).op, ← Category.assoc]
  congr 1
  have h₁ : U.toSpecΓ.appLE ⊤ ⊤ le_top = U.toSpecΓ.appTop := Scheme.Hom.appLE_eq_app _
  have h₂ : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    -- Both sides restrict along the equality `U.ι ''ᵁ ⊤ = U`; morphisms of opens are unique.
    rfl
  rw [h₁, h₂, Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

/-- The map $`\Gamma(B, V) \longrightarrow \Gamma(U, T)` induced by the structure morphism
$`U \longrightarrow \operatorname{Spec} \Gamma(B, V)` of an open subscheme {lean}`U` of {lean}`Z`
over the affine open {lean}`V` of {lean}`B` is {lean}`k.appLE` followed by restriction to {lean}`T`.
-/
lemma Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE {Z B : Scheme.{u}} (k : Z ⟶ B) {V : B.Opens}
    (hV : IsAffineOpen V) (U : Z.Opens) (e : U ≤ k ⁻¹ᵁ V) (T : U.toScheme.Opens) :
    (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (k.resLE V U e ≫ hV.isoSpec.hom).appLE ⊤ T le_top =
      k.appLE V U e ≫ U.ι.appLE U T (by simp) := by
  calc (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (k.resLE V U e ≫ hV.isoSpec.hom).appLE ⊤ T le_top
      _ = (Scheme.ΓSpecIso Γ(B, V)).inv ≫
          (U.toSpecΓ ≫ Spec.map (k.appLE V U e)).appLE ⊤ T (by simp) := by
        simp only [IsAffineOpen.isoSpec_hom, ← Scheme.Opens.toSpecΓ_SpecMap_appLE]
      _ = (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (Spec.map (k.appLE V U e)).appTop ≫
          U.toSpecΓ.appLE ⊤ T (by simp) :=
        congrArg _ (Scheme.Hom.comp_appLE _ _ _ _ _)
      _ = k.appLE V U e ≫ U.ι.appLE U T (by simp) := by
        rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
          Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE]

/-- For a cartesian square $`g' \gg f = f' \gg g`, an affine open {lean}`U` of {lean}`Y` and an
affine open $`V \le g^{-1} U` of {lean}`Y'`, the open subscheme $`f'^{-1} V` of {lean}`X'` is the
base change of the open subscheme $`f^{-1} U` of {lean}`X` along
{lean}`Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`. -/
lemma _root_.CategoryTheory.IsPullback.isPullback_resLE_preimage
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (hle : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U) :
    IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle)
      (f'.resLE V (f' ⁻¹ᵁ V) le_rfl ≫ hV.isoSpec.hom) (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom)
      (Spec.map (g.appLE U V hVU)) :=
  (Scheme.Hom.isPullback_resLE H hVU le_rfl (inf_eq_right.2 hle).symm).paste_vert
    (IsPullback.of_vert_isIso ⟨(Scheme.Opens.toSpecΓ_SpecMap_appLE g U V hVU).symm⟩)

/-- Reading a function on an affine open chart {lean}`ι : Spec A ⟶ X` as an element of {lean}`A` and
mapping it along $`\varphi : A \longrightarrow A'` is the same as restricting it to the image
{lean}`V` of {lean}`Spec A'` and reading it as an element of {lean}`A'`. -/
theorem Scheme.ΓSpecIso_appIso_hom_map_eq_restrict {X : Scheme.{u}} {A A' : CommRingCat.{u}}
    (φ : A ⟶ A') (ι : Spec A ⟶ X) (j : Spec A' ⟶ X) [IsOpenImmersion ι]
    [IsOpenImmersion j] (h : Spec.map φ ≫ ι = j) {V : X.Opens}
    (hle : V ≤ ι ''ᵁ ⊤) (hV : j ''ᵁ ⊤ = V) (a : Γ(X, ι ''ᵁ ⊤)) :
    φ ((Scheme.ΓSpecIso A).hom ((ι.appIso ⊤).hom a)) =
      (Scheme.ΓSpecIso A').hom ((j.appIso ⊤).hom
        (X.presheaf.map (eqToHom hV).op (X.presheaf.map (homOfLE hle).op a))) := by
  subst h hV
  have := IsOpenImmersion.of_comp (Spec.map φ) ι
  simp only [← CommRingCat.comp_apply, Category.assoc]
  congr 2
  rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.comp_appIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, Category.assoc,
    ← Functor.map_comp_assoc]
  -- The opens of `X` form a thin category, so whatever composite of restrictions `subst` and
  -- `comp_appIso` leave here is the restriction along `ι ''ᵁ (Spec.map φ ''ᵁ ⊤) ≤ ι ''ᵁ ⊤`.
  rw [show ∀ g : Opposite.op (ι ''ᵁ ⊤) ⟶ Opposite.op (ι ''ᵁ (Spec.map φ ''ᵁ ⊤)),
      X.presheaf.map g = X.presheaf.map (ι.opensFunctor.map (homOfLE le_top)).op from
    fun _ ↦ congrArg _ (Subsingleton.elim _ _)]
  -- Restricting along `ι` commutes with the inclusion of the image of `Spec A'` into `⊤`.
  have := Scheme.Hom.appIso_hom_naturality ι (homOfLE (le_top : Spec.map φ ''ᵁ ⊤ ≤ ⊤)).op
  rw [Quiver.Hom.unop_op] at this
  rw [reassoc_of% this]
  congr 1
  -- `appTop` abbreviates `app ⊤`, which is `appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤)` by `app_eq_appLE`;
  -- rewriting that preimage to `⊤` with `preimage_top` matches the right-hand side, the two `appLE`
  -- terms then differing only in their (irrelevant) proofs.
  rw [Scheme.Hom.appIso_hom', ← Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
    Scheme.Hom.app_eq_appLE]
  simp only [Scheme.Hom.preimage_top]

/-- On an affine open chart {lean}`ι : Spec A ⟶ X` lying over {lean}`Spec R` through
$`\varphi : R \longrightarrow A`, a function on {lean}`Spec R` pulled back along
{lean}`f : X ⟶ Spec R` and read as an element of {lean}`A` is its image under {lean}`φ`. -/
theorem Scheme.ΓSpecIso_appIso_hom_appLE {X : Scheme.{u}} {R A : CommRingCat.{u}}
    (ι : Spec A ⟶ X) [IsOpenImmersion ι] (f : X ⟶ Spec R) (φ : R ⟶ A) (h : ι ≫ f = Spec.map φ)
    (a : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso A).hom ((ι.appIso ⊤).hom (f.appLE ⊤ (ι ''ᵁ ⊤) le_top a)) =
      φ ((Scheme.ΓSpecIso R).hom a) := by
  suffices h' : f.appLE ⊤ (ι ''ᵁ ⊤) le_top ≫ (ι.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom =
      (Scheme.ΓSpecIso R).hom ≫ φ from congr($h' a)
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv, Iso.inv_hom_id_assoc, Scheme.Hom.appIso_hom',
    reassoc_of% Scheme.Hom.appLE_comp_appLE ι f ⊤ (ι ''ᵁ ⊤) ⊤ le_top
    (Scheme.Hom.preimage_image_eq _ _).ge]
  -- The proof that `⊤` lies over `⊤` has to be generalized before rewriting `ι ≫ f`.
  generalize_proofs e
  revert e
  rw [h]
  intro e
  -- `Spec.map φ ⁻¹ᵁ ⊤ = ⊤` holds by `rfl` (`Scheme.Hom.preimage_top`), and `appTop` is an
  -- abbreviation for `app ⊤`, so this `appLE` is `appTop` by `Scheme.Hom.appLE_eq_app`. A plain
  -- `rw [Scheme.Hom.appLE_eq_app]` cannot match its `⊤` against the preimage, so the `show`
  -- states the instance.
  rw [show Scheme.Hom.appLE _ ⊤ ⊤ e = Scheme.Hom.appTop _ from Scheme.Hom.appLE_eq_app _,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- For a morphism $`g : S' \longrightarrow S`, the affine opens of {lean}`S'` contained in the
preimage of an affine open of {lean}`S` form a basis of the topology of {lean}`S'`. -/
theorem Scheme.Hom.isBasis_range_affineOpens_le_preimage {S S' : Scheme.{u}} (g : S' ⟶ S) :
    TopologicalSpace.Opens.IsBasis (Set.range fun i :
      {p : S'.affineOpens × S.affineOpens // (p.1 : S'.Opens) ≤ g ⁻¹ᵁ p.2} ↦
        (i.val.1 : S'.Opens)) := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx, hxV⟩ : x ∈ U ⊓ g ⁻¹ᵁ V)
      (U ⊓ g ⁻¹ᵁ V).isOpen
  exact ⟨U', ⟨⟨(⟨U', hU'⟩, ⟨V, hV⟩), fun y hy ↦ (hU'U hy).2⟩, rfl⟩, hxU', fun y hy ↦ (hU'U hy).1⟩

/-- If a scheme morphism induces the topology on its source, the preimages of affine opens in
the target form a basis for the source. -/
theorem Scheme.Hom.isBasis_range_preimage_affineOpens_of_isInducing
    {X Z : Scheme.{u}} (i : Z ⟶ X) (hi : Topology.IsInducing i) :
    TopologicalSpace.Opens.IsBasis (Set.range fun V : X.affineOpens ↦ i ⁻¹ᵁ V.val) := by
  rw [← Set.image_eq_range]
  exact X.isBasis_affineOpens.of_isInducing hi

/-- *Fixed points of an endomorphism of an affine scheme.* For an endomorphism {lean}`f` of an
affine scheme {lean}`X`, the elements $`f^*(a) - a` of $`\Gamma(X, \top)` generate the unit ideal if
and only if {lean}`f` fixes no point of {lean}`X` with values in a nonempty scheme: a point
$`x : T \longrightarrow X` with $`x \gg f = x` forces $`T` to be empty. The ideal generated by these
elements cuts out the scheme-theoretic fixed locus of {lean}`f`. -/
theorem Scheme.Hom.span_range_appTop_sub_eq_top_iff {X : Scheme.{u}} [IsAffine X] (f : X ⟶ X) :
    Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a) = ⊤ ↔
      ∀ (T : Scheme.{u}) (x : T ⟶ X), x ≫ f = x → IsEmpty T := by
  constructor
  · -- the global sections of a fixed point kill every `f^*(a) - a`, hence the unit ideal
    intro h T x hx
    by_contra hT
    have : Nonempty (⊤ : T.Opens) := ⟨⟨(not_isEmpty_iff.1 hT).some, trivial⟩⟩
    have hle : Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a) ≤
        RingHom.ker x.appTop.hom := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      have := congrArg (fun g : T ⟶ X ↦ g.appTop a) hx
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      simp [SetLike.mem_coe, RingHom.mem_ker, map_sub, this]
    have h1 : x.appTop (1 : Γ(X, ⊤)) = 0 := hle (h ▸ Submodule.mem_top)
    simp at h1
  · -- otherwise the fixed locus `Spec (Γ(X, ⊤) ⧸ I)` is a nonempty scheme of fixed points
    intro h
    by_contra hI
    let I := Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a)
    have : Nontrivial (Γ(X, ⊤) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    refine (h (Spec (.of (Γ(X, ⊤) ⧸ I)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ X.isoSpec.inv) ?_).false
      (Nonempty.some inferInstance)
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, rfl⟩)

/-- *A group acting on a scheme acts on its global functions*, by pullback along inverses:
$`g \cdot a = (\sigma(g^{-1}))^*(a)`. Pullback reverses composition, so pulling back along inverses
makes this a left action. For affine {lean}`X`, this is the ring action whose invariant quotient
{name (scope := "TauCeti.AlgebraicGeometry.Quotient.Affine")}`TauCeti.AffineInvariantQuotient.quotient`
forms. -/
@[instance_reducible]
noncomputable def Scheme.globalSectionsMulSemiringAction {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) : MulSemiringAction G Γ(X, ⊤) where
  smul g a := (σ g⁻¹).asIso.hom.appTop a
  -- In the two proofs below, `g • a` is `(σ g⁻¹)^*(a)` by the `smul` field above, and `show`
  -- states the goal in that form.
  one_smul a := show (σ 1⁻¹).asIso.hom.appTop a = a by simp
  mul_smul g h a := show (σ (g * h)⁻¹).asIso.hom.appTop a =
      (σ g⁻¹).asIso.hom.appTop ((σ h⁻¹).asIso.hom.appTop a) by
    simp only [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

/-- Under {lean}`Scheme.globalSectionsMulSemiringAction σ`, {lean}`g` acts on a global function by
pullback along {lean}`σ g⁻¹`. -/
@[simp]
theorem Scheme.globalSectionsMulSemiringAction_smul_def {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) (g : G) (a : Γ(X, ⊤)) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    g • a = (σ g⁻¹).asIso.hom.appTop a :=
  (rfl)

open Pointwise in
/-- For the action of {lean}`G` on global functions by $`g \cdot a = (\sigma(g^{-1}))^*(a)`, the
point of {lean}`Spec Γ(X, ⊤)` under $`\sigma g x` has prime ideal the translate by {lean}`g` of that
of {lean}`x`: a function vanishes at $`\sigma g x` exactly when its translate by $`g^{-1}` vanishes
at {lean}`x`. -/
theorem Scheme.toSpecΓ_apply_asIdeal_eq_smul {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) (g : G) (x : X) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (X.toSpecΓ ((σ g).asIso.hom x)).asIdeal = g • (X.toSpecΓ x).asIdeal := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  have h := congr($(Scheme.toSpecΓ_naturality (σ g).asIso.hom) x)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  ext a
  have hc := PrimeSpectrum.comap_asIdeal (σ g).asIso.hom.appTop.hom (X.toSpecΓ x)
  rw [h, Spec.map_apply, hc, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Scheme.globalSectionsMulSemiringAction_smul_def, inv_inv]

/-- For arbitrary commutative rings, a spectral map is an isomorphism over $`D(r)` exactly
when the induced map between the localizations away from {lean}`r` and its image is bijective. -/
theorem isIso_SpecMap_morphismRestrict_basicOpen_iff {R S : CommRingCat.{u}}
    (f : R ⟶ S) (r : R) :
    IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen r) ↔
      Function.Bijective (Localization.awayMap f.hom r) :=
  ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (SpecMapRestrictBasicOpenIso f r)).trans isIso_SpecMap_iff

/-- *{name}`Spec` of an intermediate ring of a localization.* Let {lean}`S` be a localization of
{lean}`R` away from {lean}`a`, and let {lean}`B` be an {lean}`R`-algebra whose map to {lean}`S` is
injective, for instance an {lean}`R`-subalgebra of {lean}`S`. Then
$`\operatorname{Spec} B \longrightarrow \operatorname{Spec} R` restricts to an isomorphism over the
basic open $`D(a)`. -/
theorem isIso_SpecMap_morphismRestrict_basicOpen_of_injective {R B : Type u} {S : Type*}
    [CommRing R] [CommRing B] [CommSemiring S] [Algebra R B] [Algebra B S] [Algebra R S]
    [IsScalarTower R B S] (a : R) [IsLocalization.Away a S]
    (h : Function.Injective (algebraMap B S)) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R B)) ∣_ PrimeSpectrum.basicOpen a) := by
  exact (isIso_SpecMap_morphismRestrict_basicOpen_iff
    (CommRingCat.ofHom (algebraMap R B)) a).mpr
    (IsLocalization.Away.bijective_awayMap_of_injective a h)

/-- On an affine open {lean}`U`, the basic open of $`f \in \Gamma(X, U)` is covered by the basic
opens of a set {lean}`s` of functions on {lean}`U` iff {lean}`f` lies in the radical of the ideal
generated by {lean}`s`. -/
theorem IsAffineOpen.basicOpen_le_iSup_basicOpen_iff {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {s : Set Γ(X, U)} {f : Γ(X, U)} :
    X.basicOpen f ≤ ⨆ g ∈ s, X.basicOpen g ↔ f ∈ (Ideal.span s).radical := by
  have key (p : Spec Γ(X, U)) (g : Γ(X, U)) :
      hU.fromSpec p ∈ X.basicOpen g ↔ g ∉ p.asIdeal := by
    rw [← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    rfl
  rw [← Ideal.span_singleton_le_iff_mem, ← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff,
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.zeroLocus_span]
  constructor
  · intro h p hp
    by_contra hf
    obtain ⟨g, hg, hpg⟩ : ∃ g ∈ s, hU.fromSpec p ∈ X.basicOpen g := by
      simpa using h ((key p f).2 fun h' ↦ hf (Set.singleton_subset_iff.2 h'))
    exact (key p g).1 hpg (hp hg)
  · intro h x hx
    obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact X.basicOpen_le f hx
    have : p ∉ PrimeSpectrum.zeroLocus s := fun hp ↦
      (key p f).1 hx (Set.singleton_subset_iff.1 (h hp))
    obtain ⟨g, hg, hpg⟩ := Set.not_subset.1 this
    simpa using ⟨g, hg, (key p g).2 hpg⟩

/-- On an affine open {lean}`U`, the basic opens $`D(g) \subseteq D(f)` lying in a covering sieve of
the basic open $`D(f)` of $`f \in \Gamma(X, U)` are defined by functions $`g` on {lean}`U` whose
ideal has {lean}`f` in its radical. -/
theorem IsAffineOpen.mem_radical_span_setOf_basicOpen_mem_sieve {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) {S : Sieve (X.basicOpen f)}
    (hS : S ∈ Opens.grothendieckTopology X (X.basicOpen f)) :
    f ∈ (Ideal.span
      {g : Γ(X, U) | ∃ h : X.basicOpen g ≤ X.basicOpen f, S (homOfLE h)}).radical := by
  rw [← hU.basicOpen_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨V, i, hi, hxV⟩ := hS x hx
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ (X.basicOpen_le f (i.le hxV))
  simp only [TopologicalSpace.Opens.mem_iSup]
  exact ⟨g, ⟨hgV.trans i.le, S.downward_closed hi (homOfLE hgV)⟩, hxg⟩

/-- The map $`\operatorname{Spec} R \longrightarrow U \subseteq S` induced by the structure map of a
$`\Gamma(S, U)`-algebra {lean}`R` on an affine open {lean}`U` sends a point {lean}`u` of
$`\operatorname{Spec} R` over the prime {lean}`s` of $`\Gamma(S, U)` to {lean}`s`. -/
theorem IsAffineOpen.spec_algebraMap_comp_fromSpec_apply {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {s : S} (hs : s ∈ U) (R : Type u) [CommRing R] [Algebra Γ(S, U) R]
    (u : Spec ↧R) [u.asIdeal.LiesOver (hU.primeIdealOf ⟨s, hs⟩).asIdeal] :
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R)) ≫ hU.fromSpec) u = s := by
  rw [Scheme.Hom.comp_apply]
  refine Eq.trans ?_ (hU.fromSpec_primeIdealOf ⟨s, hs⟩)
  congr 1
  exact PrimeSpectrum.ext <| (congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (CommRingCat.ofHom (algebraMap Γ(S, U) R)) u)).trans
    (Ideal.over_def u.asIdeal _).symm

/-- Uniqueness of the point {lean}`g v` of $`g(D(e))` over {lean}`u`: if an open immersion {lean}`g`
from $`\operatorname{Spec} A` into a scheme {lean}`Y` over $`\operatorname{Spec} R` is compatible
with $`R \to A`, a point $`g(z)` of $`g(D(e))` over {lean}`u` has $`z` over the prime {lean}`u` with
$`e \notin z`, so $`z = v` if {lean}`v` is the only such prime. -/
theorem Scheme.Hom.eq_of_comp_eq_of_forall_liesOver_eq {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {Y : Scheme.{u}} (p : Y ⟶ Spec ↧R) (g : Spec ↧A ⟶ Y) [IsOpenImmersion g]
    (hgp : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e : A) (u : Spec ↧R) (v : Spec ↧A)
    (huniq : ∀ P'' : Ideal A, P''.IsPrime → P''.LiesOver u.asIdeal → e ∉ P'' → P'' = v.asIdeal)
    (hv : g v ∈ g ''ᵁ PrimeSpectrum.basicOpen e) (w : g ''ᵁ PrimeSpectrum.basicOpen e)
    (hw : p w.val = u) : w = ⟨g v, hv⟩ := by
  obtain ⟨z, hz, hzw⟩ := w.property
  have hzu : Spec.map (CommRingCat.ofHom (algebraMap R A)) z = u := by
    rw [← hgp, Scheme.Hom.comp_apply]
    exact hzw.symm ▸ hw
  have : z.asIdeal.LiesOver u.asIdeal :=
    ⟨congr(($hzu).asIdeal).symm.trans (congrArg PrimeSpectrum.asIdeal (Spec.map_apply _ z))⟩
  obtain rfl : z = v := PrimeSpectrum.ext (huniq z.asIdeal z.isPrime this hz)
  exact Subtype.ext hzw.symm

/-- Let $`j : Y \longrightarrow X` be an open immersion and {lean}`U` a quasi-compact and
quasi-separated open of {lean}`X`, for instance an affine open, whose intersection with the image of
{lean}`j` is the basic open of $`s \in \Gamma(X, U)`. Then the sections of {lean}`Y` over
$`j^{-1} U` are the localization $`\Gamma(X, U)_s`, as a $`\Gamma(X, U)`-algebra through {lean}`j`.
-/
theorem Scheme.Hom.isLocalization_app_of_inf_opensRange_eq {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) {s : Γ(X, U)} (h : U ⊓ j.opensRange = X.basicOpen s) :
    letI := (j.app U).hom.toAlgebra
    IsLocalization.Away s Γ(Y, j ⁻¹ᵁ U) := by
  let := (j.app U).hom.toAlgebra
  have := isLocalization_basicOpen_of_qcqs hU hU' s
  -- The image `j (j⁻¹ U) = U ∩ j(Y)` is the basic open `D(s)`.
  have e : j ''ᵁ j ⁻¹ᵁ U = X.basicOpen s := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm, h]
  -- Transport along `Γ(X, D(s)) = Γ(X, j (j⁻¹ U)) ≅ Γ(Y, j⁻¹ U)`, which is compatible with the
  -- maps from `Γ(X, U)` by `Scheme.Hom.app_appIso_inv`.
  have key : X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ X.presheaf.map (eqToHom e).op =
      j.app U ≫ (j.appIso (j ⁻¹ᵁ U)).inv := by
    rw [j.app_appIso_inv, ← Functor.map_comp]
    rfl
  refine IsLocalization.isLocalization_of_algEquiv (.powers s) (AlgEquiv.ofCommutes
    (e := (X.presheaf.mapIso (eqToIso e).op ≪≫ j.appIso (j ⁻¹ᵁ U)).commRingCatIsoToRingEquiv)
    fun x ↦ ?_)
  calc _ = (j.appIso (j ⁻¹ᵁ U)).hom ((j.appIso (j ⁻¹ᵁ U)).inv (j.app U x)) :=
        congrArg (j.appIso (j ⁻¹ᵁ U)).hom congr($(key).hom x)
    _ = _ := (j.appIso (j ⁻¹ᵁ U)).inv_hom_id_apply _

/-- Let $`\iota : W \longrightarrow U` be a quasi-compact open of an affine scheme and
$`D(b) \subseteq U` a basic open contained in {lean}`W`. Then restriction of functions
$`\Gamma(U) \to \Gamma(W)` becomes bijective after inverting {lean}`b`: both sides are the functions
on $`D(b)`. -/
lemma Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le {W U : Scheme.{u}} [IsAffine U]
    (ι : W ⟶ U) [IsOpenImmersion ι] [CompactSpace W] (b : Γ(U, ⊤))
    (hb : U.basicOpen b ≤ ι.opensRange) :
    Function.Bijective (Localization.awayMap ι.appTop.hom b) := by
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated ι
  let L := Γ(W, W.basicOpen (ι.appTop b))
  let : Algebra Γ(W, ⊤) L := (W.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away (ι.appTop b) L :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ _
  let : Algebra Γ(U, ⊤) L := ((algebraMap Γ(W, ⊤) L).comp ι.appTop.hom).toAlgebra
  refine (IsLocalization.Away.bijective_awayMap_iff (L := L) ι.appTop.hom b rfl).mpr ?_
  have hpre : ι ⁻¹ᵁ U.basicOpen b = W.basicOpen (ι.appTop b) := Scheme.preimage_basicOpen_top ι b
  have : IsIso (ι.app (U.basicOpen b)) := ι.isIso_app _ hb
  let e : Γ(U, U.basicOpen b) ≅ L :=
    asIso (ι.app (U.basicOpen b)) ≪≫ W.presheaf.mapIso (eqToIso hpre.symm).op
  let : Algebra Γ(U, ⊤) Γ(U, U.basicOpen b) :=
    (U.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away b Γ(U, U.basicOpen b) :=
    (isAffineOpen_top U).isLocalization_basicOpen b
  -- `e` is compatible with the restrictions from `Γ(U)`, by naturality of `ι.app`.
  have he : U.presheaf.map (homOfLE le_top).op ≫ e.hom =
      ι.appTop ≫ W.presheaf.map (homOfLE le_top).op := by
    simp only [e, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      ι.naturality_assoc, ← Functor.map_comp]
    -- The two restrictions `W ⟶ W.basicOpen (ι.appTop b)` agree, as `W.Opens` is a preorder.
    congr 1
  refine IsLocalization.isLocalization_of_algEquiv (.powers b)
    (AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv fun x ↦ ?_)
  simpa [RingHom.algebraMap_toAlgebra, ← Iso.commRingCatIsoToRingEquiv_toRingHom] using
    congr($he x)

end AlgebraicGeometry

open AlgebraicGeometry

namespace CommRingCat

/-- A natural number is a unit in the global sections of an affine spectrum exactly when it is
a unit in the defining ring. -/
@[simp]
theorem isUnit_natCast_ΓSpec_iff (R : CommRingCat.{u}) (n : ℕ) :
    IsUnit (n : Γ(Spec R, ⊤)) ↔ IsUnit (n : R) := by
  simpa only [map_natCast] using
    (MulEquiv.isUnit_map (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm (x := (n : R)))

/-- An integer is a unit in the global sections of an affine spectrum exactly when it is a unit
in the defining ring. -/
@[simp]
theorem isUnit_intCast_ΓSpec_iff (R : CommRingCat.{u}) (m : ℤ) :
    IsUnit (m : Γ(Spec R, ⊤)) ↔ IsUnit (m : R) := by
  simpa only [map_intCast] using
    (MulEquiv.isUnit_map (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm (x := (m : R)))

end CommRingCat

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A commutative square of commutative rings $`b \circ a = d \circ c` gives a commutative square of
their spectra,
$`\operatorname{Spec} b \gg \operatorname{Spec} a = \operatorname{Spec} d \gg \operatorname{Spec} c`.
-/
lemma commSq_SpecMap_ofHom {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] {a : R →+* S} {b : S →+* T} {c : R →+* U} {d : U →+* T}
    (h : b.comp a = d.comp c) :
    CommSq (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom d))
      (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom c)) :=
  ⟨by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    h]⟩

/-- Let $`j : T \longrightarrow S` be a morphism to an affine scheme, {lean}`Y` a scheme over
{lean}`S` and {lean}`Y'` an affine scheme over {lean}`S`. If restriction of global sections
$`\Gamma(Y, \mathcal{O}) \to \Gamma(Y \times_S T, \mathcal{O})` is an isomorphism, then base change
along {lean}`j` is a bijection from morphisms $`Y \longrightarrow Y'` over {lean}`S` to morphisms
$`Y \times_S T \longrightarrow Y' \times_S T` over {lean}`T`.
-/
theorem overPullback_map_bijective_of_isIso_appTop {S T : Scheme.{u}} [IsAffine S] (j : T ⟶ S)
    {Y Y' : Over S} [IsAffine Y'.left] (h : IsIso (Limits.pullback.fst Y.hom j).appTop) :
    Function.Bijective (fun g : Y ⟶ Y' ↦ (Over.pullback j).map g) := by
  set e := Limits.pullback.fst Y.hom j
  have := h
  -- The base change of `g` is determined by its composite with the first projection.
  have hmap (g : Y ⟶ Y') : ((Over.pullback j).map g).left ≫ Limits.pullback.fst Y'.hom j =
      e ≫ g.left :=
    Limits.pullback.lift_fst _ _ _
  refine ⟨fun g g' hgg' ↦ ?_, fun φ ↦ ?_⟩
  · refine Over.OverMorphism.ext (e.eq_of_comp_eq_of_mono_appTop ?_)
    rw [← hmap, ← hmap]
    exact congrArg (fun k ↦ k.left ≫ Limits.pullback.fst Y'.hom j) hgg'
  -- The composite `χ : Y ×_S T ⟶ Y'` extends along `e`, which is an isomorphism on functions.
  set φ' : Limits.pullback Y.hom j ⟶ Limits.pullback Y'.hom j := φ.left
  have hw : φ' ≫ Limits.pullback.snd Y'.hom j = Limits.pullback.snd Y.hom j :=
    Over.w φ
  set χ := φ' ≫ Limits.pullback.fst Y'.hom j with hχ
  let ψ : Y.left ⟶ Y'.left := (e.precompEquivOfIsIsoAppTop Y'.left).symm χ
  have hψ : e ≫ ψ = χ := e.comp_precompEquivOfIsIsoAppTop_symm_apply _ _
  have hψS : ψ ≫ Y'.hom = Y.hom := e.eq_of_comp_eq_of_mono_appTop <| by
    calc e ≫ ψ ≫ Y'.hom = φ' ≫ Limits.pullback.snd Y'.hom j ≫ j := by
          rw [reassoc_of% hψ, hχ, Category.assoc, Limits.pullback.condition]
      _ = Limits.pullback.snd Y.hom j ≫ j := by rw [reassoc_of% hw]
      _ = e ≫ Y.hom := Limits.pullback.condition.symm
  refine ⟨Over.homMk ψ hψS, Over.OverMorphism.ext ?_⟩
  dsimp only
  apply Limits.pullback.hom_ext
  · exact (hmap _).trans hψ
  · exact (Limits.pullback.lift_snd _ _ _).trans hw.symm

/-- Let $`f : R \longrightarrow S` be a ring map and {lean}`W` an open of {lean}`Spec S` from which
{lean}`S` is recovered: the restriction {lean}`Γ(Spec S, ⊤) → Γ(W, ⊤)` is bijective. If a scheme
{lean}`X` over {lean}`Spec R` is identified with {lean}`W` over {lean}`Spec R`, then the map
$`R \to \Gamma(X, \top)` induced by {lean}`X ⟶ Spec R` is {lean}`f` followed by an isomorphism. -/
theorem Spec.exists_isIso_appTop_eq_comp_of_bijective {R S : CommRingCat.{u}} (f : R ⟶ S)
    {X : Scheme.{u}} (p : X ⟶ Spec R) (W : (Spec S).Opens)
    (hW : Function.Bijective W.ι.appTop) (e : X ≅ W.toScheme)
    (he : e.hom ≫ W.ι ≫ Spec.map f = p) :
    ∃ σ : S ⟶ Γ(X, ⊤), IsIso σ ∧ (Scheme.ΓSpecIso R).inv ≫ p.appTop = f ≫ σ := by
  have : IsIso W.ι.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hW
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  refine ⟨(Scheme.ΓSpecIso S).inv ≫ W.ι.appTop ≫ e.hom.appTop, inferInstance, ?_⟩
  simp only [← he, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]

/-- If an open subscheme {lean}`U` of $`\operatorname{Spec} A` is the basic open $`D(t)`, its ring
of functions is the localization $`A_t`, as an {lean}`A`-algebra through restriction from
$`\operatorname{Spec} A`. -/
theorem Spec.isLocalization_away_of_eq_basicOpen {A : Type u} [CommRing A]
    {U : (Spec (.of A)).Opens} {t : A} (ht : U = PrimeSpectrum.basicOpen t) :
    letI := ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop).hom.toAlgebra
    IsLocalization.Away t Γ(U.toScheme, ⊤) := by
  let : Algebra Γ(Spec (.of A), ⊤) Γ(Spec (.of A), U.ι ''ᵁ ⊤) :=
    ((Spec (.of A)).presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op).hom.toAlgebra
  -- Over `Γ(Spec A, ⊤)`, this is the localization of an affine scheme at a basic open.
  have : IsLocalization.Away ((Scheme.ΓSpecIso (.of A)).inv t) Γ(Spec (.of A), U.ι ''ᵁ ⊤) :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_of_eq_basicOpen _ (homOfLE le_top)
      (by rw [Scheme.Opens.ι_image_top, basicOpen_eq_of_affine]; exact ht)
  -- Transport the base ring along `Γ(Spec A, ⊤) ≅ A`.
  have := IsLocalization.isLocalization_of_base_ringEquiv
    (.powers ((Scheme.ΓSpecIso (.of A)).inv t)) Γ(Spec (.of A), U.ι ''ᵁ ⊤)
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso (.of A)).inv t) = t := (Scheme.ΓSpecIso (.of A)).inv_hom_id_apply t
  -- The transported algebra structure is restriction precomposed with `(ΓSpecIso A).inv`, which is
  -- the algebra structure of the statement by definition.
  rwa [Submonoid.map_powers, he] at this

/-- Let {lean}`U` be a quasi-compact open subscheme of {lean}`Spec R` and $`f : V \longrightarrow U`
an affine morphism. If an {lean}`R`-algebra {lean}`B` with a map
$`h : B \longrightarrow \Gamma(V, \top)` exhibits $`\Gamma(V, \top)` as the pushout
$`\Gamma(U, \top) \otimes_{R} B`, then {lean}`V` is the restriction of {lean}`Spec B` to {lean}`U`,
with {lean}`V ⟶ Spec B` induced by {lean}`h`. -/
theorem Spec.isPullback_toSpecΓ_of_isPushout {R : CommRingCat.{u}} {U : (Spec R).Opens}
    [CompactSpace U] {V : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f] {B : CommRingCat.{u}}
    {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (H : IsPushout ((Scheme.ΓSpecIso R).inv ≫ U.ι.appTop) g f.appTop h) :
    IsPullback f (V.toSpecΓ ≫ Spec.map h) U.ι (Spec.map g) := by
  have : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion U.ι
  -- `V` is the restriction of `Spec Γ(V, ⊤)` to `U`, and `Spec Γ(V, ⊤)` that of `Spec B`.
  have hU : U.toScheme.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ U.ι.appTop) = U.ι := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  simpa only [hU] using
    (Scheme.isPullback_toSpecΓ_toSpecΓ f).paste_vert (isPullback_SpecMap_of_isPushout _ _ _ _ H)

/-- Let {lean}`p : Y ⟶ Spec R` be a morphism from a quasi-compact quasi-separated scheme,
$`r \in R`, and $`j : Z \longrightarrow Y` an open immersion onto the preimage of the basic open
$`D(r)`. Then $`\Gamma(Z, \top)` is the localization of $`\Gamma(Y, \top)` away from the image of
{lean}`r`, as a $`\Gamma(Y, \top)`-algebra through {lean}`j`. -/
theorem Spec.isLocalization_away_of_opensRange_eq {R : CommRingCat.{u}} {Y Z : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (p : Y ⟶ Spec R) (j : Z ⟶ Y) [IsOpenImmersion j]
    {r : R} (hj : j.opensRange = p ⁻¹ᵁ PrimeSpectrum.basicOpen r) :
    letI := j.appTop.hom.toAlgebra
    IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r) Γ(Z, ⊤) :=
  j.isLocalization_app_of_inf_opensRange_eq isCompact_univ isQuasiSeparated_univ <| by
    rw [top_inf_eq, hj, ← basicOpen_eq_of_affine, Scheme.preimage_basicOpen_top,
      CommRingCat.comp_apply]

/-- Let $`f : V \longrightarrow U` be a morphism from a quasi-compact quasi-separated scheme to an
open subscheme {lean}`U` of {lean}`Spec R`, and $`r \in R`. The functions on the part of {lean}`V`
over the basic open $`D(r)` are the localization of $`\Gamma(V, \top)` away from the image of
{lean}`r`, as a $`\Gamma(V, \top)`-algebra by restriction. -/
theorem Spec.isLocalization_away_pullback_fst_ι_basicOpen {R : CommRingCat.{u}}
    {U : (Spec R).Opens} {V : Scheme.{u}} [CompactSpace V] [QuasiSeparatedSpace V] (f : V ⟶ U)
    (r : R) :
    letI := (Limits.pullback.fst f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι).appTop.hom.toAlgebra
    IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) r)
      Γ(Limits.pullback f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι, ⊤) :=
  Spec.isLocalization_away_of_opensRange_eq (f ≫ U.ι) _ <| by
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
    exact (Scheme.Hom.comp_preimage f U.ι _).symm

/-- Let {lean}`U` be an open subscheme of {lean}`Spec R`, $`f : V \longrightarrow U` an affine
morphism from a quasi-compact scheme, and $`r \in R` with $`D(r) \subseteq U`. If an
{lean}`R`-algebra {lean}`B` with a map $`h : B \longrightarrow \Gamma(V, \top)` of
{lean}`R`-algebras becomes isomorphic to $`\Gamma(V, \top)` after inverting {lean}`r`, then the part
of {lean}`V` over $`D(r)` is the restriction of {lean}`Spec B` to $`D(r)`. -/
private theorem Spec.isPullback_pullback_ι_basicOpen_of_bijective_awayMap {R : CommRingCat.{u}}
    {U : (Spec R).Opens} {V : Scheme.{u}} [CompactSpace V] (f : V ⟶ U) [IsAffineHom f]
    {B : CommRingCat.{u}} {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (hgh : g ≫ h = (Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) {r : R}
    (hr : PrimeSpectrum.basicOpen r ≤ U)
    (hs : Function.Bijective (Localization.awayMap h.hom (g r))) :
    IsPullback (Limits.pullback.snd f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι)
      (Limits.pullback.fst f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι ≫ V.toSpecΓ ≫ Spec.map h)
      ((U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι ≫ U.ι) (Spec.map g) := by
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated (f ≫ U.ι)
  set E : (Spec R).Opens := PrimeSpectrum.basicOpen r
  set D : U.toScheme.Opens := U.ι ⁻¹ᵁ E
  -- Apply the pushout criterion to the part of `V` over `D(r)`, a scheme over `W = D(r)`.
  let W := U.ι ''ᵁ D
  have hDr : W = E := (U.ι.image_preimage_eq_opensRange_inf E).trans <| by
    rw [Scheme.Opens.opensRange_ι, inf_eq_right]
    exact hr
  let e := U.ι.isoImage D
  have : CompactSpace W := isCompact_iff_compactSpace.mp <| by
    rw [hDr]; exact PrimeSpectrum.isCompact_basicOpen r
  let f' := Limits.pullback.snd f D.ι ≫ e.hom
  let h' := h ≫ (Limits.pullback.fst f D.ι).appTop
  have : IsAffineHom f' :=
    have : IsAffineHom (Limits.pullback.snd f D.ι) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) (.of_hasPullback _ _) ‹_›
    inferInstanceAs (IsAffineHom (Limits.pullback.snd f D.ι ≫ e.hom))
  have hpush : IsPushout ((Scheme.ΓSpecIso R).inv ≫ W.ι.appTop) g f'.appTop h' := by
    let := ((Scheme.ΓSpecIso R).inv ≫ W.ι.appTop).hom.toAlgebra
    let := h'.hom.toAlgebra
    have : IsLocalization.Away r Γ(W, ⊤) := Spec.isLocalization_away_of_eq_basicOpen hDr
    -- The part of `V` over `D(r)` has functions `Γ(V, ⊤)_r`, which is `B_r` by hypothesis.
    have : IsLocalization (Submonoid.map g.hom (.powers r)) Γ(Limits.pullback f D.ι, ⊤) := by
      let := (Limits.pullback.fst f D.ι).appTop.hom.toAlgebra
      have hK := Spec.isLocalization_away_pullback_fst_ι_basicOpen f r
      rw [← hgh, CommRingCat.comp_apply] at hK
      rw [Submonoid.map_powers]
      -- The algebra maps out of `Γ(V, ⊤)` and `B` are restriction and `h'`, by definition of
      -- `RingHom.toAlgebra`.
      exact (IsLocalization.Away.bijective_awayMap_iff (L := Γ(Limits.pullback f D.ι, ⊤)) h.hom
        (g r) (CommRingCat.hom_comp h (Limits.pullback.fst f D.ι).appTop).symm).mp hs
    have hw : (Scheme.ΓSpecIso R).inv ≫ W.ι.appTop ≫ f'.appTop = g ≫ h' := by
      rw [← Scheme.Hom.comp_appTop, show f' ≫ W.ι = Limits.pullback.fst f D.ι ≫ f ≫ U.ι by
        simp [f', e, W, Limits.pullback.condition_assoc], Scheme.Hom.comp_appTop,
        reassoc_of% hgh]
    exact (CommRingCat.isPushout_of_isLocalization g.hom f'.appTop.hom
      congr(($hw).hom) (.powers r)).flip
  refine (Spec.isPullback_toSpecΓ_of_isPushout f' hpush).of_iso (Iso.refl _) e.symm (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [f']
  · simp [h', Scheme.toSpecΓ_naturality_assoc]
  · simp [e]
  · simp

/-- Let {lean}`U` be a quasi-compact open subscheme of {lean}`Spec R`, covered by the basic opens
$`D(r)` for $`r` in a set {lean}`s`, and $`f : V \longrightarrow U` an affine morphism. If an
{lean}`R`-algebra {lean}`B` with a map $`h : B \longrightarrow \Gamma(V, \top)` of
{lean}`R`-algebras becomes isomorphic to $`\Gamma(V, \top)` after inverting each $`r \in s`, then
{lean}`V` is the restriction of {lean}`Spec B` to {lean}`U`, with {lean}`V ⟶ Spec B` induced by
{lean}`h`. -/
theorem Spec.isPullback_toSpecΓ_of_bijective_awayMap {R : CommRingCat.{u}}
    {U : (Spec R).Opens} [CompactSpace U] {V : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f]
    {B : CommRingCat.{u}} {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (hgh : g ≫ h = (Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) {s : Set R}
    (hU : U = ⨆ r : s, PrimeSpectrum.basicOpen r.val)
    (hs : ∀ r ∈ s, Function.Bijective (Localization.awayMap h.hom (g r))) :
    IsPullback f (V.toSpecΓ ≫ Spec.map h) U.ι (Spec.map g) := by
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
  let D (r : s) : U.toScheme.Opens := U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r.val
  have hD : ⨆ r, D r = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : U.ι x ∈ ⨆ r : s, PrimeSpectrum.basicOpen r.val := hU ▸ x.property
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨r, hr⟩
  -- Being a pullback is checked on the cover of `U` by the opens `D(r)`, whose members are the
  -- inclusions of the `D r` by definition.
  refine Scheme.isPullback_of_openCover _ _ _ _ (U.toScheme.openCoverOfIsOpenCover D hD)
    fun (r : s) ↦ Spec.isPullback_pullback_ι_basicOpen_of_bijective_awayMap f hgh ?_
      (hs r.val r.property)
  rw [hU]
  exact le_iSup (fun r : s ↦ (PrimeSpectrum.basicOpen r.val : (Spec R).Opens)) r

/-- Let {lean}`Y` be a quasi-compact quasi-separated scheme over {lean}`Spec R`, for instance an
affine one, {lean}`U` a quasi-compact open subscheme of {lean}`Spec R` and $`r \in R` with
$`D(r) \subseteq U`. Restriction of functions from {lean}`Y` to its part over {lean}`U` becomes
bijective after inverting the image of {lean}`r`: both sides are then the functions on the part of
{lean}`Y` over $`D(r)`. -/
theorem Spec.bijective_awayMap_appTop_pullback_fst_ι {R : CommRingCat.{u}}
    {U : (Spec R).Opens} [CompactSpace U] {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (p : Y ⟶ Spec R) {r : R}
    (hr : PrimeSpectrum.basicOpen r ≤ U) :
    Function.Bijective (Localization.awayMap (Limits.pullback.fst p U.ι).appTop.hom
      (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r)) := by
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let D : U.toScheme.Opens := U.ι ⁻¹ᵁ E
  let P : Scheme.{u} := Limits.pullback p U.ι
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd p U.ι)
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.fst p U.ι)
  let i := Limits.pullback.fst (Limits.pullback.snd p U.ι) D.ι
  -- The functions on the part of `Y` over `D(r)` are a localization of the functions on its part
  -- over `U` ...
  let := i.appTop.hom.toAlgebra
  have hP := Spec.isLocalization_away_pullback_fst_ι_basicOpen (Limits.pullback.snd p U.ι) r
  rw [← Limits.pullback.condition, Scheme.Hom.comp_appTop, ← Category.assoc,
    CommRingCat.comp_apply] at hP
  -- ... and of `Γ(Y, ⊤)`, since this part is the basic open of `r` in `Y`.
  let := (i ≫ Limits.pullback.fst p U.ι).appTop.hom.toAlgebra
  have : IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r)
      Γ(Limits.pullback (Limits.pullback.snd p U.ι) D.ι, ⊤) :=
    Spec.isLocalization_away_of_opensRange_eq p _ <| by
      -- Its image in `Y` is the preimage of `U ⊓ D(r) = D(r)`.
      simpa [i, D, Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_pullbackFst,
        IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
          (IsPullback.of_hasPullback p U.ι).flip, Scheme.Hom.image_preimage_eq_opensRange_inf]
        using congrArg (p ⁻¹ᵁ ·) (inf_eq_right.mpr hr)
  exact (IsLocalization.Away.bijective_awayMap_iff _ _
    congr(($(Scheme.Hom.comp_appTop i (Limits.pullback.fst p U.ι))).hom).symm).mpr this

open TensorProduct in
/-- For a morphism $`f : T' \longrightarrow T` of affine {lean}`S`-schemes, the scheme
$`\operatorname{Spec} (\Gamma(T', \mathcal{O}) \otimes_{\Gamma(T, \mathcal{O})} \Gamma(T', \mathcal{O}))`
is an affine {lean}`S`-scheme with two maps $`g_1`, $`g_2` to {lean}`T'` that agree after composing
with {lean}`f`. Under the identification $`\kappa` of its global sections with the tensor product,
they induce the two inclusions of the factors. -/
theorem exists_affine_pair_comp_eq {S : Scheme.{u}} {T T' : Over S} (f : T' ⟶ T) [IsAffine T.left]
    [IsAffine T'.left] :
    letI := f.left.appTop.hom.toAlgebra
    ∃ (Z : Over S) (_ : IsAffine Z.left) (g₁ g₂ : Z ⟶ T')
      (κ : Γ(Z.left, ⊤) →+* Γ(T'.left, ⊤) ⊗[Γ(T.left, ⊤)] Γ(T'.left, ⊤)),
      g₁ ≫ f = g₂ ≫ f ∧ (∀ a, κ (g₁.left.appTop a) = a ⊗ₜ 1) ∧
        ∀ a, κ (g₂.left.appTop a) = 1 ⊗ₜ a := by
  algebraize [f.left.appTop.hom]
  let A := Γ(T.left, ⊤)
  let A' := Γ(T'.left, ⊤)
  -- The test scheme `Z = Spec (A' ⊗[A] A')` over `S`, with the two maps `g₁`, `g₂ : Z ⟶ T'`
  -- induced by the inclusions `χ₁`, `χ₂` of the two factors.
  let B := CommRingCat.of (A' ⊗[A] A')
  let χ₁ : A' ⟶ B := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let χ₂ : A' ⟶ B := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hχ : f.left.appTop ≫ χ₁ = f.left.appTop ≫ χ₂ := by
    ext a
    exact (Algebra.TensorProduct.algebraMap_apply (R := A) (A := A') (B := A') a).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' a)
  let ι (χ : A' ⟶ B) : Spec B ⟶ T'.left := Spec.map χ ≫ T'.left.isoSpec.inv
  have hι : ι χ₁ ≫ f.left = ι χ₂ ≫ f.left := by
    simp only [ι, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Spec.map_comp_assoc, hχ]
  let κ := (Scheme.ΓSpecIso B).hom.hom
  have hκ (χ : A' ⟶ B) (a : A') : κ ((ι χ).appTop a) = χ a := by
    have h : (ι χ).appTop ≫ (Scheme.ΓSpecIso B).hom = χ := by
      rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop, Category.assoc,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact congr(($h).hom a)
  let Z : Over S := Over.mk (ι χ₁ ≫ T'.hom)
  have : IsAffine Z.left := inferInstanceAs (IsAffine (Spec B))
  let g₁ : Z ⟶ T' := Over.homMk (ι χ₁)
  let g₂ : Z ⟶ T' := Over.homMk (ι χ₂) (by
    dsimp only [Z, Over.mk_hom]
    rw [← Over.w f, reassoc_of% hι])
  exact ⟨Z, this, g₁, g₂, κ, Over.OverMorphism.ext hι, hκ χ₁, hκ χ₂⟩

end TauCeti.AlgebraicGeometry

open scoped AlgebraicGeometry

/-- A finite subset of an affine open has a basic-open neighbourhood contained in any
prescribed open containing the subset. -/
theorem AlgebraicGeometry.IsAffineOpen.exists_basicOpen_superset_le
    {X : AlgebraicGeometry.Scheme} {V W : X.Opens} (hV : AlgebraicGeometry.IsAffineOpen V)
    {s : Set X} (hs : s.Finite) (hsV : s ⊆ V) (hsW : s ⊆ W) :
    ∃ r : Γ(X, V), s ⊆ X.basicOpen r ∧ X.basicOpen r ≤ W := by
  classical
  let _ := hs.fintype
  let primes : s → Ideal Γ(X, V) := fun x ↦ (hV.primeIdealOf ⟨x.val, hsV x.property⟩).asIdeal
  let sections : Set Γ(X, V) := {r | X.basicOpen r ≤ W}
  have hnot : ¬ (Ideal.span sections : Set Γ(X, V)) ⊆
      ⋃ P ∈ Set.range primes, (P : Set Γ(X, V)) := by
    rw [Ideal.subset_union_prime_finite (Set.finite_range primes) ⊤ ⊤ (by
      rintro _ ⟨x, rfl⟩ _ _
      exact (hV.primeIdealOf ⟨x.val, hsV x.property⟩).isPrime)]
    rintro ⟨P, ⟨x, rfl⟩, hle⟩
    obtain ⟨r, hrW, hrx⟩ := hV.exists_basicOpen_le ⟨x.val, hsW x.property⟩ (hsV x.property)
    exact (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x.val, hsV x.property⟩ r).mp hrx
      (hle (Ideal.subset_span hrW))
  obtain ⟨r, hrI, hr⟩ := Set.not_subset.mp hnot
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    apply (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hsV hx⟩ r).mpr
    intro h
    apply hr
    exact Set.mem_iUnion.mpr ⟨primes ⟨x, hx⟩,
      Set.mem_iUnion.mpr ⟨Set.mem_range_self _, h⟩⟩
  · exact (hV.basicOpen_le_iSup_basicOpen_iff.mpr
      (Ideal.le_radical hrI)).trans (iSup₂_le fun r hr ↦ hr)

/-- An affine morphism transfers a finite affine neighbourhood from the target, and the source
neighbourhood can be chosen inside any prescribed open containing the finite set. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isAffineHom
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.IsAffineHom f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W)
    (hY : ∃ V : Y.Opens, AlgebraicGeometry.IsAffineOpen V ∧ f '' s ⊆ V) :
    ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨V, hV, hsV⟩ := hY
  have hpre := hV.preimage f
  have hsPre : s ⊆ f ⁻¹ᵁ V := fun x hx ↦ f.mem_preimage.mpr
    (hsV (Set.mem_image_of_mem f hx))
  obtain ⟨r, hsr, hrW⟩ := hpre.exists_basicOpen_superset_le hs hsPre hsW
  exact ⟨X.basicOpen r, hpre.basicOpen r, hsr, hrW⟩

namespace AlgebraicGeometry

/-- An affine test morphism factors through the complement of a zero locus exactly
when the defining ideal becomes the unit ideal. -/
lemma Scheme.Hom.range_subset_compl_zeroLocus_iff {T W : Scheme.{u}} [IsAffine W]
    (a : W ⟶ T)
    (J : Ideal Γ(T, ⊤)) :
    Set.range a ⊆ (T.zeroLocus (U := ⊤) (J : Set Γ(T, ⊤)))ᶜ ↔ J.map a.appTop.hom = ⊤ := by
  have hpre : a ⁻¹' T.zeroLocus (U := ⊤) (J : Set Γ(T, ⊤)) =
      W.zeroLocus (U := ⊤) (a.appTop.hom '' (J : Set Γ(T, ⊤))) :=
    Scheme.preimage_zeroLocus a _
  have himage : (W.toSpecΓ : W → PrimeSpectrum Γ(W, ⊤)) ''
      W.zeroLocus (U := ⊤) (a.appTop.hom '' (J : Set Γ(T, ⊤))) =
        PrimeSpectrum.zeroLocus (a.appTop.hom '' (J : Set Γ(T, ⊤))) :=
    W.toSpecΓ_image_zeroLocus _
  rw [Set.subset_compl_iff_disjoint_left, ← Set.preimage_eq_empty_iff, hpre,
    ← Set.image_eq_empty (f := (W.toSpecΓ : W → PrimeSpectrum Γ(W, ⊤))), himage,
    ← PrimeSpectrum.zeroLocus_span, ← Ideal.map_span, Ideal.span_eq]
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top

end AlgebraicGeometry
