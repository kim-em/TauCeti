/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected
public import TauCeti.AlgebraicGeometry.Gluing.Pushout
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Localization
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The scheme of a function field glued from two affine charts

Let $`F / k` be an algebraic function field and $`x \in F` nonzero. The places of $`F / k` at which
$`x` is regular and those at which $`x^{-1}` is regular cover all places. Their holomorphy rings are

* $`\mathcal{O}_x = \operatorname{holomorphyRing}(\{P \mid x \in \mathcal{O}_P\})`, the integral
  closure of $`k[x]` in $`F`, and
* $`\mathcal{O}_{x^{-1}} = \operatorname{holomorphyRing}(\{P \mid x^{-1} \in \mathcal{O}_P\})`, the
  integral closure of $`k[x^{-1}]` in $`F`

(for the integral closures, see
{name (scope := "TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure")}`TauCeti.restrictScalars_integralClosure_adjoin_eq_holomorphyRing`).
Both restrict to the holomorphy ring $`\mathcal{O}_{x, x^{-1}}` of the places at which $`x` is a
unit, which is the localization of $`\mathcal{O}_x` away from $`x` and of $`\mathcal{O}_{x^{-1}}`
away from $`x^{-1}` ({name}`TauCeti.isLocalization_away_holomorphyRing_inter`). Hence
$`\operatorname{Spec} \mathcal{O}_{x, x^{-1}}` is an open subscheme of both
$`\operatorname{Spec} \mathcal{O}_x` and $`\operatorname{Spec} \mathcal{O}_{x^{-1}}`, and gluing the
two charts along it, as the pushout of these two open immersions, gives the integral scheme
{forward}`TauCeti.AlgebraicGeometry.twoChartModel`; this is defined for every nonzero $`x`.

When $`x` is transcendental over $`k`, $`\operatorname{Spec} \mathcal{O}_x` and
$`\operatorname{Spec} \mathcal{O}_{x^{-1}}` are the two affine charts of a curve with function field
$`F`. For $`F = k(x)` they are $`\operatorname{Spec} k[x]` and $`\operatorname{Spec} k[x^{-1}]`,
glued into the projective line; in general they are the normalizations in $`F` of the two standard
affine charts of the projective line, and this is the gluing from which the normalization of the
projective line in $`F` is built. (When $`x` is algebraic over $`k`, $`x` and $`x^{-1}` are regular
at every place, and the construction does not have this interpretation.)

This file proves that the glued scheme is a quasi-compact integral scheme over $`k`, covered by the
two charts, and that for transcendental $`x` its function field is $`F` as a $`k`-algebra.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.twoChartModel`: the scheme glued from
  $`\operatorname{Spec} \mathcal{O}_x` and $`\operatorname{Spec} \mathcal{O}_{x^{-1}}` along
  $`\operatorname{Spec} \mathcal{O}_{x, x^{-1}}`.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.ιFinite` and
  {forward}`TauCeti.AlgebraicGeometry.twoChartModel.ιInfinity`: the open immersions of the two
  charts.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.chartCover`: the open cover by these two charts.
* the instance $`\operatorname{twoChartModel}(hF, hx)` over $`\operatorname{Spec} k`, given on each
  chart by the inclusion of the constants.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv`: for $`x` transcendental
  over $`k`, the $`k`-algebra isomorphism $`k(X) \simeq_{k} F`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isOpenImmersion_specMap_inclusion_holomorphyRing`:
  $`\operatorname{Spec}` of the restriction from the holomorphy ring of $`S` to that of
  $`S \cap \{P \mid x^{-1} \in \mathcal{O}_P\}` is an open immersion.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.isPushout`: the two charts glue along their
  overlap.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.range_ιFinite_union_range_ιInfinity`: the two
  charts cover the scheme.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.isPullback`: the two charts meet exactly in
  their overlap.
* the instance $`\operatorname{IsIntegral}(\operatorname{twoChartModel}(hF, hx))`: the scheme is
  integral.
* the instance $`\operatorname{CompactSpace}(\operatorname{twoChartModel}(hF, hx))`: the scheme is
  quasi-compact.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.fromSpec_isAffineOpen_image_ιFinite_top`: the
  canonical morphism from the spectrum of the sections of the finite chart factors through the
  chart.
* {forward}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv_germToFunctionField`: the
  isomorphism $`k(X) \simeq F` sends the germ of a function on the finite chart to that function.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section III.2 and Appendix B.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Section I.6 and Exercise II.2.12.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- *{name}`Spec` of an inclusion of holomorphy rings that inverts a single function is an open
immersion*: if $`T = S \cap \{P \mid x^{-1} \in \mathcal{O}_P\}` for a nonzero
$`x \in \mathcal{O}_S`, then
$`\operatorname{Spec} \mathcal{O}_T \to \operatorname{Spec} \mathcal{O}_S` is an open immersion, the
scheme-level form of {name}`TauCeti.isLocalization_away_holomorphyRing_inter`. -/
theorem isOpenImmersion_specMap_inclusion_holomorphyRing (hF : IsFunctionField k F)
    {S T : Set (Place k F)} (x : holomorphyRing S) (hx : (x : F) ≠ 0)
    (hT : T = S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers}) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (holomorphyRing_antitone (hT.trans_le Set.inter_subset_left))).toRingHom)) := by
  have h : holomorphyRing S ≤ holomorphyRing T :=
    holomorphyRing_antitone (hT.trans_le Set.inter_subset_left)
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower (holomorphyRing S) (holomorphyRing T) F :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (Subalgebra.coe_inclusion h a).symm
  have := isLocalization_away_holomorphyRing_inter hF x hx hT
  exact IsOpenImmersion.of_isLocalization x

namespace twoChartModel

/-- The restriction of a function regular wherever {lean}`x` is to the places at which {lean}`x` is
a unit. -/
noncomputable abbrev finiteChartRestriction (x : F) :
    holomorphyRing {P : Place k F | x ∈ P.integers} →ₐ[k]
      holomorphyRing ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers}) :=
  Subalgebra.inclusion (holomorphyRing_antitone Set.inter_subset_left)

/-- The restriction of a function regular wherever $`x^{-1}` is to the places at which {lean}`x` is
a unit. -/
noncomputable abbrev infinityChartRestriction (x : F) :
    holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers} →ₐ[k]
      holomorphyRing ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers}) :=
  Subalgebra.inclusion (holomorphyRing_antitone Set.inter_subset_right)

/-- $`\operatorname{Spec} \mathcal{O}_{x, x^{-1}} \to \operatorname{Spec} \mathcal{O}_x` is an open
immersion: the restriction to the overlap is the localization away from {lean}`x`. -/
theorem isOpenImmersion_specMap_finiteChartRestriction (hF : IsFunctionField k F) {x : F}
    (hx : x ≠ 0) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom)) :=
  isOpenImmersion_specMap_inclusion_holomorphyRing hF
    ⟨x, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩ hx rfl

/-- $`\operatorname{Spec} \mathcal{O}_{x, x^{-1}} \to \operatorname{Spec} \mathcal{O}_{x^{-1}}` is
an open immersion: the restriction to the overlap is the localization away from $`x^{-1}`. -/
theorem isOpenImmersion_specMap_infinityChartRestriction (hF : IsFunctionField k F) {x : F}
    (hx : x ≠ 0) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom)) :=
  isOpenImmersion_specMap_inclusion_holomorphyRing hF
    (T := {P | x ∈ P.integers} ∩ {P | x⁻¹ ∈ P.integers})
    ⟨x⁻¹, mem_holomorphyRing_iff.mpr fun _ hP ↦ hP⟩ (inv_ne_zero hx)
    (by rw [inv_inv, Set.inter_comm])

end twoChartModel

open twoChartModel

/-- *The scheme of {lean}`F` glued from the two charts of {lean}`x`*: the pushout of the open
immersions
$`\operatorname{Spec} \mathcal{O}_x \leftarrow \operatorname{Spec} \mathcal{O}_{x, x^{-1}} \to \operatorname{Spec} \mathcal{O}_{x^{-1}}`,
where $`\mathcal{O}_x`, $`\mathcal{O}_{x^{-1}}` and $`\mathcal{O}_{x, x^{-1}}` are the holomorphy
rings of the places at which {lean}`x`, $`x^{-1}`, and both are regular. -/
noncomputable def twoChartModel (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) : Scheme.{u} :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction hF hx
  haveI := isOpenImmersion_specMap_infinityChartRestriction hF hx
  pushout (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom))

namespace twoChartModel

variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)

/-- The finite chart $`\operatorname{Spec} \mathcal{O}_x` of {name}`twoChartModel`, on which
{lean}`x` is regular. -/
noncomputable def ιFinite :
    Spec (.of (holomorphyRing {P : Place k F | x ∈ P.integers})) ⟶ twoChartModel hF hx :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction hF hx
  haveI := isOpenImmersion_specMap_infinityChartRestriction hF hx
  pushout.inl _ _

/-- The chart at infinity $`\operatorname{Spec} \mathcal{O}_{x^{-1}}` of {name}`twoChartModel`, on
which $`x^{-1}` is regular. -/
noncomputable def ιInfinity :
    Spec (.of (holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers})) ⟶ twoChartModel hF hx :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction hF hx
  haveI := isOpenImmersion_specMap_infinityChartRestriction hF hx
  pushout.inr _ _

instance : IsOpenImmersion (ιFinite hF hx) := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  exact inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

instance : IsOpenImmersion (ιInfinity hF hx) := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  exact inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- *The two charts glue along their overlap*: {name}`twoChartModel` is the pushout of
$`\operatorname{Spec} \mathcal{O}_x \leftarrow \operatorname{Spec} \mathcal{O}_{x, x^{-1}} \to \operatorname{Spec} \mathcal{O}_{x^{-1}}`
along the two chart inclusions. -/
theorem isPushout :
    IsPushout (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom))
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom))
      (ιFinite hF hx) (ιInfinity hF hx) := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  exact IsPushout.of_hasPushout _ _

/-- The open cover by the finite chart at {name}`false` and the chart at infinity at {name}`true`.
-/
-- Keep the index and chart objects reducible so rewriting chart maps also identifies their
-- implicit source schemes, without unfolding the transported pushout cover in consumers.
@[expose, implicit_reducible]
noncomputable def chartCover : (twoChartModel hF hx).OpenCover :=
  haveI := isOpenImmersion_specMap_finiteChartRestriction hF hx
  haveI := isOpenImmersion_specMap_infinityChartRestriction hF hx
  let 𝒰 := (Scheme.pushoutOpenCover
    (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom))).pushforwardIso
      (isPushout hF hx).isoPushout.inv
  { 𝒰 with
    I₀ := Bool
    X := fun b ↦ if b then Spec (.of (holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}))
      else Spec (.of (holomorphyRing {P : Place k F | x ∈ P.integers})) }

/-- The first member of the chart cover is the finite chart inclusion. -/
@[simp]
theorem chartCover_f_false : (chartCover hF hx).f false = ιFinite hF hx := by
  -- Extended rewriting identifies the transported cover's index with `Bool`.
  erw [Scheme.Cover.pushforwardIso_f, Scheme.pushoutOpenCover_f_false,
    IsPushout.inl_isoPushout_inv]

/-- The second member of the chart cover is the chart inclusion at infinity. -/
@[simp]
theorem chartCover_f_true : (chartCover hF hx).f true = ιInfinity hF hx := by
  -- Extended rewriting identifies the transported cover's index with `Bool`.
  erw [Scheme.Cover.pushforwardIso_f, Scheme.pushoutOpenCover_f_true,
    IsPushout.inr_isoPushout_inv]

/-- The two charts agree on their overlap. -/
@[reassoc]
theorem condition :
    Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom) ≫ ιFinite hF hx =
      Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom) ≫
        ιInfinity hF hx :=
  (isPushout hF hx).w

/-- *The two charts cover {name}`twoChartModel`.* -/
theorem range_ιFinite_union_range_ιInfinity :
    Set.range (ιFinite hF hx) ∪ Set.range (ιInfinity hF hx) = Set.univ := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  exact Scheme.range_pushout_inl_union_range_pushout_inr _ _

/-- *The two charts meet.* The overlap $`\operatorname{Spec} \mathcal{O}_{x, x^{-1}}` is nonempty,
and its image lies in both charts. -/
theorem range_ιInfinity_inter_range_ιFinite_nonempty :
    (Set.range (ιInfinity hF hx) ∩ Set.range (ιFinite hF hx)).Nonempty := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (holomorphyRing
      ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers})))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  refine ⟨ιFinite hF hx
      (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom) p),
    ⟨Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom) p, ?_⟩,
    ⟨_, rfl⟩⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, condition]

/-- *The two charts meet exactly in their overlap*: the square of the gluing is also a pullback, so
$`\operatorname{Spec} \mathcal{O}_{x, x^{-1}}` is the intersection of
$`\operatorname{Spec} \mathcal{O}_x` and $`\operatorname{Spec} \mathcal{O}_{x^{-1}}` in
{name}`twoChartModel`. -/
theorem isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom))
      (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom))
      (ιFinite hF hx) (ιInfinity hF hx) := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  exact Scheme.isPullback_pushout_of_isOpenImmersion _ _

/-- *{name}`twoChartModel` is an integral scheme*: its charts are spectra of domains, glued along
the nonempty spectrum of the overlap ring. -/
instance : IsIntegral (twoChartModel hF hx) := by
  have := isOpenImmersion_specMap_finiteChartRestriction hF hx
  have := isOpenImmersion_specMap_infinityChartRestriction hF hx
  have : Nonempty (Spec (.of (holomorphyRing
      ({P : Place k F | x ∈ P.integers} ∩ {P : Place k F | x⁻¹ ∈ P.integers})))) :=
    inferInstance
  exact inferInstanceAs (IsIntegral (pushout
    (Spec.map (CommRingCat.ofHom (finiteChartRestriction (k := k) x).toRingHom))
    (Spec.map (CommRingCat.ofHom (infinityChartRestriction (k := k) x).toRingHom))))

/-- *{name}`twoChartModel` is quasi-compact*, as the union of its two affine charts. -/
instance : CompactSpace (twoChartModel hF hx) where
  isCompact_univ := by
    rw [← range_ιFinite_union_range_ιInfinity hF hx]
    exact (isCompact_range (ιFinite hF hx).continuous).union
      (isCompact_range (ιInfinity hF hx).continuous)

/-! ### The structure morphism to $`\operatorname{Spec} k` -/

/-- The structure morphism of {name}`twoChartModel` to $`\operatorname{Spec} k`, given on each chart
by the inclusion of the constants. -/
noncomputable instance : (twoChartModel hF hx).Over (Spec (.of k)) where
  hom := (isPushout hF hx).desc
    (Spec.map
      (CommRingCat.ofHom (algebraMap k (holomorphyRing {P : Place k F | x ∈ P.integers}))))
    (Spec.map
      (CommRingCat.ofHom (algebraMap k (holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}))))
    (by
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
        AlgHom.comp_algebraMap])

/-- On the finite chart, the structure morphism is {name}`Spec` of the inclusion of the constants.
-/
@[reassoc (attr := simp)]
theorem ιFinite_over : ιFinite hF hx ≫ (twoChartModel hF hx ↘ Spec (.of k)) =
    Spec.map (CommRingCat.ofHom (algebraMap k (holomorphyRing {P : Place k F | x ∈ P.integers}))) :=
  (isPushout hF hx).inl_desc _ _ _

/-- On the chart at infinity, the structure morphism is {name}`Spec` of the inclusion of the
constants. -/
@[reassoc (attr := simp)]
theorem ιInfinity_over : ιInfinity hF hx ≫ (twoChartModel hF hx ↘ Spec (.of k)) =
    Spec.map
      (CommRingCat.ofHom (algebraMap k (holomorphyRing {P : Place k F | x⁻¹ ∈ P.integers}))) :=
  (isPushout hF hx).inr_desc _ _ _

/-! ### The function field -/

instance : Nonempty (ιFinite hF hx ''ᵁ ⊤) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (holomorphyRing {P : Place k F | x ∈ P.integers}))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  exact ⟨⟨ιFinite hF hx p, p, trivial, rfl⟩⟩

/-- The finite chart is an affine open subscheme. -/
theorem isAffineOpen_image_ιFinite_top : IsAffineOpen (ιFinite hF hx ''ᵁ ⊤) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

/-- The functions on the finite chart are the functions of {lean}`F` regular wherever {lean}`x` is.
-/
noncomputable def finiteChartSectionsEquiv :
    Γ(twoChartModel hF hx, ιFinite hF hx ''ᵁ ⊤) ≃+*
      holomorphyRing {P : Place k F | x ∈ P.integers} :=
  ((ιFinite hF hx).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

/-- {name}`TauCeti.AlgebraicGeometry.twoChartModel.finiteChartSectionsEquiv` restricts a function on
the finite chart along the chart and reads it as an element of $`\mathcal{O}_x`. -/
theorem finiteChartSectionsEquiv_apply (a : Γ(twoChartModel hF hx, ιFinite hF hx ''ᵁ ⊤)) :
    finiteChartSectionsEquiv hF hx a =
      (Scheme.ΓSpecIso _).hom (((ιFinite hF hx).appIso ⊤).hom a) :=
  (rfl)

/-- On the finite chart, the functions on $`\operatorname{Spec} k` pulled back along the structure
morphism are the constants of $`\mathcal{O}_x`. -/
@[simp]
theorem finiteChartSectionsEquiv_appLE (a : Γ(Spec (.of k), ⊤)) :
    finiteChartSectionsEquiv hF hx ((twoChartModel hF hx ↘ Spec (.of k)).appLE ⊤ _ le_top a) =
      algebraMap k _ ((Scheme.ΓSpecIso (.of k)).hom a) :=
  Scheme.ΓSpecIso_appIso_hom_appLE _ _ _ (ιFinite_over hF hx) a

/-- The canonical morphism from the spectrum of the sections of the finite chart is {name}`Spec` of
the identification of these sections with $`\mathcal{O}_x`, followed by the chart inclusion. -/
theorem fromSpec_isAffineOpen_image_ιFinite_top :
    (isAffineOpen_image_ιFinite_top hF hx).fromSpec =
      Spec.map (CommRingCat.ofHom (finiteChartSectionsEquiv hF hx).symm.toRingHom) ≫
        ιFinite hF hx := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec (ιFinite hF hx)
    (isAffineOpen_image_ιFinite_top hF hx) (isAffineOpen_top _)
    (Scheme.Hom.preimage_image_eq _ _).ge
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Scheme.Hom.appIso_hom'] at h
  -- By definition, the inverse of `finiteChartSectionsEquiv` is the inverse of the isomorphism
  -- `Γ(X, ιFinite ''ᵁ ⊤) ≅ Γ(Spec 𝒪_x, ⊤) ≅ 𝒪_x`.
  change _ = Spec.map ((ιFinite hF hx).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).inv ≫ _
  rw [Iso.trans_inv, Spec.map_comp, Category.assoc, ← h, ← Spec.map_comp_assoc,
    Iso.hom_inv_id, Spec.map_id, Category.id_comp]

variable {hF hx}

/-- *The function field of {name}`twoChartModel` is {lean}`F`*, as a {lean}`k`-algebra, for
{lean}`x` transcendental over {lean}`k`. It identifies the germ of a function on the finite chart
with that function of {lean}`F`
({forward}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv_germToFunctionField`). -/
noncomputable def functionFieldEquiv (hxt : Transcendental k x) :
    (twoChartModel hF hx).functionField ≃ₐ[k] F :=
  haveI := isFractionRing_holomorphyRing_setOf_mem hF hxt
  (ιFinite hF hx).functionFieldAlgEquivOfIsOpenImmersion (ιFinite_over hF hx) F

/-- {name}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv` sends the germ of a function
on the finite chart to the corresponding function of {lean}`F`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField (hxt : Transcendental k x)
    (a : Γ(twoChartModel hF hx, ιFinite hF hx ''ᵁ ⊤)) :
    functionFieldEquiv hxt ((twoChartModel hF hx).germToFunctionField _ a) =
      finiteChartSectionsEquiv hF hx a :=
  haveI := isFractionRing_holomorphyRing_setOf_mem hF hxt
  Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion_germToFunctionField _ (ιFinite_over hF hx) F a

end twoChartModel

end TauCeti.AlgebraicGeometry
