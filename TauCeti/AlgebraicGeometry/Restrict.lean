/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import TauCeti.CategoryTheory.Comma.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting local properties of scheme morphisms

For a morphism of schemes $`f : X \longrightarrow Y` and an open $`U` of $`Y`, Mathlib's
{forward_lean}`f ∣_ U` is the restriction {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U ⟶ U`. A
property local on the target passes from this restriction to every smaller open, and from the
restrictions over a family of opens to their union. A property local on the source holds for a
morphism that has it on an open neighbourhood of every point of its source, and for a morphism out
of a binary coproduct that has it on both summands. An open immersion restricts to an isomorphism
over opens in its range. Restricting the source to an open equal to the full preimage gives a
pullback square, which transfers properties stable under base change to
{name (full := AlgebraicGeometry.Scheme.Hom.resLE)}`Scheme.Hom.resLE`. Between affine opens, a
property attached to a ring-hom property holds for
{name (full := AlgebraicGeometry.Scheme.Hom.resLE)}`Scheme.Hom.resLE` iff the ring-hom property
holds for {name (full := AlgebraicGeometry.Scheme.Hom.appLE)}`Scheme.Hom.appLE`. Dually, in a
pullback square of the inclusion of an open $`U` along $`f`, pullback of functions along the top
morphism identifies the functions on {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U` with the
global functions of the base change.

For a source open contained in the preimage of a base open,
{forward (full := AlgebraicGeometry.Scheme.Hom.resLEPullbackMap)}`Scheme.Hom.resLEPullbackMap`
identifies the base-changed source inclusion as an open immersion. A slice object whose structure
map lands in an open lifts to the slice over that open, and morphisms to objects over the open lift
along the same inclusion.

## Main results

* {forward}`AlgebraicGeometry.morphismRestrictRestrictOfLE`: for opens $`V \le U`, restricting $`f`
  over $`U` and then over the preimage of $`V` is isomorphic to restricting $`f` over $`V`.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtTarget.morphismRestrict_of_isPullback`: a target-local
  property of a pullback along an open immersion holds over the image of the immersion.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtTarget.restrict_of_le`: a property local on the target
  passes from {forward_lean}`f ∣_ U` to {forward_lean}`f ∣_ V` when $`V \le U`.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtTarget.restrict_iSup`: a property local on the target
  passes from $`f|_{U_i}` for every $`i` to $`f|_{\sup_i U_i}`.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtSource.of_forall_exists_ι_comp`: a property local on
  the source holds for $`f` if every point of $`X` has an open neighbourhood $`U` with
  $`P(f \circ \iota_U)`.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtSource.coprodDesc`: a property local on the source
  holds for {name}`CategoryTheory.Limits.coprod.desc` of $`f` and $`g` when it holds for $`f` and
  for $`g`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_le_opensRange`: an open immersion
  restricts to an isomorphism over every open contained in its range.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_resLE_of_eq`: the restriction of $`f` to an open
  $`U` of the target and an open $`V` of the source equal to
  {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U` is a pullback of $`f`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_resLEPullbackMap`: the comparison map for a
  base-changed restriction is a pullback of the source open inclusion.
* {forward}`AlgebraicGeometry.Scheme.Hom.range_resLEPullbackMap`: the range of the comparison map is
  the preimage of the source open under the ambient pullback projection.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_resLEPullbackMap_naturality`: the comparison
  maps form a pullback square along each morphism of test schemes over the base open.
* {forward}`CategoryTheory.Over.liftToOpenIso`: the lift of a slice object through an open inclusion
  maps back to an object isomorphic to the original one.
* {forward}`CategoryTheory.Over.liftToOpenHom`: a morphism to an object over the open induces a
  canonical morphism in the slice over the open.
* {forward}`AlgebraicGeometry.Scheme.Hom.range_pullbackFst_resLE`: the base change of
  $`r : T \longrightarrow U` along the restriction
  {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U ⟶ U` of $`f` has image the part of $`T` over the
  range of $`f`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_morphismRestrict_homOfLE`: for opens $`V \le U`,
  {forward_lean}`f ∣_ V` is the pullback of {forward_lean}`f ∣_ U` along the inclusion
  $`V \longrightarrow U`.
* {forward}`AlgebraicGeometry.IsAffineOpen.isPullback_morphismRestrict_isoSpec`: over an affine open
  $`U`, the restriction of $`f` to {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U`, as a morphism
  to $`\operatorname{Spec} \Gamma(Y, U)`, is the base change of $`f` along
  $`\operatorname{Spec} \Gamma(Y, U) \longrightarrow Y`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPullback_pullback_fst_preimage`: the preimage of an open
  $`U` of the source of $`f` under $`X \times_Y T \longrightarrow X` is the base change of $`U`
  along $`T \longrightarrow Y`.
* {forward}`AlgebraicGeometry.Scheme.Hom.exists_dense_open_of_comp_iso`: a property respecting
  isomorphisms that holds for the restriction of $`e \circ f` over a dense open, for an isomorphism
  $`e`, holds for the restriction of $`f` over a dense open.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_isIso_comp`: if an open immersion
  $`\iota` contains {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ V` in its range and
  $`(f \circ \iota)|_V` is an isomorphism, so is {forward_lean}`f ∣_ V`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_pullbackFst_morphismRestrict`: being an isomorphism
  over an open is preserved by base change.
* {forward}`AlgebraicGeometry.Scheme.Hom.isIso_pullbackFst_of_preimage_eq_top`: if $`f^{-1}(U)` is
  all of $`X` and $`\varphi` is an isomorphism over $`U`, the base change
  $`X \times_Y S' \longrightarrow X` is an isomorphism.
* {forward}`AlgebraicGeometry.Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict`: if $`f`
  restricts to an isomorphism over $`U`, every point of $`U` has a unique preimage under $`f`.
* {forward}`AlgebraicGeometry.HasRingHomProperty.resLE_iff`: for affine opens
  $`V \subseteq f^{-1}(U)`, a property attached to a ring-hom property $`Q` holds for
  {name (full := AlgebraicGeometry.Scheme.Hom.resLE)}`Scheme.Hom.resLE` applied to $`f`, $`U` and
  $`V` iff $`Q` holds for {name (full := AlgebraicGeometry.Scheme.Hom.appLE)}`Scheme.Hom.appLE`
  applied to $`f`, $`U` and $`V`.
* {forward}`CategoryTheory.CommSq.appLE_app_topIso_hom`: in a commutative square over the inclusion
  of an open $`U`, the two ways of pulling a function on $`U` back to the source of the square
  agree.
* {forward}`CategoryTheory.IsPullback.isIso_appLE`: in a pullback square of the inclusion of an open
  $`U` along $`f`, pullback along the top morphism identifies the functions on
  {forward_lean (ns := AlgebraicGeometry)}`f ⁻¹ᵁ U` with the global functions of the base change.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse-image open maps by an open immersion when the restriction over the
target open is an isomorphism. -/
instance Scheme.Hom.isOpenImmersion_preimage_ι_comp (U : Y.Opens)
    [IsIso (f ∣_ U)] : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  rw [← morphismRestrict_ι]
  infer_instance

/-- If the restriction over an open is an isomorphism, the image of its inverse-image open
is the whole open. -/
theorem Scheme.Hom.opensRange_preimage_ι_comp (U : Y.Opens)
    [IsIso (f ∣_ U)] :
    ((f ⁻¹ᵁ U).ι ≫ f).opensRange = U := by
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_opensRange, ← morphismRestrict_ι, ← Scheme.Hom.coe_opensRange,
    Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- Over an open {lean}`U` where {lean}`f` is an isomorphism, the part of a source open {lean}`D`
lying over {lean}`U` is the full preimage of some open contained in {lean}`U`. -/
theorem Scheme.Hom.exists_le_and_preimage_eq_inf_of_isIso_morphismRestrict
    (U : Y.Opens) (D : X.Opens) [IsIso (f ∣_ U)] :
    ∃ V : Y.Opens, V ≤ U ∧ f ⁻¹ᵁ V = (f ⁻¹ᵁ U) ⊓ D := by
  let a := (f ⁻¹ᵁ U).ι
  let V := (a ≫ f) ''ᵁ (a ⁻¹ᵁ D)
  have hVU : V ≤ U :=
    ((a ≫ f).image_le_opensRange _).trans (f.opensRange_preimage_ι_comp U).le
  refine ⟨V, hVU, ?_⟩
  -- Both preimages lie in the range of the inverse-image open's inclusion.
  calc
    f ⁻¹ᵁ V = a ''ᵁ (a ⁻¹ᵁ f ⁻¹ᵁ V) := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (f.preimage_mono hVU)]
    _ = a ''ᵁ (a ⁻¹ᵁ D) := by
      rw [← Scheme.Hom.comp_preimage]
      dsimp only [V]
      rw [Scheme.Hom.preimage_image_eq]
    _ = _ := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- For opens $`V \le U` of the target, restricting {lean}`f` over {lean}`U` and then over the
preimage of {lean}`V` is isomorphic to restricting {lean}`f` over {lean}`V`. -/
noncomputable def morphismRestrictRestrictOfLE {U V : Y.Opens} (hVU : V ≤ U) :
    Arrow.mk (f ∣_ U ∣_ U.ι ⁻¹ᵁ V) ≅ Arrow.mk (f ∣_ V) :=
  morphismRestrictRestrict f _ _ ≪≫ morphismRestrictEq f (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hVU)

/-- A property local at the target holds over the image of an open immersion if it holds
on the pullback along that immersion. -/
theorem IsZariskiLocalAtTarget.morphismRestrict_of_isPullback
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {U V : Scheme.{u}} {q : V ⟶ X} {c : V ⟶ U} {f : X ⟶ Y} {b : U ⟶ Y}
    [IsOpenImmersion b] (hbc : IsPullback q c f b) (hc : P c) :
    P (f ∣_ b.opensRange) := by
  refine (MorphismProperty.arrow_mk_iso_iff _ (morphismRestrictOpensRange _ b)).mpr ?_
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk hbc.isoPullback (Iso.refl _) ?_)).mp hc
  rw [Iso.refl_hom, Category.comp_id]
  exact hbc.isoPullback_hom_snd

/-- A property local on the target passes from the restriction over {lean}`U` to the restriction
over every open $`V \le U`. -/
theorem IsZariskiLocalAtTarget.restrict_of_le (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {f : X ⟶ Y} {U V : Y.Opens} (h : P (f ∣_ U)) (hVU : V ≤ U) :
    P (f ∣_ V) :=
  (P.arrow_mk_iso_iff (morphismRestrictRestrictOfLE f hVU)).mp
    (IsZariskiLocalAtTarget.restrict h _)

/-- A property local on the target that holds for the restrictions of {lean}`f` over a family of
opens holds for the restriction of {lean}`f` over their union. -/
theorem IsZariskiLocalAtTarget.restrict_iSup (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] {f : X ⟶ Y} {ι : Sort*} {U : ι → Y.Opens}
    (h : ∀ i, P (f ∣_ U i)) : P (f ∣_ ⨆ i, U i) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  exact ⟨_, hi, (P.arrow_mk_iso_iff (morphismRestrictRestrictOfLE f (le_iSup U i))).mpr (h i)⟩

/-- A property local on the source passes from an open to any smaller open. -/
theorem IsZariskiLocalAtSource.ι_comp_of_le {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {f : X ⟶ Y} {U V : X.Opens} (h : P (U.ι ≫ f)) (hVU : V ≤ U) :
    P (V.ι ≫ f) := by
  rw [← X.homOfLE_ι hVU, Category.assoc]
  exact IsZariskiLocalAtSource.comp h _

/-- A property local on the source holds for a morphism if every point of its source has an
open neighbourhood on which it holds. -/
theorem IsZariskiLocalAtSource.of_forall_exists_ι_comp {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {f : X ⟶ Y} (H : ∀ x, ∃ U : X.Opens, x ∈ U ∧ P (U.ι ≫ f)) :
    P f := by
  choose U hxU hU using H
  exact of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) hU

/-- A property local on the source holds for a morphism out of a binary coproduct when it holds
for its restrictions to both summands. -/
theorem IsZariskiLocalAtSource.coprodDesc {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {A B : Scheme.{u}} {f : A ⟶ Y} {g : B ⟶ Y} (hf : P f) (hg : P g) :
    P (Limits.coprod.desc f g) :=
  of_openCover (coprodOpenCover.{u, u} A B) fun i ↦ by
    rcases i with ⟨⟩ | ⟨⟩ <;> simpa [coprodOpenCover]

/-- An open immersion {lean}`f` restricts to an isomorphism over every open {lean}`V` contained in
its range. -/
theorem Scheme.Hom.isIso_morphismRestrict_of_le_opensRange [IsOpenImmersion f] {V : Y.Opens}
    (hV : V ≤ f.opensRange) : IsIso (f ∣_ V) := by
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := hV y.property
  exact ⟨⟨z, (Scheme.Hom.mem_preimage _).mpr (hz ▸ y.property)⟩,
    Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hz)⟩

/-- Restricting {lean}`f` over an open {lean}`U` of the target, with source the open
{lean}`V = f ⁻¹ᵁ U` (up to a propositional equality), gives a pullback of {lean}`f` along the
inclusion of {lean}`U`. -/
theorem Scheme.Hom.isPullback_resLE_of_eq (U : Y.Opens) {V : X.Opens} (h : V = f ⁻¹ᵁ U) :
    IsPullback (f.resLE U V h.le) V.ι U.ι f := by
  subst h
  simpa [Scheme.Hom.resLE_eq_morphismRestrict] using isPullback_morphismRestrict f U

/-- Restricting the source of a commutative square to an open and its preimage gives
another commutative square. -/
theorem _root_.CategoryTheory.CommSq.restrictSource
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
    {g' : X' ⟶ X} (H : CommSq g' f' f g) (V : X.Opens) :
    CommSq (g'.resLE V (g' ⁻¹ᵁ V) le_rfl) ((g' ⁻¹ᵁ V).ι ≫ f') (V.ι ≫ f) g :=
  (g'.isPullback_resLE_of_eq V rfl).toCommSq.vert_comp H

/-- A Cartesian square remains Cartesian after restricting its source to an open and
its preimage. -/
theorem _root_.CategoryTheory.IsPullback.restrictSource
    {X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) (V : X.Opens) :
    IsPullback (g'.resLE V (g' ⁻¹ᵁ V) le_rfl) ((g' ⁻¹ᵁ V).ι ≫ f') (V.ι ≫ f) g :=
  (g'.isPullback_resLE_of_eq V rfl).paste_vert H

/-- Let {lean}`U` be an open of the target of $`f : X \longrightarrow Y` and
$`r : T \longrightarrow U` a morphism. The base change of {lean}`r` along the restriction
{forward_lean}`f ⁻¹ᵁ U ⟶ U` of {lean}`f` maps into {lean}`T` with image the part of {lean}`T` over
the range of {lean}`f`. -/
theorem Scheme.Hom.range_pullbackFst_resLE {T : Scheme.{u}} (U : Y.Opens) (r : T ⟶ U.toScheme) :
    Set.range (Limits.pullback.fst r (f.resLE U (f ⁻¹ᵁ U) le_rfl)) =
      (r ≫ U.ι) ⁻¹' Set.range f := by
  set g := f.resLE U (f ⁻¹ᵁ U) le_rfl
  have hg (o : (f ⁻¹ᵁ U).toScheme) : U.ι (g o) = f ((f ⁻¹ᵁ U).ι o) := by
    rw [← Scheme.Hom.comp_apply, f.resLE_comp_ι, Scheme.Hom.comp_apply]
  ext v
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, Set.mem_preimage, Scheme.Hom.comp_apply]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨o, ho⟩
    rw [← ho, hg]
    exact ⟨_, rfl⟩
  · obtain ⟨x, hx⟩ := hv
    have hxO : x ∈ f ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage, hx]
      exact (r v).property
    exact ⟨(⟨x, hxO⟩ : (f ⁻¹ᵁ U).toScheme), U.ι.isOpenEmbedding.injective ((hg _).trans hx)⟩

/-- For opens $`V \le U` of the target, restricting {lean}`f` over {lean}`V` is the pullback of
restricting it over {lean}`U` along the inclusion $`V \longrightarrow U`. -/
theorem Scheme.Hom.isPullback_morphismRestrict_homOfLE {U V : Y.Opens} (hVU : V ≤ U) :
    IsPullback (X.homOfLE (f.preimage_mono hVU)) (f ∣_ V) (f ∣_ U) (Y.homOfLE hVU) := by
  -- Paste onto the pullback square of `f ∣_ U` over `U.ι`.
  refine (IsPullback.of_bot ?_ (morphismRestrict_homOfLE f V U hVU)
    (isPullback_morphismRestrict f U)).flip
  rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  exact isPullback_morphismRestrict f V

/-- Over an affine open {lean}`U` of the target, the restriction of {lean}`f` to {lean}`f ⁻¹ᵁ U`,
viewed as a morphism to {lean}`Spec Γ(Y, U)` through {lean}`hU.isoSpec`, is the base change of
{lean}`f` along {lean}`hU.fromSpec : Spec Γ(Y, U) ⟶ Y`. -/
theorem IsAffineOpen.isPullback_morphismRestrict_isoSpec {U : Y.Opens} (hU : IsAffineOpen U) :
    IsPullback (f ⁻¹ᵁ U).ι (f ∣_ U ≫ hU.isoSpec.hom) f hU.fromSpec := by
  have H := (isPullback_morphismRestrict f U).flip.paste_vert
    (IsPullback.of_vert_isIso (fst := U.ι) (snd := hU.isoSpec.hom) (f := 𝟙 Y)
      (g := hU.fromSpec) ⟨by simp [hU.isoSpec_hom_fromSpec]⟩)
  rwa [Category.comp_id] at H

/-- The preimage of an open {lean}`U` of {lean}`X` under the first projection
$`pr : X \times_Y T \longrightarrow X` is the base change of {lean}`U` along
$`t : T \longrightarrow Y`: the square with $`pr|_U`, the inclusion of $`pr^{-1}(U)` followed by the
second projection, the inclusion of {lean}`U` followed by {lean}`f`, and {lean}`t` is a pullback
square. -/
theorem Scheme.Hom.isPullback_pullback_fst_preimage (U : X.Opens) {T : Scheme.{u}}
    (t : T ⟶ Y) :
    IsPullback (Limits.pullback.fst f t ∣_ U)
      ((Limits.pullback.fst f t ⁻¹ᵁ U).ι ≫ Limits.pullback.snd f t) (U.ι ≫ f) t :=
  (isPullback_morphismRestrict _ U).paste_vert (.of_hasPullback f t)

/-- A property respecting isomorphisms that holds for the restriction of {lean}`f ≫ e.hom` over a
dense open, for an isomorphism of targets {lean}`e`, holds for the restriction of {lean}`f` over the
preimage of that open, which is dense. -/
theorem Scheme.Hom.exists_dense_open_of_comp_iso (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {Z : Scheme.{u}} (e : Y ≅ Z)
    (h : ∃ U : Z.Opens, Dense (U : Set Z) ∧ P ((f ≫ e.hom) ∣_ U)) :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ P (f ∣_ U) := by
  obtain ⟨U, hU, hP⟩ := h
  refine ⟨e.hom ⁻¹ᵁ U, hU.preimage e.hom.homeomorph.isOpenMap, ?_⟩
  rw [morphismRestrict_comp] at hP
  exact (P.cancel_right_of_respectsIso _ _).mp hP

/-- If the range of an open immersion {lean}`ι` contains {lean}`f ⁻¹ᵁ V` and {lean}`(ι ≫ f) ∣_ V` is
an isomorphism, then so is {lean}`f ∣_ V`: over {lean}`V`, the morphism {lean}`f` is $`\iota \gg f`
up to an isomorphism. -/
theorem Scheme.Hom.isIso_morphismRestrict_of_isIso_comp {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsOpenImmersion ι] {V : Y.Opens} (hV : f ⁻¹ᵁ V ≤ ι.opensRange)
    (h : IsIso ((ι ≫ f) ∣_ V)) : IsIso (f ∣_ V) := by
  have : IsIso (ι ∣_ f ⁻¹ᵁ V) := ι.isIso_morphismRestrict_of_le_opensRange hV
  rw [morphismRestrict_comp] at h
  -- `h` is passed explicitly: the source of the composite in its type is written
  -- `(ι ≫ f) ⁻¹ᵁ V` rather than `ι ⁻¹ᵁ f ⁻¹ᵁ V`, which instance search does not unfold.
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (ι ∣_ f ⁻¹ᵁ V) (f ∣_ V) _ h

/-- If $`\varphi : S' \longrightarrow Y` is an isomorphism over {lean}`U`, then the projection
$`X \times_Y S' \longrightarrow X` is an isomorphism over $`f^{-1}(U)`: it is the base change of
$`\varphi^{-1}(U) \cong U` along $`f^{-1}(U) \longrightarrow U`. -/
theorem Scheme.Hom.isIso_pullbackFst_morphismRestrict {S' : Scheme.{u}} (φ : S' ⟶ Y)
    {U : Y.Opens} (hU : IsIso (φ ∣_ U)) : IsIso (Limits.pullback.fst f φ ∣_ (f ⁻¹ᵁ U)) := by
  have s := (isPullback_morphismRestrict (Limits.pullback.fst f φ) (f ⁻¹ᵁ U)).flip.paste_horiz
    (IsPullback.of_hasPullback f φ).flip
  rw [← morphismRestrict_ι] at s
  exact (s.of_right' (isPullback_morphismRestrict φ U).flip).isIso_snd_of_isIso

/-- If $`f^{-1}(U)` is all of {lean}`X` and $`\varphi : S' \longrightarrow Y` is an isomorphism over
{lean}`U`, then the projection $`X \times_Y S' \longrightarrow X` is an isomorphism. -/
theorem Scheme.Hom.isIso_pullbackFst_of_preimage_eq_top {S' : Scheme.{u}} (φ : S' ⟶ Y)
    {U : Y.Opens} (h : f ⁻¹ᵁ U = ⊤) (hU : IsIso (φ ∣_ U)) : IsIso (Limits.pullback.fst f φ) := by
  have := f.isIso_pullbackFst_morphismRestrict φ hU
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun _ : Unit ↦ f ⁻¹ᵁ U) (by simp [h]) fun _ ↦ this

/-- If the restriction of {lean}`f` over {lean}`U` is an isomorphism, every point in {lean}`U` has a
unique preimage in the whole source of {lean}`f`. -/
theorem Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict (U : Y.Opens)
    [IsIso (f ∣_ U)] {x : Y} (hx : x ∈ U) : ∃! y : X, f y = x := by
  have hf : Function.Bijective (f ∣_ U) := by
    simpa only [Scheme.coe_homeoOfIso, asIso_hom] using
      (Scheme.homeoOfIso (asIso (f ∣_ U))).bijective
  obtain ⟨y, hy, huniq⟩ := hf.existsUnique ⟨x, hx⟩
  refine ⟨y.val, (morphismRestrict_base_coe f U y).symm.trans (congrArg Subtype.val hy),
    fun z hz ↦ ?_⟩
  have hzU : z ∈ f ⁻¹ᵁ U := (Scheme.Hom.mem_preimage f).mpr (hz.symm ▸ hx)
  have hz' : (f ∣_ U) ⟨z, hzU⟩ = ⟨x, hx⟩ :=
    Subtype.ext ((morphismRestrict_base_coe f U ⟨z, hzU⟩).trans hz)
  exact congrArg Subtype.val (huniq ⟨z, hzU⟩ hz')

/-- Let $`V \subseteq f^{-1} U` with {lean}`U` and {lean}`V` affine, and let {lean}`P` be a morphism
property attached to the ring-hom property $`Q`. Then {lean}`P` holds for the restriction
$`V \longrightarrow U` of {lean}`f` iff $`Q` holds for {lean}`f.appLE U V : Γ(Y, U) ⟶ Γ(X, V)`. -/
theorem HasRingHomProperty.resLE_iff (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    {f : X ⟶ Y} {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) : P (f.resLE U V hVU) ↔ Q (f.appLE U V hVU).hom := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  rw [HasRingHomProperty.iff_of_isAffine (P := P)]
  exact (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso f U V hVU)

/-- A square of open immersions identifying the source with the full inverse image
of the target open identifies its top arrow with the restriction of the bottom arrow. -/
noncomputable def Scheme.Hom.morphismRestrictArrowIso {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    Arrow.mk (f ∣_ j.opensRange) ≅ Arrow.mk g := by
  have hi : Set.range (f ⁻¹ᵁ j.opensRange).ι = Set.range i := by
    rw [Scheme.Opens.range_ι, he]
    rfl
  have hj : Set.range j.opensRange.ι = Set.range j := by
    rw [Scheme.Opens.range_ι]
    rfl
  refine Arrow.isoMk' (f ∣_ j.opensRange) g
    (IsOpenImmersion.isoOfRangeEq (f ⁻¹ᵁ j.opensRange).ι i hi)
    (IsOpenImmersion.isoOfRangeEq j.opensRange.ι j hj) ?_
  rw [← cancel_mono j, Category.assoc, Category.assoc, ← h,
    IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι]


/-- The source isomorphism identifying a restriction with an open square respects its inclusion. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.morphismRestrictArrowIso_hom_left_comp {U V : Scheme.{u}}
    {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    (f.morphismRestrictArrowIso g h he).hom.left ≫ i = (f ⁻¹ᵁ j.opensRange).ι := by
  simp [morphismRestrictArrowIso, Arrow.isoMk']

/-- The target isomorphism identifying a restriction with an open square respects its inclusion. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.morphismRestrictArrowIso_hom_right_comp {U V : Scheme.{u}}
    {i : U ⟶ X} {j : V ⟶ Y} (g : U ⟶ V) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (he : f ⁻¹ᵁ j.opensRange = i.opensRange) :
    (f.morphismRestrictArrowIso g h he).hom.right ≫ j = j.opensRange.ι := by
  simp [morphismRestrictArrowIso, Arrow.isoMk']

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Limits

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V)

/-- The inclusion of the restricted source into the ambient source after base change. -/
noncomputable def resLEPullbackMap (W : Over V.toScheme) :
    pullback W.hom (f.resLE V U h) ⟶ pullback (W.hom ≫ V.ι) f :=
  pullback.map _ _ _ _ (𝟙 _) U.ι V.ι (by simp) (by simp [Scheme.Hom.resLE_comp_ι])

/-- The base change of the restriction preserves the projection to the test scheme. -/
@[simp, reassoc (attr := simp)]
lemma resLEPullbackMap_fst (W : Over V.toScheme) :
    resLEPullbackMap f h W ≫ pullback.fst (W.hom ≫ V.ι) f =
      pullback.fst W.hom (f.resLE V U h) := by
  simp [resLEPullbackMap, pullback.map]

/-- The projection to the ambient source factors through the chosen open. -/
@[simp, reassoc (attr := simp)]
lemma resLEPullbackMap_snd (W : Over V.toScheme) :
    resLEPullbackMap f h W ≫ pullback.snd (W.hom ≫ V.ι) f =
      pullback.snd W.hom (f.resLE V U h) ≫ U.ι := by
  simp [resLEPullbackMap, pullback.map]

/-- The comparison map is the pullback of the inclusion of the source open. -/
lemma isPullback_resLEPullbackMap (W : Over V.toScheme) :
    IsPullback (pullback.snd W.hom (f.resLE V U h)) (resLEPullbackMap f h W) U.ι
      (pullback.snd ((Over.map V.ι).obj W).hom f) := by
  have H : IsPullback (pullback.fst W.hom (f.resLE V U h))
      (pullback.snd W.hom (f.resLE V U h)) (W.hom ≫ V.ι) (U.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f h, ← Category.comp_id (pullback.fst W.hom _)]
    exact (IsPullback.of_hasPullback W.hom (f.resLE V U h)).paste_horiz
      (IsPullback.of_horiz_isIso_mono ⟨by simp⟩)
  rw [← resLEPullbackMap_fst f h W] at H
  exact (IsPullback.of_right H (resLEPullbackMap_snd f h W)
    (IsPullback.of_hasPullback (W.hom ≫ V.ι) f)).flip

/-- Base change makes the inclusion of the restricted source an open immersion. -/
instance (W : Over V.toScheme) : IsOpenImmersion (resLEPullbackMap f h W) :=
  MorphismProperty.of_isPullback (isPullback_resLEPullbackMap f h W) inferInstance

/-- The base-changed inclusion has image the inverse image of the chosen open of the source. -/
lemma range_resLEPullbackMap (W : Over V.toScheme) :
    Set.range (resLEPullbackMap f h W) =
      pullback.snd (W.hom ≫ V.ι) f ⁻¹' (U : Set X) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, resLEPullbackMap_snd,
      Scheme.Hom.comp_apply, ← Scheme.Opens.range_ι U]
    exact ⟨_, rfl⟩
  · intro hz
    rw [Set.mem_preimage, ← Scheme.Opens.range_ι U] at hz
    obtain ⟨u, hu⟩ := hz
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_resLEPullbackMap f h W) u z hu
    exact ⟨y, hy⟩

/-- The comparison maps form a pullback square under change of the test scheme. -/
lemma isPullback_resLEPullbackMap_naturality {W W' : Over V.toScheme} (a : W' ⟶ W) :
    IsPullback ((Over.pullback (f.resLE V U h)).map a).left (resLEPullbackMap f h W')
      (resLEPullbackMap f h W) ((Over.pullback f).map ((Over.map V.ι).map a)).left := by
  refine (IsPullback.of_bot ?_ ?_ (isPullback_resLEPullbackMap f h W).flip).flip
  · simpa only [Over.pullback_map_left, pullback.lift_snd] using
      (isPullback_resLEPullbackMap f h W').flip
  · apply pullback.hom_ext <;> simp [resLEPullbackMap, Over.pullback_map_left, pullback.map]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over

open AlgebraicGeometry

variable {S : Scheme.{u}} {V : S.Opens}

/-- A slice object whose structure map lands in an open lifts to the slice over that open. -/
noncomputable def liftToOpen (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    Over V.toScheme :=
  Over.mk (IsOpenImmersion.lift V.ι W.hom (by simpa only [Scheme.Opens.range_ι] using hW))

/-- Lifting a slice object to an open leaves its underlying scheme unchanged. -/
@[simp]
lemma liftToOpen_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpen hW).left = W.left := by
  simp [liftToOpen]

/-- The lifted structure map factors the original structure map through the open. -/
@[reassoc (attr := simp)]
lemma liftToOpen_hom_ι (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpen hW).hom ≫ V.ι = eqToHom (W.liftToOpen_left hW) ≫ W.hom := by
  -- Unfold the lift so that the equality of underlying schemes is reflexive.
  change IsOpenImmersion.lift V.ι W.hom _ ≫ V.ι = 𝟙 W.left ≫ W.hom
  rw [IsOpenImmersion.lift_fac, Category.id_comp]

/-- Composing the lifted structure map with the open inclusion recovers the slice object. -/
noncomputable def liftToOpenIso (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (Over.map V.ι).obj (W.liftToOpen hW) ≅ W :=
  Over.isoMk (eqToIso (W.liftToOpen_left hW)) (by simp)

/-- The lift isomorphism is the identity on the underlying scheme. -/
@[simp]
lemma liftToOpenIso_hom_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpenIso hW).hom.left = eqToHom (W.liftToOpen_left hW) := by
  unfold liftToOpenIso
  exact (Over.isoMk_hom_left _ _).trans (eqToIso.hom _)

/-- The inverse lift isomorphism also fixes the underlying scheme. -/
@[simp]
lemma liftToOpenIso_inv_left (W : Over S) (hW : Set.range W.hom ⊆ (V : Set S)) :
    (W.liftToOpenIso hW).inv.left = eqToHom (W.liftToOpen_left hW).symm := by
  unfold liftToOpenIso
  exact (Over.isoMk_inv_left _ _).trans (eqToIso.inv _)

/-- An arrow into an object over the open lifts through the open on the same underlying map. -/
noncomputable def liftToOpenHom {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) : W.liftToOpen hW ⟶ Y :=
  Over.homMk (eqToHom (W.liftToOpen_left hW) ≫ b.left) (by
    rw [← cancel_mono V.ι, liftToOpen_hom_ι]
    simp only [Category.assoc, ← Over.map_obj_hom, Over.w])

/-- The canonical lift preserves the underlying morphism of schemes. -/
@[simp]
lemma liftToOpenHom_left {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) :
    (liftToOpenHom hW b).left = eqToHom (W.liftToOpen_left hW) ≫ b.left := by
  simp [liftToOpenHom]

/-- The canonical lift agrees with the original arrow after composing with the open inclusion. -/
lemma map_liftToOpenHom {W : Over S} (hW : Set.range W.hom ⊆ (V : Set S))
    {Y : Over V.toScheme} (b : W ⟶ (Over.map V.ι).obj Y) :
    (Over.map V.ι).map (liftToOpenHom hW b) = (W.liftToOpenIso hW).hom ≫ b := by
  apply Over.OverMorphism.ext
  simp

/-- The structure map of any object mapping to a slice object over the open lands in that open. -/
lemma range_hom_subset_of_hom_map_open {W : Over S} {Y : Over V.toScheme}
    (b : W ⟶ (Over.map V.ι).obj Y) : Set.range W.hom ⊆ (V : Set S) := by
  rw [← Over.w b, Over.map_obj_hom, ← Scheme.Opens.range_ι, ← Category.assoc]
  rintro _ ⟨w, rfl⟩
  exact ⟨(b.left ≫ Y.hom) w, (Scheme.Hom.comp_apply _ _ _).symm⟩

end CategoryTheory.Over

namespace CategoryTheory

open AlgebraicGeometry

variable {Z Y T : Scheme.{u}} {U : T.Opens} {j : Z ⟶ Y} {g : Z ⟶ U} {f : Y ⟶ T}

/-- In a commutative square over the inclusion of an open {lean}`U`, the top morphism {lean}`j` maps
all of its source into {lean}`f ⁻¹ᵁ U`. -/
theorem CommSq.top_le_preimage_preimage (h : CommSq j g f U.ι) : ⊤ ≤ j ⁻¹ᵁ f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact (Scheme.Hom.preimage_top g).ge

/-- In a commutative square over the inclusion of an open {lean}`U`, pulling a function on {lean}`U`
back to the source along {lean}`g` is pulling it back along {lean}`f` to {lean}`f ⁻¹ᵁ U` and then
along {lean}`j`. -/
theorem CommSq.appLE_app_topIso_hom (h : CommSq j g f U.ι) (r : Γ(U, ⊤)) :
    j.appLE (f ⁻¹ᵁ U) ⊤ h.top_le_preimage_preimage (f.app U (U.topIso.hom r)) = g.appTop r := by
  have hι : U.ι.appLE U ⊤ U.ι_preimage_self.ge (U.topIso.hom r) = r := by
    rw [← CommRingCat.comp_apply]
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact congr($((T.presheaf.map_comp _ _).symm.trans (T.presheaf.map_id _)) r)
  rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.congr_appLE _ h.w _ _ _
      (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; exact le_rfl),
    ← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ U.ι_preimage_self.ge (Scheme.Hom.preimage_top _).ge,
    CommRingCat.comp_apply, hι]
  exact congr($((Scheme.Hom.app_eq_appLE _).symm) r)

/-- In a pullback square of the inclusion of an open {lean}`U` along {lean}`f`, pullback of
functions along the top morphism {lean}`j` is an isomorphism {lean}`Γ(Y, f ⁻¹ᵁ U) ≅ Γ(Z, ⊤)`. -/
theorem IsPullback.isIso_appLE (h : IsPullback j g f U.ι) :
    IsIso (j.appLE (f ⁻¹ᵁ U) ⊤ h.toCommSq.top_le_preimage_preimage) := by
  -- Through the pullback square of `f ∣_ U`, `j` is an isomorphism onto `f ⁻¹ᵁ U` followed by
  -- the inclusion of this open, on whose sections over `f ⁻¹ᵁ U` pullback is an isomorphism.
  let e := h.isoIsPullback _ _ (isPullback_morphismRestrict f U).flip
  have he : e.hom ≫ (f ⁻¹ᵁ U).ι = j := h.isoIsPullback_hom_fst _ _ _
  have h2 := Scheme.Hom.appLE_comp_appLE e.hom (f ⁻¹ᵁ U).ι (f ⁻¹ᵁ U) ⊤ ⊤
    (f ⁻¹ᵁ U).ι_preimage_self.ge le_top
  simp only [he] at h2
  rw [← h2]
  have : IsIso (e.hom.appLE ⊤ ⊤ le_top) :=
    (Scheme.Hom.appLE_congr _ le_rfl rfl e.hom.preimage_top fun φ ↦ IsIso φ).mp
      (by rw [Scheme.Hom.appLE_eq_app]; infer_instance)
  infer_instance

end CategoryTheory
