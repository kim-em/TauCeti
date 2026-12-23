/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Invariants
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.RelativeSpec.Affine
public import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equalizer
import TauCeti.AlgebraicGeometry.Scheme.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# The descended scheme of a descent datum on an affine morphism

Let $`p : S' \longrightarrow S` be an affine morphism of schemes and $`D` a descent datum relative
to $`p`, in the sense of {name}`TauCeti.DescentDatum` (for $`p` and $`X`), on a scheme
$`X \longrightarrow S'` affine over $`S'`. Write $`\pi : X \longrightarrow S`, the composite of the
structure morphism of $`X` with $`p`, an affine morphism. The datum gives two morphisms over $`S`
from $`S' \times_S X` to $`X`: the action $`(s, x) \mapsto s \cdot x` and the second projection
$`(s, x) \mapsto x`. On functions, these are two morphisms of quasi-coherent
$`\mathcal{O}_S`-algebras
$`\pi_* \mathcal{O}_X \longrightarrow (\pi')_* \mathcal{O}_{S' \times_S X}`, and this file defines
the _descended scheme_ {forward}`TauCeti.DescentDatum.descended` of $`D` as the relative spectrum
over $`S` of their equalizer
({name (full := CategoryTheory.CommMon.equalizerSubalgebraPresheaf)}`CommMon.equalizerSubalgebraPresheaf`).
Over an affine open $`U` of $`S` it is the spectrum of the functions on $`\pi^{-1} U` which are
invariant under the descent datum
({name (full := CategoryTheory.CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover)}`CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover`);
this is the global form of the invariant subalgebra {name}`TauCeti.Algebra.DescentDatum.descended`
used over an affine base.

The quotient map {forward}`TauCeti.DescentDatum.toDescended` of $`D`, from $`X` to
{forward}`TauCeti.DescentDatum.descended` of $`D` lies over $`S` and is invariant under the action
({forward (full := TauCeti.DescentDatum.act_toDescended)}`DescentDatum.act_toDescended`).
Consequently it induces a morphism of descent data
{forward}`TauCeti.DescentDatum.toBaseChangeDescended` of $`D` (a
{name}`TauCeti.DescentDatum.Hom`) from $`D` to the canonical descent datum
{name}`TauCeti.DescentDatum.baseChange` on the fibre product over $`S` of
{forward}`TauCeti.DescentDatum.descended` of $`D` with $`S'`. Faithfully flat descent for affine
morphisms asserts that this comparison is an isomorphism when $`p` is flat,
so that $`D` is then effective with descended scheme
{forward}`TauCeti.DescentDatum.descended` of $`D`.

This file constructs the comparison and proves that it is an isomorphism whenever $`p` is flat
({forward (full := TauCeti.DescentDatum.isIso_toBaseChangeDescended_hom)}`DescentDatum.isIso_toBaseChangeDescended_hom`),
over an arbitrary base $`S`. Being an isomorphism is local on $`S`, so it suffices to work over an
affine open $`U` of $`S`. There the descent datum restricts to the descent datum
{name}`TauCeti.DescentDatum.pullbackAlong` of $`D` along {name}`AlgebraicGeometry.Scheme.Opens.ι` of
$`U` relative to $`U \times_S S' \longrightarrow U`, on $`X \times_{S'} (U \times_S S')`, the part
of $`X` over $`U`. Its invariant functions are the equalizer sections over $`U`, by which the chart
of $`\operatorname{descended}(D)` over $`U` is defined. Effective descent for affine schemes in
terms of invariant functions
({name (full := TauCeti.DescentDatum.isPushout_invariants)}`DescentDatum.isPushout_invariants`) then
shows that the part of $`X` over $`U` is the base change of this chart.

## Main declarations

* {forward_lean}`TauCeti.DescentDatum.actAlgebraMap D` and
  {forward_lean}`TauCeti.DescentDatum.sndAlgebraMap p X`: pullback of functions along the action and
  along the second projection;
* {forward}`TauCeti.DescentDatum.descended` of $`D`: the descended scheme, affine over $`S`,
  identified with the relative spectrum of the equalizer by
  {forward}`TauCeti.DescentDatum.descended_left` and {forward}`TauCeti.DescentDatum.descended_hom`;
* {forward}`TauCeti.DescentDatum.toDescended` of $`D`: the quotient map from $`X` to
  {forward}`TauCeti.DescentDatum.descended` of $`D` over $`S`, with
  {forward}`TauCeti.DescentDatum.relativeSpecFunctionsToScheme_toDescended` and
  {forward}`TauCeti.DescentDatum.act_toDescended`;
* {forward}`TauCeti.DescentDatum.toBaseChangeDescended` of $`D`: the comparison morphism of descent
  data from $`D` to the canonical descent datum on the base change of
  $`\operatorname{descended}(D)`;
* {forward}`TauCeti.DescentDatum.isIso_toBaseChangeDescended_hom`: for $`p` flat, the comparison is
  an isomorphism, so that $`D` is effective with descended scheme
  {forward}`TauCeti.DescentDatum.descended` of $`D`;
* {forward}`TauCeti.DescentDatum.isPullback_toDescended`: for $`p` flat, $`X` is the base change of
  $`\operatorname{descended}(D)` along $`p`, through the quotient map.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental_ (SGA 1), Exposé VIII,
  Théorème 2.1.
* The Stacks Project, Chapter _Descent_, Section _Descent data for schemes over schemes_.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace DescentDatum

universe u

noncomputable section

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [IsAffineHom p] {X : Over S'} [IsAffineHom X.hom]
  (D : DescentDatum p X)

omit [IsAffineHom X.hom] in
/-- The structure morphism $`S' \times_S X \longrightarrow S` is affine. -/
instance isAffineHom_pullback_snd_comp :
    IsAffineHom (pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p) :=
  have : IsAffineHom (pullback.snd p (X.hom ≫ p)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›
  inferInstance

/-- Pullback of functions along the action of {lean}`D`, as a morphism of function algebras over
{lean}`S`. -/
abbrev actAlgebraMap :
    (X.hom ≫ p).pushforwardStructureAlgebra ⟶
      (pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p).pushforwardStructureAlgebra :=
  Scheme.Hom.pushforwardStructureAlgebraMap D.act D.act_comp_hom_comp

variable (p X) in
/-- Pullback of functions along the second projection $`S' \times_S X \longrightarrow X`, as a
morphism of function algebras over {lean}`S`. -/
abbrev sndAlgebraMap :
    (X.hom ≫ p).pushforwardStructureAlgebra ⟶
      (pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p).pushforwardStructureAlgebra :=
  Scheme.Hom.pushforwardStructureAlgebraMap (pullback.snd p (X.hom ≫ p)) rfl

/-- The scheme descended from a descent datum {lean}`D` on an affine morphism
$`X \longrightarrow S'`: the relative spectrum over {lean}`S` of the functions on {lean}`X` whose
pullbacks along the action and along the second projection $`S' \times_S X \longrightarrow X` agree.
-/
-- Implicitly reducible, so that morphisms into `D.descended.left` unify with morphisms into the
-- relative spectrum of the equalizer, and the equalizer lemmas rewrite them.
@[expose, implicit_reducible]
def descended : Over S :=
  Over.mk
    (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).relativeSpecToBase

/-- The underlying scheme of the descended scheme is the relative spectrum of the equalizer of
{lean}`D.actAlgebraMap` and {lean}`sndAlgebraMap p X`. -/
theorem descended_left :
    D.descended.left =
      (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).relativeSpec :=
  (rfl)

/-- The structure morphism of the descended scheme is that of the relative spectrum of the
equalizer. -/
theorem descended_hom :
    D.descended.hom = CommMon.SubalgebraPresheaf.relativeSpecToBase
      (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)) :=
  (rfl)

/-- The descended scheme is affine over {lean}`S`. -/
instance isAffineHom_descended_hom : IsAffineHom D.descended.hom := by
  rw [descended_hom]
  infer_instance

/-- The quotient map from {lean}`X` to the scheme descended from {lean}`D`. -/
def toDescended : X.left ⟶ D.descended.left :=
  inv (X.hom ≫ p).relativeSpecFunctionsToScheme ≫
    (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).relativeSpecπ

/-- Through the identification of {lean}`X` with the relative spectrum of its functions over
{lean}`S`, the quotient map is the projection {name}`CommMon.SubalgebraPresheaf.relativeSpecπ`. -/
@[reassoc]
theorem relativeSpecFunctionsToScheme_toDescended :
    (X.hom ≫ p).relativeSpecFunctionsToScheme ≫ D.toDescended =
      (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).relativeSpecπ := by
  rw [toDescended, IsIso.hom_inv_id_assoc]

/-- The quotient map lies over {lean}`S`. -/
@[reassoc (attr := simp)]
theorem toDescended_hom : D.toDescended ≫ D.descended.hom = X.hom ≫ p := by
  rw [← cancel_epi (X.hom ≫ p).relativeSpecFunctionsToScheme,
    relativeSpecFunctionsToScheme_toDescended_assoc, descended_hom,
    CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecToBase,
    Scheme.Hom.relativeSpecFunctionsToScheme_comp]

/-- The quotient map is invariant under the descent datum: $`s \cdot x` and $`x` have the same
image. -/
@[reassoc]
theorem act_toDescended :
    D.act ≫ D.toDescended = pullback.snd p (X.hom ≫ p) ≫ D.toDescended := by
  -- Both maps are, through the identifications of affine schemes over `S` with the relative
  -- spectra of their function algebras, the relative spectra of the two algebra maps, which
  -- the projection to the relative spectrum of the equalizer coequalizes.
  rw [toDescended,
    Scheme.Hom.inv_relativeSpecFunctionsToScheme_naturality_assoc D.act D.act_comp_hom_comp,
    Scheme.Hom.inv_relativeSpecFunctionsToScheme_naturality_assoc _ rfl,
    CommMon.relativeSpecMap_equalizerSubalgebraPresheaf_relativeSpecπ]

/-- The comparison morphism from {lean}`D` to the canonical descent datum on the base change
$`\operatorname{descended}(D) \times_S S'` of the descended scheme, the map sending $`x` to the pair
of its images under {lean}`D.toDescended` and {lean}`X.hom`. When it is an isomorphism, the descent
datum {lean}`D` is effective with descended scheme {lean}`D.descended`. -/
def toBaseChangeDescended : Hom D (baseChange p D.descended) where
  hom := Over.homMk (pullback.lift D.toDescended X.hom D.toDescended_hom) (pullback.lift_snd _ _ _)
  map_act := by
    apply pullback.hom_ext
    · simp [act_toDescended]
    · simp

/-- The first component of the comparison morphism is the quotient map. -/
@[reassoc (attr := simp)]
theorem toBaseChangeDescended_hom_left_fst :
    D.toBaseChangeDescended.hom.left ≫ pullback.fst D.descended.hom p = D.toDescended :=
  pullback.lift_fst _ _ _

section Effective

open Opposite

omit [IsAffineHom p] [IsAffineHom X.hom] in
variable {D} in
/-- Over an open {lean}`U` of {lean}`S`, the equalizer sections of the function algebra of
$`X \longrightarrow S` are the functions on the inverse image of {lean}`U` which become invariant
under the restriction {lean}`D.pullbackAlong U.ι` of {lean}`D` over {lean}`U`, once pulled back to
its carrier $`X \times_{S'} (U \times_S S')`, isomorphic to {lean}`(X.hom ≫ p) ⁻¹ᵁ U`. -/
private theorem mem_equalizerSections_iff {U : S.Opens} {x : Γ(X.left, (X.hom ≫ p) ⁻¹ᵁ U)} :
    ((X.hom ≫ p).pushforwardStructureAlgebraSectionsRingEquiv U).symm x ∈
        CommMon.equalizerSections D.actAlgebraMap (sndAlgebraMap p X) U ↔
      (pullback.fst X.hom (pullback.snd U.ι p)).appLE _ ⊤
          (isPullback_pullbackAlongObj U.ι X).toCommSq.top_le_preimage_preimage x ∈
        (D.pullbackAlong U.ι).invariants := by
  have hP := isPullback_pullbackAlongActionComparison (p := p) U.ι X
  have : IsIso ((pullbackAlongActionComparison (p := p) U.ι X).appLE _ ⊤
      hP.toCommSq.top_le_preimage_preimage) := hP.isIso_appLE
  -- Pulling back along a morphism `aU` of the restricted action space which the comparisons
  -- intertwine with a morphism `a` of the action space is restriction of the pullback along `a`.
  have key (a : pullback p (X.hom ≫ p) ⟶ X.left)
      (ha : a ≫ X.hom ≫ p = pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p) (aU)
      (hU : aU ≫ pullback.fst X.hom (pullback.snd U.ι p) =
        pullbackAlongActionComparison (p := p) U.ι X ≫ a) :
      aU.appTop ((pullback.fst X.hom (pullback.snd U.ι p)).appLE _ ⊤
          (isPullback_pullbackAlongObj U.ι X).toCommSq.top_le_preimage_preimage x) =
        (pullbackAlongActionComparison (p := p) U.ι X).appLE _ ⊤
          hP.toCommSq.top_le_preimage_preimage
          (a.appLE ((X.hom ≫ p) ⁻¹ᵁ U) ((pullback.snd p (X.hom ≫ p) ≫ X.hom ≫ p) ⁻¹ᵁ U)
            (by rw [← Scheme.Hom.comp_preimage, ha]) x) := by
    -- `Scheme.Hom.app_eq_appLE` states this with the open `aU ⁻¹ᵁ ⊤`, which is `⊤` only up to
    -- defeq; the `show` retypes it with `⊤` so that the composite below is well-typed.
    rw [show aU.appTop = aU.appLE ⊤ ⊤ (Scheme.Hom.preimage_top aU).ge from
        Scheme.Hom.app_eq_appLE _,
      ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact congr($(Scheme.Hom.congr_appLE _ hU _ _ _ _) x)
  rw [CommMon.mem_equalizerSections, mem_invariants_iff,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply,
    Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply, RingEquiv.apply_symm_apply,
    EmbeddingLike.apply_eq_iff_eq,
    key D.act D.act_comp_hom_comp _ (pullbackAlong_act_fst U.ι D),
    key (pullback.snd p (X.hom ≫ p)) rfl _ (pullbackAlongActionComparison_snd U.ι X).symm,
    (ConcreteCategory.bijective_of_isIso
      ((pullbackAlongActionComparison (p := p) U.ι X).appLE _ ⊤ _)).injective.eq_iff]

omit [IsAffineHom p] [IsAffineHom X.hom] in
/-- The equalizer sections over an open {lean}`U` of {lean}`S` are isomorphic to the invariant
functions of the restriction of {lean}`D` over {lean}`U`, by pullback along
$`X \times_{S'} (U \times_S S') \longrightarrow X`. -/
private noncomputable def equalizerSectionsEquiv (U : S.Opens) :
    (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).sections U ≃+*
      (D.pullbackAlong U.ι).invariants :=
  have := (isPullback_pullbackAlongObj (p := p) U.ι X).isIso_appLE
  (((X.hom ≫ p).pushforwardStructureAlgebraSectionsRingEquiv U).trans
    (RingEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((pullback.fst X.hom (pullback.snd U.ι p)).appLE _ ⊤
        (isPullback_pullbackAlongObj U.ι X).toCommSq.top_le_preimage_preimage)))).restrict _ _
    fun x ↦ by
      have h := mem_equalizerSections_iff (D := D)
        (x := (X.hom ≫ p).pushforwardStructureAlgebraSectionsRingEquiv U x)
      rwa [RingEquiv.symm_apply_apply, ← CommMon.equalizerSubalgebraPresheaf_sections] at h

omit [IsAffineHom p] [IsAffineHom X.hom] in
/-- The isomorphism {name}`equalizerSectionsEquiv` is pullback of functions along the inclusion of
the part of {lean}`X` over {lean}`U`. -/
private theorem coe_equalizerSectionsEquiv_apply (U : S.Opens)
    (x : (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).sections U) :
    (D.equalizerSectionsEquiv U x : Γ((pullbackAlongObj (p := p) U.ι X).left, ⊤)) =
      (pullback.fst X.hom (pullback.snd U.ι p)).appLE _ ⊤
        (isPullback_pullbackAlongObj U.ι X).toCommSq.top_le_preimage_preimage
        ((X.hom ≫ p).pushforwardStructureAlgebraSectionsRingEquiv U x) :=
  (rfl)

omit [IsAffineHom X.hom] in
variable (p) in
/-- Over an affine open {lean}`U` of {lean}`S`, the base change $`U \times_S S'` is affine. -/
private theorem isAffine_pullback_ι {U : S.Opens} (hU : IsAffineOpen U) :
    IsAffine (pullback U.ι p) :=
  have : IsAffine U := hU
  inferInstance

variable (p X) in
/-- Over an affine open {lean}`U` of {lean}`S`, the part $`X \times_{S'} (U \times_S S')` of
{lean}`X` over {lean}`U` is affine. -/
private theorem isAffine_pullbackAlongObj_left {U : S.Opens} (hU : IsAffineOpen U) :
    IsAffine (pullbackAlongObj (p := p) U.ι X).left :=
  have := isAffine_pullback_ι p hU
  inferInstanceAs (IsAffine (pullback X.hom (pullback.snd U.ι p)))

/-- Over an affine open {lean}`U` of {lean}`S`, effective descent for the restriction
{lean}`D.pullbackAlong U.ι` of {lean}`D`, with its invariant functions replaced by the equalizer
sections over {lean}`U`: the carrier $`X \times_{S'} (U \times_S S')` is the base change of
{name}`Spec` of the equalizer sections along $`U \times_S S' \longrightarrow U`. -/
private theorem isPullback_spec_equalizerSections [Flat p] {U : S.Opens} (hU : IsAffineOpen U) :
    IsPullback ((pullbackAlongObj (p := p) U.ι X).left.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (D.pullbackAlong U.ι).invariants.subtype) ≫
          Spec.map (CommRingCat.ofHom (D.equalizerSectionsEquiv U).toRingHom))
      (pullbackAlongObj (p := p) U.ι X).hom
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) ((CommMon.equalizerSubalgebraPresheaf
        D.actAlgebraMap (sndAlgebraMap p X)).sections U))) ≫ hU.isoSpec.inv)
      (pullback.fst U.ι p) := by
  have : IsAffine U := hU
  have := isAffine_pullback_ι p hU
  have := isAffine_pullbackAlongObj_left p X hU
  -- Effective descent for the restricted datum over the affine scheme `U`.
  have hpb : IsPullback ((pullbackAlongObj (p := p) U.ι X).left.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (D.pullbackAlong U.ι).invariants.subtype))
      (pullbackAlongObj (p := p) U.ι X).hom
      (Spec.map (CommRingCat.ofHom (D.pullbackAlong U.ι).toInvariants) ≫
        (U : Scheme).isoSpec.inv)
      (pullback.fst U.ι p) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (D.pullbackAlong U.ι).isPushout_invariants).of_iso
      (pullbackAlongObj (p := p) U.ι X).left.isoSpec.symm (Iso.refl _)
      (pullback U.ι p).isoSpec.symm (U : Scheme).isoSpec.symm (by simp)
      (by simp [Scheme.isoSpec_inv_naturality]) (by simp) (by simp [Scheme.isoSpec_inv_naturality])
  refine hpb.of_iso (Iso.refl _)
    (Scheme.Spec.mapIso (D.equalizerSectionsEquiv U).toCommRingCatIso.op) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  -- It remains to see that the functions on `S` restricted to `U` map to the invariant functions
  -- of the restricted datum as they do through the equalizer sections.
  have hr : (U.topIso.hom ≫ CommRingCat.ofHom (algebraMap Γ(S, U)
      ((CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)).sections U)) ≫
        CommRingCat.ofHom (D.equalizerSectionsEquiv U).toRingHom :
      Γ(U, ⊤) ⟶ CommRingCat.of (D.pullbackAlong U.ι).invariants) =
        CommRingCat.ofHom (D.pullbackAlong U.ι).toInvariants := by
    ext r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, D.coe_equalizerSectionsEquiv_apply,
      Subalgebra.coe_algebraMap, Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
      Scheme.Hom.pushforwardStructureAlgebra_algebraMap, coe_toInvariants]
    exact (isPullback_pullbackAlongObj (p := p) U.ι X).toCommSq.appLE_app_topIso_hom r
  rw [← hr]
  simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Iso.op_hom,
    IsAffineOpen.isoSpec_inv, Scheme.Spec_map, Quiver.Hom.unop_op, Spec.map_comp, Category.assoc]
  rw [Scheme.Opens.topIso_hom, RingEquiv.toCommRingCatIso_hom, RingEquiv.toRingHom_eq_coe]

/-- On the chart of the descended scheme over an affine open {lean}`U` of {lean}`S`, the quotient
map from $`X` to {forward}`TauCeti.DescentDatum.descended` of $`D` restricted to
$`X \times_{S'} (U \times_S S')` is {name}`Spec` of the inclusion of the equalizer sections, read as
invariant functions of the restricted datum. -/
private theorem toSpecΓ_comp_relativeSpecCover {U : S.Opens} (hU : IsAffineOpen U) :
    ((pullbackAlongObj (p := p) U.ι X).left.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (D.pullbackAlong U.ι).invariants.subtype) ≫
          Spec.map (CommRingCat.ofHom (D.equalizerSectionsEquiv U).toRingHom)) ≫
        (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap
          (sndAlgebraMap p X)).relativeSpecCover.f ⟨U, hU⟩ =
      pullback.fst X.hom (pullback.snd U.ι p) ≫ D.toDescended := by
  have := isAffine_pullbackAlongObj_left p X hU
  -- The same instance, stated for the underlying pullback on which `γ` below is defined.
  have : IsAffine (pullback X.hom (pullback.snd U.ι p)) := this
  -- Rebind the charts over `U` and the maps of rings between them at their explicit sources and
  -- targets, so that ordinary rewriting applies.
  let E := CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap (sndAlgebraMap p X)
  let cA : Spec (CommRingCat.of Γ((X.hom ≫ p).pushforwardStructureAlgebra.X, U)) ⟶
      (X.hom ≫ p).pushforwardStructureAlgebra.relativeSpec :=
    (X.hom ≫ p).pushforwardStructureAlgebra.relativeSpecCover.f ⟨U, hU⟩
  let cE : Spec (CommRingCat.of (E.sections U)) ⟶ D.descended.left :=
    E.relativeSpecCover.f ⟨U, hU⟩
  let iE : CommRingCat.of (E.sections U) ⟶
      CommRingCat.of Γ((X.hom ≫ p).pushforwardStructureAlgebra.X, U) :=
    E.sectionsPresheafι.app (op U)
  let e : CommRingCat.of Γ((X.hom ≫ p).pushforwardStructureAlgebra.X, U) ≅
      Γ(X.left, (X.hom ≫ p) ⁻¹ᵁ U) :=
    ((X.hom ≫ p).pushforwardStructureAlgebraSectionsRingEquiv U).toCommRingCatIso
  let γ := (pullback.fst X.hom (pullback.snd U.ι p)).appLE _ ⊤
    (isPullback_pullbackAlongObj (p := p) U.ι X).toCommSq.top_le_preimage_preimage
  have hA : cA ≫ (X.hom ≫ p).relativeSpecFunctionsToScheme =
      Spec.map e.inv ≫ (hU.preimage (X.hom ≫ p)).fromSpec := by
    have h := Scheme.Hom.relativeSpecCover_f_relativeSpecFunctionsToScheme (X.hom ≫ p) ⟨U, hU⟩
    rw [Scheme.Hom.pushforwardStructureAlgebraPresheafIso_inv_app] at h
    exact h
  have hA' : Spec.map e.hom ≫ cA ≫ (X.hom ≫ p).relativeSpecFunctionsToScheme =
      (hU.preimage (X.hom ≫ p)).fromSpec := by
    rw [hA, ← Spec.map_comp_assoc, e.inv_hom_id, Spec.map_id, Category.id_comp]
  have hπ : cA ≫ E.relativeSpecπ = Spec.map iE ≫ cE := E.relativeSpecCover_f_relativeSpecπ ⟨U, hU⟩
  have hq : (X.hom ≫ p).relativeSpecFunctionsToScheme ≫ D.toDescended = E.relativeSpecπ :=
    D.relativeSpecFunctionsToScheme_toDescended
  -- Through `X ≅ Spec_S (π_* 𝒪_X)`, the inclusion of `(X.hom ≫ p) ⁻¹ᵁ U` followed by the
  -- quotient map is the chart of `π_* 𝒪_X` over `U` followed by the projection to the relative
  -- spectrum of the equalizer.
  have hk : (hU.preimage (X.hom ≫ p)).fromSpec ≫ D.toDescended =
      Spec.map e.hom ≫ Spec.map iE ≫ cE := by
    rw [← hA', Category.assoc, Category.assoc, hq, hπ]
  have hj : (pullbackAlongObj (p := p) U.ι X).left.toSpecΓ ≫ Spec.map γ ≫
      (hU.preimage (X.hom ≫ p)).fromSpec = pullback.fst X.hom (pullback.snd U.ι p) := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec _ _ (isAffineOpen_top _), IsAffineOpen.fromSpec_top]
    exact (pullbackAlongObj (p := p) U.ι X).left.toSpecΓ_isoSpec_inv_assoc _
  have hring : CommRingCat.ofHom (D.equalizerSectionsEquiv U).toRingHom ≫
      CommRingCat.ofHom (D.pullbackAlong U.ι).invariants.subtype = iE ≫ e.hom ≫ γ := by
    ext x
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, iE, e,
      CommMon.SubalgebraPresheaf.sectionsPresheafι_app, RingEquiv.toCommRingCatIso_hom]
    exact D.coe_equalizerSectionsEquiv_apply U x
  -- State the goal with the rebound chart `cE`, so that `hk` and `hring` rewrite it.
  suffices h : ((pullbackAlongObj (p := p) U.ι X).left.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (D.pullbackAlong U.ι).invariants.subtype) ≫
        Spec.map (CommRingCat.ofHom (D.equalizerSectionsEquiv U).toRingHom)) ≫ cE =
      pullback.fst X.hom (pullback.snd U.ι p) ≫ D.toDescended from h
  refine Eq.trans ?_ (congrArg (· ≫ D.toDescended) hj)
  simp only [Category.assoc]
  rw [hk, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hring]

/-- Over an affine open {lean}`U` of {lean}`S`, the restriction $`X \times_{S'} (U \times_S S')` of
{lean}`X` is the base change of the descended scheme along $`U \times_S S' \longrightarrow S`,
through the quotient map. -/
private theorem isPullback_restrict [Flat p] {U : S.Opens} (hU : IsAffineOpen U) :
    IsPullback (pullback.fst X.hom (pullback.snd U.ι p) ≫ D.toDescended)
      (pullbackAlongObj (p := p) U.ι X).hom D.descended.hom (pullback.snd U.ι p ≫ p) := by
  have hB := (CommMon.equalizerSubalgebraPresheaf D.actAlgebraMap
    (sndAlgebraMap p X)).isPullback_relativeSpecCover ⟨U, hU⟩
  rw [CommMon.SubalgebraPresheaf.toSectionsPresheaf_app] at hB
  have := (D.isPullback_spec_equalizerSections hU).paste_horiz hB.flip
  rwa [D.toSpecΓ_comp_relativeSpecCover hU, pullback.condition] at this

/-- *Effective descent for affine morphisms.* If $`p : S' \longrightarrow S` is affine and flat, the
comparison from a descent datum {lean}`D` on a scheme {lean}`X` affine over {lean}`S'` to the
canonical descent datum on the base change of the descended scheme {lean}`D.descended` is an
isomorphism, over an arbitrary base {lean}`S`. So {lean}`D` is effective, with descended scheme
{lean}`D.descended`. -/
instance isIso_toBaseChangeDescended_hom [Flat p] : IsIso D.toBaseChangeDescended.hom := by
  suffices IsIso ((Over.forget S').map D.toBaseChangeDescended.hom) from
    isIso_of_reflects_iso _ (Over.forget S')
  rw [Over.forget_map]
  -- Cover `D.descended ×_S S'` by its parts over `U ×_S S'` for the affine opens `U` of `S`.
  let 𝒱 := ((Scheme.AffineZariskiSite.directedCover S).pullback₂ p).pullback₁
    (pullback.snd D.descended.hom p)
  refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := .isomorphisms Scheme) 𝒱
    fun V ↦ ?_
  -- Over `U ×_S S'`, the comparison is the comparison of two pullbacks of `D.descended ⟶ S` along
  -- `U ×_S S' ⟶ S`, which commutes with their projections.
  obtain ⟨U, hU⟩ := V
  let g : (pullbackAlongObj (p := p) U.ι X).left ⟶
      pullback (pullback.snd D.descended.hom p) (pullback.snd U.ι p) :=
    pullback.map _ _ _ _ D.toBaseChangeDescended.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hsq : IsPullback (pullback.fst X.hom (pullback.snd U.ι p)) g
      D.toBaseChangeDescended.hom.left
      (pullback.fst (pullback.snd D.descended.hom p) (pullback.snd U.ι p)) := by
    refine IsPullback.of_bot ?_ (by simp [g]) (IsPullback.of_hasPullback _ _)
    simpa [g] using IsPullback.of_hasPullback X.hom (pullback.snd U.ι p)
  have hQ := (IsPullback.of_hasPullback (pullback.snd D.descended.hom p)
    (pullback.snd U.ι p)).paste_horiz (IsPullback.of_hasPullback D.descended.hom p)
  have hg : g = ((D.isPullback_restrict hU).isoIsPullback _ _ hQ).hom := by
    apply hQ.hom_ext <;> simp [g]
  have : IsIso g := by rw [hg]; infer_instance
  exact hsq.isoPullback_inv_snd ▸ inferInstanceAs (IsIso (hsq.isoPullback.inv ≫ g))

/-- If $`p : S' \longrightarrow S` is affine and flat, {lean}`X` is the base change of the descended
scheme: the square formed by the quotient map {forward}`TauCeti.DescentDatum.toDescended` of $`D`,
from $`X` to {forward}`TauCeti.DescentDatum.descended` of $`D`, the structure morphisms
$`X \longrightarrow S'` and $`\operatorname{descended}(D) \longrightarrow S`, and {lean}`p` is
cartesian. -/
theorem isPullback_toDescended [Flat p] : IsPullback D.toDescended X.hom D.descended.hom p := by
  have : IsIso D.toBaseChangeDescended.hom.left :=
    (Over.forget S').map_isIso D.toBaseChangeDescended.hom
  exact .of_iso_pullback ⟨D.toDescended_hom⟩ (asIso D.toBaseChangeDescended.hom.left)
    D.toBaseChangeDescended_hom_left_fst D.toBaseChangeDescended.hom_left_snd

end Effective

end

end DescentDatum

end TauCeti
