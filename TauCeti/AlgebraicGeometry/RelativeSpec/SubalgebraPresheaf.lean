/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.RelativeSpec.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative spectrum of a presheaf of subalgebras of sections

Let $`A` be a commutative $`\mathcal{O}_x`-algebra on a scheme $`X`. A
{forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf.IsCoequifibered)}`CommMon.SubalgebraPresheaf A`
is a family of $`\Gamma(X, U)`-subalgebras $`S(U)` of the sections $`\Gamma(A, U)`, stable under
restriction. Such a family is a presheaf of rings
{forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf)}`sectionsPresheaf S`
on $`X`, under the structure presheaf and inside the sections of $`A`. When it is coequifibered over
the structure presheaf on the affine opens
({forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.IsCoequifibered)}`CommMon.SubalgebraPresheaf.IsCoequifibered`),
that is, when its sections over a basic open of an affine open are localizations, the affine schemes
$`\operatorname{Spec}(S(U))` glue, with Mathlib's relative gluing on the small affine Zariski site,
to a scheme $`\operatorname{Spec}_X(S)`
({forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpec)}`CommMon.SubalgebraPresheaf.relativeSpec`)
affine over $`X`. For quasi-coherent $`A`, the inclusions of the subalgebras glue to a morphism
{forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecπ)}`CommMon.SubalgebraPresheaf.relativeSpecπ`
from $`\operatorname{Spec}_X(A)` to $`\operatorname{Spec}_X(S)` over $`X`, which over every affine
open of $`X` is $`\operatorname{Spec}` of the inclusion. Likewise an inclusion $`S \le T` gives a
morphism $`\operatorname{Spec}_X(T) \to \operatorname{Spec}_X(S)` over $`X`, so a monotone family
of such presheaves gives a diagram of relative spectra.

This is the common construction behind the relative spectrum of an equalizer of quasi-coherent
algebras
({name (scope := "TauCeti.AlgebraicGeometry.RelativeSpec.Equalizer")}`CategoryTheory.CommMon.equalizerSubalgebraPresheaf`)
and the quotient of a scheme affine over $`X` by a finite group
({name (scope := "TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Relative.Basic")}`CategoryTheory.CommMon.invariantSubalgebraPresheaf`).

## Main declarations

* {forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf.IsCoequifibered)}`CommMon.SubalgebraPresheaf A`:
  families of subalgebras of the sections of $`A` stable under restriction, with the presheaf of
  rings
  {forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf)}`sectionsPresheaf S`,
  its structure map
  {forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf)}`toSectionsPresheaf S`
  and its inclusion
  {forward_lean (ns := CategoryTheory.CommMon.SubalgebraPresheaf)}`sectionsPresheafι S`
  into the sections of $`A`;
* {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.IsCoequifibered)}`CommMon.SubalgebraPresheaf.IsCoequifibered`:
  the localization condition under which the spectra glue, with the criterion
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.IsCoequifibered.of_isLocalizationAway)}`CommMon.SubalgebraPresheaf.IsCoequifibered.of_isLocalizationAway`;
* {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpec)}`CommMon.SubalgebraPresheaf.relativeSpec`,
  with the affine structure morphism
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecToBase)}`CommMon.SubalgebraPresheaf.relativeSpecToBase`,
  the chart description
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover)}`CommMon.SubalgebraPresheaf.isPullback_relativeSpecCover`
  and the chartwise criterion
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecToBase_iff)}`CommMon.SubalgebraPresheaf.relativeSpecToBase_iff`
  for its local properties;
* {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecπ)}`CommMon.SubalgebraPresheaf.relativeSpecπ`,
  with
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.isPullback_relativeSpecπ)}`CommMon.SubalgebraPresheaf.isPullback_relativeSpecπ`
  and
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecMap_relativeSpecπ)}`CommMon.SubalgebraPresheaf.relativeSpecMap_relativeSpecπ`;
* the partial order on presheaves of subalgebras, and for $`S \le T` the affine morphism
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecMapOfLE)}`CommMon.SubalgebraPresheaf.relativeSpecMapOfLE`
  from $`\operatorname{Spec}_X(T)` to $`\operatorname{Spec}_X(S)` over $`X`,
  which is $`\operatorname{Spec}` of the inclusion on affine charts, with its functoriality
  ({forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecMapOfLE_refl)}`relativeSpecMapOfLE_refl`,
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecMapOfLE_comp)}`relativeSpecMapOfLE_comp`)
  and its compatibility
  {forward (full := CategoryTheory.CommMon.SubalgebraPresheaf.relativeSpecπ_relativeSpecMapOfLE)}`relativeSpecπ_relativeSpecMapOfLE`
  with the morphisms from
  {name (scope := "TauCeti.AlgebraicGeometry.RelativeSpec.Basic")}`CategoryTheory.CommMon.relativeSpec`
  of $`A`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum via gluing).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

namespace CategoryTheory.CommMon

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- A family of $`\Gamma(X, U)`-subalgebras of the sections of a commutative
$`\mathcal{O}_x`-algebra {lean}`A` over the opens $`U` of {name}`X`, stable under restriction: a
sub-presheaf of rings of the sections of {lean}`A` under the structure presheaf. -/
structure SubalgebraPresheaf (A : CommMon X.Modules) where
  /-- The subalgebra of sections over {lean}`U`. -/
  sections (U : X.Opens) : Subalgebra Γ(X, U) Γ(A.X, U)
  /-- Restriction of sections preserves the subalgebras. -/
  restrictSections_mem {U V : X.Opens} (i : V ⟶ U) {x : Γ(A.X, U)} :
    x ∈ sections U → A.restrictSections i x ∈ sections V

namespace SubalgebraPresheaf

variable {A : CommMon X.Modules} (S : A.SubalgebraPresheaf)

/-- Two presheaves of subalgebras are equal when they have the same sections over every open. -/
@[ext]
lemma ext {S T : A.SubalgebraPresheaf}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U ↔ x ∈ T.sections U) : S = T := by
  obtain ⟨S, _⟩ := S
  obtain ⟨T, _⟩ := T
  congr
  exact funext fun U ↦ Subalgebra.ext (h U)

/-- Presheaves of subalgebras are ordered by inclusion of their sections over every open. -/
instance : PartialOrder A.SubalgebraPresheaf :=
  PartialOrder.lift sections fun S T h ↦ ext fun U x ↦ by rw [h]

/-- $`S \le T` exactly when the sections of {lean}`S` over every open lie in those of {lean}`T`. -/
lemma le_def {S T : A.SubalgebraPresheaf} : S ≤ T ↔ ∀ U, S.sections U ≤ T.sections U :=
  Iff.rfl

/-- The presheaf of rings {lean}`fun (U : X.Opens) ↦ S.sections U`. -/
@[expose]
def sectionsPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (S.sections U.unop)
  map i := CommRingCat.ofHom ((A.restrictSections i.unop).restrict _ _
    fun _ ↦ S.restrictSections_mem i.unop)
  map_id U := by
    ext x
    exact ConcreteCategory.congr_hom (A.sectionsPresheaf.map_id U) x.val
  map_comp i j := by
    ext x
    exact ConcreteCategory.congr_hom (A.sectionsPresheaf.map_comp i j) x.val

@[simp]
lemma sectionsPresheaf_obj (U : X.Opensᵒᵖ) :
    S.sectionsPresheaf.obj U = CommRingCat.of (S.sections U.unop) :=
  (rfl)

@[simp]
lemma sectionsPresheaf_map {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    S.sectionsPresheaf.map i =
      CommRingCat.ofHom ((A.restrictSections i.unop).restrict _ _
        fun _ ↦ S.restrictSections_mem i.unop) :=
  (rfl)

/-- The structure morphism from the structure presheaf of {name}`X`: regular functions act on
{lean}`A` through the algebra map, whose image lies in every subalgebra. -/
def toSectionsPresheaf : X.presheaf ⟶ S.sectionsPresheaf where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop) (S.sections U.unop))
  naturality {U V} i := by
    ext r
    exact Subtype.ext (A.restrictSections_algebraMap i.unop r).symm

@[simp]
lemma toSectionsPresheaf_app (U : X.Opensᵒᵖ) :
    S.toSectionsPresheaf.app U =
      CommRingCat.ofHom (algebraMap Γ(X, U.unop) (S.sections U.unop)) :=
  (rfl)

/-- The inclusion of the subalgebras into all sections of {lean}`A`. -/
def sectionsPresheafι : S.sectionsPresheaf ⟶ A.sectionsPresheaf where
  app U := CommRingCat.ofHom (S.sections U.unop).val.toRingHom
  naturality _ _ _ := (rfl)

@[simp]
lemma sectionsPresheafι_app (U : X.Opensᵒᵖ) :
    S.sectionsPresheafι.app U = CommRingCat.ofHom (S.sections U.unop).val.toRingHom :=
  (rfl)

/-- The inclusion of the subalgebras is the algebra map of the subalgebra. -/
lemma sectionsPresheafι_app_eq_algebraMap (U : X.Opens) :
    S.sectionsPresheafι.app (op U) =
      CommRingCat.ofHom (algebraMap (S.sections U) Γ(A.X, U)) :=
  (rfl)

/-- The inclusion of the subalgebras is compatible with the structure maps from the structure
presheaf. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafι :
    S.toSectionsPresheaf ≫ S.sectionsPresheafι = A.toSectionsPresheaf := by
  ext U r
  rw [NatTrans.comp_app, CommMon.toSectionsPresheaf_app]
  rfl

/-- If the algebra morphisms {lean}`f` and {lean}`g` agree on the subalgebras, the inclusion of the
subalgebras equalizes the morphisms of section rings they induce. -/
lemma sectionsPresheafι_comp_sectionsPresheafMap {B : CommMon X.Modules} {f g : A ⟶ B}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U →
      sectionsAlgHom f U x = sectionsAlgHom g U x) :
    S.sectionsPresheafι ≫ sectionsPresheafMap f = S.sectionsPresheafι ≫ sectionsPresheafMap g := by
  ext U x
  simp only [NatTrans.comp_app, sectionsPresheafMap_app, sectionsPresheafι_app]
  exact h _ _ x.property

/-- On the affine opens of {name}`X`, the presheaf of rings {lean}`S.sectionsPresheaf` is
coequifibered over the structure presheaf: its sections over basic opens are localizations. This is
the condition under which Mathlib glues the spectra of its sections
({name}`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). -/
class IsCoequifibered : Prop where
  /-- The structure map of {lean}`S`, restricted to the affine opens, is coequifibered. -/
  coequifibered_toSectionsPresheaf :
    ((toOpensFunctor X).op.whiskerLeft S.toSectionsPresheaf).Coequifibered

variable {S} in
/-- {lean}`S` is coequifibered when, over the basic open $`\operatorname{basicOpen}(X, r)` of every
affine open $`U`, its subalgebra is the localization away from $`r` of its subalgebra over $`U`. -/
lemma IsCoequifibered.of_isLocalizationAway
    (h : ∀ {U : X.Opens} (_ : IsAffineOpen U) (r : Γ(X, U)),
      letI := ((A.restrictSections (homOfLE (X.basicOpen_le r))).restrict (S.sections U)
        (S.sections (X.basicOpen r)) fun _ ↦ S.restrictSections_mem _).toAlgebra
      IsLocalization.Away (algebraMap Γ(X, U) (S.sections U) r) (S.sections (X.basicOpen r))) :
    S.IsCoequifibered :=
  ⟨coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦ h U.property r⟩

variable [S.IsCoequifibered]

/-- The relative gluing datum of {lean}`S`: the affine schemes $`\operatorname{Spec}(S(U))` over the
affine opens $`U` of {name}`X`. -/
@[expose]
def relativeSpecGluingData : (directedCover X).RelativeGluingData :=
  relativeGluingData (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))

/-- The gluing diagram of the relative spectrum of {lean}`S` is locally directed. -/
instance isLocallyDirected_relativeSpecGluingData :
    (S.relativeSpecGluingData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The relative spectrum of a coequifibered presheaf of subalgebras of the sections of {lean}`A`,
glued from the affine schemes $`\operatorname{Spec}(S(U))` over the affine opens $`U` of {name}`X`.
-/
@[expose]
def relativeSpec : Scheme.{u} :=
  S.relativeSpecGluingData.glued

/-- The structure morphism of the relative spectrum of {lean}`S`. -/
@[expose]
def relativeSpecToBase : S.relativeSpec ⟶ X :=
  S.relativeSpecGluingData.toBase

/-- The open cover of the relative spectrum of {lean}`S` by the spectra of its subalgebras over the
affine opens of {name}`X`. -/
@[expose]
def relativeSpecCover : S.relativeSpec.OpenCover :=
  S.relativeSpecGluingData.cover

instance isOpenImmersion_relativeSpecCover_f (U : X.AffineZariskiSite) :
    IsOpenImmersion (S.relativeSpecCover.f U) :=
  isOpenImmersion_relativeGluingData_cover_f _ U

lemma relativeSpecCover_X (U : X.AffineZariskiSite) :
    S.relativeSpecCover.X U = Spec (CommRingCat.of (S.sections U.val)) :=
  relativeGluingData_cover_X _ U

/-- Over an affine open {lean}`U`, the structure morphism of the relative spectrum of {lean}`S` is
{name}`Spec` of the structure map $`\Gamma(X, U) \to S(U)`. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecToBase (U : X.AffineZariskiSite) :
    S.relativeSpecCover.f U ≫ S.relativeSpecToBase =
      Spec.map (S.toSectionsPresheaf.app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- The preimage of an affine open {lean}`U` under the structure morphism of the relative spectrum
of {lean}`S` is the image of its chart over {lean}`U`. -/
lemma relativeSpecToBase_preimage (U : X.AffineZariskiSite) :
    S.relativeSpecToBase ⁻¹ᵁ U.val = (S.relativeSpecCover.f U).opensRange :=
  relativeGluingData_toBase_preimage (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- Over an affine open {lean}`U` of {name}`X`, the relative spectrum of {lean}`S` is
$`\operatorname{Spec}(S(U))`. -/
lemma isPullback_relativeSpecCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (S.toSectionsPresheaf.app (op U.val)) ≫ U.property.isoSpec.inv)
      (S.relativeSpecCover.f U) U.val.ι S.relativeSpecToBase :=
  isPullback_relativeGluingData_cover (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S)) U

/-- The structure morphism of the relative spectrum of {lean}`S` is affine. -/
instance isAffineHom_relativeSpecToBase : IsAffineHom S.relativeSpecToBase :=
  isAffineHom_relativeGluingData_toBase (IsCoequifibered.coequifibered_toSectionsPresheaf (S := S))

/-- A morphism property which is local on the target holds for the structure morphism of the
relative spectrum of {lean}`S` exactly when it holds for {name}`Spec` of the structure maps
$`\Gamma(X, U) \to S(U)` over the affine opens $`U` of {name}`X`. -/
lemma relativeSpecToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P S.relativeSpecToBase ↔ ∀ U : X.affineOpens,
      P (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.val) (S.sections U.val)))) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
  refine forall_congr' fun U ↦ ?_
  -- Over `U`, the restriction of the structure morphism is the chart of `S` over `U`.
  have h := S.isPullback_relativeSpecCover ⟨U.val, U.property⟩
  have h' := isPullback_morphismRestrict S.relativeSpecToBase U.val
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso, toSectionsPresheaf_app]
  rfl

/-- Maps out of the relative spectrum of {lean}`S` are determined on its affine charts. -/
lemma relativeSpec_hom_ext {T : Scheme.{u}} {f g : S.relativeSpec ⟶ T}
    (h : ∀ U : X.AffineZariskiSite, S.relativeSpecCover.f U ≫ f = S.relativeSpecCover.f U ≫ g) :
    f = g :=
  colimit.hom_ext h

section Quasicoherent

variable [A.X.IsQuasicoherent]

/-- The morphism {lean}`A.relativeSpec ⟶ S.relativeSpec` over {name}`X`, given on each affine chart
by {name}`Spec` of the inclusion $`S(U) \to \Gamma(A, U)`. -/
def relativeSpecπ : A.relativeSpec ⟶ S.relativeSpec :=
  colimMap (Functor.whiskerRight
    (((toOpensFunctor X).op.whiskerLeft S.sectionsPresheafι).rightOp) Scheme.Spec)

/-- On an affine chart, {lean}`S.relativeSpecπ` is {name}`Spec` of the inclusion of the subalgebra.
-/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecπ (U : X.AffineZariskiSite) :
    A.relativeSpecCover.f U ≫ S.relativeSpecπ =
      Spec.map (S.sectionsPresheafι.app (op U.val)) ≫ S.relativeSpecCover.f U :=
  ι_colimMap _ U

/-- {lean}`S.relativeSpecπ` is a morphism over {name}`X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecToBase :
    S.relativeSpecπ ≫ S.relativeSpecToBase = A.relativeSpecToBase := by
  apply A.relativeSpec_hom_ext
  intro U
  -- Rebind the chart inclusions and the ring maps at their explicit sources and targets,
  -- rather than the definitionally equal objects of the open covers and of the presheaves, so
  -- that ordinary rewriting applies.
  let ιA : Spec (CommRingCat.of Γ(A.X, U.val)) ⟶ A.relativeSpec := A.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let iU : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of Γ(A.X, U.val) :=
    S.sectionsPresheafι.app (op U.val)
  let eU : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (S.sections U.val) :=
    S.toSectionsPresheaf.app (op U.val)
  let aU : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of Γ(A.X, U.val) :=
    A.toSectionsPresheaf.app (op U.val)
  have hπ : ιA ≫ S.relativeSpecπ = Spec.map iU ≫ ιS := S.relativeSpecCover_f_relativeSpecπ U
  have hS : ιS ≫ S.relativeSpecToBase = Spec.map eU ≫ U.property.fromSpec :=
    S.relativeSpecCover_f_relativeSpecToBase U
  have hA : ιA ≫ A.relativeSpecToBase = Spec.map aU ≫ U.property.fromSpec :=
    A.relativeSpecCover_f_relativeSpecToBase U
  have hcomp : eU ≫ iU = aU :=
    NatTrans.congr_app S.toSectionsPresheaf_comp_sectionsPresheafι (op U.val)
  change ιA ≫ S.relativeSpecπ ≫ S.relativeSpecToBase = ιA ≫ A.relativeSpecToBase
  rw [reassoc_of% hπ, hS, ← Spec.map_comp_assoc, hcomp, hA]

/-- If the algebra morphisms {lean}`f` and {lean}`g` agree on the subalgebras, then
{lean}`S.relativeSpecπ` coequalizes the morphisms of relative spectra they induce. -/
lemma relativeSpecMap_relativeSpecπ {B : CommMon X.Modules} [B.X.IsQuasicoherent] {f g : A ⟶ B}
    (h : ∀ (U : X.Opens) (x : Γ(A.X, U)), x ∈ S.sections U →
      sectionsAlgHom f U x = sectionsAlgHom g U x) :
    relativeSpecMap f ≫ S.relativeSpecπ = relativeSpecMap g ≫ S.relativeSpecπ := by
  apply B.relativeSpec_hom_ext
  intro U
  -- Rebind the chart inclusions and the ring maps at their explicit sources, as above.
  let ιA : Spec (CommRingCat.of Γ(A.X, U.val)) ⟶ A.relativeSpec := A.relativeSpecCover.f U
  let ιB : Spec (CommRingCat.of Γ(B.X, U.val)) ⟶ B.relativeSpec := B.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let iU : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of Γ(A.X, U.val) :=
    S.sectionsPresheafι.app (op U.val)
  let hU (k : A ⟶ B) : CommRingCat.of Γ(A.X, U.val) ⟶ CommRingCat.of Γ(B.X, U.val) :=
    CommRingCat.ofHom (sectionsAlgHom k U.val).toRingHom
  have hπ : ιA ≫ S.relativeSpecπ = Spec.map iU ≫ ιS := S.relativeSpecCover_f_relativeSpecπ U
  have hB (k : A ⟶ B) : ιB ≫ relativeSpecMap k = Spec.map (hU k) ≫ ιA :=
    relativeSpecCover_f_relativeSpecMap k U
  -- On the chart over `U`, both composites are `Spec` of the inclusion of the subalgebra
  -- followed by the algebra map on sections.
  have key (k : A ⟶ B) : ιB ≫ relativeSpecMap k ≫ S.relativeSpecπ =
      Spec.map (iU ≫ hU k) ≫ ιS := by
    rw [reassoc_of% hB k, hπ, ← Spec.map_comp_assoc]
  have hι : iU ≫ hU f = iU ≫ hU g := by
    have h := NatTrans.congr_app (S.sectionsPresheafι_comp_sectionsPresheafMap h) (op U.val)
    rwa [NatTrans.comp_app, NatTrans.comp_app, sectionsPresheafMap_app,
      sectionsPresheafMap_app] at h
  change ιB ≫ relativeSpecMap f ≫ S.relativeSpecπ = ιB ≫ relativeSpecMap g ≫ S.relativeSpecπ
  rw [key f, key g, hι]

/-- Over an affine open {lean}`U` of {name}`X`, {lean}`S.relativeSpecπ` is {name}`Spec` of the
inclusion $`S(U) \to \Gamma(A, U)`: the square formed with the two charts over {lean}`U` is a
pullback square. -/
lemma isPullback_relativeSpecπ (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (S.sectionsPresheafι.app (op U.val))) (A.relativeSpecCover.f U)
      (S.relativeSpecCover.f U) S.relativeSpecπ := by
  refine IsPullback.of_right ?_ (S.relativeSpecCover_f_relativeSpecπ U).symm
    (S.isPullback_relativeSpecCover U)
  rw [relativeSpecπ_relativeSpecToBase, ← Spec.map_comp_assoc, ← NatTrans.comp_app,
    toSectionsPresheaf_comp_sectionsPresheafι]
  exact A.isPullback_relativeSpecCover U

/-- A morphism property which is local on the target holds for {lean}`S.relativeSpecπ` exactly when
it holds for {name}`Spec` of the inclusions $`S(U) \to \Gamma(A, U)` over the affine opens $`U` of
{name}`X`. -/
lemma relativeSpecπ_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P S.relativeSpecπ ↔ ∀ U : X.AffineZariskiSite,
      P (Spec.map (CommRingCat.ofHom (algebraMap (S.sections U.val) Γ(A.X, U.val)))) := by
  simp only [← sectionsPresheafι_app_eq_algebraMap]
  refine ⟨fun H U ↦ MorphismProperty.IsLocalAtTarget.of_isPullback S.relativeSpecCover U
    (S.isPullback_relativeSpecπ U).flip H,
    fun H ↦ MorphismProperty.IsLocalAtTarget.of_zeroHypercover S.relativeSpecCover
      fun U ↦ ?_⟩
  -- The second projection of the pullback is the chart of `S.relativeSpecπ`, up to isomorphism.
  have h := (S.isPullback_relativeSpecπ U).flip
  exact h.isoPullback_inv_snd ▸ (P.cancel_left_of_respectsIso h.isoPullback.inv _).mpr (H U)

end Quasicoherent

/-! ### Inclusions of presheaves of subalgebras

For $`S \le T`, the inclusions $`S(U) \to T(U)` glue to a morphism of relative spectra
$`\operatorname{Spec}_X(T) \to \operatorname{Spec}_X(S)` over {name}`X`, functorially in the
inclusion. -/

section OfLE

variable {S T R : A.SubalgebraPresheaf}

/-- For $`S \le T`, the inclusion of the presheaves of rings {lean}`S.sectionsPresheaf` into
{lean}`T.sectionsPresheaf`. -/
def sectionsPresheafInclusion (h : S ≤ T) : S.sectionsPresheaf ⟶ T.sectionsPresheaf where
  app U := CommRingCat.ofHom (Subalgebra.inclusion (h U.unop)).toRingHom
  naturality _ _ _ := (rfl)

/-- The components of {lean}`sectionsPresheafInclusion h` are the inclusions of the subalgebras. -/
@[simp]
lemma sectionsPresheafInclusion_app (h : S ≤ T) (U : X.Opensᵒᵖ) :
    (sectionsPresheafInclusion h).app U =
      CommRingCat.ofHom (Subalgebra.inclusion (h U.unop)).toRingHom :=
  (rfl)

/-- The inclusion of {lean}`S` into itself is the identity. -/
@[simp]
lemma sectionsPresheafInclusion_refl : sectionsPresheafInclusion (le_refl S) = 𝟙 _ := by
  ext U x
  rfl

/-- Inclusions of presheaves of subalgebras compose. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafInclusion_comp_sectionsPresheafInclusion (hST : S ≤ T) (hTR : T ≤ R) :
    sectionsPresheafInclusion hST ≫ sectionsPresheafInclusion hTR =
      sectionsPresheafInclusion (hST.trans hTR) :=
  (rfl)

/-- The inclusion of {lean}`S` into {lean}`T` is compatible with the structure maps from the
structure presheaf. -/
@[reassoc (attr := simp)]
lemma toSectionsPresheaf_comp_sectionsPresheafInclusion (h : S ≤ T) :
    S.toSectionsPresheaf ≫ sectionsPresheafInclusion h = T.toSectionsPresheaf := by
  ext U r
  exact Subtype.ext (rfl)

/-- The inclusion of {lean}`S` into {lean}`T` is compatible with the inclusions into the sections of
{lean}`A`. -/
@[reassoc (attr := simp)]
lemma sectionsPresheafInclusion_comp_sectionsPresheafι (h : S ≤ T) :
    sectionsPresheafInclusion h ≫ T.sectionsPresheafι = S.sectionsPresheafι :=
  (rfl)

variable [S.IsCoequifibered] [T.IsCoequifibered] [R.IsCoequifibered]

/-- For $`S \le T`, the morphism {lean}`T.relativeSpec ⟶ S.relativeSpec` over {name}`X`, given on
each affine chart by {name}`Spec` of the inclusion $`S(U) \to T(U)`. -/
def relativeSpecMapOfLE (h : S ≤ T) : T.relativeSpec ⟶ S.relativeSpec :=
  colimMap (Functor.whiskerRight
    (((toOpensFunctor X).op.whiskerLeft (sectionsPresheafInclusion h)).rightOp) Scheme.Spec)

/-- On an affine chart, {lean}`relativeSpecMapOfLE h` is {name}`Spec` of the inclusion of the
subalgebras. -/
@[reassoc (attr := simp)]
lemma relativeSpecCover_f_relativeSpecMapOfLE (h : S ≤ T) (U : X.AffineZariskiSite) :
    T.relativeSpecCover.f U ≫ relativeSpecMapOfLE h =
      Spec.map ((sectionsPresheafInclusion h).app (op U.val)) ≫ S.relativeSpecCover.f U :=
  ι_colimMap _ U

/-- {lean}`relativeSpecMapOfLE h` is a morphism over {name}`X`. -/
@[reassoc (attr := simp)]
lemma relativeSpecMapOfLE_relativeSpecToBase (h : S ≤ T) :
    relativeSpecMapOfLE h ≫ S.relativeSpecToBase = T.relativeSpecToBase := by
  refine T.relativeSpec_hom_ext fun U ↦ ?_
  -- Rebind the charts and the ring maps at their explicit sources and targets, as in
  -- `relativeSpecπ_relativeSpecToBase`. The source `T.relativeSpecCover.X U` of a chart is
  -- `Spec (T.sections U.val)` only after unfolding `relativeSpecCover` (`relativeSpecCover_X`),
  -- and the instance-transparency matching of `rw` does not unfold it, so `← Spec.map_comp`
  -- cannot fire across it. The `change` below restates the goal at these rebound charts, which
  -- are definitionally the charts of the open covers.
  let ιT : Spec (CommRingCat.of (T.sections U.val)) ⟶ T.relativeSpec := T.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let eS : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (S.sections U.val) :=
    S.toSectionsPresheaf.app (op U.val)
  let eT : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (T.sections U.val) :=
    T.toSectionsPresheaf.app (op U.val)
  let iU : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of (T.sections U.val) :=
    (sectionsPresheafInclusion h).app (op U.val)
  have hm : ιT ≫ relativeSpecMapOfLE h = Spec.map iU ≫ ιS :=
    relativeSpecCover_f_relativeSpecMapOfLE h U
  have hS : ιS ≫ S.relativeSpecToBase = Spec.map eS ≫ U.property.fromSpec :=
    S.relativeSpecCover_f_relativeSpecToBase U
  have hT : ιT ≫ T.relativeSpecToBase = Spec.map eT ≫ U.property.fromSpec :=
    T.relativeSpecCover_f_relativeSpecToBase U
  have hcomp : eS ≫ iU = eT :=
    NatTrans.congr_app (toSectionsPresheaf_comp_sectionsPresheafInclusion h) (op U.val)
  change ιT ≫ relativeSpecMapOfLE h ≫ S.relativeSpecToBase = ιT ≫ T.relativeSpecToBase
  rw [reassoc_of% hm, hS, ← Spec.map_comp_assoc, hcomp, hT]

/-- The morphism of relative spectra induced by $`S \le S` is the identity. -/
@[simp]
lemma relativeSpecMapOfLE_refl : relativeSpecMapOfLE (le_refl S) = 𝟙 S.relativeSpec := by
  refine S.relativeSpec_hom_ext fun U ↦ ?_
  -- Rebind the chart at its explicit source `Spec (S.sections U.val)`, definitionally its source
  -- `S.relativeSpecCover.X U` (`relativeSpecCover_X`); the `change` restates the goal at it, so
  -- that `Category.id_comp` applies to the identity given by `Spec.map_id`.
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  have hm : ιS ≫ relativeSpecMapOfLE (le_refl S) =
      Spec.map ((sectionsPresheafInclusion (le_refl S)).app (op U.val)) ≫ ιS :=
    relativeSpecCover_f_relativeSpecMapOfLE (le_refl S) U
  change ιS ≫ relativeSpecMapOfLE (le_refl S) = ιS ≫ 𝟙 _
  rw [hm, Category.comp_id]
  exact (congrArg (· ≫ ιS) (Spec.map_id _)).trans (Category.id_comp ιS)

/-- The morphisms of relative spectra induced by inclusions compose. -/
@[reassoc (attr := simp)]
lemma relativeSpecMapOfLE_comp (hST : S ≤ T) (hTR : T ≤ R) :
    relativeSpecMapOfLE hTR ≫ relativeSpecMapOfLE hST = relativeSpecMapOfLE (hST.trans hTR) := by
  refine R.relativeSpec_hom_ext fun U ↦ ?_
  -- Rebind the charts and the ring maps at their explicit sources and targets, and restate the
  -- goal at them by `change`, as in `relativeSpecMapOfLE_relativeSpecToBase`: the cover objects
  -- are the spectra of the sections only after unfolding `relativeSpecCover`.
  let ιR : Spec (CommRingCat.of (R.sections U.val)) ⟶ R.relativeSpec := R.relativeSpecCover.f U
  let ιT : Spec (CommRingCat.of (T.sections U.val)) ⟶ T.relativeSpec := T.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let iTR : CommRingCat.of (T.sections U.val) ⟶ CommRingCat.of (R.sections U.val) :=
    (sectionsPresheafInclusion hTR).app (op U.val)
  let iST : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of (T.sections U.val) :=
    (sectionsPresheafInclusion hST).app (op U.val)
  let iSR : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of (R.sections U.val) :=
    (sectionsPresheafInclusion (hST.trans hTR)).app (op U.val)
  have e₁ : ιR ≫ relativeSpecMapOfLE hTR = Spec.map iTR ≫ ιT :=
    relativeSpecCover_f_relativeSpecMapOfLE hTR U
  have e₂ : ιT ≫ relativeSpecMapOfLE hST = Spec.map iST ≫ ιS :=
    relativeSpecCover_f_relativeSpecMapOfLE hST U
  have e₃ : ιR ≫ relativeSpecMapOfLE (hST.trans hTR) = Spec.map iSR ≫ ιS :=
    relativeSpecCover_f_relativeSpecMapOfLE (hST.trans hTR) U
  have e₄ : iST ≫ iTR = iSR :=
    NatTrans.congr_app (sectionsPresheafInclusion_comp_sectionsPresheafInclusion hST hTR) _
  change ιR ≫ relativeSpecMapOfLE hTR ≫ relativeSpecMapOfLE hST =
    ιR ≫ relativeSpecMapOfLE (hST.trans hTR)
  rw [reassoc_of% e₁, e₂, ← Spec.map_comp_assoc, e₄, e₃]

/-- The morphism {lean}`relativeSpecMapOfLE h` is affine, as a morphism between schemes affine over
{name}`X`. -/
instance isAffineHom_relativeSpecMapOfLE (h : S ≤ T) : IsAffineHom (relativeSpecMapOfLE h) := by
  rw [← IsAffineHom.comp_iff (g := S.relativeSpecToBase), relativeSpecMapOfLE_relativeSpecToBase]
  infer_instance

/-- The morphisms {lean}`A.relativeSpec ⟶ S.relativeSpec` are compatible with the inclusions of
presheaves of subalgebras. -/
@[reassoc (attr := simp)]
lemma relativeSpecπ_relativeSpecMapOfLE [A.X.IsQuasicoherent] (h : S ≤ T) :
    T.relativeSpecπ ≫ relativeSpecMapOfLE h = S.relativeSpecπ := by
  apply A.relativeSpec_hom_ext
  intro U
  -- Rebind the charts and the ring maps at their explicit sources and targets, and restate the
  -- goal at them by `change`, as in `relativeSpecMapOfLE_relativeSpecToBase`: the cover objects
  -- are the spectra of the sections only after unfolding `relativeSpecCover`.
  let ιA : Spec (CommRingCat.of Γ(A.X, U.val)) ⟶ A.relativeSpec := A.relativeSpecCover.f U
  let ιT : Spec (CommRingCat.of (T.sections U.val)) ⟶ T.relativeSpec := T.relativeSpecCover.f U
  let ιS : Spec (CommRingCat.of (S.sections U.val)) ⟶ S.relativeSpec := S.relativeSpecCover.f U
  let jT : CommRingCat.of (T.sections U.val) ⟶ CommRingCat.of Γ(A.X, U.val) :=
    T.sectionsPresheafι.app (op U.val)
  let jS : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of Γ(A.X, U.val) :=
    S.sectionsPresheafι.app (op U.val)
  let iU : CommRingCat.of (S.sections U.val) ⟶ CommRingCat.of (T.sections U.val) :=
    (sectionsPresheafInclusion h).app (op U.val)
  have hT : ιA ≫ T.relativeSpecπ = Spec.map jT ≫ ιT := T.relativeSpecCover_f_relativeSpecπ U
  have hS : ιA ≫ S.relativeSpecπ = Spec.map jS ≫ ιS := S.relativeSpecCover_f_relativeSpecπ U
  have hm : ιT ≫ relativeSpecMapOfLE h = Spec.map iU ≫ ιS :=
    relativeSpecCover_f_relativeSpecMapOfLE h U
  have hcomp : iU ≫ jT = jS :=
    NatTrans.congr_app (sectionsPresheafInclusion_comp_sectionsPresheafι h) _
  change ιA ≫ T.relativeSpecπ ≫ relativeSpecMapOfLE h = ιA ≫ S.relativeSpecπ
  rw [reassoc_of% hT, hm, ← Spec.map_comp_assoc, hcomp, hS]

end OfLE

end SubalgebraPresheaf

end

end CategoryTheory.CommMon
