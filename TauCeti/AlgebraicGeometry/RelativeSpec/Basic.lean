/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Sections
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative spectrum of a quasi-coherent commutative algebra

Let $`X` be a scheme. A commutative $`\mathcal{O}_x`-algebra is a commutative monoid object $`A` in
the symmetric monoidal category {name}`AlgebraicGeometry.Scheme.Modules` of $`X`, and it is
quasi-coherent when its underlying module {name}`CategoryTheory.Mon.X` of $`A` is. This file
constructs the relative spectrum $`\operatorname{Spec}_X(A) \longrightarrow X` of a quasi-coherent
commutative $`\mathcal{O}_x`-algebra by gluing the affine schemes
$`\operatorname{Spec} \Gamma(A, U)` over the affine opens $`U` of $`X`.

The sections $`\Gamma(A, U)` of a commutative $`\mathcal{O}_x`-algebra form a commutative
$`\Gamma(X, U)`-algebra: the sections functor
{forward_lean (ns := AlgebraicGeometry.Scheme.AffineZariskiSite)}`Scheme.Modules.sectionsFunctor U`
is lax braided monoidal, so it carries $`A` to a commutative monoid in $`\Gamma(X, U)`-modules.
Restriction of sections is a ring homomorphism, which gives a presheaf of commutative rings
{name}`CategoryTheory.CommMon.sectionsPresheaf` of $`A` on $`X` under the structure presheaf. When
$`A` is quasi-coherent, the sections over a basic open $`X_f` of an affine open $`U` are the
localization of the sections over $`U` at $`f`
({forward}`CategoryTheory.CommMon.isLocalization_basicOpen`). This is exactly the input of Mathlib's
relative gluing on the small affine Zariski site
({name}`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`).

## Main declarations

* {forward}`CategoryTheory.CommMon.isLocalization_basicOpen`: for quasi-coherent $`A`, an affine
  open $`U` and $`f \in \Gamma(X, U)`, $`\Gamma(A, X_f)` is the localization of $`\Gamma(A, U)`
  away from $`f`;
* {forward}`AlgebraicGeometry.Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover` and
  {forward}`AlgebraicGeometry.Scheme.AffineZariskiSite.isAffineHom_relativeGluingData_toBase`: for
  any presheaf of rings on the affine opens of $`X` coequifibered over the structure presheaf, the
  glued scheme is affine over $`X`, with chart $`\operatorname{Spec} F(U)` over each affine open
  $`U`;
* {forward}`CategoryTheory.CommMon.relativeSpec` of $`A`: the relative spectrum of a quasi-coherent
  commutative $`\mathcal{O}_x`-algebra, with structure morphism
  {forward}`CategoryTheory.CommMon.relativeSpecToBase` of $`A`, which is affine;
* {forward}`CategoryTheory.CommMon.isPullback_relativeSpecCover`: over an affine open $`U` of $`X`,
  the relative spectrum is $`\operatorname{Spec} \Gamma(A, U)`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative spectrum
  via gluing).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.3.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

open TauCeti

universe u

noncomputable section

variable {X : Scheme.{u}} (A : CommMon X.Modules)

namespace TauCeti

/-- The $`\Gamma(X, U)`-module structure on the sections over a basic open {lean}`X.basicOpen f` of
an $`\mathcal{O}_x`-module ({name}`Scheme.Modules.moduleBasicOpen`) is, for a commutative
$`\mathcal{O}_x`-algebra, multiplication by the restriction of the structure map. -/
private lemma smul_basicOpen {U : X.Opens} (f r : Γ(X, U)) (x : Γ(A.X, X.basicOpen f)) :
    r • x = A.X.presheaf.map (homOfLE (X.basicOpen_le f)).op
      (algebraMap Γ(X, U) Γ(A.X, U) r) * x := by
  have h := A.toSectionsPresheaf.naturality (homOfLE (X.basicOpen_le f)).op
  dsimp only [CommMon.sectionsPresheaf] at h
  erw [CommMon.toSectionsPresheaf_app, CommMon.toSectionsPresheaf_app] at h
  have hh := congrArg (fun q ↦ CommRingCat.Hom.hom q r) h
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    CommMon.restrictSections_apply] at hh
  exact (Algebra.smul_def (R := Γ(X, X.basicOpen f)) _ x).trans (congrArg (· * x) hh)

end TauCeti

namespace CategoryTheory.CommMon

/-- The sections of a quasi-coherent commutative $`\mathcal{O}_x`-algebra over the basic open
{lean}`X.basicOpen f` of an affine open {lean}`U` are the localization of its sections over
{lean}`U` away from {lean}`f`. This is the algebra counterpart of
{name}`AlgebraicGeometry.IsAffineOpen.isLocalization_basicOpen`. -/
theorem isLocalization_basicOpen [A.X.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    letI := (A.restrictSections (homOfLE (X.basicOpen_le f))).toAlgebra
    IsLocalization.Away (algebraMap Γ(X, U) Γ(A.X, U) f) Γ(A.X, X.basicOpen f) := by
  let := (A.restrictSections (homOfLE (X.basicOpen_le f))).toAlgebra
  have hloc := A.X.isLocalizedModule_basicOpenRestrict hU f
  have hres : ∀ r : Γ(X, U), algebraMap Γ(A.X, U) Γ(A.X, X.basicOpen f)
      (algebraMap Γ(X, U) Γ(A.X, U) r) =
        algebraMap Γ(X, X.basicOpen f) Γ(A.X, X.basicOpen f) (algebraMap Γ(X, U) _ r) :=
    fun r ↦ by
      have h := A.toSectionsPresheaf.naturality (homOfLE (X.basicOpen_le f)).op
      dsimp only [CommMon.sectionsPresheaf] at h
      erw [CommMon.toSectionsPresheaf_app, CommMon.toSectionsPresheaf_app] at h
      exact (congrArg (fun q ↦ CommRingCat.Hom.hom q r) h).symm
  -- Each condition for a localization is read off from the module localization `hloc`, using
  -- that `f` acts on sections by multiplication by the image of the structure map.
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    dsimp only
    rw [map_pow, hres]
    exact (X.toRingedSpace.isUnit_res_basicOpen f).map _ |>.pow n
  · intro z
    obtain ⟨⟨x, _, n, rfl⟩, hx⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (A.X.basicOpenRestrict f) z
    refine ⟨⟨x, ⟨algebraMap Γ(X, U) Γ(A.X, U) f ^ n, n, rfl⟩⟩, ?_⟩
    dsimp only at hx ⊢
    rw [Submonoid.smul_def, smul_basicOpen, Scheme.Modules.basicOpenRestrict_apply] at hx
    rw [mul_comm, ← map_pow]
    simpa only [RingHom.algebraMap_toAlgebra, CommMon.restrictSections_apply] using hx
  · intro x y h
    have h' : A.X.basicOpenRestrict f x = A.X.basicOpenRestrict f y := by
      rw [Scheme.Modules.basicOpenRestrict_apply, Scheme.Modules.basicOpenRestrict_apply]
      simpa only [RingHom.algebraMap_toAlgebra, CommMon.restrictSections_apply] using h
    obtain ⟨⟨s, hs⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) h'
    rw [Submonoid.mk_smul, Submonoid.mk_smul] at hc
    obtain ⟨n, rfl⟩ := hs
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    dsimp only
    rw [← map_pow]
    exact (Algebra.smul_def (R := Γ(X, U)) _ x).symm.trans
      (hc.trans (Algebra.smul_def (R := Γ(X, U)) _ y))

/-- On the affine opens of {name}`X`, the presheaf of sections of a quasi-coherent commutative
$`\mathcal{O}_x`-algebra is coequifibered over the structure presheaf: its sections over basic opens
are localizations. This is the condition under which Mathlib glues the spectra of its sections
({name}`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). -/
theorem coequifibered_toSectionsPresheaf [A.X.IsQuasicoherent] :
    ((toOpensFunctor X).op.whiskerLeft A.toSectionsPresheaf).Coequifibered := by
  apply coequifibered_iff_forall_isLocalizationAway.mpr
  intro U f
  dsimp only [CommMon.sectionsPresheaf]
  erw [Functor.whiskerLeft_app, CommMon.toSectionsPresheaf_app]
  exact A.isLocalization_basicOpen U.property f

end CategoryTheory.CommMon

namespace AlgebraicGeometry.Scheme.AffineZariskiSite

section RelativeGluingData

/-! ### Relative gluing of a coequifibered presheaf of rings

The relative spectrum of a quasi-coherent commutative $`\mathcal{O}_x`-algebra, and its variants
such as the relative spectrum of an equalizer of such algebras, are all glued by Mathlib's
{name}`Scheme.AffineZariskiSite.relativeGluingData` from a presheaf of rings $`F` on the affine
opens of $`X` under the structure presheaf, coequifibered over it. The lemmas below describe the
glued scheme over the affine opens of $`X` for an arbitrary such $`F`. -/

variable {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-- The gluing diagram of a coequifibered presheaf of rings on the affine opens is locally
directed. -/
instance isLocallyDirected_relativeGluingData :
    ((relativeGluingData H).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

instance isOpenImmersion_relativeGluingData_cover_f
    (U : X.AffineZariskiSite) : IsOpenImmersion ((relativeGluingData H).cover.f U) :=
  (relativeGluingData H).cover.map_prop U

lemma relativeGluingData_cover_X
    (U : X.AffineZariskiSite) : (relativeGluingData H).cover.X U = Spec (F.obj (op U)) :=
  (rfl)

/-- Over an affine open {lean}`U`, the structure morphism of the glued scheme is {name}`Spec` of the
structure map $`\Gamma(X, U) \longrightarrow F(U)`. -/
@[reassoc]
lemma relativeGluingData_cover_f_toBase
    (U : X.AffineZariskiSite) :
    (relativeGluingData H).cover.f U ≫ (relativeGluingData H).toBase =
      Spec.map (α.app (op U)) ≫ U.property.fromSpec :=
  colimit.ι_desc _ _

/-- The preimage of an affine open {lean}`U` under the structure morphism of the glued scheme is the
image of the chart $`\operatorname{Spec} F(U)`. -/
lemma relativeGluingData_toBase_preimage
    (U : X.AffineZariskiSite) :
    (relativeGluingData H).toBase ⁻¹ᵁ U.val = ((relativeGluingData H).cover.f U).opensRange := by
  have h := (relativeGluingData H).toBase_preimage_eq_opensRange_ι U
  simp only [Scheme.Opens.opensRange_ι] at h
  exact h

/-- Over an affine open {lean}`U` of {lean}`X`, the glued scheme is $`\operatorname{Spec} F(U)`: its
chart over {lean}`U` is the base change of the structure morphism along $`U \longrightarrow X`. -/
lemma isPullback_relativeGluingData_cover
    (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (α.app (op U)) ≫ U.property.isoSpec.inv)
      ((relativeGluingData H).cover.f U) U.val.ι (relativeGluingData H).toBase :=
  (relativeGluingData H).isPullback_natTrans_ι_toBase U

/-- The structure morphism of the scheme glued from a coequifibered presheaf of rings is affine. -/
instance isAffineHom_relativeGluingData_toBase :
    IsAffineHom (relativeGluingData H).toBase := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  let V : X.AffineZariskiSite := ⟨U.val, U.property⟩
  refine ⟨V.val, hxU, V.property, ?_⟩
  have : IsAffine ((relativeGluingData H).cover.X V) := by
    rw [relativeGluingData_cover_X]
    infer_instance
  rw [relativeGluingData_toBase_preimage H V]
  exact isAffineOpen_opensRange _

end RelativeGluingData

end AlgebraicGeometry.Scheme.AffineZariskiSite

namespace CategoryTheory.CommMon

variable [A.X.IsQuasicoherent]

/-- The relative gluing datum of a quasi-coherent commutative $`\mathcal{O}_x`-algebra: the affine
schemes $`\operatorname{Spec} \Gamma(A, U)` over the affine opens $`U` of {name}`X`. -/
@[expose]
def relativeSpecGluingData :
    (directedCover X).RelativeGluingData :=
  relativeGluingData A.coequifibered_toSectionsPresheaf

/-- The transition map between relative-spectrum charts is the spectrum of restriction
of sections along the corresponding inclusion of affine opens. -/
lemma relativeSpecGluingData_functor_map
    {U U' : X.AffineZariskiSite} (h : U ⟶ U') :
    A.relativeSpecGluingData.functor.map h =
      Spec.map (A.sectionsPresheaf.map ((toOpensFunctor X).map h).op) :=
  (rfl)

/-- The gluing diagram of the relative spectrum is locally directed. -/
instance isLocallyDirected_relativeSpecGluingData :
    (A.relativeSpecGluingData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The relative spectrum $`\operatorname{Spec}_X(A)` of a quasi-coherent commutative
$`\mathcal{O}_x`-algebra {lean}`A`, glued from the affine schemes
$`\operatorname{Spec} \Gamma(A, U)` over the affine opens $`U` of {name}`X`. -/
@[expose, stacks 01LL]
def relativeSpec : Scheme.{u} :=
  A.relativeSpecGluingData.glued

/-- The structure morphism $`\operatorname{Spec}_X(A) \longrightarrow X` of the relative spectrum.
-/
@[expose]
def relativeSpecToBase : A.relativeSpec ⟶ X :=
  A.relativeSpecGluingData.toBase

/-- The open cover of the relative spectrum by the spectra $`\operatorname{Spec} \Gamma(A, U)` of
the sections over the affine opens $`U` of {name}`X`. -/
@[expose]
def relativeSpecCover : A.relativeSpec.OpenCover :=
  A.relativeSpecGluingData.cover

instance isOpenImmersion_relativeSpecCover_f
    (U : X.AffineZariskiSite) : IsOpenImmersion (A.relativeSpecCover.f U) :=
  A.relativeSpecCover.map_prop U

lemma relativeSpecCover_X (U : X.AffineZariskiSite) :
    A.relativeSpecCover.X U = Spec (CommRingCat.of Γ(A.X, U.val)) :=
  (rfl)

/-- Over an affine open {lean}`U`, the structure morphism of the relative spectrum is {name}`Spec`
of the structure map $`\Gamma(X, U) \longrightarrow \Gamma(A, U)`. -/
@[reassoc]
lemma relativeSpecCover_f_relativeSpecToBase
    (U : X.AffineZariskiSite) :
    A.relativeSpecCover.f U ≫ A.relativeSpecToBase =
      Spec.map (A.toSectionsPresheaf.app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase A.coequifibered_toSectionsPresheaf U

/-- The preimage of an affine open {lean}`U` under the structure morphism of the relative spectrum
is the image of the chart $`\operatorname{Spec} \Gamma(A, U)`. -/
lemma relativeSpecToBase_preimage (U : X.AffineZariskiSite) :
    A.relativeSpecToBase ⁻¹ᵁ U.val = (A.relativeSpecCover.f U).opensRange :=
  relativeGluingData_toBase_preimage A.coequifibered_toSectionsPresheaf U

/-- Over an affine open {lean}`U` of {name}`X`, the relative spectrum is
$`\operatorname{Spec} \Gamma(A, U)`: the chart of the relative spectrum over {lean}`U` is the base
change of the structure morphism along $`U \longrightarrow X`. -/
lemma isPullback_relativeSpecCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (A.toSectionsPresheaf.app (op U.val)) ≫ U.property.isoSpec.inv)
      (A.relativeSpecCover.f U) U.val.ι A.relativeSpecToBase :=
  isPullback_relativeGluingData_cover A.coequifibered_toSectionsPresheaf U

/-- The structure morphism of the relative spectrum is affine. -/
instance isAffineHom_relativeSpecToBase :
    IsAffineHom A.relativeSpecToBase :=
  isAffineHom_relativeGluingData_toBase A.coequifibered_toSectionsPresheaf

end CategoryTheory.CommMon

end
