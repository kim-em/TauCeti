/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.Algebra.Category.CommAlgCat.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of a localization as a limit of principal opens

For a submonoid $`M` of a commutative ring $`R` and a localization $`S` of $`R` at $`M`, the ring
$`S` is the filtered colimit of the principal localizations $`R[1/\prod s]` over the finite sets
$`s` of elements of $`M` ({name}`Submonoid.localizationAwayRingCoconeIsColimit`). Applying
$`\operatorname{Spec}`, the scheme $`\operatorname{Spec} S` is the cofiltered limit of the principal
opens $`\operatorname{Spec} R[1/\prod s]` of $`\operatorname{Spec} R`, whose transition maps are
open immersions ({forward}`Submonoid.localizationAwaySpecConeIsLimit`). For $`M` the
{name}`Ideal.primeCompl` of $`p` this presents $`\operatorname{Spec} R_p` as the limit of the
principal open neighbourhoods of $`p`, which is the starting point for spreading out from a local
scheme (Stacks, Lemma 32.20.3 (0BQ5)).

For a point $`x` of an affine open $`U` of a scheme $`X`, this specializes to a presentation of
$`\operatorname{Spec} \mathcal{O}_{X,x}` as the limit of the principal open neighbourhoods of $`x`
in $`U` ({forward}`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`), with stage maps to $`X`
that are open immersions containing $`x` in their image and compatible with
{name}`AlgebraicGeometry.Scheme.fromSpecStalk`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Submonoid

variable {R : Type u} [CommRing R] (M : Submonoid R)

/-- The spectra of the principal localizations $`R[1/\prod s]`, for finite sets $`s` of elements of
{lean}`M`, with the maps induced by inverting more elements. -/
abbrev localizationAwaySpecDiagram : (Finset M)ᵒᵖ ⥤ Scheme.{u} :=
  (M.localizationAwayDiagram ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙ Scheme.Spec

/-- The members of {name}`Submonoid.localizationAwaySpecDiagram` are the spectra of the principal
localizations. -/
@[simp]
lemma localizationAwaySpecDiagram_obj (s : (Finset M)ᵒᵖ) :
    M.localizationAwaySpecDiagram.obj s = Spec (.of (M.localizationAwayDiagram.obj s.unop)) :=
  rfl

/-- The members of {name}`Submonoid.localizationAwaySpecDiagram` are affine. -/
instance (s : (Finset M)ᵒᵖ) : IsAffine ((M.localizationAwaySpecDiagram).obj s) := by
  rw [localizationAwaySpecDiagram_obj]
  infer_instance

/-- The open immersion $`\operatorname{Spec} R[1/\prod s] \to \operatorname{Spec} R` of a member of
{name}`Submonoid.localizationAwaySpecDiagram`. -/
abbrev localizationAwaySpecToSpec (s : (Finset M)ᵒᵖ) :
    (M.localizationAwaySpecDiagram).obj s ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (M.localizationAwayDiagram.obj s.unop)))

/-- The transition maps of {name}`Submonoid.localizationAwaySpecDiagram` commute with the open
immersions into $`\operatorname{Spec} R`. -/
@[reassoc]
lemma localizationAwaySpecDiagram_map_localizationAwaySpecToSpec {s s' : (Finset M)ᵒᵖ}
    (f : s ⟶ s') :
    (M.localizationAwaySpecDiagram).map f ≫ M.localizationAwaySpecToSpec s' =
      M.localizationAwaySpecToSpec s := by
  dsimp only [localizationAwaySpecDiagram, localizationAwaySpecToSpec, Functor.comp_map,
    Functor.op_map, Scheme.Spec_map]
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (M.localizationAwayDiagram.map f.unop).hom.commutes x

/-- The maps $`\operatorname{Spec} R[1/\prod s] \to \operatorname{Spec} R` are open immersions. -/
instance (s : (Finset M)ᵒᵖ) : IsOpenImmersion (M.localizationAwaySpecToSpec s) := by
  -- The stage is `Localization.Away (∏ x ∈ s, x)` up to the identification of its object.
  have h : CommRingCat.ofHom (algebraMap R (M.localizationAwayDiagram.obj s.unop)) =
      CommRingCat.ofHom (algebraMap R (Localization.Away (∏ x ∈ s.unop, (x : R)))) ≫
        (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map
          (eqToHom (M.localizationAwayDiagram_obj s.unop).symm) := by
    ext x
    exact ((eqToHom (M.localizationAwayDiagram_obj s.unop).symm).hom.commutes x).symm
  rw [localizationAwaySpecToSpec, h, Spec.map_comp]
  infer_instance

/-- The transition maps of {name}`Submonoid.localizationAwaySpecDiagram` are open immersions. -/
instance {s s' : (Finset M)ᵒᵖ} (f : s ⟶ s') :
    IsOpenImmersion ((M.localizationAwaySpecDiagram).map f) :=
  have : IsOpenImmersion ((M.localizationAwaySpecDiagram).map f ≫
      M.localizationAwaySpecToSpec s') := by
    rw [localizationAwaySpecDiagram_map_localizationAwaySpecToSpec]; infer_instance
  .of_comp _ (M.localizationAwaySpecToSpec s')

/-- The transition maps of {name}`Submonoid.localizationAwaySpecDiagram` are affine. -/
instance {s s' : (Finset M)ᵒᵖ} (f : s ⟶ s') :
    IsAffineHom ((M.localizationAwaySpecDiagram).map f) :=
  isAffineHom_of_isAffine _

variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The cone over {name}`Submonoid.localizationAwaySpecDiagram` with point $`\operatorname{Spec} S`,
given by the maps $`\operatorname{Spec} S \to \operatorname{Spec} R[1/\prod s]`. -/
abbrev localizationAwaySpecCone : Cone M.localizationAwaySpecDiagram :=
  Scheme.Spec.mapCone (M.localizationAwayRingCocone S).op

/-- The point of {name}`Submonoid.localizationAwaySpecCone` is $`\operatorname{Spec} S`. -/
lemma localizationAwaySpecCone_pt : (M.localizationAwaySpecCone S).pt = Spec (.of S) :=
  rfl

/-- The legs of {name}`Submonoid.localizationAwaySpecCone` are {name}`Spec` of the legs of
{name}`Submonoid.localizationAwayRingCocone`. -/
lemma localizationAwaySpecCone_π_app (s : (Finset M)ᵒᵖ) :
    (M.localizationAwaySpecCone S).π.app s =
      Spec.map ((M.localizationAwayRingCocone S).ι.app s.unop) :=
  rfl

/-- The spectrum of a localization is the cofiltered limit of the spectra of the principal
localizations, as {name}`Spec` turns the filtered colimit
$`M^{-1}R = \operatorname{colim} R[1/\prod s]` into a limit. -/
def localizationAwaySpecConeIsLimit : IsLimit (M.localizationAwaySpecCone S) :=
  isLimitOfPreserves Scheme.Spec (M.localizationAwayRingCoconeIsColimit S).op

/-- The legs of {name}`Submonoid.localizationAwaySpecCone`, followed by the open immersions into
$`\operatorname{Spec} R`, are the map
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`. -/
@[reassoc]
lemma localizationAwaySpecCone_π_app_localizationAwaySpecToSpec (s : (Finset M)ᵒᵖ) :
    (M.localizationAwaySpecCone S).π.app s ≫ M.localizationAwaySpecToSpec s =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [localizationAwaySpecCone_π_app, localizationAwaySpecToSpec]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext1
  exact M.localizationAwayRingCocone_ι_app_comp_algebraMap S s.unop

end Submonoid

namespace AlgebraicGeometry.IsAffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)

/-- The principal open neighbourhoods $`\operatorname{Spec} \Gamma(X, U)[1/\prod s]` of a point
{lean}`x` of an affine open {lean}`U`, for finite sets $`s` of sections not vanishing at {lean}`x`.
Their limit is $`\operatorname{Spec} \mathcal{O}_{X,x}`
({forward}`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`). -/
abbrev specStalkDiagram : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ ⥤ Scheme.{u} :=
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecDiagram

/-- The cone over {name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagram` with point
$`\operatorname{Spec} \mathcal{O}_{X,x}`. -/
abbrev specStalkCone : Cone (hU.specStalkDiagram hx) :=
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecCone (X.presheaf.stalk x)

/-- $`\operatorname{Spec} \mathcal{O}_{X,x}` is the cofiltered limit of the principal open
neighbourhoods of {lean}`x` in an affine open {lean}`U` (Stacks, Lemma 32.20.3, 0BQ5, for the
presentation). -/
def specStalkConeIsLimit : IsLimit (hU.specStalkCone hx) :=
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl.localizationAwaySpecConeIsLimit
    (X.presheaf.stalk x)

/-- The open immersion of a principal open neighbourhood of {lean}`x` in {lean}`U` into {lean}`X`.
-/
def specStalkDiagramι (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkDiagram hx).obj t ⟶ X :=
  Submonoid.localizationAwaySpecToSpec _ t ≫ hU.fromSpec

/-- The stage map {name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagramι` is the inclusion of a
principal open of {lean}`Spec Γ(X, U)` followed by {name}`AlgebraicGeometry.IsAffineOpen.fromSpec`.
-/
lemma specStalkDiagramι_def (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    hU.specStalkDiagramι hx t = Submonoid.localizationAwaySpecToSpec _ t ≫ hU.fromSpec := by
  rw [specStalkDiagramι]

/-- The stage maps {name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagramι` are open immersions. -/
instance (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    IsOpenImmersion (hU.specStalkDiagramι hx t) := by
  rw [specStalkDiagramι_def]
  infer_instance

/-- Every principal open neighbourhood of {lean}`x` in
{name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagram` lies in {lean}`U`. -/
lemma opensRange_specStalkDiagramι_le
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkDiagramι hx t).opensRange ≤ U := by
  rintro _ ⟨y, rfl⟩
  rw [specStalkDiagramι_def, Scheme.Hom.comp_apply]
  exact hU.range_fromSpec.subset ⟨_, rfl⟩

/-- The transition maps of {name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagram` commute with the
open immersions into {lean}`X`. -/
@[reassoc]
lemma specStalkDiagram_map_specStalkDiagramι
    {t t' : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ} (a : t ⟶ t') :
    (hU.specStalkDiagram hx).map a ≫ hU.specStalkDiagramι hx t' = hU.specStalkDiagramι hx t :=
  Submonoid.localizationAwaySpecDiagram_map_localizationAwaySpecToSpec_assoc _ a _

/-- The legs of {name}`AlgebraicGeometry.IsAffineOpen.specStalkCone`, followed by the open
immersions into {lean}`X`, are {name}`AlgebraicGeometry.Scheme.fromSpecStalk`. -/
@[reassoc]
lemma specStalkCone_π_app_specStalkDiagramι
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    (hU.specStalkCone hx).π.app t ≫ hU.specStalkDiagramι hx t = X.fromSpecStalk x := by
  rw [specStalkDiagramι_def,
    Submonoid.localizationAwaySpecCone_π_app_localizationAwaySpecToSpec_assoc,
    ← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    TopCat.Presheaf.stalk_open_algebraMap X.presheaf ⟨x, hx⟩, CommRingCat.ofHom_hom]

/-- Every principal open neighbourhood of {lean}`x` in
{name}`AlgebraicGeometry.IsAffineOpen.specStalkDiagram` contains {lean}`x`. -/
lemma mem_opensRange_specStalkDiagramι
    (t : (Finset (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)ᵒᵖ) :
    x ∈ (hU.specStalkDiagramι hx t).opensRange := by
  have h : ((hU.specStalkCone hx).π.app t ≫ hU.specStalkDiagramι hx t)
      (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x := by
    rw [specStalkCone_π_app_specStalkDiagramι]
    exact Scheme.fromSpecStalk_closedPoint
  exact Scheme.Hom.mem_opensRange.mpr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans h⟩

end AlgebraicGeometry.IsAffineOpen
