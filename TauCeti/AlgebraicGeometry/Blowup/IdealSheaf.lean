/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The blowup of a scheme along an ideal sheaf

Let $`I \subseteq \mathcal{O}_X` be an ideal sheaf on a scheme $`X`. The _blowup_ of $`X` along the
closed subscheme $`V(I)` is the relative $`\operatorname{Proj}` of the Rees algebra
$`\bigoplus_n I^n` of $`I` ({name}`AlgebraicGeometry.Scheme.IdealSheafData.reesAlgebra`),

$`\operatorname{Bl}_I X = \operatorname{Proj}_X\left(\bigoplus_n I^n\right) \longrightarrow X`.

Over an affine open $`U` of $`X`, the graded ring of sections $`\bigoplus n, \Gamma(I^n, U)` of the
Rees algebra is the Rees algebra $`\Gamma(X, U)[I(U)t]` of the ideal $`I(U) \subseteq \Gamma(X, U)`,
with its grading by the power of $`t`
({name}`AlgebraicGeometry.Scheme.IdealSheafData.reesAlgebraSectionsEquiv`). Consequently the part of
the blowup over $`U` is the blowup $`\operatorname{Proj} \Gamma(X, U)[I(U)t]` of the affine scheme
$`U \cong \operatorname{Spec} \Gamma(X, U)` along $`V(I(U))`, whose affine charts, universal
property, behaviour away from the centre and base change are developed in the other files of this
directory. When $`I` is of finite type, the Rees algebras $`\Gamma(X, U)[I(U)t]` are finitely
generated, and the blowup is proper over $`X`.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.IdealSheafData.blowup I`: the blowup of $`X` along
  $`V(I)`, with structure morphism
  {forward_lean}`AlgebraicGeometry.Scheme.IdealSheafData.blowupToBase I`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.blowupChart` applied to $`I` and an affinity
  proof hU of $`U`: for an affine open $`U`, the open immersion of the affine blowup
  $`\operatorname{Proj} \Gamma(X, U)[I(U)t]` into the blowup of $`X`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupChart`: over an affine open
  $`U`, the blowup of $`X` along $`V(I)` is the blowup $`\operatorname{Proj} \Gamma(X, U)[I(U)t]` of
  $`U` along $`V(I(U))`; the chart lies over $`U`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.blowupChart_blowupToBase)}`blowupChart_blowupToBase`)
  and its image is the preimage of $`U`
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.opensRange_blowupChart)}`opensRange_blowupChart`).
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isProper_blowupToBase`: the blowup along an
  ideal sheaf of finite type is proper; in particular every blowup of a locally noetherian scheme is
  proper
  ({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isProper_blowupToBase_of_isLocallyNoetherian)}`isProper_blowupToBase_of_isLocallyNoetherian`).

## References

* [The Stacks Project, Tag 01OF](https://stacks.math.columbia.edu/tag/01OF): the blowing up of a
  scheme along a quasi-coherent sheaf of ideals as the relative $`\operatorname{Proj}` of
  $`\bigoplus_n I^n`, and its affine-local description.
* [The Stacks Project, Lemma 02NS](https://stacks.math.columbia.edu/tag/02NS): the blowing up along
  an ideal sheaf of finite type is projective, hence proper.
* R. Hartshorne, _Algebraic Geometry_, Section II.7, _Blowing up_.
-/

public section

open CategoryTheory MonoidalCategory Limits DirectSum Polynomial

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### The graded isomorphism over an affine open -/

section Affine

variable {U : X.Opens} (hU : IsAffineOpen U)
include hU

/-- {name}`reesAlgebraSectionsEquiv`, as a graded ring homomorphism. -/
private def reesAlgebraSectionsGradedHom :
    I.reesAlgebra.obj.gradedSectionsGrading U →+*ᵍ reesAlgebra.grade (I.ideal ⟨U, hU⟩) where
  __ := (I.reesAlgebraSectionsEquiv hU).toRingHom
  map_mem hx := (I.reesAlgebraSectionsEquiv_mem_grade_iff hU).mpr hx

/-- The inverse of {name}`reesAlgebraSectionsEquiv`, as a graded ring homomorphism. -/
private def reesAlgebraSectionsGradedHomInv :
    reesAlgebra.grade (I.ideal ⟨U, hU⟩) →+*ᵍ I.reesAlgebra.obj.gradedSectionsGrading U where
  __ := (I.reesAlgebraSectionsEquiv hU).symm.toRingHom
  map_mem {_ x} hx := (I.reesAlgebraSectionsEquiv_mem_grade_iff hU).mp <| by
    convert hx using 1
    exact (I.reesAlgebraSectionsEquiv hU).apply_symm_apply x

/-- The graded form of {name}`reesAlgebraSectionsEquiv` preserves the scalars in degree zero. -/
private lemma reesAlgebraSectionsGradedHom_algebraMap (r : Γ(X, U)) :
    (I.reesAlgebraSectionsGradedHom hU).gradedZeroRingHom
        (algebraMap Γ(X, U) (I.reesAlgebra.obj.gradedSectionsGrading U 0) r) =
      algebraMap Γ(X, U) (reesAlgebra.grade (I.ideal ⟨U, hU⟩) 0) r :=
  Subtype.ext <| by
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      SetLike.GradeZero.coe_algebraMap]
    exact (I.reesAlgebraSectionsEquiv hU).commutes r

/-- The isomorphism of projective spectra induced by {name}`reesAlgebraSectionsEquiv` lies over
{lean}`Spec Γ(X, U)`. -/
private lemma map_reesAlgebraSectionsGradedHom_toSpecCoeff :
    (Proj.mapIso (I.reesAlgebraSectionsGradedHom hU) (I.reesAlgebraSectionsGradedHomInv hU)
        (I.reesAlgebraSectionsEquiv hU).apply_symm_apply
        (I.reesAlgebraSectionsEquiv hU).symm_apply_apply).hom ≫
      Proj.toSpecCoeff (I.reesAlgebra.obj.gradedSectionsGrading U) =
    Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) :=
  (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans
    (Proj.map_toSpecCoeff _ _ _ (I.reesAlgebraSectionsGradedHom_algebraMap hU))

end Affine

/-! ### The blowup -/

section Blowup

/-- The *blowup* $`\operatorname{Bl}_I X` of a scheme {name}`X` along the closed subscheme $`V(I)`
cut out by an ideal sheaf {lean}`I`: the relative {name}`Proj` of the Rees algebra
$`\bigoplus_n I^n` of {lean}`I`. It is an abbreviation, so that the API of the relative {name}`Proj`
applies to it directly. -/
abbrev blowup : Scheme.{u} :=
  I.reesAlgebra.obj.relativeProj

/-- The structure morphism $`\operatorname{Bl}_I X \longrightarrow X` of the blowup of {name}`X`
along $`V(I)`. -/
abbrev blowupToBase : I.blowup ⟶ X :=
  I.reesAlgebra.obj.relativeProjToBase

namespace BlowupOver

/-- View the blowup as a scheme over the base via the blowup projection. -/
scoped instance blowupOver {X S : Scheme.{u}} [X.Over S] (J : X.IdealSheafData) :
    J.blowup.Over S := ⟨J.blowupToBase ≫ (X ↘ S)⟩

/-- The blowup projection respects the induced structure map. -/
scoped instance blowupToBaseIsOver {X S : Scheme.{u}} [X.Over S] (J : X.IdealSheafData) :
    J.blowupToBase.IsOver S := ⟨rfl⟩

end BlowupOver

/-- The *affine chart of the blowup* over an affine open {lean}`U` of {name}`X`: the open immersion
of the blowup $`\operatorname{Proj} \Gamma(X, U)[I(U)t]` of {lean}`Spec Γ(X, U)` along $`V(I(U))`
into the blowup of {name}`X` along $`V(I)`. Its image is the preimage of {lean}`U`
({forward}`isPullback_blowupChart`). -/
def blowupChart {U : X.Opens} (hU : IsAffineOpen U) :
    Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) ⟶ I.blowup :=
  (Proj.mapIso (I.reesAlgebraSectionsGradedHom hU) (I.reesAlgebraSectionsGradedHomInv hU)
      (I.reesAlgebraSectionsEquiv hU).apply_symm_apply
      (I.reesAlgebraSectionsEquiv hU).symm_apply_apply).hom ≫
    I.reesAlgebra.obj.relativeProjCover.f (⟨U, hU⟩ : X.AffineZariskiSite)

instance {U : X.Opens} (hU : IsAffineOpen U) : IsOpenImmersion (I.blowupChart hU) :=
  -- instance search does not find the open immersion property of the chart of the relative `Proj`
  -- at an index written as an anonymous constructor, so it is supplied explicitly
  @IsOpenImmersion.comp _ _ _ _ _ inferInstance
    (I.reesAlgebra.obj.isOpenImmersion_relativeProjCover_f ⟨U, hU⟩)

/-- The affine chart of the blowup over {lean}`U` lies over {lean}`U`: followed by the structure
morphism of the blowup, it is the structure morphism
$`\operatorname{Proj} \Gamma(X, U)[I(U)t] \longrightarrow \operatorname{Spec} \Gamma(X, U)` followed
by the inclusion $`\operatorname{Spec} \Gamma(X, U) \cong U \longrightarrow X`. -/
@[reassoc]
theorem blowupChart_blowupToBase {U : X.Opens} (hU : IsAffineOpen U) :
    I.blowupChart hU ≫ I.blowupToBase =
      Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) ≫ hU.fromSpec := by
  rw [blowupChart]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (I.reesAlgebra.obj.relativeProjCover_f_relativeProjToBase ⟨U, hU⟩)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ hU.fromSpec) (I.map_reesAlgebraSectionsGradedHom_toSpecCoeff hU))))

/-- *Pullback of an ideal sheaf to an affine blowup chart.* Over an affine open {lean}`U` of
{name}`X` and $`a \in I(U)`, pulling back an arbitrary ideal sheaf {lean}`L` on {name}`X` to the
chart $`\operatorname{Spec} \Gamma(X, U)[I(U)/a]` extends $`L(U)` along
$`\Gamma(X, U) \to \Gamma(X, U)[I(U)/a]`. -/
theorem comap_affineBlowupι_blowupChart {I L : X.IdealSheafData} {U : X.Opens}
    (hU : IsAffineOpen U) {a : Γ(X, U)} (S : Type u) [CommRing S] [Algebra Γ(X, U) S]
    [IsLocalization.Away a S] (ha : a ∈ I.ideal ⟨U, hU⟩) :
    (L.comap I.blowupToBase).comap (affineBlowupι S ha ≫ I.blowupChart hU) =
      ofIdealTop (((L.ideal ⟨U, hU⟩).map (algebraMap Γ(X, U)
          ((I.ideal ⟨U, hU⟩).affineBlowup a S))).map
        (Scheme.ΓSpecIso (.of ((I.ideal ⟨U, hU⟩).affineBlowup a S))).inv.hom) := by
  rw [← comap_comp, Category.assoc, I.blowupChart_blowupToBase hU, ← Category.assoc,
    affineBlowupι_toSpecCoeff]
  exact L.comap_SpecMap_fromSpec_eq_ofIdealTop hU _

/-- The image of the affine chart of the blowup over {lean}`U` is the preimage of {lean}`U`. -/
theorem opensRange_blowupChart {U : X.Opens} (hU : IsAffineOpen U) :
    (I.blowupChart hU).opensRange = I.blowupToBase ⁻¹ᵁ U :=
  -- as for the `IsOpenImmersion` instance above, the open immersion property of the chart of the
  -- relative `Proj` is supplied explicitly
  (@Scheme.Hom.opensRange_comp_of_isIso _ _ _ _ _ (Iso.isIso_hom _)
    (I.reesAlgebra.obj.isOpenImmersion_relativeProjCover_f ⟨U, hU⟩)).trans
      (I.reesAlgebra.obj.relativeProjToBase_preimage ⟨U, hU⟩).symm

/-- Over an affine open {lean}`U` where $`I(U)` is generated by a family {lean}`s`, every point of
$`\operatorname{Bl}_I X` lying over {lean}`U` belongs to the affine chart
$`\operatorname{Spec} \Gamma(X, U)[I(U)/s_i] \longrightarrow \operatorname{Bl}_I X` for some $`i`.
-/
theorem exists_mem_range_affineBlowupι_blowupChart {U : X.Opens} (hU : IsAffineOpen U)
    {ι : Type*} {s : ι → Γ(X, U)} (hs : Ideal.span (Set.range s) = I.ideal ⟨U, hU⟩)
    {y : I.blowup} (hy : I.blowupToBase y ∈ U) :
    ∃ i : ι, y ∈ Set.range
      (affineBlowupι (Localization.Away (s i)) (hs ▸ Ideal.subset_span (Set.mem_range_self i)) ≫
        I.blowupChart hU) := by
  have hyU : y ∈ (I.blowupChart hU).opensRange := by
    rw [I.opensRange_blowupChart]
    exact I.blowupToBase.mem_preimage.mpr hy
  obtain ⟨z, rfl⟩ := hyU
  have hz := (iSup_opensRange_affineBlowupι hs).symm ▸
    (TopologicalSpace.Opens.mem_top z :
      z ∈ (⊤ : (Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩))).Opens))
  obtain ⟨i, q, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  exact ⟨i, q, Scheme.Hom.comp_apply _ _ q⟩

/-- *Over an affine open {lean}`U` of {name}`X`, the blowup of {name}`X` along $`V(I)` is the blowup
$`\operatorname{Proj} \Gamma(X, U)[I(U)t]` of $`U \cong \operatorname{Spec} \Gamma(X, U)` along
$`V(I(U))`*: the affine chart over {lean}`U` is the base change of the blowup along the inclusion
$`U \longrightarrow X`. -/
theorem isPullback_blowupChart {U : X.Opens} (hU : IsAffineOpen U) :
    IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩)) ≫ hU.isoSpec.inv)
      (I.blowupChart hU) U.ι I.blowupToBase := by
  refine (I.reesAlgebra.obj.isPullback_relativeProjCover (⟨U, hU⟩ : X.AffineZariskiSite)).of_iso'
    (Proj.mapIso (I.reesAlgebraSectionsGradedHom hU) (I.reesAlgebraSectionsGradedHomInv hU)
      (I.reesAlgebraSectionsEquiv hU).apply_symm_apply
      (I.reesAlgebraSectionsEquiv hU).symm_apply_apply) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ (Category.comp_id _).symm (by simp) (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ hU.isoSpec.inv) (I.map_reesAlgebraSectionsGradedHom_toSpecCoeff hU))

/-- The affine chart of the blowup over {lean}`U` is the base change of the blowup along
{lean}`Spec Γ(X, U) ⟶ X`: the form of {name}`isPullback_blowupChart` over the spectrum of the
sections. -/
theorem isPullback_blowupChart_fromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal ⟨U, hU⟩))) (I.blowupChart hU)
      hU.fromSpec I.blowupToBase := by
  refine (I.reesAlgebra.obj.isPullback_relativeProjCover_fromSpec ⟨U, hU⟩).of_iso'
    (Proj.mapIso (I.reesAlgebraSectionsGradedHom hU) (I.reesAlgebraSectionsGradedHomInv hU)
      (I.reesAlgebraSectionsEquiv hU).apply_symm_apply
      (I.reesAlgebraSectionsEquiv hU).symm_apply_apply) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ (Category.comp_id _).symm (by simp) (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  exact I.map_reesAlgebraSectionsGradedHom_toSpecCoeff hU

/-- *The blowup along an ideal sheaf of finite type is proper.* If the ideal $`I(U)` is finitely
generated for every affine open $`U` of {name}`X`, then $`\operatorname{Bl}_I X \longrightarrow X`
is proper. -/
theorem isProper_blowupToBase (hI : ∀ U : X.affineOpens, (I.ideal U).FG) :
    IsProper I.blowupToBase := by
  refine CommMon.isProper_relativeProjToBase (fun U hU ↦ ?_) (fun U _ ↦ ?_)
  · exact Algebra.FiniteType.equiv (reesAlgebra.finiteType_of_fg (hI ⟨U, hU⟩))
      (I.reesAlgebraSectionsEquiv hU).symm
  · -- the unit `𝒪_X ⟶ I⁰` of the Rees algebra is an isomorphism
    exact I.reesAlgebra.obj.finite_sections_zero_of_isIso_one U

/-- *The blowup of a locally noetherian scheme is proper.* On a locally noetherian scheme every
ideal sheaf is of finite type, so $`\operatorname{Bl}_I X \longrightarrow X` is proper for every
ideal sheaf {lean}`I`. -/
instance isProper_blowupToBase_of_isLocallyNoetherian [IsLocallyNoetherian X] :
    IsProper I.blowupToBase :=
  I.isProper_blowupToBase I.fg_ideal

end Blowup

end

end AlgebraicGeometry.Scheme.IdealSheafData
