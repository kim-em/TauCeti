/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Projectivity of blowups

For a finite-type ideal sheaf $`I` on any scheme $`X`, $`\operatorname{Bl}_I X \to X` is projective.
The map from the symmetric algebra of $`I` to its Rees algebra gives a closed immersion of the
blowup into the projective bundle of $`I` over $`X`.

The blowup $`\operatorname{Proj} R[It]` of $`\operatorname{Spec} R` along a finitely generated ideal
$`I = (f_1, \ldots, f_n)` is projective over $`R`: the Rees algebra $`R[It]` is generated over $`R`
by the elements $`f_i t` of degree one, so the graded surjection $`R[T_1, \ldots, T_n] \to R[It]`,
$`T_i \mapsto f_i t`, embeds $`\operatorname{Proj} R[It]` as a closed subscheme of
$`\mathbb{P}^{n-1}_R` over $`R` ({name}`Ideal.FG.isProjectiveOver_proj_reesAlgebra`).

For an ideal sheaf $`I` on an arbitrary scheme $`X`, the preimage of an affine open $`U` in the
blowup $`\operatorname{Bl}_I X` is the blowup of $`\operatorname{Spec} \Gamma(X, U)` along $`I(U)`
({name (full := AlgebraicGeometry.Scheme.IdealSheafData.isPullback_blowupChart)}`IdealSheafData.isPullback_blowupChart`).
Hence, if $`I(U)` is finitely generated, this preimage is projective over $`\Gamma(X, U)`. When $`I`
is of finite type this holds for every affine open of $`X`: the blowup morphism
$`\operatorname{Bl}_I X \to X` is projective locally over $`X`. For affine $`X` the whole blowup is
projective over $`\Gamma(X, \top)`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowupToBase`: the blowup morphism
  of a finite-type ideal sheaf is projective.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_preimage_blowupToBase`: for an
  affine open $`U` of $`X` with $`I(U)` finitely generated, the preimage of $`U` in the blowup is
  projective over $`\Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.isProjectiveOver_blowup_of_isAffine`: the blowup
  of an affine scheme along an ideal sheaf with finitely generated global ideal is projective over
  the ring of global sections.

## References

* [The Stacks Project, Lemma 31.33.13, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS):
  blowups along ideals of finite type are projective.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Section II.7, the blowup of a
  coherent sheaf of ideals and its projectivity.
* The QPainleve project ({url}`https://github.com/q-painleve-lean/QPainleve`, Apache-2.0), file
  [QPainleve/AlgebraicGeometry/Blowup/Projective/Basic.lean](https://github.com/q-painleve-lean/QPainleve/blob/main/QPainleve/AlgebraicGeometry/Blowup/Projective/Basic.lean),
  whose projectivity statement for blowups of affine schemes is adapted here.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

open TauCeti.AlgebraicGeometry in
/-- The blowup along a finite-type ideal sheaf is projective over the original scheme. Its
projective presentation comes from the canonical graded map from the symmetric algebra of
the degree-one part of the Rees algebra to the Rees algebra. -/
@[stacks 02NS]
instance isProjective_blowupToBase [I.sheaf.IsFiniteType] : IsProjective I.blowupToBase := by
  have : (I.reesAlgebra.obj.X 1).IsFiniteType := by
    simpa only [I.reesAlgebra_obj_X, pow_one] using
      (inferInstance : I.sheaf.IsFiniteType)
  exact CommMon.isProjective_relativeProjToBase_of_isGeneratedInDegreeOne
    I.isGeneratedInDegreeOne_reesAlgebra

/-- *The blowup is projective over the affine opens of the base.* Let {lean}`U` be an affine open of
{lean}`X` on which the ideal $`I(U)` is finitely generated. Then the preimage of {lean}`U` in the
blowup $`\operatorname{Bl}_I X`, a scheme over $`\Gamma(X, U)` through the restriction of the blowup
morphism, is projective over $`\Gamma(X, U)`. The structure morphism is taken as a hypothesis, so
that the statement applies to any {name}`Over` instance agreeing with the restricted blowup
morphism. -/
theorem isProjectiveOver_preimage_blowupToBase {U : X.Opens} (hU : IsAffineOpen U)
    (hI : (I.ideal ⟨U, hU⟩).FG) [(I.blowupToBase ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(X, U)))]
    (h : (I.blowupToBase ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(X, U)) =
      I.blowupToBase ∣_ U ≫ hU.isoSpec.hom) :
    (I.blowupToBase ⁻¹ᵁ U).toScheme.IsProjectiveOver Γ(X, U) := by
  let 𝒜 := reesAlgebra.grade (I.ideal ⟨U, hU⟩)
  let : (Proj 𝒜).Over (Spec (.of Γ(X, U))) := ⟨Proj.toSpecCoeff 𝒜⟩
  have : (Proj 𝒜).IsProjectiveOver Γ(X, U) := hI.isProjectiveOver_proj_reesAlgebra rfl
  -- The affine chart over `U` and the preimage of `U` are both pullbacks of the blowup along `U`.
  let e := (I.isPullback_blowupChart hU).isoIsPullback _ _
    (isPullback_morphismRestrict I.blowupToBase U)
  have he : e.hom ≫ I.blowupToBase ∣_ U = Proj.toSpecCoeff 𝒜 ≫ hU.isoSpec.inv :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have : e.inv.IsOver (Spec (.of Γ(X, U))) := by
    refine ⟨?_⟩
    rw [h, Iso.inv_comp_eq, reassoc_of% he, Iso.inv_hom_id, Category.comp_id]
    -- the structure morphism of the local instance on `Proj 𝒜` is `Proj.toSpecCoeff 𝒜`
    rfl
  exact Scheme.IsProjectiveOver.of_isClosedImmersion _ e.inv

/-- *The blowup of an affine scheme is projective.* If {lean}`X` is affine and the ideal $`I(X)` of
global sections is finitely generated, then the blowup $`\operatorname{Bl}_I X`, a scheme over
$`\Gamma(X, \top)` through the blowup morphism, is projective over $`\Gamma(X, \top)`. The structure
morphism is taken as a hypothesis, so that the statement applies to any {name}`Over` instance
agreeing with the blowup morphism. -/
theorem isProjectiveOver_blowup_of_isAffine [IsAffine X]
    (hI : (I.ideal ⟨⊤, isAffineOpen_top X⟩).FG) [I.blowup.Over (Spec (.of Γ(X, ⊤)))]
    (h : I.blowup ↘ Spec (.of Γ(X, ⊤)) = I.blowupToBase ≫ X.isoSpec.hom) :
    I.blowup.IsProjectiveOver Γ(X, ⊤) := by
  let : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme.Over (Spec (.of Γ(X, ⊤))) :=
    ⟨I.blowupToBase ∣_ ⊤ ≫ (isAffineOpen_top X).isoSpec.hom⟩
  have hrestrict : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme ↘ Spec (.of Γ(X, ⊤)) =
      I.blowupToBase ∣_ ⊤ ≫ (isAffineOpen_top X).isoSpec.hom := rfl
  have : (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).toScheme.IsProjectiveOver Γ(X, ⊤) :=
    I.isProjectiveOver_preimage_blowupToBase (isAffineOpen_top X) hI hrestrict
  let e := I.blowup.isoOfEq I.blowupToBase.preimage_top ≪≫ I.blowup.topIso
  have he : e.hom = (I.blowupToBase ⁻¹ᵁ (⊤ : X.Opens)).ι := by simp [e]
  have htop := (isAffineOpen_top X).isoSpec_hom_fromSpec
  rw [IsAffineOpen.fromSpec_top, Iso.comp_inv_eq] at htop
  have : e.inv.IsOver (Spec (.of Γ(X, ⊤))) := by
    refine ⟨?_⟩
    rw [hrestrict, htop, morphismRestrict_ι_assoc, h, ← he, Iso.inv_hom_id_assoc]
  exact Scheme.IsProjectiveOver.of_isClosedImmersion _ e.inv

end AlgebraicGeometry.Scheme.IdealSheafData
