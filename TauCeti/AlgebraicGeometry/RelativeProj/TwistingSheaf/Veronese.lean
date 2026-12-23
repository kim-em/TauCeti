/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Localization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Veronese
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.Veronese
-- The construction identifies the colimit and chart presentations of the relative Proj
-- isomorphism and the glued module, including in the types of the comparison isomorphisms.
import all TauCeti.AlgebraicGeometry.RelativeProj.Veronese
import all TauCeti.AlgebraicGeometry.Modules.Gluing
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisting sheaves of the relative $`\operatorname{Proj}` of a Veronese subalgebra

Let $`A` be a graded algebra on a scheme $`X` with quasi-coherent homogeneous components,
$`d \ne 0`, and $`A^{(d)}` its Veronese subalgebra, with $`A^{(d)}_k = A_{d k}`. The relative
$`\operatorname{Proj}` of $`A^{(d)}` is isomorphic to that of $`A` over $`X`
({name}`CategoryTheory.CommMon.relativeProjVeroneseIso`). This file shows that under this
isomorphism the twisting sheaf $`\mathcal{O}(n)` of $`\operatorname{Proj}_X(A^{(d)})` corresponds to
the twisting sheaf $`\mathcal{O}(d n)` of $`\operatorname{Proj}_X(A)` (Stacks, Lemma 27.11.8 (0B5J),
on affine charts), for every $`n \in \mathbb{Z}`, with no finite generation or generation in degree
one.

Over an affine open $`U` of $`X`, the chart isomorphism
$`c : \operatorname{Proj} (\bigoplus k, \Gamma(A_{d k}, U)) \cong \operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))`
is the identification of the graded sections of $`A^{(d)}` with the Veronese subalgebra of the
graded sections of $`A`, followed by the Veronese isomorphism of projective spectra. The
corresponding isomorphisms of twisting sheaves, {name}`AlgebraicGeometry.Proj.twistingSheafMap` (an
isomorphism for a bijective graded homomorphism,
{name}`AlgebraicGeometry.Proj.isIso_twistingSheafMap_of_bijective`) and
{name}`AlgebraicGeometry.Proj.veroneseTwistingSheafMap`, give
$`c_* \mathcal{O}(n) \cong \mathcal{O}(d n)`
({forward}`CategoryTheory.CommMon.relativeProjVeroneseChartTwistingSheafIso`). On sections it pulls
a local fraction back along the maps of localizations
({forward}`CategoryTheory.CommMon.relativeProjVeroneseChartTwistingSheafIso_hom_app`), so these
chart isomorphisms are compatible with the transition maps of the twisting sheaves of the charts
({name}`AlgebraicGeometry.Proj.twistingSheaf.comap_comapVeronese_comap_eq`). They therefore glue to
a morphism into the glued twisting sheaf $`\mathcal{O}(d n)`
({forward}`CategoryTheory.CommMon.relativeProjVeroneseTwistingSheafHom`), which is an isomorphism
because it is bijective on sections over every open contained in a chart.

## Main definitions

* {forward}`CategoryTheory.CommMon.relativeProjVeroneseChartTwistingSheafIso` applied to $`A`, $`d`,
  $`U`, $`n`: over an open $`U` of $`X`, the isomorphism
  $`c_* \mathcal{O}(n) \cong \mathcal{O}(d n)` of twisting sheaves of the charts.
* {forward}`CategoryTheory.CommMon.relativeProjVeroneseTwistingSheafIso` applied to $`A`, $`d`,
  $`n`: the isomorphism $`v_* \mathcal{O}(n) \cong \mathcal{O}(d n)` for
  $`v : \operatorname{Proj}_X(A^{(d)}) \cong \operatorname{Proj}_X(A)` the Veronese isomorphism.
* {forward}`CategoryTheory.CommMon.pullbackRelativeProjVeroneseTwistingSheafIso` applied to $`A`,
  $`d`, $`n`: its form $`(v^{-1})^* \mathcal{O}(n) \cong \mathcal{O}(d n)` as a pullback.

## Main results

* {forward}`CategoryTheory.CommMon.relativeProjVeroneseTwistingSheafHom_comp_π`: over the chart of
  an affine open $`U`, the comparison is the chart isomorphism of twisting sheaves.
* {forward}`CategoryTheory.CommMon.isIso_relativeProjVeroneseTwistingSheafHom`: the glued comparison
  is an isomorphism.

## Implementation notes

As in {module -checked}`TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Map`, the glued
twisting sheaves live on the colimit of the gluing diagram, so the gluing is carried out along the
colimit isomorphism underlying {name}`CategoryTheory.CommMon.relativeProjVeroneseIso`, and the
section computations use the pointwise pullback formulas.

## References

* [The Stacks Project, Lemma 27.11.8 (0B5J)](https://stacks.math.columbia.edu/tag/0B5J)
* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.GradedAlgebra DirectSum

namespace CategoryTheory.CommMon

universe u

noncomputable section

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d]

/-- *The twisting sheaves of the Veronese chart comparison*: for the isomorphism
$`c : \operatorname{Proj} (\bigoplus k, \Gamma(A_{d k}, U)) \cong \operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))`
of the charts over {lean}`U` ({name}`CategoryTheory.CommMon.relativeProjVeroneseChartIso`), the
isomorphism $`c_* \mathcal{O}(n) \cong \mathcal{O}(d n)`. It is the morphism of twisting sheaves
along the identification of the graded sections of $`A^{(d)}` with the Veronese subalgebra, followed
by {name}`AlgebraicGeometry.Proj.veroneseTwistingSheafMap`. -/
def relativeProjVeroneseChartTwistingSheafIso (U : X.Opens) (n : ℤ) :
    (Scheme.Modules.pushforward (A.relativeProjVeroneseChartIso d U).hom).obj
        (Proj.twistingSheaf ((A.veronese d).gradedSectionsGrading U) n) ≅
      Proj.twistingSheaf (A.gradedSectionsGrading U) (d * n) :=
  have := Proj.isIso_twistingSheafMap_of_bijective (A.veroneseSectionsGradedHom d U)
      (A.irrelevant_le_map_veroneseSectionsGradedHom d U)
      ⟨(A.veroneseSectionsGradedHom_leftInverse d U).injective,
        (A.veroneseSectionsGradedHom_rightInverse d U).surjective⟩ n
  (Scheme.Modules.pushforward (A.relativeProjVeroneseChartIso d U).hom).mapIso
    (asIso (Proj.twistingSheafMap (A.veroneseSectionsGradedHom d U)
      (A.irrelevant_le_map_veroneseSectionsGradedHom d U) n) ≪≫
    (Scheme.Modules.pushforward (Proj.map (A.veroneseSectionsGradedHom d U)
      (A.irrelevant_le_map_veroneseSectionsGradedHom d U))).mapIso
      (asIso (Proj.veroneseTwistingSheafMap (A.gradedSectionsGrading U) d n)) ≪≫
    (Scheme.Modules.pushforwardComp (Proj.veroneseIso (A.gradedSectionsGrading U) d).inv
      (Proj.map (A.veroneseSectionsGradedHom d U)
        (A.irrelevant_le_map_veroneseSectionsGradedHom d U))).app
      (Proj.twistingSheaf (A.gradedSectionsGrading U) (d * n)) ≪≫
    (Scheme.Modules.pushforwardCongr (A.relativeProjVeroneseChartIso_inv d U).symm).app
      (Proj.twistingSheaf (A.gradedSectionsGrading U) (d * n))) ≪≫
  (Scheme.Modules.pushforwardComp (A.relativeProjVeroneseChartIso d U).inv
    (A.relativeProjVeroneseChartIso d U).hom).app _ ≪≫
  (Scheme.Modules.pushforwardCongr (A.relativeProjVeroneseChartIso d U).inv_hom_id).app _ ≪≫
  (Scheme.Modules.pushforwardId _).app _

/-- On sections over {lean}`W`, the chart comparison of twisting sheaves pulls a section of
$`\mathcal{O}(n)` back along the identification of graded sections, then along the Veronese
contraction. -/
theorem relativeProjVeroneseChartTwistingSheafIso_hom_app (U : X.Opens) (n : ℤ)
    (W : (Proj (A.gradedSectionsGrading U)).Opens)
    (hW : W ≤ (Proj.veroneseIso (A.gradedSectionsGrading U) d).inv ⁻¹ᵁ
      (Proj.map (A.veroneseSectionsGradedHom d U)
        (A.irrelevant_le_map_veroneseSectionsGradedHom d U) ⁻¹ᵁ
          ((A.relativeProjVeroneseChartIso d U).hom ⁻¹ᵁ W)))
    (s : Γ(Proj.twistingSheaf ((A.veronese d).gradedSectionsGrading U) n,
      (A.relativeProjVeroneseChartIso d U).hom ⁻¹ᵁ W)) :
    (A.relativeProjVeroneseChartTwistingSheafIso d U n).hom.app W s =
      Proj.twistingSheaf.comapVeronese hW
        (Proj.twistingSheaf.comap (A.veroneseSectionsGradedHom d U)
          (A.irrelevant_le_map_veroneseSectionsGradedHom d U) (fun _ h ↦ h) s) := by
  simp only [relativeProjVeroneseChartTwistingSheafIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom,
    asIso_hom, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app, Proj.twistingSheafMap_app,
    Proj.veroneseTwistingSheafMap_app]
  -- `simp` cannot remove the concrete-category coercions here: its implicit transparency
  -- does not identify chart sections with pushforward sections. `change` only removes those
  -- coercions after the public coherence formulas above have computed the morphisms.
  change (Proj.twistingSheaf (A.gradedSectionsGrading U) (d * n)).presheaf.map _
      ((Proj.twistingSheaf (A.gradedSectionsGrading U) (d * n)).presheaf.map _
        (Proj.twistingSheaf.comapVeronese (𝒜 := A.gradedSectionsGrading U) (d := d)
          (n := n) _
          (Proj.twistingSheaf.comap (A.veroneseSectionsGradedHom d U)
            (A.irrelevant_le_map_veroneseSectionsGradedHom d U) (fun _ h ↦ h) s))) = _
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  erw [Proj.twistingSheaf.res_apply, Proj.twistingSheaf.res_apply,
    Proj.twistingSheaf.comapVeronese_apply, Proj.twistingSheaf.comapVeronese_apply]
  -- An inclusion of opens leaves the underlying point unchanged.
  rfl

variable [∀ n, (A.X n).IsQuasicoherent]

/-- Over the chart of an affine open {lean}`U`, the isomorphism
$`v_* (\iota'_U)_* \mathcal{O}(n) \cong (\iota_U)_* \mathcal{O}(d n)` given by the chart comparison
of twisting sheaves, where $`\iota'_U` and $`\iota_U` are the charts of
$`\operatorname{Proj}_X(A^{(d)})` and $`\operatorname{Proj}_X(A)` over {lean}`U` and $`v` is the
Veronese isomorphism, written as the isomorphism of colimits of the gluing diagrams. -/
def relativeProjVeroneseTwistingSheafChartIso (n : ℤ) (U : X.AffineZariskiSite) :
    (Scheme.Modules.pushforward
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).obj
        ((Scheme.Modules.pushforward
          (colimit.ι (A.veronese d).relativeProjGluingData.functor U)).obj
            (((A.veronese d).relativeProjTwistingSheafGlueData n).obj U)) ≅
      (Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).obj
        ((A.relativeProjTwistingSheafGlueData (d * n)).obj U) :=
  (Scheme.Modules.pushforwardComp (colimit.ι (A.veronese d).relativeProjGluingData.functor U)
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).app _ ≪≫
    (Scheme.Modules.pushforwardCongr
      (HasColimit.ι_isoOfNatIso_hom (A.relativeProjVeroneseFunctorIso d) U)).app _ ≪≫
    ((Scheme.Modules.pushforwardComp (A.relativeProjVeroneseChartIso d U.toOpens).hom
      (colimit.ι A.relativeProjGluingData.functor U)).app _).symm ≪≫
    (Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).mapIso
      (A.relativeProjVeroneseChartTwistingSheafIso d U.toOpens n)

/-- On sections over {lean}`W`, the chart component pulls a section of $`\mathcal{O}(n)` on the
chart of $`\operatorname{Proj}_X(A^{(d)})` back to $`\mathcal{O}(d n)` on the chart of
$`\operatorname{Proj}_X(A)`. -/
theorem relativeProjVeroneseTwistingSheafChartIso_hom_app (n : ℤ) (U : X.AffineZariskiSite)
    (W : (colimit A.relativeProjGluingData.functor).Opens)
    (t : Γ(Proj.twistingSheaf ((A.veronese d).gradedSectionsGrading U.toOpens) n,
      colimit.ι (A.veronese d).relativeProjGluingData.functor U ⁻¹ᵁ
        ((HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom ⁻¹ᵁ W))) :
    ((A.relativeProjVeroneseTwistingSheafChartIso d n U).hom.app W t :
        Γ(Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) (d * n),
          colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W)) =
      Proj.twistingSheaf.comapVeronese
        (A.colimit_ι_preimage_eq_veroneseIso_inv_preimage d U W).le
        (Proj.twistingSheaf.comap (A.veroneseSectionsGradedHom d U.toOpens)
          (A.irrelevant_le_map_veroneseSectionsGradedHom d U.toOpens) (fun _ h ↦ h) t) := by
  have he : (A.relativeProjVeroneseChartIso d U.toOpens).hom ⁻¹ᵁ
        (colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W) =
      colimit.ι (A.veronese d).relativeProjGluingData.functor U ⁻¹ᵁ
        ((HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom ⁻¹ᵁ W) := by
    -- `erw` identifies the gluing functor's chart object with its projective spectrum.
    erw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
    exact congrArg (fun f ↦ f ⁻¹ᵁ W)
      (HasColimit.ι_isoOfNatIso_hom (A.relativeProjVeroneseFunctorIso d) U).symm
  let s := (Proj.twistingSheaf ((A.veronese d).gradedSectionsGrading U.toOpens) n).presheaf.map
    (eqToHom he).op t
  have hW : colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W ≤
      (Proj.veroneseIso (A.gradedSectionsGrading U.toOpens) d).inv ⁻¹ᵁ
        (Proj.map (A.veroneseSectionsGradedHom d U.toOpens)
          (A.irrelevant_le_map_veroneseSectionsGradedHom d U.toOpens) ⁻¹ᵁ
            ((A.relativeProjVeroneseChartIso d U.toOpens).hom ⁻¹ᵁ
              (colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W))) := by
    erw [he]
    exact (A.colimit_ι_preimage_eq_veroneseIso_inv_preimage d U W).le
  have h := A.relativeProjVeroneseChartTwistingSheafIso_hom_app d U.toOpens n _ hW s
  refine Proj.twistingSheaf.ext (𝒜 := A.gradedSectionsGrading U.toOpens) (n := d * n)
    (U := colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W) fun x ↦ ?_
  -- Only the outer pushforward coherence is computed here; the chart morphism stays intact
  -- so its characteristic equation applies without unfolding its construction.
  refine (congrArg (fun s ↦ s.val x) h).trans ?_
  dsimp only [s]
  erw [Proj.twistingSheaf.comapVeronese_apply, Proj.twistingSheaf.comapVeronese_apply,
    Proj.twistingSheaf.comap_apply, Proj.twistingSheaf.res_apply,
    Proj.twistingSheaf.comap_apply]
  rfl

/-- The chart components are compatible with the transition maps of the twisting sheaves of the
charts of $`\operatorname{Proj}_X(A^{(d)})` and of $`\operatorname{Proj}_X(A)`. -/
theorem relativeProjVeroneseTwistingSheafChartIso_hom_transition (n : ℤ)
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (A.relativeProjVeroneseTwistingSheafChartIso d n V).hom ≫
        (A.relativeProjTwistingSheafGlueData (d * n)).transition i =
      (Scheme.Modules.pushforward
          (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).map
          (((A.veronese d).relativeProjTwistingSheafGlueData n).transition i) ≫
        (A.relativeProjVeroneseTwistingSheafChartIso d n U).hom := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  have key := Proj.twistingSheaf.comap_comapVeronese_comap_eq
    (A.veroneseSectionsGradedHom d V.toOpens)
    (A.irrelevant_le_map_veroneseSectionsGradedHom d V.toOpens)
    (A.veroneseSectionsGradedHom d U.toOpens)
    (A.irrelevant_le_map_veroneseSectionsGradedHom d U.toOpens) _
    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i) _
    ((A.veronese d).irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
    (A.veroneseSectionsGradedHom_comp_restrictGradedSectionsGradedHom d
      ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (fun _ h ↦ h) (A.colimit_ι_preimage_eq_veroneseIso_inv_preimage d V W).le
    (A.colimit_ι_preimage_subset_comap_preimage i W)
    ((A.veronese d).colimit_ι_preimage_subset_comap_preimage i _)
    (fun _ h ↦ h) (A.colimit_ι_preimage_eq_veroneseIso_inv_preimage d U W).le t
  -- the sections of a composite are the composite of the sections; `Scheme.Modules.Hom.comp_app`
  -- does not rewrite here, as the pushforwards are typed along the colimit isomorphism
  change ((A.relativeProjTwistingSheafGlueData (d * n)).transition i).app W
      ((A.relativeProjVeroneseTwistingSheafChartIso d n V).hom.app W t) =
    (A.relativeProjVeroneseTwistingSheafChartIso d n U).hom.app W
      ((((A.veronese d).relativeProjTwistingSheafGlueData n).transition i).app
          ((HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom ⁻¹ᵁ W) t)
  refine (congrArg _ (A.relativeProjVeroneseTwistingSheafChartIso_hom_app d n V W t)).trans ?_
  refine (A.relativeProjTwistingSheafGlueData_transition_app i W (d * n) _).trans ?_
  refine key.trans ?_
  symm
  refine (congrArg _
    ((A.veronese d).relativeProjTwistingSheafGlueData_transition_app i _ n t)).trans ?_
  exact A.relativeProjVeroneseTwistingSheafChartIso_hom_app d n U W _

/-- The projections of $`\mathcal{O}(n)` on $`\operatorname{Proj}_X(A^{(d)})` followed by the chart
components are compatible with the transition maps of the charts of $`\operatorname{Proj}_X(A)`, so
that they glue. -/
theorem π_relativeProjVeroneseTwistingSheafChartIso_transition (n : ℤ)
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    ((Scheme.Modules.pushforward
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).map
      (((A.veronese d).relativeProjTwistingSheafGlueData n).π V) ≫
      (A.relativeProjVeroneseTwistingSheafChartIso d n V).hom) ≫
        (A.relativeProjTwistingSheafGlueData (d * n)).transition i =
    (Scheme.Modules.pushforward
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).map
      (((A.veronese d).relativeProjTwistingSheafGlueData n).π U) ≫
      (A.relativeProjVeroneseTwistingSheafChartIso d n U).hom := by
  rw [Category.assoc, relativeProjVeroneseTwistingSheafChartIso_hom_transition, ← Category.assoc,
    ← Functor.map_comp, ModulesGlueData.π_transition]

/-- *The Veronese comparison of twisting sheaves of relative {name}`Proj`*: the morphism
$`v_* \mathcal{O}(n) \longrightarrow \mathcal{O}(d n)` on $`\operatorname{Proj}_X(A)`, for $`v` the
isomorphism of the colimits of the gluing diagrams underlying
{name}`CategoryTheory.CommMon.relativeProjVeroneseIso`, glued from the chart comparisons. -/
def relativeProjVeroneseTwistingSheafHom (n : ℤ) :
    (Scheme.Modules.pushforward
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).obj
        ((A.veronese d).relativeProjTwistingSheafGlueData n).glued ⟶
      (A.relativeProjTwistingSheafGlueData (d * n)).glued :=
  (A.relativeProjTwistingSheafGlueData (d * n)).lift
    (fun U ↦ (Scheme.Modules.pushforward
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).map
      (((A.veronese d).relativeProjTwistingSheafGlueData n).π U) ≫
      (A.relativeProjVeroneseTwistingSheafChartIso d n U).hom)
    (A.π_relativeProjVeroneseTwistingSheafChartIso_transition d n)

/-- The Veronese comparison of twisting sheaves, followed by the projection of $`\mathcal{O}(d n)`
to the chart over {lean}`U`, is the projection of $`\mathcal{O}(n)` followed by the chart
comparison. -/
@[simp]
theorem relativeProjVeroneseTwistingSheafHom_comp_π (n : ℤ) (U : X.AffineZariskiSite) :
    A.relativeProjVeroneseTwistingSheafHom d n ≫ (A.relativeProjTwistingSheafGlueData (d * n)).π U =
      (Scheme.Modules.pushforward
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom).map
        (((A.veronese d).relativeProjTwistingSheafGlueData n).π U) ≫
        (A.relativeProjVeroneseTwistingSheafChartIso d n U).hom :=
  ModulesGlueData.lift_π _ _ _ U

/-- The Veronese comparison of twisting sheaves is an isomorphism: over an open $`W` contained in
the chart of an affine open $`U`, the projections of both twisting sheaves to the charts are
bijective on sections, and the chart comparison is an isomorphism. -/
instance isIso_relativeProjVeroneseTwistingSheafHom (n : ℤ) :
    IsIso (A.relativeProjVeroneseTwistingSheafHom d n) := by
  -- the preimage of an open inside the chart over `U` lies in the chart of `Proj_X(A^{(d)})`
  have hpre (U : X.AffineZariskiSite) {W : (colimit A.relativeProjGluingData.functor).Opens}
      (hW : W ≤ (colimit.ι A.relativeProjGluingData.functor U).opensRange) :
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom ⁻¹ᵁ W ≤
        (colimit.ι (A.veronese d).relativeProjGluingData.functor U).opensRange := by
    intro x hx
    obtain ⟨y, hy⟩ := hW hx
    refine ⟨(A.relativeProjVeroneseChartIso d U.toOpens).inv y, ?_⟩
    have hchart : colimit.ι (A.veronese d).relativeProjGluingData.functor U
        ((A.relativeProjVeroneseChartIso d U.toOpens).inv y) =
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).inv
          (colimit.ι A.relativeProjGluingData.functor U y) :=
      congrArg (fun f ↦ f y)
        (HasColimit.ι_isoOfNatIso_inv (A.relativeProjVeroneseFunctorIso d) U).symm
    calc
      _ = (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).inv
          (colimit.ι A.relativeProjGluingData.functor U y) := hchart
      _ = (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).inv
          ((HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom x) := congrArg _ hy
      _ = x := congrArg (fun f ↦ f x)
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom_inv_id
  refine Scheme.Modules.Hom.isIso_of_isBasis _ A.isBasis_relativeProjChartOpens
    fun ⟨W, U, hW⟩ ↦ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  refine ((A.relativeProjTwistingSheafGlueData (d * n)).bijective_π_app
    (A.bijective_relativeProjTwistingSheafGlueData_map_app (d * n)) hW).of_comp_iff' _ |>.mp ?_
  rw [← ConcreteCategory.coe_comp, ← Scheme.Modules.Hom.comp_app,
    relativeProjVeroneseTwistingSheafHom_comp_π, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    ((((A.veronese d).relativeProjTwistingSheafGlueData n).bijective_π_app
      ((A.veronese d).bijective_relativeProjTwistingSheafGlueData_map_app n)
        (hpre U hW)))

/-- *Relative {name}`Proj` of a Veronese subalgebra and twisting sheaves* (Stacks, Lemma 27.11.8):
under the isomorphism $`v : \operatorname{Proj}_X(A^{(d)}) \cong \operatorname{Proj}_X(A)` over
{name}`X`, the twisting sheaf $`\mathcal{O}(n)` of $`\operatorname{Proj}_X(A^{(d)})` corresponds to
the twisting sheaf $`\mathcal{O}(d n)` of $`\operatorname{Proj}_X(A)`, that is,
$`v_* \mathcal{O}(n) \cong \mathcal{O}(d n)`.
-/
@[stacks 0B5J "relative form, twisting sheaves"]
def relativeProjVeroneseTwistingSheafIso (n : ℤ) :
    (Scheme.Modules.pushforward (A.relativeProjVeroneseIso d).hom).obj
        ((A.veronese d).relativeProjTwistingSheaf n) ≅ A.relativeProjTwistingSheaf (d * n) :=
  -- elaborated without the expected type, whose categories of modules are those of the relative
  -- `Proj` rather than of the colimits on which the twisting sheaves are glued
  (asIso (A.relativeProjVeroneseTwistingSheafHom d n) :)

/-- The pushforward isomorphism has the glued chart comparison as its forward morphism,
after identifying pushforward along the relative Veronese isomorphism with its colimit form. -/
@[simp]
theorem relativeProjVeroneseTwistingSheafIso_hom (n : ℤ) :
    (A.relativeProjVeroneseTwistingSheafIso d n).hom =
      ((Scheme.Modules.pushforwardCongr (A.relativeProjVeroneseIso_hom_def d)).app
        ((A.veronese d).relativeProjTwistingSheaf n)).hom ≫
          A.relativeProjVeroneseTwistingSheafHom d n := by
  have hcongr : (Scheme.Modules.pushforwardCongr
      (rfl : (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom =
        (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom)).hom.app
        ((A.veronese d).relativeProjTwistingSheaf n) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro W
    exact (Scheme.Modules.pushforwardCongr_hom_app_app
      (M := (A.veronese d).relativeProjTwistingSheaf n)
      (f := (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom) rfl W).trans
        (((A.veronese d).relativeProjTwistingSheaf n).presheaf.map_id _)
  dsimp only [relativeProjVeroneseTwistingSheafIso, relativeProjVeroneseIso]
  simp only [asIso_hom]
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) hcongr.symm)

/-- The pullback of the twisting sheaf $`\mathcal{O}(n)` of $`\operatorname{Proj}_X(A^{(d)})` along
the inverse of the Veronese isomorphism
$`\operatorname{Proj}_X(A^{(d)}) \cong \operatorname{Proj}_X(A)` is the twisting sheaf
$`\mathcal{O}(d n)` of $`\operatorname{Proj}_X(A)`. -/
def pullbackRelativeProjVeroneseTwistingSheafIso (n : ℤ) :
    (Scheme.Modules.pullback (A.relativeProjVeroneseIso d).inv).obj
        ((A.veronese d).relativeProjTwistingSheaf n) ≅ A.relativeProjTwistingSheaf (d * n) :=
  (Scheme.Hom.pullbackIsoPushforwardInv (A.relativeProjVeroneseIso d).inv).app _ ≪≫
    (Scheme.Modules.pushforwardCongr (IsIso.Iso.inv_inv _)).app _ ≪≫
      A.relativeProjVeroneseTwistingSheafIso d n

/-- The pullback comparison factors through the canonical identification with pushforward
along the Veronese isomorphism, followed by the glued chart comparison. -/
@[simp]
theorem pullbackRelativeProjVeroneseTwistingSheafIso_hom (n : ℤ) :
    (A.pullbackRelativeProjVeroneseTwistingSheafIso d n).hom =
      ((Scheme.Hom.pullbackIsoPushforwardInv (A.relativeProjVeroneseIso d).inv).app _).hom ≫
        ((Scheme.Modules.pushforwardCongr (IsIso.Iso.inv_inv _)).app _).hom ≫
          (A.relativeProjVeroneseTwistingSheafIso d n).hom :=
  (rfl)

end

end CategoryTheory.CommMon
