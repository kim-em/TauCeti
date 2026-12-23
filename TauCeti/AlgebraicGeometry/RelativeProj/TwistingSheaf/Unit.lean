/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisting sheaf $`\mathcal{O}(0)` of a relative $`\operatorname{Proj}` is the structure sheaf

Let $`A` be a graded algebra on a scheme $`X` with quasi-coherent homogeneous components. The
twisting sheaf $`\mathcal{O}(0)` of the relative $`\operatorname{Proj}` of $`A` is glued from the
twisting sheaves $`\mathcal{O}(0)` of the charts
$`\operatorname{Proj} (\bigoplus n, \Gamma(A_n, U))` over the affine opens $`U` of $`X`
({name}`CategoryTheory.CommMon.relativeProjTwistingSheaf`). On each chart, $`\mathcal{O}(0)` is the
structure sheaf ({name}`AlgebraicGeometry.Proj.unitIsoTwistingSheafZero`), and these identifications
are compatible with the transition maps of the charts. They therefore glue to an isomorphism
$`\mathcal{O} \cong \mathcal{O}(0)` on the relative $`\operatorname{Proj}`. No hypothesis on $`A`
(finite generation, generation in degree one) is needed.

## Main definitions

* {forward}`CategoryTheory.CommMon.relativeProjUnitIsoTwistingSheafZero` applied to $`A`: the
  isomorphism $`\mathcal{O} \cong \mathcal{O}(0)` on the relative $`\operatorname{Proj}` of $`A`.

## Main results

* {forward}`CategoryTheory.CommMon.π_app_relativeProjUnitIsoTwistingSheafZero_hom_app`: on the chart
  over an affine open $`U`, the isomorphism is the restriction of functions to the chart followed by
  the identification of the structure sheaf of the chart with its $`\mathcal{O}(0)`.
* {forward}`CategoryTheory.CommMon.colimit_ι_app_relativeProjUnitIsoTwistingSheafZero_inv_app`: the
  same description of the inverse of the isomorphism in the charts.
* {forward (full := CategoryTheory.CommMon.relativeProjTwistingSheafMul_relativeProjUnitIsoTwistingSheafZero_hom_app)}`CommMon.relativeProjTwistingSheafMul_relativeProjUnitIsoTwistingSheafZero_hom_app`:
  the section of $`\mathcal{O}(0)` corresponding to a function $`a` multiplies sections of
  $`\mathcal{O}(n)` by $`a`; in particular the section $`1` of $`\mathcal{O}(0)` is a unit for the
  multiplication of sections.

## References

* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.CommMon

open TauCeti _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- The morphism from the structure sheaf of the relative {name}`Proj` to the pushforward of the
twisting sheaf $`\mathcal{O}(0)` of the chart over an affine open {lean}`U`: restriction of
functions to the chart, followed by the identification of the structure sheaf of the chart with its
$`\mathcal{O}(0)`. -/
private noncomputable def relativeProjUnitToChartTwistingSheafZero (U : X.AffineZariskiSite) :
    SheafOfModules.unit (colimit A.relativeProjGluingData.functor).ringCatSheaf ⟶
      (Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).obj
        ((A.relativeProjTwistingSheafGlueData 0).obj U) :=
  SheafOfModules.unitToPushforwardObjUnit
      (colimit.ι A.relativeProjGluingData.functor U).toRingCatSheafHom ≫
    (Scheme.Modules.pushforward (colimit.ι A.relativeProjGluingData.functor U)).map
      (Proj.unitIsoTwistingSheafZero (A.gradedSectionsGrading U.toOpens)).hom

/-- On sections over {lean}`W`, the morphism to the chart over {lean}`U` sends a function {lean}`a`
to the section of $`\mathcal{O}(0)` corresponding to the restriction of {lean}`a` to the chart. -/
private theorem relativeProjUnitToChartTwistingSheafZero_app (U : X.AffineZariskiSite)
    (W : (colimit A.relativeProjGluingData.functor).Opens)
    (a : Γ(colimit A.relativeProjGluingData.functor, W)) :
    Scheme.Modules.Hom.app (A.relativeProjUnitToChartTwistingSheafZero U) W a =
      Proj.sectionsLinearEquivTwistingSheafZero (A.gradedSectionsGrading U.toOpens) _
        ((colimit.ι A.relativeProjGluingData.functor U).app W a) :=
  (rfl)

/-- The morphisms from the structure sheaf to the charts' $`\mathcal{O}(0)` are compatible with the
transition maps of the gluing datum of $`\mathcal{O}(0)`. -/
private theorem relativeProjUnitToChartTwistingSheafZero_transition {U V : X.AffineZariskiSite}
    (i : U ⟶ V) :
    A.relativeProjUnitToChartTwistingSheafZero V ≫
        (A.relativeProjTwistingSheafGlueData 0).transition i =
      A.relativeProjUnitToChartTwistingSheafZero U := by
  refine Scheme.Modules.hom_ext _ _
    fun (W : (colimit A.relativeProjGluingData.functor).Opens) ↦ ?_
  ext (a : Γ(colimit A.relativeProjGluingData.functor, W))
  let F := A.relativeProjGluingData.functor
  have hle : colimit.ι F U ⁻¹ᵁ W ≤ F.map i ⁻¹ᵁ colimit.ι F V ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, colimit.w]
  -- restricting a function to the chart over `V` and then to the chart over `U` is restricting it
  -- to the chart over `U`
  have key : ∀ (h : F.obj U ⟶ colimit F) (_ : F.map i ≫ colimit.ι F V = h)
      (e : colimit.ι F U ⁻¹ᵁ W ≤ h ⁻¹ᵁ W), h.appLE W _ e a =
        (F.map i).appLE (colimit.ι F V ⁻¹ᵁ W) _ hle ((colimit.ι F V).app W a) := by
    rintro _ rfl e
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
  have h := key _ (colimit.w F i) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  refine (A.relativeProjTwistingSheafGlueData_transition_app i W 0 _).trans ?_
  refine (Proj.twistingSheaf.comap_sectionsLinearEquivTwistingSheafZero _ _ _ _).trans ?_
  exact congrArg (Proj.sectionsLinearEquivTwistingSheafZero _ _) h.symm

/-- The morphism $`\mathcal{O} \longrightarrow \mathcal{O}(0)` on the relative {name}`Proj`, glued
from the identifications of the structure sheaves of the charts with their $`\mathcal{O}(0)`. -/
private noncomputable def relativeProjUnitToTwistingSheafZero :
    SheafOfModules.unit (colimit A.relativeProjGluingData.functor).ringCatSheaf ⟶
      (A.relativeProjTwistingSheafGlueData 0).glued :=
  (A.relativeProjTwistingSheafGlueData 0).lift A.relativeProjUnitToChartTwistingSheafZero
    (A.relativeProjUnitToChartTwistingSheafZero_transition ·)

/-- The morphism $`\mathcal{O} \longrightarrow \mathcal{O}(0)`, followed by the projection to the
chart over {lean}`U`, is the restriction of functions to the chart followed by the identification of
its structure sheaf with its $`\mathcal{O}(0)`.
-/
private theorem relativeProjUnitToTwistingSheafZero_comp_π (U : X.AffineZariskiSite) :
    A.relativeProjUnitToTwistingSheafZero ≫ (A.relativeProjTwistingSheafGlueData 0).π U =
      A.relativeProjUnitToChartTwistingSheafZero U :=
  ModulesGlueData.lift_π _ _ _ U

/-- The morphism $`\mathcal{O} \longrightarrow \mathcal{O}(0)` on the relative {name}`Proj` is an
isomorphism: over an open $`W` contained in the chart of an affine open $`U`, the projection of
$`\mathcal{O}(0)` to the chart is bijective on sections, and so are restriction of functions to the
chart and the identification of the chart's structure sheaf with its $`\mathcal{O}(0)`. -/
private instance isIso_relativeProjUnitToTwistingSheafZero :
    IsIso A.relativeProjUnitToTwistingSheafZero := by
  let F := A.relativeProjGluingData.functor
  refine Scheme.Modules.Hom.isIso_of_isBasis _ A.isBasis_relativeProjChartOpens
    fun ⟨W, U, hW⟩ ↦ ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have hg : Function.Bijective
      (Scheme.Modules.Hom.app (A.relativeProjUnitToChartTwistingSheafZero U) W) := by
    have := (colimit.ι F U).isIso_app W hW
    rw [show ⇑(Scheme.Modules.Hom.app (A.relativeProjUnitToChartTwistingSheafZero U) W) = _ from
      funext (A.relativeProjUnitToChartTwistingSheafZero_app U W)]
    exact (Proj.sectionsLinearEquivTwistingSheafZero _ _).bijective.comp
      (ConcreteCategory.bijective_of_isIso ((colimit.ι F U).app W))
  refine ((A.relativeProjTwistingSheafGlueData 0).bijective_π_app
    (A.bijective_relativeProjTwistingSheafGlueData_map_app 0) hW).of_comp_iff' _ |>.mp ?_
  have e : ⇑(Scheme.Modules.Hom.app ((A.relativeProjTwistingSheafGlueData 0).π U) W) ∘
      ⇑(Scheme.Modules.Hom.app A.relativeProjUnitToTwistingSheafZero W) =
      ⇑(Scheme.Modules.Hom.app (A.relativeProjUnitToChartTwistingSheafZero U) W) :=
    funext fun a ↦
      congr(Scheme.Modules.Hom.app $(A.relativeProjUnitToTwistingSheafZero_comp_π U) W a)
  exact (congrArg Function.Bijective e).mpr hg

/-- *The twisting sheaf $`\mathcal{O}(0)` of a relative {name}`Proj` is the structure sheaf.* -/
@[stacks 01NR "𝒪(0) is the structure sheaf"]
noncomputable def relativeProjUnitIsoTwistingSheafZero :
    SheafOfModules.unit A.relativeProj.ringCatSheaf ≅ A.relativeProjTwistingSheaf 0 :=
  -- elaborated without the expected type, whose categories of modules are those of the relative
  -- `Proj` rather than of the colimit on which `𝒪(0)` is glued
  (asIso A.relativeProjUnitToTwistingSheafZero :)

/-- *The isomorphism $`\mathcal{O} \cong \mathcal{O}(0)` in the charts*: the image in the chart over
an affine open {lean}`U` of the section of $`\mathcal{O}(0)` corresponding to a function {lean}`a`
is the section of the chart's $`\mathcal{O}(0)` corresponding to the restriction of {lean}`a` to the
chart. -/
@[simp]
theorem π_app_relativeProjUnitIsoTwistingSheafZero_hom_app (U : X.AffineZariskiSite)
    (W : A.relativeProj.Opens) (a : Γ(A.relativeProj, W)) :
    ((A.relativeProjTwistingSheafGlueData 0).π U).app W
        (Scheme.Modules.Hom.app A.relativeProjUnitIsoTwistingSheafZero.hom W a) =
      Proj.sectionsLinearEquivTwistingSheafZero (A.gradedSectionsGrading U.toOpens) _
        ((colimit.ι A.relativeProjGluingData.functor U).app W a) :=
  -- the forward map of the isomorphism is `relativeProjUnitToTwistingSheafZero`
  congr(Scheme.Modules.Hom.app $(A.relativeProjUnitToTwistingSheafZero_comp_π U) W a)

/-- *The inverse of the isomorphism $`\mathcal{O} \cong \mathcal{O}(0)` in the charts*: the
restriction to the chart over an affine open {lean}`U` of the function corresponding to a section
{lean}`s` of $`\mathcal{O}(0)` is the function on the chart corresponding to the image of {lean}`s`
in the chart's $`\mathcal{O}(0)`. -/
@[simp]
theorem colimit_ι_app_relativeProjUnitIsoTwistingSheafZero_inv_app (U : X.AffineZariskiSite)
    (W : A.relativeProj.Opens) (s : Γ(A.relativeProjTwistingSheaf 0, W)) :
    (colimit.ι A.relativeProjGluingData.functor U).app W
        (Scheme.Modules.Hom.app A.relativeProjUnitIsoTwistingSheafZero.inv W s) =
      (Proj.sectionsLinearEquivTwistingSheafZero (A.gradedSectionsGrading U.toOpens) _).symm
        (((A.relativeProjTwistingSheafGlueData 0).π U).app W s) := by
  refine (LinearEquiv.eq_symm_apply _).mpr <|
    (A.π_app_relativeProjUnitIsoTwistingSheafZero_hom_app U W _).symm.trans ?_
  exact congr(((A.relativeProjTwistingSheafGlueData 0).π U).app W
    (Scheme.Modules.Hom.app $(A.relativeProjUnitIsoTwistingSheafZero.inv_hom_id) W s))

/-- *A function acts on the twisting sheaves through its section of $`\mathcal{O}(0)`*: multiplying
a section {lean}`t` of $`\mathcal{O}(n)` by the section of $`\mathcal{O}(0)` corresponding to a
function {lean}`a` is multiplying {lean}`t` by {lean}`a`, up to the identification of
$`\mathcal{O}(n)` with $`\mathcal{O}(0 + n)`. In particular the section $`1` of $`\mathcal{O}(0)` is
a unit for the multiplication of sections. -/
theorem relativeProjTwistingSheafMul_relativeProjUnitIsoTwistingSheafZero_hom_app {n : ℤ}
    (W : A.relativeProj.Opens) (a : Γ(A.relativeProj, W))
    (t : Γ(A.relativeProjTwistingSheaf n, W)) :
    A.relativeProjTwistingSheafMul W 0 n
        (Scheme.Modules.Hom.app A.relativeProjUnitIsoTwistingSheafZero.hom W a) t =
      Scheme.Modules.Hom.app (eqToHom (congrArg A.relativeProjTwistingSheaf (zero_add n).symm))
        W (a • t) := by
  refine (A.relativeProjTwistingSheafGlueData (0 + n)).π_ext fun U ↦
    Proj.twistingSheaf.ext fun x ↦ ?_
  refine Eq.trans ?_ (π_app_eqToHom_relativeProjTwistingSheaf_apply (zero_add n).symm U _ x).symm
  -- in the chart, both sides are the product of the restriction of `a` with the image of `t`
  rw [π_app_relativeProjTwistingSheafMul U _ t, π_app_relativeProjUnitIsoTwistingSheafZero_hom_app]
  -- the projection to the chart is applied over `unop (op W)`, which `rw` does not see through
  erw [Scheme.Modules.Hom.app_smul ((A.relativeProjTwistingSheafGlueData n).π U) a t]
  exact Proj.mul_sectionsLinearEquivTwistingSheafZero_apply _ _ x

end CategoryTheory.CommMon
