/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the area transgression on the torus

The area transgression of loops of seamed paths
({name}`TauCeti.SmoothMappingTorus.areaTransgression`) is evaluated here for the identity of the
torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2` with its area form $`dx \land dy`
({forward}`TauCeti.Examples.SeamedArea.areaForm`). The seamed paths of the identity are the loops of
$`T^2`, and its mapping torus is $`T^2 \times S^1`.

The loop of loops $`\gamma_s(t) = ([t], [s])`
({forward}`TauCeti.Examples.SeamedArea.horizontalLoop`) sweeps out the torus
$`(t, s) \mapsto [\gamma_s(t), t]`, which projects onto $`T^2` by the identity in the orientation
$`dt \land ds`. Its area transgression is $`\int_{T^2} dx \land dy = 1`
({forward}`TauCeti.Examples.SeamedArea.areaTransgression_horizontalLoop`). Every map of a sphere
into $`T^2` is null-homotopic, so $`dx \land dy` has zero area on spheres; the transgression is
nonzero all the same, because the swept torus is a torus in the mapping torus, not the image of a
sphere of $`T^2`. A loop of constant loops $`\gamma_s \equiv x_s` sweeps out a torus lying over the
circle $`s \mapsto x_s` instead, and has area transgression $`0`
({name}`TauCeti.SmoothMappingTorus.areaTransgression_torusClassHom_eq_zero_of_const`).
-/

public section

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace TauCeti.Examples.SeamedArea

/-- The torus $`T^2 = \mathbb{R}^2 / \mathbb{Z}^2`. -/
abbrev T2 : Type := UnitAddCircle × UnitAddCircle

/-- The area form $`dx \land dy` of the torus, the wedge of the time forms of the two circles
({name}`AddCircle.wedgeTimeForm`). -/
def areaForm : SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) T2 :=
  (AddCircle.wedgeTimeForm 1 1).val

/-- The area form $`dx \land dy` evaluates on two tangent vectors of the torus as their determinant.
-/
@[simp]
theorem areaForm_apply (x : T2) (v : Fin 2 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    areaForm.val x v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2 := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv, areaForm, AddCircle.coe_wedgeTimeForm]
  exact (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
    (AddCircle.eval₂_wedge_timeForm 1 1 x (v 0) (v 1))

/-- The area form of the torus is closed. -/
theorem isClosed_areaForm : areaForm.IsClosed :=
  SmoothForm.mem_closedForms_iff_isClosed.1 (AddCircle.wedgeTimeForm 1 1).property

/-- The loop of seamed paths $`s \mapsto (t \mapsto ([t], [s]))` of the identity of the torus: each
path runs once around the first circle, at the height $`[s]` in the second. -/
def horizontalLoop :
    C(UnitAddCircle, SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) T2 ∞).toHomeomorph.symm) where
  toFun s := ⟨⟨fun t ↦ (((t : ℝ) : UnitAddCircle), s), by fun_prop⟩, by simp⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _
      (by fun_prop : Continuous fun p : UnitAddCircle × unitInterval ↦
        (((p.2 : ℝ) : UnitAddCircle), p.1))).subtype_mk fun _ ↦ by simp

/-- The paths of the loop {name}`TauCeti.Examples.SeamedArea.horizontalLoop`. -/
theorem horizontalLoop_apply (s : UnitAddCircle) (t : unitInterval) :
    (horizontalLoop s).val t = (((t : ℝ) : UnitAddCircle), s) :=
  (rfl)

/-- *The area transgression of the horizontal loop of the torus is the area of the torus.* For the
identity of $`T^2` and its area form $`dx \land dy`, the loop of seamed paths
$`\gamma_s(t) = ([t], [s])` ({name}`TauCeti.Examples.SeamedArea.horizontalLoop`) sweeps out the
torus $`(t, s) \mapsto [\gamma_s(t), t]` in the mapping torus $`T^2 \times S^1`, which projects onto
$`T^2` by the identity in the orientation $`dt \land ds`. Its area transgression is
$`\int_{T^2} dx \land dy = 1`. -/
theorem areaTransgression_horizontalLoop :
    SmoothMappingTorus.areaTransgression (SmoothForm.mpullback_refl areaForm) isClosed_areaForm
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ horizontalLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 1 := by
  -- The loop is traced by `u (s, t) = ([t], [s])`, the quotient map after exchanging coordinates.
  let u : ℝ × ℝ → T2 := fun z ↦ ((z.2 : UnitAddCircle), (z.1 : UnitAddCircle))
  -- Its derivative exchanges the two coordinates.
  have hd (z : ℝ × ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    ContinuousLinearMap.id_comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) ▸ (AddCircle.hasMFDerivAt_prodMap_coe 1 1 (z.2, z.1)).comp z
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasMFDerivAt
  have hv (z v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z v = v.swap := by
    rw [(hd z).mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ v
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ u :=
    (AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞).contMDiff.comp
      (contDiff_snd.prodMk contDiff_fst).contMDiff
  -- The integrand is `(dx ∧ dy)((0, 1), (1, 0)) = -1`.
  have hval (z : ℝ × ℝ) : areaForm.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) u z (0, 1)] = -1 := by
    -- `areaForm` is the wedge of the time forms, so the integrand is `eval₂_wedge_timeForm` at
    -- `(0, 1)` and `(1, 0)`.
    rw [hv, hv, Prod.swap_prod_mk, Prod.swap_prod_mk, areaForm, AddCircle.coe_wedgeTimeForm]
    exact (SmoothBundleForm.eval₂_apply _ (u z) (0, 1) (1, 0)).symm.trans
      ((AddCircle.eval₂_wedge_timeForm 1 1 (u z) _ _).trans (by norm_num))
  rw [SmoothMappingTorus.areaTransgression_singularHomologyMap_sectionFamily _ _ hu
    (fun s t ↦ by simp [u]) horizontalLoop (fun s t ↦ rfl), neg_eq_iff_eq_neg, rectangleIntegral_eq]
  simp only [hval]
  -- The bounds `(0, 0).1`, `(1, 1).1`, `(0, 0).2`, `(1, 1).2` of the iterated integral are `0, 1`.
  exact (by simp : ∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (-1 : ℝ) = -1)

end TauCeti.Examples.SeamedArea
