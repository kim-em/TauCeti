/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Symm
import scripts.DocRoles

set_option doc.verso true

/-!
# The area transgressions of a diffeomorphism and of its inverse

Let $`\varphi` be a diffeomorphism of a manifold $`M` preserving a closed two-form $`\sigma`, so
that $`\varphi^{-1}` preserves $`\sigma` as well. The fiber forms of $`\sigma` on the mapping tori
$`Y_{\varphi}` and $`Y_{\varphi^{-1}}` ({name}`TauCeti.SmoothMappingTorus.fiberForm`) are both
$`\sigma` on the fibres, and the time reversal $`[t, x] \mapsto [1 - t, x]`
({name}`TauCeti.SmoothMappingTorus.symmMap`) only reverses the circle coordinate, so it pulls one
fiber form back to the other ({forward}`TauCeti.SmoothMappingTorus.mpullback_symmMap_fiberForm`).
Hence the fiber periods agree under the time reversal
({forward}`TauCeti.SmoothMappingTorus.fiberPeriodHom_singularHomologyMap_symmMap`).

Read on the topological mapping tori, this is the *period-sign transport of the area transgression*:
through the reversal $`Y_{\varphi^{-1}} \simeq_{t} Y_\varphi`, $`[x, t] \mapsto [x, 1 - t]`, of the
topological mapping tori ({name}`TauCeti.MappingTorus.symmHomeomorph`), the area transgression of
$`\varphi^{-1}` reads as the area transgression of $`\varphi`
({forward}`TauCeti.SmoothMappingTorus.areaTransgression_symm_singularHomologyMap_symmHomeomorph`).
This is the hypothesis on the area transgressions under which reversal of seamed paths lifts to the
reference-cylinder covers
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Cover")}`TauCeti.Floer.referenceCylinderCoverSymm`):
the transgressions agree on the classes, and a reversed loop of seamed paths sweeps out the torus of
the loop with the opposite orientation, so its period class is the negative of that of the loop
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Cover")}`TauCeti.Floer.seamedPeriodHom_ofMul_map_seamedPathComponentCongr_symmHomeomorph`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mpullback_symmMap_fiberForm`: the time reversal pulls the
  fiber form of $`\sigma` on $`Y_{\varphi^{-1}}` back to the fiber form of $`\sigma` on
  $`Y_{\varphi}`.
* {forward}`TauCeti.SmoothMappingTorus.fiberPeriodHom_singularHomologyMap_symmMap`: the fiber
  periods agree under the time reversal.
* {forward}`TauCeti.SmoothMappingTorus.areaTransgression_symm_singularHomologyMap_symmHomeomorph`:
  the area transgressions of $`\varphi^{-1}` and $`\varphi` agree through the reversal of the
  topological mapping tori.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the period characters of loops of sections of
  the mapping torus.
-/

public section

noncomputable section

open Function CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)

/-- *The time reversal pulls the fiber form back to the fiber form.* The time reversal
$`[t, x] \mapsto [1 - t, x]` of the mapping tori of {lean}`φ` and $`\varphi^{-1}` pulls the fiber
form of {lean}`σ` on $`Y_{\varphi^{-1}}` back to the fiber form of {lean}`σ` on $`Y_{\varphi}`: on
$`\mathbb{R} \times M` it is $`(t, x) \mapsto (1 - t, x)`, which does not change the second
coordinate. -/
theorem mpullback_symmMap_fiberForm :
    SmoothForm.mpullback (symmMap φ) (contMDiff_symmMap φ)
        (fiberForm φ.symm σ (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ)) =
      fiberForm φ σ hσ := by
  rw [eq_fiberForm_iff, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [symmMap_comp_uncurry_mk]
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ ↦ 1 - t := (contDiff_const.sub contDiff_id).contMDiff
  rw [SmoothForm.mpullback_comp _ _ (hr.prodMap contMDiff_id) (contMDiff_uncurry_mk φ.symm),
    LinearMap.comp_apply, mpullback_uncurry_mk_fiberForm,
    SmoothForm.mpullback_prodMap_mpullback_snd hr contMDiff_id, SmoothForm.mpullback_id,
    LinearMap.id_apply]

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] (hσc : σ.IsClosed)

/-- *The fiber periods agree under the time reversal.* The fiber period on $`Y_{\varphi^{-1}}` of
the image of a class of $`Y_{\varphi}` under the time reversal is its fiber period on
$`Y_{\varphi}`. -/
theorem fiberPeriodHom_singularHomologyMap_symmMap
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 2) :
    fiberPeriodHom (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) hσc
        (ContinuousMap.singularHomologyMap ℤ 2 ⟨symmMap φ, continuous_symmMap φ⟩ c) =
      fiberPeriodHom hσ hσc c := by
  rw [fiberPeriodHom_apply, fiberPeriodHom_apply,
    ← closedFormHomologyPeriod_mpullback (contMDiff_symmMap φ)]
  congr 2
  exact Subtype.ext (by rw [closedForms.coe_mpullback, mpullback_symmMap_fiberForm])

/-- *Period-sign transport of the area transgression.* Through the reversal
$`[x, t] \mapsto [x, 1 - t]` of the topological mapping tori
({name}`TauCeti.MappingTorus.symmHomeomorph`), the area transgression of the inverse
$`\varphi^{-1}`, on the second homology of the topological mapping torus of {lean}`φ`, reads as the
area transgression of {lean}`φ`, on the second homology of the topological mapping torus of
$`\varphi^{-1}`. -/
theorem areaTransgression_symm_singularHomologyMap_symmHomeomorph
    (A : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm))) :
    areaTransgression (φ := φ.symm) (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) hσc
        (ContinuousMap.singularHomologyMap ℤ 2
          (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap A) =
      areaTransgression hσ hσc A := by
  -- Read in the smooth mapping tori, the reversal of the topological mapping tori is the time
  -- reversal. The two mapping tori of `φ⁻¹⁻¹` and of `(φ⁻¹)⁻¹` agree only up to unfolding
  -- `Diffeomorph.symm`, so the comparison is assembled in term mode, where they are unified.
  have hcomp : (homeomorphMappingTorus φ.symm).symm.toContinuousMap.comp
      (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap =
      (⟨symmMap φ, continuous_symmMap φ⟩ : C(_, _)).comp
        (homeomorphMappingTorus φ).symm.toContinuousMap :=
    ContinuousMap.ext fun w ↦ (homeomorphMappingTorus φ.symm).symm_apply_eq.2
      ((homeomorphMappingTorus_symmMap φ _).trans
        (congrArg _ ((homeomorphMappingTorus φ).apply_symm_apply w))).symm
  calc _ = fiberPeriodHom (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) hσc
          (ContinuousMap.singularHomologyMap ℤ 2
            (homeomorphMappingTorus φ.symm).symm.toContinuousMap
            (ContinuousMap.singularHomologyMap ℤ 2
              (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap A)) :=
        areaTransgression_apply _ _ _
    _ = fiberPeriodHom (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) hσc
          (ContinuousMap.singularHomologyMap ℤ 2 ⟨symmMap φ, continuous_symmMap φ⟩
            (ContinuousMap.singularHomologyMap ℤ 2
              (homeomorphMappingTorus φ).symm.toContinuousMap A)) :=
        congrArg _ ((ContinuousMap.singularHomologyMap_comp _ _ A).symm.trans
          ((congrArg (fun f ↦ ContinuousMap.singularHomologyMap ℤ 2 f A) hcomp).trans
            (ContinuousMap.singularHomologyMap_comp _ _ A)))
    _ = _ := (fiberPeriodHom_singularHomologyMap_symmMap hσ hσc _).trans
        (areaTransgression_apply hσ hσc A).symm

end TauCeti.SmoothMappingTorus
