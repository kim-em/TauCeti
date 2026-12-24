/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Symm
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Transgression
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chern transgressions of a symplectomorphism and of its inverse

Let $`\varphi` be a diffeomorphism of a σ-compact manifold $`M` preserving a nondegenerate two-form
$`\sigma`, so that $`\varphi^{-1}` preserves $`\sigma` as well, and let $`Y_{\varphi}` and
$`Y_{\varphi^{-1}}` be their smooth mapping tori, with vertical tangent bundles $`V = \ker dp` and
fiber forms $`\sigma_v`. The time reversal $`[t, x] \mapsto [1 - t, x]`
({name}`TauCeti.SmoothMappingTorus.symmMap`) carries the fibre of $`Y_{\varphi}` over $`t` to the
fibre of $`Y_{\varphi^{-1}}` over $`1 - t` by the identity of $`M`. So its differential maps the
vertical tangent space of $`Y_{\varphi}` at $`[t, x]` into that of $`Y_{\varphi^{-1}}` at
$`[1 - t, x]` ({forward}`TauCeti.SmoothMappingTorus.mfderiv_symmMap_mem_ker_mfderiv_proj`), and
there it pulls one fiber form back to the other
({forward}`TauCeti.SmoothMappingTorus.eval₂_fiberForm_mfderiv_symmMap`): both are $`\sigma` read
through the fibre inclusions. Hence the vertical Chern number of a torus in $`Y_{\varphi}` is that
of its image in $`Y_{\varphi^{-1}}`
({forward}`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_symmMap`), by the comparison of
first Chern numbers of symplectic distributions along a map
({name}`TauCeti.SmoothTwoForm.restrictTorusChernNumber_comp`).

Reversing time turns a $`\varphi^{-1}`-seamed path $`\gamma` into a $`\varphi`-seamed path
$`\gamma^-`, $`\gamma^- t = \gamma (1 - t)` ({name}`TauCeti.SeamedPath.symmHomeomorph`), and a loop
$`s \mapsto \gamma_s` of $`\varphi^{-1}`-seamed paths into a loop of $`\varphi`-seamed paths. The
torus $`(t, s) \mapsto [t, \gamma_s (1 - t)]` that the reversed loop sweeps out in
$`Y_{\varphi^{-1}}` is the image under the time reversal of the torus
$`(t, s) \mapsto [t, \gamma_s t]` swept out in $`Y_{\varphi}`, read through the reflection
$`(t, s) \mapsto (1 - t, s)` of the square ({name}`TauCeti.SingularCube.squareReflect`), which
reverses its orientation. So the time reversal transports the Chern transgression with a sign
({forward}`TauCeti.SmoothMappingTorus.chernTransgression_symm_ofMul_map_symmHomeomorph`):

$`\psi_c^{\varphi^{-1}}(\gamma^-_\bullet) = -\psi_c^{\varphi}(\gamma_\bullet)`.

This is the period-sign transport of the Chern transgression under the reflection that exchanges the
Floer theories of $`\varphi` and $`\varphi^{-1}`. It matches that of the torus classes
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass")}`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`),
which also change sign, while the vertical Chern numbers and the area transgressions, as functions
on tori and on classes, are preserved by the time reversal
({name (scope := "TauCeti.Geometry.Manifold.DeRham.MappingTorus.Symm")}`TauCeti.SmoothMappingTorus.areaTransgression_symm_singularHomologyMap_symmHomeomorph`).

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mfderiv_symmMap_mem_ker_mfderiv_proj`: the differential of
  the time reversal maps the vertical tangent spaces of $`Y_{\varphi}` into those of
  $`Y_{\varphi^{-1}}`.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_fiberForm_mfderiv_symmMap`: on vertical vectors it
  pulls the fiber form of $`\sigma` on $`Y_{\varphi^{-1}}` back to that on $`Y_{\varphi}`.
* {forward}`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_symmMap`: the time reversal
  preserves vertical Chern numbers of tori.
* {forward}`TauCeti.SmoothMappingTorus.chernTransgression_symm_ofMul_map_symmHomeomorph`: the Chern
  transgression of a reversed loop of seamed paths is minus the Chern transgression of the loop.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2, on the action functional and the
  reversal of time.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the period characters of loops of sections of
  the mapping torus.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The time reversal on the vertical bundles -/

variable (φ) in
/-- *The time reversal preserves vertical vectors.* The differential of the time reversal
$`Y_{\varphi} \to Y_{\varphi^{-1}}` maps the vertical tangent space $`\ker dp` of $`Y_{\varphi}` at
{lean}`z` into that of $`Y_{\varphi^{-1}}` at the image of {lean}`z`. -/
theorem mfderiv_symmMap_mem_ker_mfderiv_proj (z : SmoothMappingTorus φ)
    (v : TangentSpace (𝓘(ℝ).prod I) z) (hv : v ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (symmMap φ) z v ∈
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ.symm) (symmMap φ z)).ker := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair] at hv ⊢
  rw [← range_mfderiv_mk] at hv
  obtain ⟨a, rfl⟩ := hv
  rw [ContinuousLinearMap.coe_coe, mfderiv_symmMap_mfderiv_mk φ (by simp), symmMap_mk,
    ← range_mfderiv_mk]
  exact ⟨a, rfl⟩

/-- *The time reversal carries the fiber form to the fiber form on vertical vectors.* On vertical
tangent vectors of $`Y_{\varphi}`, the fiber form of {lean}`σ` on $`Y_{\varphi^{-1}}` evaluated on
their images under the time reversal is the fiber form of {lean}`σ` on $`Y_{\varphi}`: on the fibres
both are {lean}`σ`. -/
theorem eval₂_fiberForm_mfderiv_symmMap {σ : SmoothTwoForm I M}
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (z : SmoothMappingTorus φ)
    (v : TangentSpace (𝓘(ℝ).prod I) z) (hv : v ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker)
    (w : TangentSpace (𝓘(ℝ).prod I) z) (hw : w ∈ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) z).ker) :
    (fiberForm φ.symm σ (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ)).eval₂ (symmMap φ z)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (symmMap φ) z v)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (symmMap φ) z w) =
      (fiberForm φ σ hσ).eval₂ z v w := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ z
  rw [uncurry_apply_pair] at hv hw ⊢
  rw [← range_mfderiv_mk] at hv hw
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  simp only [ContinuousLinearMap.coe_coe]
  rw [mfderiv_symmMap_mfderiv_mk φ (by simp), mfderiv_symmMap_mfderiv_mk φ (by simp), symmMap_mk,
    eval₂_fiberForm_mfderiv_mk, eval₂_fiberForm_mfderiv_mk]

/-! ### Vertical Chern numbers and Chern transgressions -/

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- *The time reversal preserves vertical Chern numbers.* The vertical Chern number of
$`(V, \sigma_v)` on the image in $`Y_{\varphi^{-1}}` of a map {lean}`u` of the torus into
$`Y_{\varphi}` under the time reversal is the vertical Chern number of {lean}`u`. -/
theorem verticalTorusChernNumber_comp_symmMap
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ))
    (hR : ∀ t, u ![1, t] = u ![0, t]) (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    verticalTorusChernNumber (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) h G
        ((⟨symmMap φ, continuous_symmMap φ⟩ : C(SmoothMappingTorus φ,
          SmoothMappingTorus φ.symm)).comp u) =
      verticalTorusChernNumber hσ h G u := by
  rw [verticalTorusChernNumber_def, verticalTorusChernNumber_def]
  exact SmoothTwoForm.restrictTorusChernNumber_comp (fiberForm φ σ hσ)
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G ((contMDiff_symmMap φ).of_le (by simp))
    (isContMDiffDistribution_ker_mfderiv_proj φ.symm (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h) (mfderiv_symmMap_mem_ker_mfderiv_proj φ)
    (fun z v hv w hw ↦ eval₂_fiberForm_mfderiv_symmMap hσ z v hv w hw) u hR hT

omit [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]
  [SigmaCompactSpace M] in
open SingularCube in
/-- The torus swept out by a reversed loop of seamed paths in $`Y_{\varphi^{-1}}` is the image under
the time reversal of the torus swept out by the loop in $`Y_{\varphi}`, read through the reflection
$`(t, s) \mapsto (1 - t, s)` of the square. -/
private theorem freeLoopTorusCube_map_symmHomeomorph {γ : SeamedPath φ.toHomeomorph.symm}
    (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    freeLoopTorusCube (GenLoop.map (seamedPathLoop φ.symm) rfl
        (GenLoop.map (SeamedPath.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap rfl p) :
          SingularCube C(Circle, SmoothMappingTorus φ.symm) 1) =
      (⟨symmMap φ, continuous_symmMap φ⟩ : C(SmoothMappingTorus φ, SmoothMappingTorus φ.symm)).comp
        ((freeLoopTorusCube (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)).comp squareReflect) := by
  ext z
  simp only [ContinuousMap.comp_apply, freeLoopTorusCube_apply, GenLoop.coe_map,
    ContinuousMap.coe_mk, squareReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [seamedPathLoop_unitToCircle, seamedPathLoop_unitToCircle, symmMap_mk,
    unitInterval.coe_symm_eq, sub_sub_cancel]
  -- The reversed seamed path at time `t` is the seamed path at time `1 - t`. The reversed loop
  -- lives in the `φ⁻¹⁻¹`-seamed paths, which are the `φ.symm⁻¹`-seamed paths only up to unfolding
  -- `Diffeomorph.symm`, so `rw [GenLoop.map_apply]` cannot build its motive; `erw` matches it.
  erw [GenLoop.map_apply]
  exact congrArg (mk φ.symm (z 0)) (SeamedPath.symmHomeomorph_apply _ (p fun _ ↦ z 1) (z 0))

open SingularCube in
/-- *Period-sign transport of the Chern transgression.* Reversing time turns a loop of
$`\varphi^{-1}`-seamed paths at {lean}`γ` into a loop of {lean}`φ`-seamed paths at the reversed path
$`\gamma^-` ({name}`TauCeti.SeamedPath.symmHomeomorph`). Its Chern transgression, for the
symplectomorphism $`\varphi^{-1}`, is minus the Chern transgression of the loop: the torus it sweeps
out in $`Y_{\varphi^{-1}}` is the image under the time reversal of the torus of the loop with its
circle coordinate reversed. -/
theorem chernTransgression_symm_ofMul_map_symmHomeomorph
    (γ : SeamedPath φ.toHomeomorph.symm)
    (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)) :
    chernTransgression (φ := φ.symm) (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) h G
        (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ)
        (Additive.ofMul (HomotopyGroup.map
          (SeamedPath.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap rfl a.toMul)) =
      -chernTransgression hσ h G γ a := by
  induction a using Additive.rec with | ofMul a =>
  induction a using Quotient.inductionOn with | h p =>
  set T := freeLoopTorusCube (GenLoop.map (seamedPathLoop φ) rfl p :
    SingularCube C(Circle, SmoothMappingTorus φ) 1)
  have hR (t : unitInterval) : T.comp squareReflect ![1, t] = T.comp squareReflect ![0, t] := by
    simp [T]
  have hT (s : unitInterval) : T.comp squareReflect ![s, 1] = T.comp squareReflect ![s, 0] := by
    simpa [T] using (freeLoopTorusCube_top _ (unitInterval.symm s)).trans
      (freeLoopTorusCube_bottom _ (unitInterval.symm s)).symm
  -- Both transgressions are vertical Chern numbers of swept tori, related by the time reversal
  -- and the reflection of the square. The steps are terms rather than rewrites: the reversed loop
  -- is a loop of `φ⁻¹⁻¹`-seamed paths, which `chernTransgression (φ := φ.symm)` reads as
  -- `φ.symm⁻¹`-seamed paths only up to unfolding `Diffeomorph.symm`, and `HomotopyGroup.map` of a
  -- class is the class of the mapped loop (`HomotopyGroup.map_mk`).
  calc _ = verticalTorusChernNumber (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) h G
          (freeLoopTorusCube (GenLoop.map (seamedPathLoop φ.symm) rfl
            (GenLoop.map (SeamedPath.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap rfl p) :
              SingularCube C(Circle, SmoothMappingTorus φ.symm) 1)) :=
        chernTransgression_ofMul_mk (φ := φ.symm) _ h G _
    _ = verticalTorusChernNumber (SmoothForm.mpullback_symm_eq_of_mpullback_eq hσ) h G
          ((⟨symmMap φ, continuous_symmMap φ⟩ : C(SmoothMappingTorus φ,
            SmoothMappingTorus φ.symm)).comp (T.comp squareReflect)) :=
        congrArg _ (freeLoopTorusCube_map_symmHomeomorph p)
    _ = verticalTorusChernNumber hσ h G (T.comp squareReflect) :=
        verticalTorusChernNumber_comp_symmMap hσ h G _ hR hT
    _ = -verticalTorusChernNumber hσ h G T := by
        rw [verticalTorusChernNumber_def, verticalTorusChernNumber_def,
          SmoothTwoForm.restrictTorusChernNumber_comp_squareReflect]
    _ = -chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) := by
        rw [chernTransgression_ofMul_mk]

end TauCeti.SmoothMappingTorus
