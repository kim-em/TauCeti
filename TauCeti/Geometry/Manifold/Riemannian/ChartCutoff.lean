/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart cutoffs on a Riemannian manifold

To localize an integral estimate from the model space to a manifold with a continuous Riemannian
metric, one reads a function $`u` in a chart around a point $`c` and cuts it off with a bump
function $`b` centred at the chart image of $`c`. This file supplies the comparisons that such a
localization needs:

* near the chart image of $`c` there is a coordinate ball on which the coordinate derivative of
  every function is bounded by a fixed multiple of the length of its gradient, and the chart volume
  density is comparable to its value at $`c`
  ({forward}`TauCeti.Manifold.exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo`);
* on such a ball, $`\int \|D(b \cdot u)\|^p` with respect to Lebesgue measure on the model space is
  bounded by a constant multiple of $`C_1^p \int |\nabla u|^p \, dV + G^p \int |u|^p \, dV`, where
  $`C_1` is the derivative comparison constant and $`G` bounds the derivative of the bump
  ({forward}`ContDiffBump.lintegral_enorm_fderiv_mul_comp_extChartAt_symm_rpow_le`), so its $`L^p`
  norm is at most a constant times $`\|\nabla u\|_{L^p} + \|u\|_{L^p}`
  ({forward}`ContDiffBump.eLpNorm_fderiv_mul_comp_extChartAt_symm_le`);
* where the bump is $`1` and the chart density is at most $`m`, an integral of $`F \circ u` over the
  chart preimage of a ball is bounded by $`m` times the integral of $`F (b \cdot u)` over the ball
  ({forward}`ContDiffBump.setLIntegral_inter_preimage_le_mul_setLIntegral_mul_comp_extChartAt_symm`),
  so the $`L^{p'}` norm of $`u` over that chart preimage is at most $`m^{1 / p'}` times the flat
  $`L^{p'}` norm of $`b \cdot u \circ \varphi^{-1}`
  ({forward}`ContDiffBump.eLpNorm_restrict_inter_preimage_ball_le_mul_eLpNorm_mul_comp_extChartAt_symm`).

When $`L` carries the coordinate measure at $`c` to $`(\rho c)^{-1}` times the volume of a Euclidean
space, where $`\rho` is the chart density (as coordinates orthonormal for the metric at $`c` do), a
function $`w` supported in a coordinate ball can be compared with its Euclidean transplant $`v`,
given by $`v(L(y - \varphi(c))) = w(\varphi^{-1}(y))`:

* where the chart density is at most $`(1 + \delta) \rho c`, the integral $`\int |w|^q \, dV` is at
  most $`1 + \delta` times $`\int |v|^q`
  ({forward}`TauCeti.Manifold.integral_abs_rpow_le_mul_integral_abs_rpow_of_eq_comp_extChartAt_symm`);
* where the chart density is at least $`(1 - \delta) \rho c` and coordinate differentials are at
  most $`1 + \delta` times gradients, $`(1 - \delta) \int |dv|^2` is at most
  $`(1 + \delta)^2 \int |\nabla w|^2 \, dV`
  ({forward}`TauCeti.Manifold.mul_integral_norm_fderiv_sq_le_mul_integral_norm_mgradient_sq`), using
  that the operator norm of a functional read through $`L` is its norm in the metric at $`c`
  ({forward}`TauCeti.Manifold.norm_comp_symm_eq_norm_comp_continuousLinearMapAt`).

They are used for the Trudinger and Sobolev inequalities on a closed Riemannian manifold, and for
the sharp Sobolev inequality up to $`\varepsilon` of the Yamabe problem.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
open scoped ENNReal NNReal Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace TauCeti.Manifold

/-- Around the chart image of {lean}`c` there is a coordinate ball inside the chart target on which
the coordinate derivative of every function is bounded by a fixed multiple of the length of its
gradient, and the chart density lies between half and twice its value at {lean}`c`. -/
theorem exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (c : M) :
    ∃ C₁ > 0, ∃ r > 0, ball (extChartAt I c c) r ⊆ (extChartAt I c).target ∧
      ∀ y ∈ ball (extChartAt I c c) r, (∀ f : M → ℝ,
        ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤
          C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖) ∧
        chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ∈
          Ioo (chartVolumeDensity (I := I) c c / 2) (2 * chartVolumeDensity (I := I) c c) := by
  obtain ⟨C₁, hC₁, hcmp⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) (M := M) c
  set φ := extChartAt I c
  set ρ := chartVolumeDensity (I := I) c
  have hρc : 0 < ρ c := chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  have hρcont : ContinuousAt ρ c := by
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    exact ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) c).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) c).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' c)))
  have hρev : ∀ᶠ x in 𝓝 c, ρ x ∈ Ioo (ρ c / 2) (2 * ρ c) :=
    hρcont.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  -- Read both neighbourhoods of `c` in the chart.
  have hsymm : Tendsto φ.symm (𝓝 (φ c)) (𝓝 c) := by
    have h := continuousAt_extChartAt_symm (I := I) c
    rwa [ContinuousAt, extChartAt_to_inv] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := I) c) (hsymm.eventually (hcmp.and hρev)))
  refine ⟨C₁, hC₁, r, hr, fun y hy ↦ (hball hy).1, fun y hy ↦ ⟨fun f ↦ ?_, (hball hy).2.2⟩⟩
  have h := (hball hy).2.1 f
  rwa [φ.right_inv (hball hy).1] at h

end TauCeti.Manifold

namespace ContDiffBump

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- *The derivative of a chart cutoff in $`L^p`.* Let $`1 \le p`. On a coordinate ball where the
chart derivative is bounded by {lean}`C₁` times the gradient and the chart density is at least
{lean}`m`, the cut-off coordinate expression of a $`C^1` function {lean}`u` has
$`\int \|D(b \cdot u)\|^p` bounded by
$`2^{p - 1} m^{-1} \left(C_1^p \int |\nabla u|^p \, dV + G^p \int |u|^p \, dV\right)`, where
{lean}`G` bounds the derivative of the bump {lean}`b`. -/
theorem lintegral_enorm_fderiv_mul_comp_extChartAt_symm_rpow_le [LindelofSpace M] {c : M}
    (b : ContDiffBump (extChartAt I c c)) {r : ℝ}
    (hbr : closedBall (extChartAt I c c) b.rOut ⊆ ball (extChartAt I c c) r)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target) {C₁ : ℝ}
    (hcmp : ∀ y ∈ ball (extChartAt I c c) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖)
    {m : ℝ} (hm : 0 < m) (hρ : ∀ y ∈ ball (extChartAt I c c) r,
      m ≤ chartVolumeDensity (I := I) c ((extChartAt I c).symm y))
    {G : ℝ} (hG : ∀ y, ‖fderiv ℝ b y‖ ≤ G) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ y, ‖fderiv ℝ (fun y ↦ b y * u ((extChartAt I c).symm y)) y‖ₑ ^ p
        ∂(Module.finBasis ℝ E).addHaar ≤
      2 ^ (p - 1) * ENNReal.ofReal m⁻¹ *
        (ENNReal.ofReal C₁ ^ p * ∫⁻ x, ‖mgradient I u x‖ₑ ^ p ∂riemannianVolume I M +
          ENNReal.ofReal G ^ p * ∫⁻ x, ‖u x‖ₑ ^ p ∂riemannianVolume I M) := by
  set μ := (Module.finBasis ℝ E).addHaar
  set B := ball (extChartAt I c c) r
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hfin (a : ℝ) : ENNReal.ofReal a ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top
  -- On `B` the integrand is dominated by the gradient and the function.
  have hpt : ∀ y ∈ B, ‖fderiv ℝ (fun y ↦ b y * u ((extChartAt I c).symm y)) y‖ₑ ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal C₁ ^ p * ‖mgradient I u ((extChartAt I c).symm y)‖ₑ ^ p +
        ENNReal.ofReal G ^ p * ‖u ((extChartAt I c).symm y)‖ₑ ^ p) := fun y hy ↦ by
    have hbd := (b.norm_fderiv_mul_comp_extChartAt_symm_le hu hG (hrt hy)).trans
      (add_le_add (hcmp y hy u) le_rfl)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.mul_rpow_of_nonneg _ _ hp0]
    refine (ENNReal.rpow_le_rpow ?_ hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _),
      ← ENNReal.ofReal_mul hG0, Real.norm_eq_abs (u _)]
    exact (ENNReal.ofReal_le_ofReal hbd).trans ENNReal.ofReal_add_le
  have hmeas : AEMeasurable
      (fun y ↦ ENNReal.ofReal G ^ p * ‖u ((extChartAt I c).symm y)‖ₑ ^ p) (μ.restrict B) :=
    ((((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.continuousOn.mono
      hrt).aemeasurable measurableSet_ball).eNorm.pow_const p).const_mul _
  calc ∫⁻ y, ‖fderiv ℝ (fun y ↦ b y * u ((extChartAt I c).symm y)) y‖ₑ ^ p ∂μ
      = ∫⁻ y in B, ‖fderiv ℝ (fun y ↦ b y * u ((extChartAt I c).symm y)) y‖ₑ ^ p ∂μ := by
        -- The integrand vanishes off the support of the bump, which lies in `B`.
        refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
        by_contra hyB
        refine hy ?_
        simp only [b.fderiv_mul_comp_extChartAt_symm_eq_zero (u := u) fun h ↦ hyB (hbr h)]
        rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp)]
    _ ≤ ∫⁻ y in B, 2 ^ (p - 1) *
          (ENNReal.ofReal C₁ ^ p * ‖mgradient I u ((extChartAt I c).symm y)‖ₑ ^ p +
            ENNReal.ofReal G ^ p * ‖u ((extChartAt I c).symm y)‖ₑ ^ p) ∂μ :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = 2 ^ (p - 1) *
          (ENNReal.ofReal C₁ ^ p * ∫⁻ y in B, ‖mgradient I u ((extChartAt I c).symm y)‖ₑ ^ p ∂μ +
            ENNReal.ofReal G ^ p * ∫⁻ y in B, ‖u ((extChartAt I c).symm y)‖ₑ ^ p ∂μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_right' _ hmeas, lintegral_const_mul' _ _ (hfin _),
          lintegral_const_mul' _ _ (hfin _)]
    _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal C₁ ^ p *
            (ENNReal.ofReal m⁻¹ * ∫⁻ x, ‖mgradient I u x‖ₑ ^ p ∂riemannianVolume I M) +
          ENNReal.ofReal G ^ p *
            (ENNReal.ofReal m⁻¹ * ∫⁻ x, ‖u x‖ₑ ^ p ∂riemannianVolume I M)) := by
        gcongr
        · exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral c isOpen_ball hrt hm hρ
            fun x ↦ ‖mgradient I u x‖ₑ ^ p
        · exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral c isOpen_ball hrt hm hρ
            fun x ↦ ‖u x‖ₑ ^ p
    _ = _ := by ring

/-- *The derivative of a chart cutoff in $`L^p`, in norm form.* Let $`1 \le p`. On a coordinate ball
where the chart derivative is bounded by {lean}`C₁` times the gradient and the chart density is at
least {lean}`m`, the cut-off coordinate expression of a $`C^1` function {lean}`u` has
$`\|D(b \cdot u)\|_{L^p} \le 2 (C_1 + G) m^{-1/p} (\|\nabla u\|_{L^p} + \|u\|_{L^p})`, where
{lean}`G` bounds the derivative of the bump {lean}`b`. -/
theorem eLpNorm_fderiv_mul_comp_extChartAt_symm_le [LindelofSpace M] {c : M}
    (b : ContDiffBump (extChartAt I c c)) {r : ℝ}
    (hbr : closedBall (extChartAt I c c) b.rOut ⊆ ball (extChartAt I c c) r)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hcmp : ∀ y ∈ ball (extChartAt I c c) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖)
    {m : ℝ} (hm : 0 < m) (hρ : ∀ y ∈ ball (extChartAt I c c) r,
      m ≤ chartVolumeDensity (I := I) c ((extChartAt I c).symm y))
    {G : ℝ} (hG : ∀ y, ‖fderiv ℝ b y‖ ≤ G) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    {p : ℝ≥0} (hp : 1 ≤ p) :
    eLpNorm (fderiv ℝ (fun y ↦ b y * u ((extChartAt I c).symm y))) p
        (Module.finBasis ℝ E).addHaar ≤
      2 * ENNReal.ofReal (C₁ + G) * ENNReal.ofReal m⁻¹ ^ (p : ℝ)⁻¹ *
        (eLpNorm (fun x ↦ ‖mgradient I u x‖) p (riemannianVolume I M) +
          eLpNorm u p (riemannianVolume I M)) := by
  set X := eLpNorm (fun x ↦ ‖mgradient I u x‖) p (riemannianVolume I M) +
    eLpNorm u p (riemannianVolume I M)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpR : 0 < (p : ℝ) := NNReal.coe_pos.2 (zero_lt_one.trans_le hp)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hw := b.contDiff_mul_comp_extChartAt_symm (hbr.trans hrt) hu
  have hgrad := lintegral_rpow_enorm_le_rpow_eLpNorm (μ := riemannianVolume I M) hp0
    fun x ↦ ‖mgradient I u x‖
  simp only [eNorm_norm] at hgrad
  rw [← ENNReal.rpow_le_rpow_iff hpR,
    eLpNorm_nnreal_pow_eq_lintegral hp0 (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  calc _ ≤ 2 ^ ((p : ℝ) - 1) * ENNReal.ofReal m⁻¹ *
          (ENNReal.ofReal C₁ ^ (p : ℝ) * ∫⁻ x, ‖mgradient I u x‖ₑ ^ (p : ℝ) ∂riemannianVolume I M +
            ENNReal.ofReal G ^ (p : ℝ) * ∫⁻ x, ‖u x‖ₑ ^ (p : ℝ) ∂riemannianVolume I M) :=
        b.lintegral_enorm_fderiv_mul_comp_extChartAt_symm_rpow_le hbr hrt hcmp hm hρ hG hu
          (by exact_mod_cast hp)
    _ ≤ 2 ^ ((p : ℝ) - 1) * ENNReal.ofReal m⁻¹ *
          (ENNReal.ofReal (C₁ + G) ^ (p : ℝ) * X ^ (p : ℝ) +
            ENNReal.ofReal (C₁ + G) ^ (p : ℝ) * X ^ (p : ℝ)) := by
        gcongr
        · exact le_add_of_nonneg_right hG0
        · exact hgrad.trans (ENNReal.rpow_le_rpow le_self_add hpR.le)
        · exact le_add_of_nonneg_left hC₁
        · exact (lintegral_rpow_enorm_le_rpow_eLpNorm hp0 u).trans
            (ENNReal.rpow_le_rpow le_add_self hpR.le)
    _ = _ := by
        have h2 : (2 : ℝ≥0∞) ^ ((p : ℝ) - 1) * 2 ^ (1 : ℝ) = 2 ^ (p : ℝ) := by
          rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
        rw [ENNReal.rpow_one] at h2
        rw [← two_mul, ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
          ENNReal.mul_rpow_of_nonneg _ _ hpR.le, ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
          ENNReal.rpow_inv_rpow hpR.ne', ← h2]
        ring

omit [I.Boundaryless] in
/-- *Reading a chart cutoff back on {lean}`M`.* If the chart density is at most {lean}`m` on the
ball of radius {lean}`b.rIn`, where the bump is $`1`, then for every
$`F : \mathbb{R} \to \mathbb{R}\ge0\infty` the integral of $`F \circ u` over the chart preimage of
that ball is at most {lean}`m` times the integral of $`F (b \cdot u)` over the ball, with respect to
Lebesgue measure on the model space. -/
theorem setLIntegral_inter_preimage_le_mul_setLIntegral_mul_comp_extChartAt_symm [LindelofSpace M]
    {c : M}
    (b : ContDiffBump (extChartAt I c c))
    (hbt : ball (extChartAt I c c) b.rIn ⊆ (extChartAt I c).target) {m : ℝ}
    (hρ : ∀ y ∈ ball (extChartAt I c c) b.rIn,
      chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ≤ m)
    (u : M → ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) b.rIn,
        F (u x) ∂riemannianVolume I M ≤
      ENNReal.ofReal m * ∫⁻ y in ball (extChartAt I c c) b.rIn,
        F (b y * u ((extChartAt I c).symm y)) ∂(Module.finBasis ℝ E).addHaar := by
  refine (setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm c isOpen_ball hbt
    hρ (F ∘ u)).trans_eq ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [Function.comp_apply, b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

omit [I.Boundaryless] in
/-- The $`L^{p'}` norm of {lean}`u` over the chart preimage of the ball of radius {lean}`b.rIn` is
at most $`m^{1 / p'}` times the flat $`L^{p'}` norm of the cut-off function
$`b \cdot (u \circ \varphi^{-1})`, where {lean}`m` bounds the chart volume density on that ball. -/
theorem eLpNorm_restrict_inter_preimage_ball_le_mul_eLpNorm_mul_comp_extChartAt_symm
    [LindelofSpace M] {c : M} (b : ContDiffBump (extChartAt I c c))
    (hbt : ball (extChartAt I c c) b.rIn ⊆ (extChartAt I c).target) {m : ℝ}
    (hρ : ∀ y ∈ ball (extChartAt I c c) b.rIn,
      chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ≤ m)
    {p' : ℝ≥0} {u : M → ℝ}
    (hu : AEStronglyMeasurable u ((riemannianVolume I M).restrict
      ((extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) b.rIn)))
    (hw : AEStronglyMeasurable (fun y ↦ b y * u ((extChartAt I c).symm y))
      (Module.finBasis ℝ E).addHaar) :
    eLpNorm u p' ((riemannianVolume I M).restrict
        ((extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) b.rIn)) ≤
      ENNReal.ofReal m ^ (p' : ℝ)⁻¹ * eLpNorm (fun y ↦ b y * u ((extChartAt I c).symm y)) p'
        (Module.finBasis ℝ E).addHaar := by
  rcases eq_or_ne p' 0 with hp'0 | hp'0
  · rw [hp'0, ENNReal.coe_zero, eLpNorm_exponent_zero hu]
    exact zero_le
  have hp'R : 0 < (p' : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp'0)
  rw [← ENNReal.rpow_le_rpow_iff hp'R, eLpNorm_nnreal_pow_eq_lintegral hp'0 hu,
    ENNReal.mul_rpow_of_nonneg _ _ hp'R.le, ENNReal.rpow_inv_rpow hp'R.ne',
    eLpNorm_nnreal_pow_eq_lintegral hp'0 hw]
  exact (b.setLIntegral_inter_preimage_le_mul_setLIntegral_mul_comp_extChartAt_symm hbt hρ u
    fun t ↦ ‖t‖ₑ ^ (p' : ℝ)).trans (by gcongr; exact Measure.restrict_le_self)

end ContDiffBump

namespace TauCeti.Manifold

/-! ## Comparisons with a Euclidean transplant -/

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- If {lean}`L` carries the tangent chart at {lean}`p` to an isometry {lean}`O`, then precomposing
a functional on the model space with $`L^{-1}` or with the tangent chart at {lean}`p` gives the same
operator norm, the latter measured with the metric at {lean}`p`. -/
theorem norm_comp_symm_eq_norm_comp_continuousLinearMapAt (p : M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hLO : ∀ ξ : TangentSpace I p,
      L ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ)
    (ℓ : E →L[ℝ] ℝ) :
    ‖ℓ ∘L (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)‖ =
      ‖(ℓ ∘L (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
        TangentSpace I p →L[ℝ] ℝ)‖ := by
  have hLe : (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) =
      ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
        TangentSpace I p →L[ℝ] E) ∘L
        (O.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I p) := by
    ext z
    apply L.injective
    have h := hLO (O.symm z)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa using h.symm
  rw [hLe, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

section Transplant

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [I.Boundaryless] in
/-- *Comparing integrals with a Euclidean transplant from above.* Let {lean}`L` carry the coordinate
measure at {lean}`p` to $`(\rho p)^{-1}` times the volume of a Euclidean space, where $`\rho` is the
chart density. If a continuous compactly supported {lean}`w` lives in the chart preimage of a
coordinate ball where $`\rho \le (1 + \delta) \rho p`, and
$`v(L(y - \varphi(p))) = w(\varphi^{-1}(y))` on that ball, then
$`\int |w|^q \, dV \le (1 + \delta) \int |v|^q`. -/
theorem integral_abs_rpow_le_mul_integral_abs_rpow_of_eq_comp_extChartAt_symm [LindelofSpace M]
    (p : M) {R δ q : ℝ}
    (hδ : 0 ≤ 1 + δ) (hq : 0 < q)
    (hRt : ball (extChartAt I p p) R ⊆ (extChartAt I p).target)
    (hρ : ∀ y ∈ ball (extChartAt I p p) R, chartVolumeDensity (I := I) p
      ((extChartAt I p).symm y) ≤ (1 + δ) * chartVolumeDensity (I := I) p p)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hmap : Measure.map L (finBasis ℝ E).addHaar =
      (chartVolumeDensity (I := I) p p)⁻¹.toNNReal • volume)
    {w : M → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwV : tsupport w ⊆ (extChartAt I p).source ∩ extChartAt I p ⁻¹' ball (extChartAt I p p) R)
    {v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v)
    (hvw : ∀ y ∈ ball (extChartAt I p p) R,
      v (L (y - extChartAt I p p)) = w ((extChartAt I p).symm y)) :
    ∫ x, |w x| ^ q ∂riemannianVolume I M ≤ (1 + δ) * ∫ z, |v z| ^ q := by
  set ρ := chartVolumeDensity (I := I) p
  have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  have hq0 : (fun r : ℝ ↦ |r| ^ q) 0 = 0 := by simp [Real.zero_rpow hq.ne']
  have hcont : Continuous fun r : ℝ ↦ |r| ^ q := continuous_abs.rpow_const fun _ ↦ Or.inr hq.le
  -- The transplant `y ↦ v (L (y - φ p))` is continuous with compact support.
  set h : E ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (Homeomorph.addRight (-extChartAt I p p)).trans L.toHomeomorph
  have hh (y : E) : h y = L (y - extChartAt I p p) := by simp [h, sub_eq_add_neg]
  have hk : Integrable (fun y ↦ |v (L (y - extChartAt I p p))| ^ q) (finBasis ℝ E).addHaar := by
    have h1 := (hcont.comp (hv.comp h.continuous)).integrable_of_hasCompactSupport
      (μ := (finBasis ℝ E).addHaar)
      ((hvc.comp_homeomorph h).comp_left (g := fun r : ℝ ↦ |r| ^ q) hq0)
    simpa [Function.comp_def, hh] using h1
  have hcv := integral_comp_apply_sub_eq (μ := (finBasis ℝ E).addHaar) L hmap
    (extChartAt I p p) (fun z ↦ |v z| ^ q)
  rw [smul_eq_mul, Real.coe_toNNReal _ (inv_pos.2 hρp).le] at hcv
  have hle := integral_riemannianVolume_le_mul_integral_of_support_subset p isOpen_ball hRt
    (f := fun x ↦ |w x| ^ q) (fun x ↦ by positivity)
    ((hcont.comp hw).integrable_of_hasCompactSupport (hwc.comp_left hq0))
    (fun x hx ↦ hwV (subset_tsupport _ fun h0 ↦ hx (by simp [h0, Real.zero_rpow hq.ne'])))
    (fun y ↦ by positivity) hk (c := (1 + δ) * ρ p) (by positivity) fun y hy ↦ by
      rw [hvw y hy]
      exact mul_le_mul_of_nonneg_right (hρ y hy) (by positivity)
  refine hle.trans (le_of_eq ?_)
  rw [hcv]
  field_simp

omit [I.Boundaryless] in
/-- *Comparing Dirichlet energies with a Euclidean transplant from below.* In the setting of
{name}`TauCeti.Manifold.integral_abs_rpow_le_mul_integral_abs_rpow_of_eq_comp_extChartAt_symm`, let
{lean}`L` be orthonormal for the metric at {lean}`p`, and suppose that on the coordinate ball the
chart density is at least $`(1 - \delta) \rho p` and coordinate differentials, measured with the
metric at {lean}`p`, are at most $`1 + \delta` times gradients. If {lean}`W` is supported in the
ball and agrees there with the coordinate expression of a $`C^1` compactly supported {lean}`w`, then
its Euclidean transplant $`v(z) = W(\varphi(p) + L^{-1}(z))` has
$`(1 - \delta) \int |dv|^2 \le (1 + \delta)^2 \int |\nabla w|^2 \, dV`. -/
theorem mul_integral_norm_fderiv_sq_le_mul_integral_norm_mgradient_sq [LindelofSpace M] (p : M)
    {R δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hRt : ball (extChartAt I p p) R ⊆ (extChartAt I p).target)
    (hρ : ∀ y ∈ ball (extChartAt I p p) R, (1 - δ) * chartVolumeDensity (I := I) p p ≤
      chartVolumeDensity (I := I) p ((extChartAt I p).symm y))
    (hg : ∀ y ∈ ball (extChartAt I p p) R, ∀ f : M → ℝ,
      ‖(fderiv ℝ (f ∘ (extChartAt I p).symm) y ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :
          TangentSpace I p →L[ℝ] ℝ)‖ ≤ (1 + δ) * ‖mgradient I f ((extChartAt I p).symm y)‖)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (O : TangentSpace I p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))
    (hLO : ∀ ξ : TangentSpace I p,
      L ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p ξ) = O ξ)
    (hmap : Measure.map L (finBasis ℝ E).addHaar =
      (chartVolumeDensity (I := I) p p)⁻¹.toNNReal • volume)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hwc : HasCompactSupport w)
    {W : E → ℝ} (hWt : tsupport W ⊆ ball (extChartAt I p p) R)
    (hWw : ∀ y ∈ ball (extChartAt I p p) R, W y = w ((extChartAt I p).symm y)) :
    (1 - δ) * ∫ z, ‖fderiv ℝ (fun z ↦ W (extChartAt I p p + L.symm z)) z‖ ^ 2 ≤
      (1 + δ) ^ 2 * ∫ x, ‖mgradient I w x‖ ^ 2 ∂riemannianVolume I M := by
  set φ := extChartAt I p
  set ρ := chartVolumeDensity (I := I) p
  set e := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  set v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun z ↦ W (φ p + L.symm z)
  have hρp : 0 < ρ p := chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  set k : E → ℝ := fun y ↦
    ‖fderiv ℝ W y ∘L (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)‖ ^ 2
  -- The energy density of `v`, read back in the chart, is `k`.
  have hvk (y : E) : ‖fderiv ℝ v (L (y - φ p))‖ ^ 2 = k y := by
    have h : fderiv ℝ v (L (y - φ p)) = fderiv ℝ W (φ p + L.symm (L (y - φ p))) ∘L
        (L.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) := by
      -- Write `v` as a composition with `L.symm`, the form `comp_right_fderiv` rewrites.
      have hv : v = (fun x ↦ W (φ p + x)) ∘ L.symm := rfl
      rw [hv, L.symm.comp_right_fderiv, fderiv_comp_add_left]
    simp only [k, h, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
  have hcv := integral_comp_apply_sub_eq (μ := (finBasis ℝ E).addHaar) L hmap (φ p)
    (fun z ↦ ‖fderiv ℝ v z‖ ^ 2)
  simp only [hvk, smul_eq_mul, Real.coe_toNNReal _ (inv_pos.2 hρp).le] at hcv
  have hkg (y : E) (hy : y ∈ ball (φ p) R) :
      k y ≤ ((1 + δ) * ‖mgradient I w (φ.symm y)‖) ^ 2 := by
    have hWeq : W =ᶠ[𝓝 y] w ∘ φ.symm :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hWw
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hWeq.fderiv_eq, norm_comp_symm_eq_norm_comp_continuousLinearMapAt p L O hLO]
    exact hg y hy w
  -- Integrate `c k ≤ ρ |∇w|²` over the coordinate ball, with `c = (1 - δ) ρ p / (1 + δ)²`.
  have hle := mul_integral_le_integral_riemannianVolume_of_support_subset p hRt
    (f := fun x ↦ ‖mgradient I w x‖ ^ 2) (fun x ↦ sq_nonneg _)
    ((continuous_norm_sq_mgradient hw).integrable_of_hasCompactSupport
      (hwc.mono' fun x hx ↦ by_contra fun h ↦
        hx (by simp [mgradient_eq_zero_of_notMem_tsupport h])))
    (k := k) (fun y hy ↦ hWt (support_fderiv_subset ℝ fun h ↦ hy (by simp [k, h])))
    (c := (1 - δ) * ρ p / (1 + δ) ^ 2) fun y hy ↦ by
      calc (1 - δ) * ρ p / (1 + δ) ^ 2 * k y
          ≤ (1 - δ) * ρ p / (1 + δ) ^ 2 * ((1 + δ) * ‖mgradient I w (φ.symm y)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (hkg y hy)
              (div_nonneg (mul_nonneg (by linarith) hρp.le) (sq_nonneg _))
        _ = (1 - δ) * ρ p * ‖mgradient I w (φ.symm y)‖ ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hρ y hy) (sq_nonneg _)
  calc (1 - δ) * ∫ z, ‖fderiv ℝ v z‖ ^ 2
      = (1 + δ) ^ 2 * ((1 - δ) * ρ p / (1 + δ) ^ 2 * ∫ y, k y ∂(finBasis ℝ E).addHaar) := by
        rw [hcv]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

end Transplant

end TauCeti.Manifold
