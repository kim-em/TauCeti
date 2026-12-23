/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiation and the Poisson equation for planar Newtonian potentials

The first derivative of a smooth real-data potential is convolution with the locally integrable
first derivative of the singular kernel
({forward}`HasCompactSupport.fderiv_planarNewtonianKernel_convolution_apply`).

For $`f : \mathbb{C} \to F` with compact support, the *Newtonian potential* of $`f` in the plane is
the convolution $`u = G \star f`, $`u(z) = \int G(z - w) f(w) \, dw`, of $`f` with the logarithmic
kernel {forward_lean}`G = TauCeti.planarNewtonianKernel`, $`G z = -(2\pi)^{-1} \log \|z\|`. For $`f`
of class $`C^2` with compact support:

* $`u` is as smooth as $`f`;
* $`u` solves *Poisson's equation* $`-\Delta u = f` on all of $`\mathbb{C}`;
* $`u` is harmonic off the support of $`f`;
* $`u` grows like $`G` times the total mass of $`f`: $`u(z) - G(z) \cdot \int f \to 0` as
  $`z \to \infty` (already for any $`f` with compact support), while its derivative tends to zero
  (for $`f` of class $`C^1`);
* $`u` is the *unique* $`C^2` solution $`v` of $`-\Delta v = f` with
  $`v(z) - G(z) \cdot \int f \to 0` at infinity.

The same holds on every two-dimensional real inner product space $`E`, such as
{lean}`EuclideanSpace ℝ (Fin 2)`: for a linear isometry $`e : E \simeq \mathbb{C}` the kernel
$`G \circ e` is $`x \mapsto -(2\pi)^{-1} \log \|x\|`, whatever $`e` is, and the potential
$`(G \circ e) \star g` of $`g : E \to F` is the planar potential of $`g \circ e^{-1}` read in the
coordinates $`e`, because $`e` preserves volume ({name}`MeasureTheory.convolution_comp_addEquiv`).
So it is as smooth as $`g` and solves $`-\Delta u = g` on $`E`.

Unlike in dimension $`n \ge 3`
({name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential")}`TauCeti.laplacian_newtonianKernel_convolution`),
the potential does not tend to zero at infinity unless $`\int f = 0`; the logarithmic term
$`G(z) \cdot \int f` is the correct normalization at infinity. Poisson's equation follows from the
distributional identity $`-\Delta G = \delta`
({name}`TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub`) by
{name}`TauCeti.laplacian_convolution_eq_neg_of_integral_laplacian_mul`, which moves the Laplacian
onto $`f` under the convolution. Uniqueness holds because a harmonic function on $`\mathbb{C}` that
vanishes at infinity is zero ({name}`InnerProductSpace.HarmonicOnNhd.eq_zero_of_tendsto_cocompact`).

## Main declarations

* {forward}`TauCeti.contDiff_planarNewtonianKernel_convolution`: $`G \star f` is $`C^k` when $`f` is
  $`C^k` with compact support.
* {forward}`TauCeti.laplacian_planarNewtonianKernel_convolution`: $`\Delta(G \star f) = -f`.
* {forward}`TauCeti.harmonicOnNhd_planarNewtonianKernel_convolution`: $`G \star f` is harmonic off
  $`\operatorname{tsupport}(f)`.
* {forward}`TauCeti.tendsto_planarNewtonianKernel_convolution_sub_cocompact`:
  $`(G \star f)(z) - G(z) \cdot \int f \to 0` at infinity.
* {forward}`TauCeti.tendsto_fderiv_planarNewtonianKernel_convolution_cocompact`:
  $`D(G \star f)(z) \to 0` at infinity.
* {forward}`TauCeti.eq_planarNewtonianKernel_convolution_of_laplacian_eq_neg`: uniqueness among
  solutions with this behaviour at infinity.
* {forward}`TauCeti.planarNewtonianKernel_comp_convolution`,
  {forward}`TauCeti.contDiff_planarNewtonianKernel_comp_convolution` and
  {forward}`TauCeti.laplacian_planarNewtonianKernel_comp_convolution`: the potential
  $`(G \circ e) \star g` on a real inner product space $`E` identified with $`\mathbb{C}` by a
  linear isometry $`e`, which solves $`-\Delta u = g` on $`E`.

## References

* L. C. Evans, _Partial Differential Equations_, Section 2.2.1, Theorem 1 (the case $`n = 2`).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 2.4 and Section 4.2.
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}

/-- The planar Newtonian potential $`G \star f` of a $`C^k` function {lean}`f` with compact support
is $`C^k`. -/
theorem contDiff_planarNewtonianKernel_convolution {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hc : HasCompactSupport f) : ContDiff ℝ k (planarNewtonianKernel ⋆ f) :=
  hc.contDiff_convolution_right _ locallyIntegrable_planarNewtonianKernel hf

/-- *The planar Newtonian potential solves Poisson's equation.* For {lean}`f` of class $`C^2` with
compact support on $`\mathbb{C}`, the Newtonian potential $`u = G \star f` satisfies
$`-\Delta u = f`. -/
theorem laplacian_planarNewtonianKernel_convolution [CompleteSpace F] (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Δ (planarNewtonianKernel ⋆ f) = -f :=
  laplacian_convolution_eq_neg_of_integral_laplacian_mul locallyIntegrable_planarNewtonianKernel
    (fun _ hφ hφc x ↦ by
      simp_rw [planarNewtonianKernel_sub_comm x]
      exact integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc x) hf hc

/-- The planar Newtonian potential of a $`C^2` function {lean}`f` with compact support is harmonic
off the support of {lean}`f`. -/
theorem harmonicOnNhd_planarNewtonianKernel_convolution (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    HarmonicOnNhd (planarNewtonianKernel ⋆ f) (tsupport f)ᶜ := fun x hx => by
  refine ⟨(contDiff_planarNewtonianKernel_convolution hf hc).contDiffAt, ?_⟩
  by_cases hF : CompleteSpace F
  swap
  · have h0 : planarNewtonianKernel ⋆ f = 0 :=
      funext fun y => by simp [convolution_def, integral_of_not_completeSpace hF]
    exact Eventually.of_forall fun y => by
      rw [h0]
      exact congrFun (laplacian_const (c := (0 : F))) y
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
  rw [laplacian_planarNewtonianKernel_convolution hf hc, Pi.neg_apply,
    image_eq_zero_of_notMem_tsupport hy, neg_zero, Pi.zero_apply]

/-- If {lean}`f` vanishes off {lean}`closedBall 0 R` and $`R + 1 < \|z\|`, then
$`y \mapsto G (z - y) \cdot f y` is integrable if and only if {lean}`f` is: on the support of
{lean}`f` the kernel $`y \mapsto G (z - y)` is bounded and bounded away from zero. -/
private theorem integrable_planarNewtonianKernel_sub_smul_iff {R : ℝ}
    (hR : Function.support f ⊆ closedBall 0 R) {z : ℂ} (hz : R + 1 < ‖z‖) :
    Integrable (fun w ↦ planarNewtonianKernel (z - w) • f w) ↔ Integrable f := by
  have hz1 : ∀ w ∈ closedBall (0 : ℂ) R, 1 < ‖z - w‖ := fun w hw => by
    linarith [norm_sub_norm_le z w, mem_closedBall_zero_iff.1 hw]
  have hne : ∀ w ∈ closedBall (0 : ℂ) R, planarNewtonianKernel (z - w) ≠ 0 := fun w hw => by
    rw [planarNewtonianKernel_def]
    exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (by positivity))) (Real.log_pos (hz1 w hw)).ne'
  have hzw : ∀ w ∈ closedBall (0 : ℂ) R, z - w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (by linarith [hz1 w hw])
  have hcont : ContinuousOn (fun w ↦ planarNewtonianKernel (z - w)) (closedBall 0 R) :=
    fun w hw => ((contDiffAt_planarNewtonianKernel (n := 2) (hzw w hw)).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hsupp : Function.support (fun w ↦ planarNewtonianKernel (z - w) • f w) ⊆ closedBall 0 R :=
    (Function.support_smul_subset_right _ _).trans hR
  rw [← integrableOn_iff_integrable_of_support_subset hsupp,
    ← integrableOn_iff_integrable_of_support_subset hR]
  refine ⟨fun hg => ?_, fun hf => hf.continuousOn_smul hcont (isCompact_closedBall _ _)⟩
  refine (hg.continuousOn_smul (hcont.inv₀ hne) (isCompact_closedBall _ _)).congr_fun
    (fun w hw => ?_) measurableSet_closedBall
  simp only [Pi.inv_apply, smul_smul, inv_mul_cancel₀ (hne w hw), one_smul]

/-- *The planar Newtonian potential grows logarithmically.* For {lean}`f` with compact support on
$`\mathbb{C}`, $`(G \star f)(z) - G(z) \cdot \int f \to 0` as $`z \to \infty`: far from the support
of {lean}`f`, the potential is that of a point mass $`\int f` at the origin. -/
theorem tendsto_planarNewtonianKernel_convolution_sub_cocompact
    (hc : HasCompactSupport f) :
    Tendsto (fun z ↦ (planarNewtonianKernel ⋆ f) z - planarNewtonianKernel z • ∫ w, f w)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRs : Function.support f ⊆ closedBall 0 R := (subset_tsupport f).trans hR
  -- The pointwise bound off a large ball.
  have hbound : ∀ z : ℂ, 2 * R' < ‖z‖ →
      ‖(planarNewtonianKernel ⋆ f) z - planarNewtonianKernel z • ∫ w, f w‖ ≤
        Real.pi⁻¹ * (R' / ‖z‖) * ∫ w, ‖f w‖ := by
    intro z hz
    have hz₀ : 0 < ‖z‖ := by linarith
    have hz1 : R + 1 < ‖z‖ := by linarith [le_max_left R 1, le_max_right R 1]
    have hiff := integrable_planarNewtonianKernel_sub_smul_iff hRs hz1
    by_cases hfi : Integrable f
    swap
    · rw [convolution_lsmul_swap, integral_undef (mt hiff.1 hfi), integral_undef hfi, smul_zero,
        sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (div_nonneg hR'.le hz₀.le))
        (integral_nonneg fun _ => norm_nonneg _)
    have hconv := hiff.2 hfi
    rw [convolution_lsmul_swap, ← integral_smul, ← integral_sub hconv
      (hfi.smul (planarNewtonianKernel z) : Integrable fun w ↦ planarNewtonianKernel z • f w),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (ae_of_all _ fun w => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    by_cases hw : w ∈ tsupport f
    · have hwR : ‖w‖ ≤ R' := (mem_closedBall_zero_iff.1 (hR hw)).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (abs_planarNewtonianKernel_sub_sub_le hwR hz.le hz₀)
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hw]
  have hlim : Tendsto (fun z : ℂ ↦ Real.pi⁻¹ * (R' / ‖z‖) * ∫ w, ‖f w‖) (cocompact ℂ)
      (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul R'
    simpa [Function.comp_def, div_eq_mul_inv] using
      (h.const_mul Real.pi⁻¹).mul_const (∫ w, ‖f w‖)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (2 * R')] with z hz
  exact hbound z hz

/-- *The derivative of the planar Newtonian potential vanishes at infinity.* For {lean}`f` of class
$`C^1` with compact support on $`\mathbb{C}`, $`D(G \star f)(z) \to 0` as $`z \to \infty`: the
derivative is the potential $`G \star Df` of $`Df`, which has integral zero, so the logarithmic term
of {name}`TauCeti.tendsto_planarNewtonianKernel_convolution_sub_cocompact` drops out. -/
theorem tendsto_fderiv_planarNewtonianKernel_convolution_cocompact (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    Tendsto (fderiv ℝ (planarNewtonianKernel ⋆ f)) (cocompact ℂ) (𝓝 0) := by
  -- `D(G ⋆ f) = G ⋆ Df`, where the convolution of the operator-valued `Df` is along scalar
  -- multiplication.
  have hD : fderiv ℝ (planarNewtonianKernel ⋆ f) = planarNewtonianKernel ⋆ fderiv ℝ f := by
    funext z
    rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel
      hf z).fderiv, precompR_lsmul]
  have h := tendsto_planarNewtonianKernel_convolution_sub_cocompact (hc.fderiv (𝕜 := ℝ))
  rw [integral_fderiv_eq_zero_of_hasCompactSupport hf hc] at h
  simpa [hD] using h

/-- *Uniqueness for Poisson's equation in the plane.* For {lean}`f` of class $`C^2` with compact
support on $`\mathbb{C}`, the Newtonian potential $`G \star f` is the only $`C^2` solution {lean}`v`
of $`-\Delta v = f` with $`v(z) - G(z) \cdot \int f \to 0` at infinity. -/
theorem eq_planarNewtonianKernel_convolution_of_laplacian_eq_neg [CompleteSpace F]
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {v : ℂ → F} (hv : ContDiff ℝ 2 v)
    (hΔ : Δ v = -f)
    (hv₀ : Tendsto (fun z ↦ v z - planarNewtonianKernel z • ∫ w, f w) (cocompact ℂ) (𝓝 0)) :
    v = planarNewtonianKernel ⋆ f := by
  have hu := contDiff_planarNewtonianKernel_convolution hf hc
  have hw : HarmonicOnNhd (v - planarNewtonianKernel ⋆ f) univ := fun x _ =>
    ⟨(hv.sub hu).contDiffAt, Eventually.of_forall fun y => by
      rw [hv.contDiffAt.laplacian_sub hu.contDiffAt, hΔ,
        laplacian_planarNewtonianKernel_convolution hf hc, sub_self, Pi.zero_apply]⟩
  have hw₀ := hv₀.sub (tendsto_planarNewtonianKernel_convolution_sub_cocompact hc)
  rw [sub_zero] at hw₀
  refine sub_eq_zero.1 (hw.eq_zero_of_tendsto_cocompact ?_)
  refine hw₀.congr fun z => ?_
  simp

/-! ### In the coordinates of a linear isometry -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] ℂ) {g : E → F}

/-- *The planar Newtonian potential in isometric coordinates.* On a real inner product space
identified with $`\mathbb{C}` by a linear isometry {lean}`e`, the Newtonian potential
$`(G \circ e) \star g` with the kernel $`(G \circ e) x = -(2\pi)^{-1} \log \|x\|` is the planar
Newtonian potential of $`g \circ e^{-1}`, read in the coordinates {lean}`e`. -/
theorem planarNewtonianKernel_comp_convolution (g : E → F) :
    (planarNewtonianKernel ∘ e) ⋆ g = (planarNewtonianKernel ⋆ (g ∘ e.symm)) ∘ e := by
  have h := convolution_comp_addEquiv (lsmul ℝ ℝ) e.toLinearEquiv.toAddEquiv e.measurePreserving
    e.toHomeomorph.measurableEmbedding planarNewtonianKernel (g ∘ e.symm)
  have hg : (g ∘ e.symm) ∘ e.toLinearEquiv.toAddEquiv = g := funext fun x ↦ by simp
  rwa [hg] at h

/-- The planar Newtonian potential in isometric coordinates as an integral:
$`((G \circ e) \star f)(x) = \int G(e(y) - e(x)) f(y) \, dy`. -/
theorem planarNewtonianKernel_comp_convolution_apply {f : E → ℝ} (x : E) :
    ((planarNewtonianKernel ∘ e) ⋆ f) x = ∫ y, planarNewtonianKernel (e y - e x) * f y := by
  rw [convolution_eq_swap]
  simp [planarNewtonianKernel_sub_comm (e x)]

/-- The planar Newtonian potential $`(G \circ e) \star g` of a $`C^k` function {lean}`g` with
compact support, in the coordinates of a linear isometry {lean}`e`, is $`C^k`. -/
theorem contDiff_planarNewtonianKernel_comp_convolution {k : ℕ∞} (hg : ContDiff ℝ k g)
    (hc : HasCompactSupport g) : ContDiff ℝ k ((planarNewtonianKernel ∘ e) ⋆ g) :=
  hc.contDiff_convolution_right _ (locallyIntegrable_planarNewtonianKernel_comp e) hg

/-- *Poisson's equation on a two-dimensional inner product space.* For a linear isometry
$`e : E \simeq \mathbb{C}` and {lean}`g` of class $`C^2` with compact support on {lean}`E`, the
Newtonian potential $`u = (G \circ e) \star g`, with kernel $`-(2\pi)^{-1} \log \|x\|`, satisfies
$`-\Delta u = g`.
-/
theorem laplacian_planarNewtonianKernel_comp_convolution [CompleteSpace F] (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : Δ ((planarNewtonianKernel ∘ e) ⋆ g) = -g := by
  rw [planarNewtonianKernel_comp_convolution, laplacian_comp_linearIsometryEquiv_right,
    laplacian_planarNewtonianKernel_convolution (hg.comp e.symm.contDiff)
      (hc.comp_homeomorph e.symm.toHomeomorph)]
  ext x
  simp

end LinearIsometryEquiv

variable {f : ℂ → ℝ}

/-- The derivative of a smooth-data Newtonian potential can be taken on the weak derivative
of the logarithmic kernel, although that kernel is singular at zero. -/
theorem _root_.HasCompactSupport.fderiv_planarNewtonianKernel_convolution_apply
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (w v : ℂ) :
    fderiv ℝ (planarNewtonianKernel ⋆ f) w v =
      ∫ z, fderiv ℝ planarNewtonianKernel z v * f (w - z) := by
  have hD := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_planarNewtonianKernel hf w
  rw [hD.fderiv, convolution_precompR_apply _ locallyIntegrable_planarNewtonianKernel
    (hc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero), convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  let g : ℂ → ℝ := fun z ↦ f (w - z)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.sub contDiff_id)
  have hcg : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft w)
  have hderiv (z : ℂ) : fderiv ℝ g z v = -fderiv ℝ f (w - z) v := by
    have h := ((hf.differentiable one_ne_zero (w - z)).hasFDerivAt.comp z
      ((hasFDerivAt_const w z).sub (hasFDerivAt_id z))).fderiv
    simpa only [g, Function.comp_def, zero_sub, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id, neg_apply] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h
  have h := integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg hcg v
  simp_rw [hderiv, mul_neg] at h
  rw [integral_neg] at h
  exact neg_injective h

end TauCeti
