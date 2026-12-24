/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
import TauCeti.Analysis.Sobolev.GraphStep.Translation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The couple of $`L^p` and the first-order Sobolev space

For a measure $`\mu` on a finite-dimensional real normed space $`E`, a real Banach space $`F` and
$`1 \le p \le \infty`, the first-order Sobolev space $`W^{1,p}(\mu; F)` is the whole-space
weak-derivative graph {name}`TauCeti.WeakDerivStep` with parameters μ, ⊤, p and id over
$`L^p(\mu; F)`. Taking the field of an element, {name}`TauCeti.WeakDerivStep.topBaseL`, embeds it in
$`L^p(\mu; F)` without increasing norms. With $`L^p(\mu; F)` as the common ambient space this gives
the compatible couple $`(L^p(\mu; F), W^{1,p}(\mu; F))`
({forward}`TauCeti.CompatibleCouple.lpWeakDerivStep`). Its real interpolation spaces
$`(L^p, W^{1,p})_{s,p}`, $`0 < s < 1`, are compared with the fractional Sobolev spaces $`W^{s,p}`.

The sum $`L^p + W^{1,p}` is $`L^p` with its own norm, and a decomposition of $`f \in L^p` is
determined by its Sobolev part $`u`, so Peetre's $`K`-functional is

$`K(t, f) = \inf_u (\|f - u\|_p + t \|u\|_{W^{1,p}})`

({forward}`TauCeti.CompatibleCouple.kFunctional_lpWeakDerivStep_fstToSum`). On the whole space with
an additive Haar measure, a Sobolev function satisfies the translation estimate
$`\|u(\cdot + h) - u\|_p \le \|h\| \|u\|_{W^{1,p}}`
({name}`TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le`), and an $`L^p` function moves by at
most twice its norm. Applied to the two parts of a decomposition this bounds the translation
increments of $`f` by the $`K`-functional at the length of the step,

$`\|f(\cdot + h) - f\|_p \le 2 K(\|h\|, f)`

({forward}`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`), for every
$`1 \le p \le \infty` and every Banach space $`F`. Integrated against $`\|h\|^{-(d + s p)}`, this
bound gives the continuous inclusion of the real interpolation space in the fractional Sobolev
space,
{name (scope := "TauCeti.Analysis.Sobolev.Fractional.RealInterpolation")}`TauCeti.FractionalSobolev.ofKMethod`.

Conversely, for $`p < \infty` the $`K`-functional is bounded by the average translation modulus at
the same scale: there is a constant $`B` with

$`K(t, f) \le B \left(t \|f\|_p + \frac{1}{\mu(B(0, t))} \int_{B(0, t)} \|f(\cdot + h) - f\|_p \, dh\right)`

for all $`t > 0`
({forward}`TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage`). The
decomposition is given by mollification at scale $`t`: both the mollification error and $`t` times
the derivative of the mollification are bounded by the average translation modulus
({name}`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`,
{name}`HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral`). This pointwise-in-$`t`
estimate does not by itself give the reverse inclusion of the fractional Sobolev space in the real
interpolation space; it is the small-scale input to it. Integrated against the weight of the
$`K`-method it is compared with the fractional energy, while at large scales one uses
$`K(t, f) \le \|f\|_p`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223, Springer,
  1976, §3.1 (the $`K`-functional).
* R. A. DeVore and G. G. Lorentz, _Constructive Approximation_, Grundlehren 303, Springer, 1993,
  Chapter 6 (the $`K`-functional of $`(L^p, W^{r,p})` and the modulus of smoothness).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, Chapter 2 (Banach-valued fractional Sobolev spaces) and Appendix C (the real
  method).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Metric Set ContinuousLinearMap
open scoped Convolution ENNReal NNReal

namespace TauCeti

namespace CompatibleCouple

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

variable (F μ p) in
/-- The compatible couple $`(L^p(\mu; F), W^{1,p}(\mu; F))` in the common ambient space
$`L^p(\mu; F)`: the first space embeds by the identity and the first-order Sobolev space, the
whole-space weak-derivative graph over $`L^p(\mu; F)`, by its field
{name}`TauCeti.WeakDerivStep.topBaseL`. -/
def lpWeakDerivStep : CompatibleCouple ℝ (Lp F p μ)
    (WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))))
    (Lp F p μ) where
  embed₀ := ContinuousLinearMap.id ℝ _
  embed₁ := WeakDerivStep.topBaseL _
  embed₀_injective := Function.injective_id
  embed₁_injective := WeakDerivStep.topBaseL_injective Function.injective_id

@[simp]
theorem lpWeakDerivStep_embed₀ (f : Lp F p μ) : (lpWeakDerivStep F μ p).embed₀ f = f :=
  (rfl)

theorem lpWeakDerivStep_embed₁
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₁ u = WeakDerivStep.topBaseL _ u :=
  (rfl)

private theorem lpWeakDerivStep_embed₀_topBaseL
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₀ (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).embed₁ u := by
  rw [lpWeakDerivStep_embed₀, lpWeakDerivStep_embed₁]

/-- A Sobolev field and the corresponding element of $`W^{1,p}` are the same element of the sum
space $`L^p + W^{1,p}`. -/
theorem fstToSum_topBaseL_lpWeakDerivStep
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).fstToSum (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).sndToSum u :=
  fstToSum_eq_sndToSum (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL u

/-- Every element of the sum space $`L^p + W^{1,p}` comes from its image in the ambient space
$`L^p(\mu; F)`. -/
theorem fstToSum_sumSpaceEmbed_lpWeakDerivStep (v : (lpWeakDerivStep F μ p).SumSpace) :
    (lpWeakDerivStep F μ p).fstToSum ((lpWeakDerivStep F μ p).sumSpaceEmbed v) = v :=
  (lpWeakDerivStep F μ p).sumSpace_ext (sumSpaceEmbed_fstToSum _ _)

/-- *The sum norm of $`L^p + W^{1,p}`.* The sum space is $`L^p(\mu; F)` with its own norm. -/
theorem norm_lpWeakDerivStep_fstToSum (f : Lp F p μ) :
    ‖(lpWeakDerivStep F μ p).fstToSum f‖ = ‖f‖ :=
  norm_fstToSum_of_norm_le (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL
    (fun u ↦ (WeakDerivStep.norm_topBaseL _ u).trans_le (WeakDerivStep.norm_prev_le _ u)) f

/-- *The $`K`-functional of $`(L^p, W^{1,p})`.* For $`t \ge 0`, a decomposition of $`f \in L^p` is
determined by its Sobolev part, and $`K(t, f) = \inf_u (\|f - u\|_p + t \|u\|_{W^{1,p}})`. -/
theorem kFunctional_lpWeakDerivStep_fstToSum {t : ℝ} (ht : 0 ≤ t) (f : Lp F p μ) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) =
      ⨅ u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
        ‖f - WeakDerivStep.topBaseL _ u‖ + t * ‖u‖ :=
  kFunctional_fstToSum_eq_iInf (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL ht f

end FiniteOnCompacts

/-- *Translation increments are controlled by the $`K`-functional.* On the whole space with an
additive Haar measure, for every $`1 \le p \le \infty` and every Banach space {lean}`F`, translating
$`f \in L^p(\mu; F)` by {lean}`h` moves it by at most twice the $`K`-functional of $`(L^p, W^{1,p})`
at the length of the step: $`\|f(\cdot + h) - f\|_p \le 2 K(\|h\|, f)`. -/
theorem norm_translateLp_sub_le_kFunctional_lpWeakDerivStep [μ.IsAddHaarMeasure] (h : E)
    (f : Lp F p μ) :
    ‖μ.translateLp p h f - f‖ ≤
      2 * (lpWeakDerivStep F μ p).kFunctional ‖h‖ ((lpWeakDerivStep F μ p).fstToSum f) := by
  rw [← div_le_iff₀' two_pos]
  refine (le_kFunctional_iff (norm_nonneg h)).2 fun g u hgu ↦ ?_
  -- the decomposition reads `f = g + u` in `Lᵖ(μ; F)`
  have hf : f = g + WeakDerivStep.topBaseL _ u := (lpWeakDerivStep F μ p).fstToSum_injective <| by
    rw [map_add, fstToSum_topBaseL_lpWeakDerivStep, hgu]
  have hg : ‖μ.translateLp p h g - g‖ ≤ 2 * ‖g‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, two_mul])
  have hu := WeakDerivStep.norm_translateLp_topBaseL_sub_le h u
  have hsplit : μ.translateLp p h f - f =
      (μ.translateLp p h g - g) +
        (μ.translateLp p h (WeakDerivStep.topBaseL _ u) - WeakDerivStep.topBaseL _ u) := by
    rw [hf, map_add]
    abel
  have hle : ‖μ.translateLp p h f - f‖ ≤ 2 * ‖g‖ + ‖h‖ * ‖u‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hg hu)
  have hhu : 0 ≤ ‖h‖ * ‖u‖ := by positivity
  rw [div_le_iff₀' two_pos]
  linarith

section Mollification

variable [μ.IsAddHaarMeasure]

/-- *Mollification at scale {lean}`t`.* Let {lean}`φ` be a smooth bump of outer radius less than
{lean}`t`, such that its normalization and the derivative of its normalization are bounded by
{lean}`c₀` and {lean}`c₁`. Mollifying $`f \in L^p` by {lean}`φ` gives an element $`w` of $`W^{1,p}`
with $`\|f - w\|_p \le c_0 A`, $`\|w\|_p \le \|f\|_p` and $`\|Dw\|_p \le c_1 A`, where
$`A = \int_{B(0, t)} \|f(\cdot + h) - f\|_p \, dh`. -/
private theorem exists_weakDerivStep_mollification (hp : p ≠ ∞) (φ : ContDiffBump (0 : E))
    {t c₀ c₁ : ℝ} (ht : φ.rOut < t) (hc₀ : ∀ y, ‖φ.normed μ y‖ ≤ c₀)
    (hc₁ : ∀ y, ‖fderiv ℝ (φ.normed μ) y‖ ≤ c₁) (f : Lp F p μ) :
    ∃ w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      ‖f - WeakDerivStep.topBaseL _ w‖ ≤
          c₀ * (∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ).toReal ∧
        ‖WeakDerivStep.prev _ w‖ ≤ ‖f‖ ∧
        ‖WeakDerivStep.weakFDeriv _ w‖ ≤
          c₁ * (∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ).toReal := by
  set ρ := φ.normed μ
  set A := ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ
  have hA : A ≠ ∞ := μ.setLIntegral_eNorm_translateLp_sub_ne_top measure_ball_lt_top.ne f
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hf : LocallyIntegrable f μ := (Lp.memLp f).locallyIntegrable Fact.out
  have htsupp : tsupport ρ ⊆ ball 0 t := by
    rw [φ.tsupport_normed_eq]
    exact closedBall_subset_ball ht
  set g := ρ ⋆[lsmul ℝ ℝ, μ] (f : E → F)
  -- The mollification error and the derivative of the mollification are bounded by `A`.
  have hval : eLpNorm (fun x ↦ g x - f x) p μ ≤ ENNReal.ofReal c₀ * A := by
    have h := hρc.eLpNorm_convolution_sub_le_lintegral φ.continuous_normed (C := 1)
      (L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (fun a b ↦ by simp [norm_smul]) hf Fact.out hp
    simp only [ρ, φ.integral_normed, lsmul_apply, one_smul, ENNReal.coe_one, one_mul] at h
    exact h.trans (μ.lintegral_eNorm_mul_eLpNorm_sub_le measurableSet_ball
      ((subset_tsupport _).trans htsupp) hc₀ f)
  have hder : eLpNorm (fderiv ℝ g) p μ ≤ ENNReal.ofReal c₁ * A :=
    (hρc.eLpNorm_fderiv_convolution_left_le_lintegral hρ hf Fact.out hp).trans
      (μ.lintegral_eNorm_mul_eLpNorm_sub_le measurableSet_ball
        ((support_fderiv_subset ℝ).trans htsupp) hc₁ f)
  -- The mollification is the field of an element `w` of `W^{1,p}`.
  have hρi : Integrable ρ μ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hDg := hρc.fderiv_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hρ hf
  obtain ⟨w, hw, hwD⟩ := WeakDerivStep.exists_topBaseL_eq_convolutionLp hp hρc hρ f
  have hA' (c : ℝ) : ENNReal.ofReal c * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  refine ⟨w, ?_, ?_, ?_⟩
  · have hdiff : f - WeakDerivStep.topBaseL _ w =ᵐ[μ] -fun x ↦ g x - f x := by
      rw [hw]
      filter_upwards [Lp.coeFn_sub f (convolutionLp hp ρ μ f),
        convolutionLp_ae_eq_convolution_coeFn hp hρi f] with x hx hwx
      rw [hx, Pi.sub_apply, hwx, Pi.neg_apply, neg_sub]
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff, eLpNorm_neg]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg _).trans (hc₀ 0))] using
      ENNReal.toReal_mono (hA' _) hval
  · have h := WeakDerivStep.norm_topBaseL _ w
    rw [hw, ← normedBumpLp_eq_convolutionLp, ContinuousLinearMap.id_apply] at h
    rw [← h]
    simpa using (normedBumpLp hp φ μ).le_of_opNorm_le (norm_normedBumpLp_le_one hp φ) f
  · rw [Lp.norm_def,
      eLpNorm_congr_ae ((hwD.filter_mono ae_restrict_le).trans hDg.symm.eventuallyEq),
      Measure.restrict_coe_opens_top]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg _).trans (hc₁ 0))] using
      ENNReal.toReal_mono (hA' _) hder

/-- A decomposition $`f = (f - w) + w` with $`\|w\|_p \le \|f\|_p` bounds the $`K`-functional of
$`(L^p, W^{1,p})` by $`\|f - w\|_p + t \|f\|_p + t \|Dw\|_p`. -/
private theorem kFunctional_lpWeakDerivStep_le_of_norm_prev_le {t a b : ℝ} (ht : 0 ≤ t)
    (f : Lp F p μ)
    (w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))))
    (hfw : ‖f - WeakDerivStep.topBaseL _ w‖ ≤ a) (hw : ‖WeakDerivStep.prev _ w‖ ≤ ‖f‖)
    (hDw : t * ‖WeakDerivStep.weakFDeriv _ w‖ ≤ b) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
      a + t * ‖f‖ + b := by
  refine ((lpWeakDerivStep F μ p).kFunctional_le ht (x₀ := f - WeakDerivStep.topBaseL _ w) (x₁ := w)
    (by rw [← fstToSum_topBaseL_lpWeakDerivStep, ← map_add, sub_add_cancel])).trans ?_
  have := mul_le_mul_of_nonneg_left (WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ w) ht
  nlinarith [mul_le_mul_of_nonneg_left hw ht]

/-- *The $`K`-functional is bounded by the average translation modulus.* On the whole space with
an additive Haar measure and for $`1 \le p < \infty`, there is a constant $`B` such that for every
$`f \in L^p(\mu; F)` and every $`t > 0`,

$`K(t, f) \le B \left(t \|f\|_p + \frac{1}{\mu(B(0, t))} \int_{B(0, t)} \|f(\cdot + h) - f\|_p \, dh\right)`

for the couple $`(L^p, W^{1,p})`. This is the converse of
{name}`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`: mollifying
$`f` at scale $`t` gives the decomposition. -/
theorem exists_kFunctional_lpWeakDerivStep_le_setAverage (hp : p ≠ ∞) :
    ∃ B : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t →
      (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
        B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) := by
  -- The mollifier at scale `t` is `ballBump 0 t`, of radii `t / 4` and `t / 2`. It is the
  -- rescaling by `t` of `ψ = ballBump 0 1`, whose normalization has a bounded derivative.
  let ψ : ContDiffBump (0 : E) := ballBump 0 one_pos
  obtain ⟨M₁, hM₁⟩ := ((ψ.contDiff_normed (μ := μ) (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (ψ.hasCompactSupport_normed.fderiv ℝ)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_norm_normed_ballBump_le (E := E) μ
  set V₁ := μ.real (ball (0 : E) 1) with hV₁_def
  refine ⟨(1 + (M₀ + M₁) * V₁).toNNReal, fun f t ht ↦ ?_⟩
  let φ : ContDiffBump (0 : E) := ballBump 0 ht
  have hratio : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn := by
    simp only [φ, ψ, ballBump_rIn, ballBump_rOut]
    field_simp
  have hc : ψ.rIn / φ.rIn = t⁻¹ := by
    simp only [φ, ψ, ballBump_rIn]
    field_simp
  obtain ⟨w, hval, hprev, hder⟩ := exists_weakDerivStep_mollification hp φ
    (by simp only [φ, ballBump_rOut]; linarith : φ.rOut < t) (hM₀ 0 ht)
    (fun y ↦ hc ▸ φ.norm_fderiv_normed_le_of_rOut_div_rIn_eq ψ hratio hM₁ y) f
  set Avg := ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ with hAvg_def
  have hAvg0 : 0 ≤ Avg := average_nonneg fun _ ↦ norm_nonneg _
  rw [μ.toReal_setLIntegral_eNorm_translateLp_sub hp f ht, ← hAvg_def, ← hV₁_def] at hval hder
  have ht0 : t ≠ 0 := ht.ne'
  have hfw : ‖f - WeakDerivStep.topBaseL _ w‖ ≤ M₀ * V₁ * Avg :=
    hval.trans_eq (by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast]
      field_simp)
  have hDw : t * ‖WeakDerivStep.weakFDeriv _ w‖ ≤ M₁ * V₁ * Avg :=
    (mul_le_mul_of_nonneg_left hder ht.le).trans_eq (by
      rw [inv_pow, pow_succ]
      field_simp)
  refine (kFunctional_lpWeakDerivStep_le_of_norm_prev_le ht.le f w hfw hprev hDw).trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg hM₀0 hM₁0) hV₁) (mul_nonneg ht.le (norm_nonneg f))]

end Mollification

end CompatibleCouple

end TauCeti
