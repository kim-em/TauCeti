/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ForwardChain
public import TauCeti.Probability.ScoreBasedDiffusion.TwoTimeLaw
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact reverse step of the forward chain

For a noise schedule $`\beta` with $`0 < \beta s < 1` and a step $`t \ge 1`, one step of the forward
chain draws $`x_{t-1}` from the marginal
$`q_{t-1} = \operatorname{forwardMarginal}(\mu_0, \beta, t - 1)` and then $`x_t` from
$`\operatorname{noiseKernel}(1 - \beta(t), x_{t-1})`. The exact reverse step is the conditional law
of $`x_{t-1}` given $`x_t`. This file identifies it with the backward kernel of the two-time law at
the levels $`(\sqrt{a}_{t-1}, \sqrt{1 - a_{t-1}})` and $`(\sqrt{a}_t, \sqrt{1 - a_t})`, where
{forward_lean (ns := TauCeti.Probability)}`a = alphaBar β`, and specializes the description of that
kernel to the forward chain. Write $`\alpha_t = 1 - \beta t`.

* The joint law of $`(x_t, x_{t-1})` is $`q_t \otimes_{\mathrm{m}} B`, where $`B` is that backward
  kernel.
* For $`t \ge 2`, $`B(x)` is the Gaussian $`N(x / \sqrt{\alpha}_t, \beta t / \alpha_t)` tilted by
  the logarithm of the density of $`q_{t-1}`.
* The mean of $`B(x)` is
  $`\frac{1}{\sqrt{\alpha_t}} \left(x - \frac{\beta t}{\sqrt{1 - a_t}} \varepsilon^*_t(x)\right)`,
  where $`\varepsilon^*_t` given by {forward_lean (ns := TauCeti.Probability)}`scoreNoise μ₀ β t` is
  the ideal noise predictor $`-\sqrt{1 - a_t} \nabla \log q_t`. This is the noise-prediction form of
  the mean of a model step of Ho, Jain and Abbeel, evaluated at $`\varepsilon^*_t`.
* The mean squared distance of $`B(x)` to $`x / \sqrt{\alpha}_t`, averaged over $`x \sim q_t`, is
  $`d \beta t / \alpha_t`, where $`d` is the dimension.

These are the ingredients for comparing the exact reverse step with an isotropic Gaussian model
step of variance $`\beta t / \alpha_t`.

## Main definitions

* {forward}`TauCeti.Probability.scoreNoise`: the ideal noise predictor at step $`t`.

## Main results

* {forward}`TauCeti.Probability.twoTimeLaw_alphaBar_eq_compProd`: the two-time law at consecutive
  levels of the forward chain is the law of two consecutive states.
* {forward}`TauCeti.Probability.forwardMarginal_compProd_backwardKernel_eq_map_swap`: the exact
  reverse step disintegrates the law of $`(x_t, x_{t-1})` over $`q_t`.
* {forward}`TauCeti.Probability.backwardKernel_alphaBar_eq_tilted`: the exact reverse step is a
  tilted Gaussian.
* {forward}`TauCeti.Probability.integral_id_backwardKernel_alphaBar`: its mean in terms of
  {forward (full := TauCeti.Probability.scoreNoise)}`scoreNoise`.
* {forward}`TauCeti.Probability.lintegral_lintegral_enorm_sub_smul_sq_backwardKernel_alphaBar`: its
  averaged second moment about $`x / \sqrt{\alpha}_t`.

## References

* J. Ho, A. Jain and P. Abbeel, _Denoising diffusion probabilistic models_, NeurIPS 2020,
  equations (11) and (12).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ} {t : ℕ}

/-- The ideal noise predictor at step {lean}`t`:
$`\varepsilon^*_t = -\sqrt{1 - a_t} \nabla \log q_t`, where $`q_t` is the time-{lean}`t` marginal of
the forward chain started at {lean}`μ₀` and {forward_lean}`a = alphaBar β`. It minimizes the
noise-prediction loss of a denoising diffusion model
({name (scope := "TauCeti.Probability.DenoisingDiffusion.ScoreMatching")}`TauCeti.Probability.noisePrediction_minimizer`
at the signal scale $`\sqrt{a}_t` and noise scale $`\sqrt{1 - a_t}`). -/
def scoreNoise (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (-√(1 - alphaBar β t)) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t) y

theorem scoreNoise_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ ι) :
    scoreNoise μ₀ β t y =
      (-√(1 - alphaBar β t)) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t) y :=
  (rfl)

@[fun_prop]
theorem measurable_scoreNoise (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (t : ℕ) :
    Measurable (scoreNoise μ₀ β t) := by
  simp_rw [funext (scoreNoise_def μ₀ β t)]
  exact (measurable_noisyScore μ₀ _ _).const_smul (-√(1 - alphaBar β t))

/-- The levels of the forward chain at the consecutive times $`t - 1` and {lean}`t`: their ratio is
{lean}`√(1 - β t)`, the transition variance between them is {lean}`β t`, and the signal scales are
nonzero. -/
private theorem alphaBar_levels (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s < 1) (ht : 1 ≤ t) :
    √(alphaBar β (t - 1)) ≠ 0 ∧ √(alphaBar β t) ≠ 0 ∧
      √(alphaBar β t) / √(alphaBar β (t - 1)) = √(1 - β t) ∧
      √(1 - alphaBar β t) ^ 2 - √(1 - β t) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 = β t := by
  have hβ' (s : ℕ) (hs : 1 ≤ s) : 0 ≤ β s ∧ β s ≤ 1 := ⟨(hβ s hs).1, (hβ s hs).2.le⟩
  have hpos (s : ℕ) : 0 < √(alphaBar β s) :=
    Real.sqrt_pos.2 (alphaBar_pos (fun s hs ↦ (hβ s hs).2) s)
  have hbt := hβ t ht
  refine ⟨(hpos _).ne', (hpos _).ne', ?_, ?_⟩
  · rw [sqrt_alphaBar_eq_sub_one_mul (by lia) hbt.2.le, mul_div_cancel_left₀ _ (hpos _).ne']
  · rw [Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ' t)),
      Real.sq_sqrt (sub_nonneg.2 hbt.2.le),
      Real.sq_sqrt (sub_nonneg.2 (alphaBar_le_one hβ' (t - 1))), alphaBar_eq_sub_one_mul (by lia)]
    ring

/-- The levels of the forward chain at the consecutive times $`t - 1` and {lean}`t` for a schedule
with noise levels in $`(0, 1)`: in addition to {name}`alphaBar_levels`, the transition variance
between them is positive. -/
private theorem alphaBar_levels_of_pos (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t) :
    √(alphaBar β (t - 1)) ≠ 0 ∧ √(alphaBar β t) ≠ 0 ∧
      √(alphaBar β t) / √(alphaBar β (t - 1)) = √(1 - β t) ∧
      √(1 - alphaBar β t) ^ 2 - √(1 - β t) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 = β t ∧
      (√(alphaBar β t) / √(alphaBar β (t - 1))) ^ 2 * √(1 - alphaBar β (t - 1)) ^ 2 <
        √(1 - alphaBar β t) ^ 2 := by
  obtain ⟨hc₁, hc₂, hm, hv⟩ := alphaBar_levels (fun s hs ↦ ⟨(hβ s hs).1.le, (hβ s hs).2⟩) ht
  exact ⟨hc₁, hc₂, hm, hv, by rw [hm, ← sub_pos, hv]; exact (hβ t ht).1⟩

/-- For a schedule with noise levels in $`(0, 1)`, the noise scale $`\sqrt{1 - a_s}` at a time
$`s \ge 1` is nonzero. -/
private theorem sqrt_one_sub_alphaBar_ne_zero (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) {s : ℕ}
    (hs : 1 ≤ s) : √(1 - alphaBar β s) ≠ 0 :=
  (Real.sqrt_pos.2 (sub_pos.2 (alphaBar_lt_one (fun s hs ↦ ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩) hs
    (hβ s hs).1))).ne'

/-- The two-time law at the levels of the forward chain at the consecutive times $`t - 1` and
{lean}`t` is the law of the states $`(x_{t-1}, x_t)`: $`x_{t-1}` drawn from the marginal at time
$`t - 1`, followed by one noising step. -/
theorem twoTimeLaw_alphaBar_eq_compProd (μ₀ : Measure (EuclideanSpace ℝ ι))
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s < 1) (ht : 1 ≤ t) :
    twoTimeLaw μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) =
      forwardMarginal μ₀ β (t - 1) ⊗ₘ noiseKernel (1 - β t) := by
  obtain ⟨-, -, hm, hv⟩ := alphaBar_levels hβ ht
  rw [twoTimeLaw_def, hm, hv, forwardMarginal_eq_bind_gaussianKernel μ₀
    (fun s hs ↦ ⟨(hβ s hs).1, (hβ s hs).2.le⟩), noiseKernel_eq_gaussianKernel, sub_sub_cancel]

/-- *The exact reverse step disintegrates the pair law.* Drawing $`x_t` from the marginal at time
{lean}`t` and then $`x_{t-1}` from the backward kernel between the levels of times $`t - 1` and
{lean}`t` gives the law of $`(x_t, x_{t-1})` along the forward chain. -/
theorem forwardMarginal_compProd_backwardKernel_eq_map_swap (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t) :
    forwardMarginal μ₀ β t ⊗ₘ backwardKernel μ₀ √(alphaBar β (t - 1))
        √(1 - alphaBar β (t - 1)) √(alphaBar β t) √(1 - alphaBar β t) =
      (forwardMarginal μ₀ β (t - 1) ⊗ₘ noiseKernel (1 - β t)).map Prod.swap := by
  obtain ⟨hc₁, -, -, -, hlt⟩ := alphaBar_levels_of_pos hβ ht
  have h := compProd_backwardKernel_eq_map_swap (μ₀ := μ₀) hc₁ hlt
  rwa [twoTimeLaw_alphaBar_eq_compProd μ₀ (fun s hs ↦ ⟨(hβ s hs).1.le, (hβ s hs).2⟩) ht,
    ← forwardMarginal_eq_bind_gaussianKernel μ₀
      (fun s hs ↦ ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩)] at h

/-- *The exact reverse step is a tilted Gaussian.* For $`t \ge 2`, the backward kernel between the
levels of times $`t - 1` and {lean}`t` at {lean}`x` is the Gaussian
$`N(x / \sqrt{\alpha}_t, (\beta t / \alpha_t) \cdot 1)`, with $`\alpha_t = 1 - \beta t`, tilted by
the logarithm of the density of the marginal at time $`t - 1`. -/
theorem backwardKernel_alphaBar_eq_tilted (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] [NeZero μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 2 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
        √(1 - alphaBar β t) x =
      (multivariateGaussian ((√(1 - β t))⁻¹ • x) ((β t / (1 - β t)) • 1)).tilted fun y ↦
        Real.log (smoothedDensity μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) y) := by
  obtain ⟨hc₁, hc₂, hm, hv, hlt⟩ := alphaBar_levels_of_pos hβ (by lia : 1 ≤ t)
  rw [backwardKernel_eq_tilted hc₁ hc₂ (sqrt_one_sub_alphaBar_ne_zero hβ (by lia)) hlt, hm, hv,
    Real.sq_sqrt (sub_nonneg.2 (hβ t (by lia)).2.le)]

/-- *The mean of the exact reverse step.* For $`t \ge 1`, the mean of the backward kernel between
the levels of times $`t - 1` and {lean}`t` at {lean}`x` is
$`\frac{1}{\sqrt{\alpha_t}} \left(x - \frac{\beta t}{\sqrt{1 - a_t}} \varepsilon^*_t(x)\right)`,
with $`\alpha_t = 1 - \beta t`, $`a_t = \operatorname{alphaBar}(\beta, t)` and $`\varepsilon^*_t`
given by {forward_lean (ns := TauCeti.Probability)}`scoreNoise μ₀ β t`. -/
theorem integral_id_backwardKernel_alphaBar (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] [NeZero μ₀] (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t)
    (x : EuclideanSpace ℝ ι) :
    ∫ y, y ∂(backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1))
        √(alphaBar β t) √(1 - alphaBar β t) x) =
      (√(1 - β t))⁻¹ • (x - (β t / √(1 - alphaBar β t)) • scoreNoise μ₀ β t x) := by
  obtain ⟨hc₁, hc₂, hm, hv, hlt⟩ := alphaBar_levels_of_pos hβ ht
  rw [integral_id_backwardKernel hc₁ hc₂ hlt, hm, hv, scoreNoise_def, smul_smul, mul_neg,
    neg_smul, sub_neg_eq_add, div_mul_cancel₀ _ (sqrt_one_sub_alphaBar_ne_zero hβ ht)]

/-- *The averaged second moment of the exact reverse step.* For $`t \ge 1` and a probability measure
{lean}`μ₀`, the mean squared distance of the backward kernel at $`x` to $`x / \sqrt{\alpha}_t`,
averaged over the marginal $`x \sim q_t` at time {lean}`t`, is $`d \beta t / \alpha_t`, where
$`\alpha_t = 1 - \beta t` and $`d` is the dimension. -/
theorem lintegral_lintegral_enorm_sub_smul_sq_backwardKernel_alphaBar
    (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀]
    (hβ : ∀ s, 1 ≤ s → 0 < β s ∧ β s < 1) (ht : 1 ≤ t) :
    ∫⁻ x, ∫⁻ y, ‖y - (√(1 - β t))⁻¹ • x‖ₑ ^ 2
        ∂(backwardKernel μ₀ √(alphaBar β (t - 1)) √(1 - alphaBar β (t - 1)) √(alphaBar β t)
          √(1 - alphaBar β t) x) ∂(forwardMarginal μ₀ β t) =
      ENNReal.ofReal (Fintype.card ι * (β t / (1 - β t))) := by
  obtain ⟨hc₁, hc₂, hm, hv, hlt⟩ := alphaBar_levels_of_pos hβ ht
  have h := lintegral_lintegral_enorm_sub_smul_sq_backwardKernel (μ₀ := μ₀) hc₁ hc₂ hlt
  rwa [hm, hv, Real.sq_sqrt (sub_nonneg.2 (hβ t ht).2.le), measure_univ, mul_one,
    ← forwardMarginal_eq_bind_gaussianKernel μ₀
      (fun s hs ↦ ⟨(hβ s hs).1.le, (hβ s hs).2.le⟩)] at h

end TauCeti.Probability
