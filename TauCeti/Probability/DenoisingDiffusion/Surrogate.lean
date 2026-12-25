/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.Posterior
public import TauCeti.Probability.DenoisingDiffusion.VariationalBound

import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Chi.Gaussian
import scripts.DocRoles

set_option doc.verso true

/-!
# The posterior-conditioned surrogate of a denoising diffusion model

Denoising diffusion models are trained on a surrogate of the path divergence
$`\operatorname{klDiv}(\operatorname{forwardPath}(\mu_0, \beta, T), \operatorname{modelPath}(\pi, \kappa, T))`,
in which the reverse step of the forward chain from time $`t` to time $`t - 1`, which is unknown, is
replaced by the DDPM posterior $`\operatorname{postKernel}(\beta, t)`, the explicit Gaussian law of
the state at time $`t - 1` given the initial state $`x_0` and the state at time $`t`. Writing
$`\rho_t = \mu_0 \otimes_m \operatorname{noiseKernel}(\operatorname{alphaBar}(\beta, t))` for the
joint law of the states at times $`0` and $`t`, the surrogate term for a model kernel $`\kappa` is
$`\operatorname{klDiv}(\rho_t \otimes_m \operatorname{postKernel}(\beta, t), \rho_t \otimes_m \operatorname{prodMkLeft}(\kappa))`,
where $`\operatorname{prodMkLeft}(\kappa)` is $`\kappa` read as a kernel that ignores $`x_0`.

This file proves that the forward chain does have the posterior as its conditional law of the state
at time $`t - 1` given the states at times $`0` and $`t`, and that each surrogate term is the
corresponding term
$`\operatorname{klDiv}(q_t \otimes_m \operatorname{rev}(t), q_t \otimes_m \kappa)` of the path
divergence, where $`q_t` is the law of the state at time $`t` and $`\operatorname{rev}(t)` a reverse
kernel of the forward chain, plus a term that does not depend on the model: the conditional mutual
information of the states at times $`0` and $`t - 1` given the state at time $`t`. So whenever that
conditional mutual information is finite, as it is for $`t \ge 2`, minimizing the $`t`-th surrogate
term over model kernels is minimizing the corresponding reverse-step term.

## Main results

* {forward}`TauCeti.Probability.forwardPath_map_posterior`: the joint law of
  $`((x(0), x(t)), x(t - 1))` under the forward path law is
  $`(\mu_0 \otimes_m \operatorname{noiseKernel}(\operatorname{alphaBar}(\beta, t))) \otimes_m \operatorname{postKernel}(\beta, t)`.
* {forward}`TauCeti.Probability.klDiv_posterior_eq_add`: *the surrogate identity*. The surrogate
  term with model kernel $`\kappa` is
  $`\operatorname{klDiv}(q_t \otimes_m \operatorname{rev}(t), q_t \otimes_m \kappa)` plus the
  surrogate term with $`\kappa = \operatorname{rev}(t)`.
* {forward}`TauCeti.Probability.klDiv_posterior_rev_le`: that conditional mutual information is at
  most
  $`(d / 2) \cdot \log((1 - \operatorname{alphaBar}(\beta, t)) / ((1 - \beta(t)) \cdot (1 - \operatorname{alphaBar}(\beta, t - 1))))`
  for $`t \ge 2`, whatever the initial law, so for $`t \ge 2` the $`t`-th surrogate term exceeds the
  corresponding reverse-step term by a finite amount.

## Implementation notes

The bound on the conditional mutual information compares the reverse kernel with the Gaussian kernel
$`x \mapsto N(x / \sqrt{1 - \beta t}, \beta t / (1 - \beta t))`: by the surrogate identity it is at
most the posterior-conditioned term for that kernel, which is an explicit average of divergences
between isotropic Gaussians.

## References

* J. Sohl-Dickstein, E. Weiss, N. Maheswaranathan and S. Ganguli, *Deep unsupervised learning using
  nonequilibrium thermodynamics*, ICML 2015, equation (14) and Appendix B.
* J. Ho, A. Jain and P. Abbeel, _Denoising diffusion probabilistic models_, NeurIPS 2020,
  equation (5) and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ} {t T : ℕ}

/-- *The DDPM posterior is the conditional law of the forward chain.* For a schedule with noise
levels in $`[0, 1]` and {lean}`alphaBar β t < 1` (which forces $`t \ge 1`), the joint law of the
states at times $`0` and {lean}`t`, together with the state at time $`t - 1`, under the forward path
law is {lean}`(μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t`: given the states $`x_0` and
$`x` at times $`0` and {lean}`t`, the state at time $`t - 1` has law
$`\operatorname{postKernel}(\beta, t, (x_0, x))`. -/
theorem forwardPath_map_posterior (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀]
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (hab : alphaBar β t < 1) (htT : t ≤ T) :
    (forwardPath μ₀ β T).map (fun x ↦ ((pathEval 0 (Nat.zero_le T) x, pathEval t htT x),
        pathEval (t - 1) ((t.sub_le 1).trans htT) x)) =
      (μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t := by
  have ht := ne_zero_of_alphaBar_ne_one hab.ne
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  -- As kernels from the initial state, drawing the states at times `n` and `n + 1` forwards is
  -- drawing the state at time `n + 1` and then the state at time `n` from the posterior.
  have hK : noiseKernel (ι := ι) (alphaBar β n) ⊗ₖ
      Kernel.prodMkLeft _ (noiseKernel (1 - β (n + 1))) =
        (noiseKernel (alphaBar β (n + 1)) ⊗ₖ postKernel β (n + 1)).map Prod.swap := by
    ext1 x₀
    have h := ddpm_posterior (hβ (n + 1) n.succ_pos).1 (hβ (n + 1) n.succ_pos).2
      (alphaBar_le_one hβ _) hab x₀
    rw [Nat.add_sub_cancel] at h
    rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft, h,
      Kernel.map_apply _ measurable_swap, Kernel.compProd_apply_eq_compProd_sectR]
  -- The forward chain is Markov: given the states at times `0` and `n`, the state at time
  -- `n + 1` is one noising step away from the state at time `n`.
  have h3 := chainPath_map_pair_pair_succ μ₀ (fun n ↦ noiseKernel (1 - β (n + 1)))
    (Nat.zero_le n) htT
  rw [← forwardPath_def, forwardPath_map_eval_zero_eval μ₀ hβ, ← Measure.compProd_assoc, hK,
    Measure.compProd_map (by fun_prop)] at h3
  have h := congrArg (Measure.map fun p ↦ ((p.1.1, p.2), p.1.2)) h3
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  rw [← Measure.compProd_assoc]
  -- Reordering `((x 0, x n), x (n + 1))` as `((x 0, x (n + 1)), x n)` undoes the swap.
  convert h using 2
  · funext x
    simp only [Function.comp_apply, pathEval_apply, Nat.add_sub_cancel]
  · funext p
    simp [MeasurableEquiv.prodAssoc]

/-- *The surrogate identity.* Let {lean}`rev` be reverse kernels of the forward chain through time
{lean}`T`, and $`t \le T` with {lean}`alphaBar β t < 1` (which forces $`t \ge 1`). For every Markov
kernel {lean}`κ`, the posterior-conditioned surrogate term with model kernel {lean}`κ` is the
reverse-step term $`\operatorname{klDiv}(q_t \otimes_m \operatorname{rev}(t), q_t \otimes_m \kappa)`
of the path divergence, with $`q_t = \operatorname{forwardMarginal}(\mu_0, \beta, t)`, plus the
conditional mutual information of the states at times $`0` and $`t - 1` given the state at time
{lean}`t`, which is the surrogate term for {lean}`κ = rev t` and does not depend on {lean}`κ`. -/
theorem klDiv_posterior_eq_add (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (hab : alphaBar β t < 1) (htT : t ≤ T)
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [∀ t, IsMarkovKernel (rev t)]
    (hrev : IsReverseKernel μ₀ β T rev) (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ] :
    klDiv ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t)
        ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ Kernel.prodMkLeft _ κ) =
      klDiv (forwardMarginal μ₀ β t ⊗ₘ rev t) (forwardMarginal μ₀ β t ⊗ₘ κ) +
        klDiv ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t)
          ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ Kernel.prodMkLeft _ (rev t)) := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.2 (ne_zero_of_alphaBar_ne_one hab.ne)
  have hq : (μ₀ ⊗ₘ noiseKernel (alphaBar β t)).snd = forwardMarginal μ₀ β t := by
    rw [Measure.snd_compProd, forwardMarginal_def]
  rw [← hq]
  refine TauCeti.klDiv_compProd_prodMkLeft_eq_add _ _ _ _ ?_
  -- Forgetting the initial state in the posterior law leaves the law of the states at times `t`
  -- and `t - 1`, which the reverse kernel describes.
  rw [← forwardPath_map_posterior μ₀ hβ hab htT, Measure.map_map (by fun_prop) (by fun_prop), hq]
  exact isReverseKernel_iff.1 hrev t ht htT

/-- The divergence of the posterior from the Gaussian kernel
$`x \mapsto N(x / \sqrt{1 - \beta t}, \beta t / (1 - \beta t))` at the state
{lean}`√(alphaBar β t) • x₀ + √(1 - alphaBar β t) • e` at time {lean}`t` is a variance mismatch, in
terms of the ratio $`r` of the two variances, plus a multiple of $`\|e\|^2`. -/
private theorem klDiv_postKernel_gaussianKernel (hβ₀ : 0 < β t) (hβ₁ : β t < 1)
    (ha₁ : alphaBar β t < 1)
    (hr : 0 < (1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t))
    (x₀ e : EuclideanSpace ℝ ι) :
    klDiv (postKernel β t (x₀, √(alphaBar β t) • x₀ + √(1 - alphaBar β t) • e))
        (gaussianKernel (√(1 - β t))⁻¹ (β t / (1 - β t))
          (√(alphaBar β t) • x₀ + √(1 - alphaBar β t) • e)) =
      ENNReal.ofReal (Fintype.card ι / 2 *
        ((1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) - 1 -
          Real.log ((1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t))) +
        β t / (2 * (1 - alphaBar β t)) * ‖e‖ ^ 2) := by
  set r := (1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) with hr_def
  have hα : 0 < 1 - β t := sub_pos.2 hβ₁
  have hw : 0 < 1 - alphaBar β t := sub_pos.2 ha₁
  have hv : 0 < β t / (1 - β t) := div_pos hβ₀ hα
  have hpv : postVar β t = r * (β t / (1 - β t)) := by
    rw [postVar_def, hr_def]
    field_simp
  -- The two means differ by `(β t / (√(1 - β t) * √(1 - alphaBar β t))) • e`.
  have hmean : ∀ y : EuclideanSpace ℝ ι,
      ‖(√(1 - β t))⁻¹ • (y - (β t / √(1 - alphaBar β t)) • e) - (√(1 - β t))⁻¹ • y‖ ^ 2 =
        β t ^ 2 / ((1 - β t) * (1 - alphaBar β t)) * ‖e‖ ^ 2 := fun y ↦ by
    rw [← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, norm_smul, mul_pow, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs, inv_pow, div_pow, Real.sq_sqrt hα.le,
      Real.sq_sqrt hw.le]
    field_simp
  rw [postKernel_apply, postMean_eq_noise hβ₁ ha₁, gaussianKernel_apply, hpv,
    klDiv_multivariateGaussian_smul_one _ _ (mul_pos hr hv) hv, mul_div_cancel_right₀ _ hv.ne',
    hmean]
  -- Only the mean term remains: the squared distance between the two means, divided by
  -- `2 * β t / (1 - β t)`.
  congr 2
  field_simp

/-- *The conditional mutual information of a posterior-conditioned term is finite*, with no moment
assumption on the initial law. Let {lean}`rev` be reverse kernels of the forward chain through time
{lean}`T`, and let $`t \le T` with $`0 < \beta t < 1` and {lean}`alphaBar β (t - 1) < 1` (which
forces $`t \ge 2`). Then the conditional mutual information of the states at times $`0` and $`t - 1`
given the state at time {lean}`t`, the surrogate term for the reverse kernel {lean}`rev t`, is at
most
$`(d / 2) \cdot \log((1 - \operatorname{alphaBar}(\beta, t)) / ((1 - \beta(t)) \cdot (1 - \operatorname{alphaBar}(\beta, t - 1))))`,
where $`d` is the dimension. -/
theorem klDiv_posterior_rev_le (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀]
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (hβ₀ : 0 < β t) (hβ₁ : β t < 1)
    (hab : alphaBar β (t - 1) < 1) (htT : t ≤ T)
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [∀ t, IsMarkovKernel (rev t)]
    (hrev : IsReverseKernel μ₀ β T rev) :
    klDiv ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t)
        ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ Kernel.prodMkLeft _ (rev t)) ≤
      ENNReal.ofReal (Fintype.card ι / 2 * Real.log ((1 - alphaBar β t) /
        ((1 - β t) * (1 - alphaBar β (t - 1))))) := by
  have ht : t ≠ 0 := by
    have := ne_zero_of_alphaBar_ne_one hab.ne
    omega
  have ha := alphaBar_eq_sub_one_mul (β := β) ht
  have ha'₀ : 0 ≤ alphaBar β (t - 1) := alphaBar_nonneg (fun s hs ↦ (hβ s hs).2) _
  have ha₁ : alphaBar β t < 1 := by
    rw [ha]
    nlinarith
  set Q := gaussianKernel (ι := ι) (√(1 - β t))⁻¹ (β t / (1 - β t)) with hQ
  set r := (1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t) with hr_def
  set C := Fintype.card ι / 2 * (r - 1 - Real.log r) with hC_def
  set K := β t / (2 * (1 - alphaBar β t)) with hK_def
  have hr : 0 < r := div_pos (mul_pos (sub_pos.2 hβ₁) (sub_pos.2 hab)) (sub_pos.2 ha₁)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (by linarith [Real.log_le_sub_one_of_pos hr])
  have hK : 0 ≤ K := div_nonneg hβ₀.le (by linarith)
  -- Compare the reverse kernel with `Q x = N(x / √(1 - β t), β t / (1 - β t))`, whose divergence
  -- from the posterior is explicit.
  calc _ ≤ klDiv ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t)
        ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ Kernel.prodMkLeft _ Q) := by
          rw [klDiv_posterior_eq_add μ₀ hβ ha₁ htT hrev Q]
          exact le_add_self
    _ = ∫⁻ _, ∫⁻ e, ENNReal.ofReal (C + K * ‖e‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ ι) ∂μ₀ := by
          rw [TauCeti.klDiv_compProd_right,
            Measure.lintegral_compProd (Kernel.measurable_klDiv _ _)]
          refine lintegral_congr fun x₀ ↦ ?_
          have hm : Measurable fun x ↦
              klDiv (postKernel β t (x₀, x)) (Kernel.prodMkLeft (EuclideanSpace ℝ ι) Q (x₀, x)) :=
            (Kernel.measurable_klDiv _ _).comp measurable_prodMk_left
          rw [noiseKernel_apply_eq_map, lintegral_map hm (by fun_prop)]
          simp only [Kernel.prodMkLeft_apply, hQ, hC_def, hK_def, hr_def,
            klDiv_postKernel_gaussianKernel hβ₀ hβ₁ ha₁ hr x₀]
    _ = ENNReal.ofReal (C + K * Fintype.card ι) := by
          rw [lintegral_ofReal_add_mul_norm_sq_stdGaussian _ hC hK, finrank_euclideanSpace,
            lintegral_const, measure_univ, mul_one]
    _ = _ := by
          -- The bound is `-(d / 2) * log r`, since `r - 1 = -(β t / (1 - alphaBar β t))`.
          have hinv : (1 - alphaBar β t) / ((1 - β t) * (1 - alphaBar β (t - 1))) = r⁻¹ := by
            rw [hr_def, inv_div]
          have hw : 1 - alphaBar β t ≠ 0 := (sub_pos.2 ha₁).ne'
          have hr₁ : r - 1 = -(β t / (1 - alphaBar β t)) := by
            rw [hr_def]
            field_simp
            rw [ha]
            ring
          rw [hinv, Real.log_inv, hC_def, hK_def, hr₁]
          congr 1
          field_simp
          ring

end TauCeti.Probability
