/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ForwardChain

import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Randomization
import scripts.DocRoles

set_option doc.verso true

/-!
# The posterior of the forward noising chain

Let $`\beta` be a noise schedule with cumulative signal levels
{forward_lean (ns := TauCeti.Probability)}`alphaBar β t`, and write $`N(m, v)` for the isotropic
Gaussian law $`\operatorname{multivariateGaussian}(m, v \cdot 1)` on
{forward_lean}`EuclideanSpace ℝ ι`. In the forward chain of a denoising diffusion model started at
$`x_0`, the state at time $`t - 1` has law
$`\operatorname{noiseKernel}(\operatorname{alphaBar}(\beta, t - 1), x_0)` and the step to time $`t`
is $`\operatorname{noiseKernel}(1 - \beta(t))`. Given $`x_0` and the state $`x` at time $`t`, the
state at time $`t - 1` is again an isotropic Gaussian, the posterior
$`N(\operatorname{postMean}(\beta, t, x_0, x), \operatorname{postVar}(\beta, t))`. Writing
{forward_lean (ns := TauCeti.Probability)}`a₀ = alphaBar β (t - 1)` and
{forward_lean (ns := TauCeti.Probability)}`a = alphaBar β t`, its variance and mean are

* {forward_lean (ns := TauCeti.Probability)}`postVar β t = (1 - a₀) * β t / (1 - a)`,
* {forward_lean (ns := TauCeti.Probability)}`postMean β t x₀ x = (√a₀ * β t / (1 - a)) • x₀ + (√(1 - β t) * (1 - a₀) / (1 - a)) • x`.

This file defines these and proves the posterior identity as an equality of joint laws: drawing the
state at time $`t - 1` and then the state at time $`t`, or drawing the state at time $`t` from
$`\operatorname{noiseKernel}(a, x_0)` and then the state at time $`t - 1` from the posterior. It is
the isotropic Gaussian Bayes update {name}`TauCeti.Probability.compProd_gaussianKernel_eq_swap`.
Diffusion models fit their reverse kernels to this posterior, and parametrize the fit through the
noise: when $`x = \sqrt{a} \cdot x_0 + \sqrt{1 - a} \cdot \varepsilon`, the posterior mean is
$`(\sqrt{1 - \beta t})^{-1} \cdot (x - (\beta t / \sqrt{1 - a}) \cdot \varepsilon)`.

## Main definitions

* {forward}`TauCeti.Probability.postVar`: the posterior variance.
* {forward}`TauCeti.Probability.postMean`: the posterior mean.
* {forward}`TauCeti.Probability.postKernel`: the posterior kernel
  $`(x_0, x) \mapsto N(\operatorname{postMean}(\beta, t, x_0, x), \operatorname{postVar}(\beta, t))`.

## Main results

* {forward}`TauCeti.Probability.ddpm_posterior`: the joint law of the states at times $`t - 1` and
  $`t` given $`x_0` factors through the posterior kernel.
* {forward}`TauCeti.Probability.postMean_eq_noise`: the noise-prediction form of the posterior mean.
* {forward}`TauCeti.Probability.postVar_nonneg` and {forward}`TauCeti.Probability.postVar_le`:
  $`0 \le \operatorname{postVar}(\beta, t) \le \beta(t)`.
* {forward}`TauCeti.Probability.postKernel_one_apply`: at the first step the posterior is the point
  mass at $`x_0`.

## References

* J. Ho, A. Jain and P. Abbeel, _Denoising diffusion probabilistic models_, NeurIPS 2020,
  equations (6), (7) and (10).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} {β : ℕ → ℝ} {t : ℕ}

/-! ### The posterior variance -/

/-- The posterior variance {lean}`(1 - alphaBar β (t - 1)) * β t / (1 - alphaBar β t)` of the
forward chain: the variance of the state at time $`t - 1` given the initial state and the state at
time {lean}`t`. -/
def postVar (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - alphaBar β (t - 1)) * β t / (1 - alphaBar β t)

/-- Unfolding lemma for {name}`postVar`. -/
theorem postVar_def (β : ℕ → ℝ) (t : ℕ) :
    postVar β t = (1 - alphaBar β (t - 1)) * β t / (1 - alphaBar β t) :=
  (rfl)

/-- At the first step the posterior variance vanishes: the state at time $`0` is the initial
state. -/
@[simp]
theorem postVar_one (β : ℕ → ℝ) : postVar β 1 = 0 := by
  simp [postVar_def]

/-- The posterior variance is nonnegative. -/
theorem postVar_nonneg (hβ₀ : 0 ≤ β t) (hab₁ : alphaBar β (t - 1) ≤ 1) (hab : alphaBar β t ≤ 1) :
    0 ≤ postVar β t :=
  div_nonneg (mul_nonneg (sub_nonneg.2 hab₁) hβ₀) (sub_nonneg.2 hab)

/-- The posterior variance is at most the forward variance: {lean}`postVar β t ≤ β t`. At a step
$`t \ge 1`, {lean}`1 - alphaBar β t = (1 - alphaBar β (t - 1)) + alphaBar β (t - 1) * β t` is at
least {lean}`1 - alphaBar β (t - 1)`, so the factor
{lean}`(1 - alphaBar β (t - 1)) / (1 - alphaBar β t)` of {lean}`β t` is at most $`1`. -/
theorem postVar_le (hβ₀ : 0 ≤ β t) (hab₀ : 0 ≤ alphaBar β (t - 1)) (hab : alphaBar β t ≤ 1) :
    postVar β t ≤ β t := by
  rcases t with _ | t
  · simpa [postVar_def] using hβ₀
  rw [postVar_def, Nat.add_sub_cancel] at *
  rw [alphaBar_succ] at hab ⊢
  rcases (sub_nonneg.2 hab).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hβ₀
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg hab₀ (sq_nonneg (β (t + 1)))]

/-! ### The posterior mean -/

/-- The posterior mean of the forward chain: the mean of the state at time $`t - 1` given the
initial state {lean}`x₀` and the state {lean}`x` at time {lean}`t`. -/
def postMean (β : ℕ → ℝ) (t : ℕ) (x₀ x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (√(alphaBar β (t - 1)) * β t / (1 - alphaBar β t)) • x₀ +
    (√(1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)) • x

/-- Unfolding lemma for {name}`postMean`. -/
theorem postMean_def (β : ℕ → ℝ) (t : ℕ) (x₀ x : EuclideanSpace ℝ ι) :
    postMean β t x₀ x =
      (√(alphaBar β (t - 1)) * β t / (1 - alphaBar β t)) • x₀ +
        (√(1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)) • x :=
  (rfl)

/-- The posterior mean is jointly continuous in the initial and the current state. -/
@[fun_prop]
theorem continuous_postMean [Finite ι] (β : ℕ → ℝ) (t : ℕ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ postMean β t p.1 p.2 := by
  have := Fintype.ofFinite ι
  simp only [postMean_def]
  fun_prop

/-- At the first step, with a nonzero noise level, the posterior mean is the initial state. -/
theorem postMean_one (hβ : β 1 ≠ 0) (x₀ x : EuclideanSpace ℝ ι) : postMean β 1 x₀ x = x₀ := by
  simp [postMean_def, alphaBar_succ, hβ]

/-- *The posterior mean as a Bayes update.* Away from {lean}`alphaBar β t = 1`, the posterior mean
corrects the prior mean {lean}`√(alphaBar β (t - 1)) • x₀` of the state at time $`t - 1` by the gain
{lean}`√(1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)` times the innovation
{lean}`x - √(1 - β t) • √(alphaBar β (t - 1)) • x₀`. This is the mean of the isotropic Gaussian
Bayes update {name}`TauCeti.Probability.compProd_gaussianKernel_eq_swap`. -/
theorem postMean_eq_add_smul_sub (hβ₁ : β t ≤ 1) (hab : alphaBar β t ≠ 1)
    (x₀ x : EuclideanSpace ℝ ι) :
    postMean β t x₀ x = √(alphaBar β (t - 1)) • x₀ +
      (√(1 - β t) * (1 - alphaBar β (t - 1)) / (1 - alphaBar β t)) •
        (x - √(1 - β t) • √(alphaBar β (t - 1)) • x₀) := by
  have hw : 1 - alphaBar β t ≠ 0 := sub_ne_zero.2 hab.symm
  have hq2 := Real.sq_sqrt (sub_nonneg.2 hβ₁)
  rw [postMean_def, alphaBar_eq_sub_one_mul (ne_zero_of_alphaBar_ne_one hab)] at *
  generalize alphaBar β (t - 1) = a at *
  generalize β t = b at *
  generalize √a = r at *
  generalize √(1 - b) = q at *
  match_scalars
  · field_simp
    linear_combination r * (1 - a) * hq2
  · ring

/-- *The noise-prediction form of the posterior mean.* If the state at time {lean}`t` is
$`x = \sqrt{\operatorname{alphaBar}(\beta, t)} \cdot x_0 + \sqrt{1 - \operatorname{alphaBar}(\beta, t)} \cdot \varepsilon`,
then the posterior mean is
$`(\sqrt{1 - \beta(t)})^{-1} \cdot \left(x - \frac{\beta(t)}{\sqrt{1 - \operatorname{alphaBar}(\beta, t)}} \cdot \varepsilon\right)`:
it is determined by $`x` and the noise {lean}`ε` alone. -/
theorem postMean_eq_noise (hβ₁ : β t < 1) (hab : alphaBar β t < 1) (x₀ ε : EuclideanSpace ℝ ι) :
    postMean β t x₀ (√(alphaBar β t) • x₀ + √(1 - alphaBar β t) • ε) =
      (√(1 - β t))⁻¹ • (√(alphaBar β t) • x₀ + √(1 - alphaBar β t) • ε -
        (β t / √(1 - alphaBar β t)) • ε) := by
  have ht := ne_zero_of_alphaBar_ne_one hab.ne
  -- The innovation of the Bayes update is the scaled noise `√(1 - alphaBar β t) • ε`.
  rw [postMean_eq_add_smul_sub hβ₁.le hab.ne, sqrt_alphaBar_eq_sub_one_mul ht hβ₁.le]
  have : 0 < √(1 - β t) := Real.sqrt_pos.2 (sub_pos.2 hβ₁)
  have hq2 : √(1 - β t) ^ 2 = 1 - β t := Real.sq_sqrt (sub_pos.2 hβ₁).le
  have : 0 < √(1 - alphaBar β t) := Real.sqrt_pos.2 (sub_pos.2 hab)
  have hs2 : √(1 - alphaBar β t) ^ 2 = 1 - alphaBar β t := Real.sq_sqrt (sub_pos.2 hab).le
  have hw : 1 - alphaBar β t ≠ 0 := (sub_pos.2 hab).ne'
  have ha := alphaBar_eq_sub_one_mul (β := β) ht
  match_scalars
  · field_simp
    ring
  · field_simp
    linear_combination (1 - alphaBar β (t - 1)) * √(1 - alphaBar β t) ^ 2 * hq2 +
      √(1 - alphaBar β t) ^ 2 * ha - β t * hs2

/-! ### The posterior kernel -/

variable [Fintype ι] [DecidableEq ι]

/-- The posterior kernel
$`(x_0, x) \mapsto N(\operatorname{postMean}(\beta, t, x_0, x), \operatorname{postVar}(\beta, t))`
of the forward chain: the law of the state at time $`t - 1` given the initial state $`x_0` and the
state $`x` at time {lean}`t`.
-/
def postKernel (β : ℕ → ℝ) (t : ℕ) :
    Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (gaussianKernel 1 (postVar β t)).comap (fun p ↦ postMean β t p.1 p.2)
    (continuous_postMean β t).measurable

/-- The posterior kernel at $`(x_0, x)` is the isotropic Gaussian law
$`N(\operatorname{postMean}(\beta, t, x_0, x), \operatorname{postVar}(\beta, t))`. -/
@[simp]
theorem postKernel_apply (β : ℕ → ℝ) (t : ℕ) (x₀ x : EuclideanSpace ℝ ι) :
    postKernel β t (x₀, x) = multivariateGaussian (postMean β t x₀ x) (postVar β t • 1) := by
  rw [postKernel, Kernel.comap_apply, gaussianKernel_apply, one_smul]

instance (β : ℕ → ℝ) (t : ℕ) : IsMarkovKernel (postKernel (ι := ι) β t) := by
  rw [postKernel]
  infer_instance

/-- The posterior kernel at $`(x_0, x)` is the centred Gaussian law
$`N(0, \operatorname{postVar}(\beta, t))` translated by the posterior mean. -/
theorem postKernel_apply_eq_map (β : ℕ → ℝ) (t : ℕ) (x₀ x : EuclideanSpace ℝ ι) :
    postKernel β t (x₀, x) =
      (multivariateGaussian 0 (postVar β t • 1)).map (fun e ↦ postMean β t x₀ x + e) := by
  rw [postKernel, Kernel.comap_apply, gaussianKernel_apply_eq_map, one_smul]

/-- At the first step, with a nonzero noise level, the posterior is the point mass at the initial
state: the state at time $`0` is {lean}`x₀`. -/
theorem postKernel_one_apply (hβ : β 1 ≠ 0) (x₀ x : EuclideanSpace ℝ ι) :
    postKernel β 1 (x₀, x) = Measure.dirac x₀ := by
  rw [postKernel_apply, postMean_one hβ, postVar_one, zero_smul, multivariateGaussian_zero_right]

/-- *The DDPM posterior.* Started at {lean}`x₀`, the forward chain reaches the state at time
$`t - 1` with law {lean}`noiseKernel (alphaBar β (t - 1)) x₀` and then steps with
$`\operatorname{noiseKernel}(1 - \beta(t))`. The joint law of these two states is also obtained by
drawing the state at time {lean}`t` from {lean}`noiseKernel (alphaBar β t) x₀` and then the state at
time $`t - 1` from the posterior
$`\operatorname{postKernel}(\beta, t)(x_0, \cdot) = N(\operatorname{postMean}(\beta, t, x_0, \cdot), \operatorname{postVar}(\beta, t))`.
The hypotheses hold at every step $`t \ge 1` of a noise schedule with levels in $`(0, 1)`;
{lean}`alphaBar β t < 1` forces $`t \ne 0`. -/
theorem ddpm_posterior (hβ₀ : 0 ≤ β t) (hβ₁ : β t ≤ 1) (hab₁ : alphaBar β (t - 1) ≤ 1)
    (hab : alphaBar β t < 1) (x₀ : EuclideanSpace ℝ ι) :
    noiseKernel (alphaBar β (t - 1)) x₀ ⊗ₘ noiseKernel (1 - β t) =
      (noiseKernel (alphaBar β t) x₀ ⊗ₘ (postKernel β t).sectR x₀).map Prod.swap := by
  have ht := ne_zero_of_alphaBar_ne_one hab.ne
  have hw : √(1 - β t) ^ 2 * (1 - alphaBar β (t - 1)) + β t = 1 - alphaBar β t := by
    rw [Real.sq_sqrt (sub_nonneg.2 hβ₁), alphaBar_eq_sub_one_mul ht]
    ring
  have hm : √(1 - β t) • √(alphaBar β (t - 1)) • x₀ = √(alphaBar β t) • x₀ := by
    rw [sqrt_alphaBar_eq_sub_one_mul ht hβ₁, mul_smul, smul_comm (√(1 - β t))]
  -- This is the Gaussian Bayes update with prior `N(√(alphaBar β (t - 1)) • x₀,
  -- 1 - alphaBar β (t - 1))`, observation `N(√(1 - β t) • x, β t)` and marginal variance
  -- `1 - alphaBar β t`.
  rw [noiseKernel_apply (alphaBar β (t - 1)), noiseKernel_eq_gaussianKernel (1 - β t),
    sub_sub_cancel, compProd_gaussianKernel_eq_swap _ (sub_nonneg.2 hab₁) hβ₀ hw (sub_pos.2 hab),
    noiseKernel_apply, ← hm]
  congr 2
  ext1 y
  rw [Kernel.map_id_prod_const_apply _ _ (by fun_prop), Kernel.sectR_apply,
    postKernel_apply_eq_map, postMean_eq_add_smul_sub hβ₁ hab.ne, postVar_def]

end TauCeti.Probability
