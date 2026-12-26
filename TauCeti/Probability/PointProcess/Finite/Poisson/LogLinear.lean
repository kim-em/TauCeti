/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

import TauCeti.Analysis.Analytic.ExponentialIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The log-linear Poisson likelihood

For a covariate $`C : S \to E` with values in a real inner product space, the log-linear intensity
$`\lambda_\theta(u) = e^{\langle \theta, C(u) \rangle}` defines a Poisson law on a window $`W` with
density $`\operatorname{poissonConfigDensity}(\mu, W, \lambda_\theta)` against the Poisson law of
intensity $`\mu` on $`W`. Its logarithm is the log-likelihood
$`\ell(\theta) = \sum_{u \in x} \langle \theta, C(u) \rangle - \int_W e^{\langle \theta, C(u) \rangle} \, d\mu + \mu(W)`.
For a covariate that is a.e. bounded on a window of finite measure, the log-likelihood is concave,
its gradient is the score
$`\sum_{u \in x} C(u) - \int_W e^{\langle \theta, C(u) \rangle} C(u) \, d\mu`, and the derivative of
the score is minus the Fisher information
$`\int_W e^{\langle \theta, C(u) \rangle} C(u) C(u)^\top \, d\mu`.

## Main definitions

* {forward}`TauCeti.logLinearLogLik` of $`\mu`, $`W`, $`C`, $`x`, $`\theta`: the log-likelihood
  $`\mathcal{l}(\theta)`.
* {forward}`TauCeti.logLinearScore` of $`\mu`, $`W`, $`C`, $`x`, $`\theta`: the score.
* {forward}`TauCeti.logLinearFisher` of $`\mu`, $`W`, $`C`, $`\theta`: the Fisher information, as a
  continuous linear operator.

## Main statements

* {forward}`TauCeti.logLinearFisher_apply`: for a bounded covariate on a window of finite measure,
  the Fisher information applied to $`v` is
  $`\int_W e^{\langle \theta, C(u) \rangle} \langle C(u), v \rangle C(u) \, d\mu`.
* {forward}`TauCeti.poissonConfigDensity_logLinear`:
  $`\operatorname{poissonConfigDensity}(\mu, W, \lambda_\theta, x) = e^{\ell(\theta)}`.
* {forward}`TauCeti.concaveOn_logLinearLogLik`: the log-likelihood is concave in $`\theta`.
* {forward}`TauCeti.hasGradientAt_logLinearLogLik`: the gradient of the log-likelihood is the score
  and the derivative of the score is minus the Fisher information.

## References

* M. N. M. van Lieshout, _Theory of Spatial Statistics_, CRC Press, 2019, §4.8, (4.10), p. 113.
* J. Møller and R. P. Waagepetersen, _Modern statistics for spatial point processes_,
  Scand. J. Statist. 34 (2007), (42), p. 664.

The log-likelihood and its concavity follow the file MSSS/GibbsPointProcesses/PoissonLikelihood.lean
(MSSS.logLinearLogLik and its concavity lemma) in B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS),
{url}`https://github.com/bjbraams/lean-MSSS`.
-/

public section

noncomputable section

open MeasureTheory Real Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Poisson log-likelihood
$`\sum_{u \in x} \langle \theta, C(u) \rangle - \int_W e^{\langle \theta, C(u) \rangle} \, d\mu + \mu(W)`
of the log-linear intensity $`u \mapsto e^{\langle \theta, C(u) \rangle}` against the Poisson law of
intensity {lean}`μ` on {lean}`W`. The integral is the Bochner integral, so it is $`0` where
$`u \mapsto e^{\langle \theta, C(u) \rangle}` is not integrable on {lean}`W`, and $`\mu(W)` is $`0`
when $`\mu(W) = \infty`. -/
def logLinearLogLik (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) : ℝ :=
  ∑ u ∈ x, ⟪θ, C u⟫ - ∫ u in W, exp ⟪θ, C u⟫ ∂μ + (μ W).toReal

theorem logLinearLogLik_def (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) :
    logLinearLogLik μ W C x θ = ∑ u ∈ x, ⟪θ, C u⟫ - ∫ u in W, exp ⟪θ, C u⟫ ∂μ + (μ W).toReal :=
  (rfl)

/-- The log-likelihood vanishes at the zero parameter, where the intensity is {lean}`μ` itself. -/
@[simp] theorem logLinearLogLik_zero (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) :
    logLinearLogLik μ W C x 0 = 0 := by
  simp [logLinearLogLik_def, measureReal_def]

/-- The score $`\sum_{u \in x} C(u) - \int_W e^{\langle \theta, C(u) \rangle} C(u) \, d\mu` of the
log-linear Poisson model. -/
def logLinearScore (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) : E :=
  ∑ u ∈ x, C u - ∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ

theorem logLinearScore_def (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) :
    logLinearScore μ W C x θ = ∑ u ∈ x, C u - ∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ :=
  (rfl)

/-- The Fisher information $`\int_W e^{\langle \theta, C(u) \rangle} C(u) C(u)^\top \, d\mu` of the
log-linear Poisson model, as the operator
$`v \mapsto \int_W e^{\langle \theta, C(u) \rangle} \langle C(u), v \rangle C(u) \, d\mu`. -/
def logLinearFisher (μ : Measure S) (W : Set S) (C : S → E) (θ : E) : E →L[ℝ] E :=
  ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (C u) ∂μ

theorem logLinearFisher_def (μ : Measure S) (W : Set S) (C : S → E) (θ : E) :
    logLinearFisher μ W C θ = ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (C u) ∂μ :=
  (rfl)

variable {W : Set S} {C : S → E} {K : ℝ}

/-- Applied to a vector {lean}`v`, the Fisher information of a covariate that is a.e. bounded on a
window of finite measure is
$`\int_W e^{\langle \theta, C(u) \rangle} \langle C(u), v \rangle C(u) \, d\mu`. -/
theorem logLinearFisher_apply (μ : Measure S) (hW : μ W ≠ ∞)
    (hC : AEStronglyMeasurable C (μ.restrict W)) (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (θ v : E) :
    logLinearFisher μ W C θ v = ∫ u in W, (exp ⟪θ, C u⟫ * ⟪C u, v⟫) • C u ∂μ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hF : Integrable (fun u ↦ (innerSL ℝ (C u)).smulRight (C u)) (μ.restrict W) := by
    refine .of_bound ((StrongDual.smulRightL ℝ E E).aestronglyMeasurable_comp₂
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hC) hC) (K * K) ?_
    filter_upwards [hK] with u hu
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_mul hu hu (norm_nonneg _) ((norm_nonneg _).trans hu)
  rw [logLinearFisher_def,
    ContinuousLinearMap.integral_apply (integrable_exp_inner_smul hC hK hF θ)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [smul_smul]

/-- *The log-linear Poisson likelihood.* If the intensity
$`u \mapsto e^{\langle \theta, C(u) \rangle}` is integrable on {lean}`W`, the density of the Poisson
law with intensity $`e^{\langle \theta, C(u) \rangle} \, \mu` on {lean}`W` against the Poisson law
with intensity {lean}`μ` on {lean}`W` is $`e^{\mathcal{l}(\theta)}`, with
$`\mathcal{l} = \operatorname{logLinearLogLik}(\mu, W, C, x)`. This holds also when
$`\mu(W) = \infty`, where both sides read $`\mu(W)` as $`0`. -/
theorem poissonConfigDensity_logLinear (μ : Measure S) {θ : E}
    (hi : Integrable (fun u ↦ exp ⟪θ, C u⟫) (μ.restrict W)) (x : Finset S) :
    poissonConfigDensity μ W (fun u ↦ (exp ⟪θ, C u⟫).toNNReal) x =
      ENNReal.ofReal (exp (logLinearLogLik μ W C x θ)) := by
  have hlin : ∫⁻ u in W, ((exp ⟪θ, C u⟫).toNNReal : ℝ≥0∞) ∂μ =
      ENNReal.ofReal (∫ u in W, exp ⟪θ, C u⟫ ∂μ) := by
    simp_rw [ENNReal.ofNNReal_toNNReal]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le)).symm
  have hI : 0 ≤ ∫ u in W, exp ⟪θ, C u⟫ ∂μ := integral_nonneg fun _ ↦ (exp_pos _).le
  -- the real identity behind the density
  have hreal : exp ((μ W).toReal - ∫ u in W, exp ⟪θ, C u⟫ ∂μ) * ∏ u ∈ x, exp ⟪θ, C u⟫ =
      exp (logLinearLogLik μ W C x θ) := by
    rw [← exp_sum, ← exp_add, logLinearLogLik_def]
    congr 1
    ring
  rw [poissonConfigDensity_def, hlin, ENNReal.ofReal_exp_mul_expNeg _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hI, ← hreal, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le]
  simp_rw [ENNReal.ofNNReal_toNNReal]

/-- *Concavity of the log-linear Poisson log-likelihood.* For a covariate that is a.e. bounded on
{lean}`W`, $`\theta \mapsto \mathcal{l}(\theta)` is concave. When $`\mu(W) = \infty` the intensity
is nowhere integrable on {lean}`W` and $`\mathcal{l}` is linear. -/
theorem concaveOn_logLinearLogLik (μ : Measure S) (hC : AEStronglyMeasurable C (μ.restrict W))
    (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (x : Finset S) :
    ConcaveOn ℝ univ (logLinearLogLik μ W C x) := by
  have hZ : ConvexOn ℝ univ fun θ ↦ ∫ u in W, exp ⟪θ, C u⟫ ∂μ := by
    by_cases hW : μ W = ∞
    · -- On a window of infinite measure the intensity is nowhere integrable.
      simpa only [setIntegral_exp_inner_eq_zero_of_measure_eq_top hK hW] using
        convexOn_const (0 : ℝ) convex_univ
    · have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
      refine integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ fun u ↦ ?_)
        fun θ _ ↦ integrable_exp_inner hC hK θ
      exact convexOn_exp.comp_linearMap ((innerₛₗ ℝ).flip (C u))
  have hlin : ConcaveOn ℝ univ fun θ ↦ ∑ u ∈ x, ⟪θ, C u⟫ + (μ W).toReal := by
    refine (((innerₛₗ ℝ (∑ u ∈ x, C u)).concaveOn convex_univ).add_const (μ W).toReal).congr ?_
    intro θ _
    simp [real_inner_comm]
  exact (hlin.sub hZ).congr fun θ _ ↦ by simp only [Pi.sub_apply, logLinearLogLik_def]; ring

/-- *Score and Fisher information.* For a covariate that is a.e. bounded on a window of finite
measure, the gradient of the log-likelihood $`\mathcal{l}` is the score, and the derivative of the
score is minus the Fisher information. -/
theorem hasGradientAt_logLinearLogLik [CompleteSpace E] (μ : Measure S) (hW : μ W ≠ ∞)
    (hC : AEStronglyMeasurable C (μ.restrict W)) (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K)
    (x : Finset S) (θ : E) :
    HasGradientAt (logLinearLogLik μ W C x) (logLinearScore μ W C x θ) θ ∧
      HasFDerivAt (logLinearScore μ W C x) (-logLinearFisher μ W C θ) θ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hCi : Integrable C (μ.restrict W) := .of_bound hC K hK
  have hZ := hasFDerivAt_integral_exp_inner_smul hC hK (integrable_const (1 : ℝ)) θ
  have hS := hasFDerivAt_integral_exp_inner_smul hC hK hCi θ
  refine ⟨hasGradientAt_iff_hasFDerivAt.2 ?_, ?_⟩
  · have hlin : HasFDerivAt (fun ζ : E ↦ ∑ u ∈ x, ⟪ζ, C u⟫)
        (innerSL ℝ (∑ u ∈ x, C u)) θ :=
      (innerSL ℝ (∑ u ∈ x, C u)).hasFDerivAt.congr_of_eventuallyEq <| .of_forall fun ζ ↦ by
        simp [real_inner_comm]
    have hD : ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (1 : ℝ) ∂μ =
        innerSL ℝ (∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ) := by
      rw [← (innerSL ℝ).integral_comp_comm (integrable_exp_inner_smul hC hK hCi θ)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ext w
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one,
        innerSL_apply_apply]
      -- The right side is `⟪e^{⟪θ, C u⟫} • C u, w⟫`; `innerSL_apply_apply` does not fire there
      -- because the `ℝ`-module structure on `ℝ` comes from a different instance path.
      exact (real_inner_smul_left _ _ _).symm
    have hZ' : HasFDerivAt (fun ζ ↦ ∫ u in W, exp ⟪ζ, C u⟫ ∂μ)
        (innerSL ℝ (∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ)) θ := by
      simpa only [smul_eq_mul, mul_one, hD] using hZ
    have h := (hlin.sub hZ').add_const (μ W).toReal
    rw [← map_sub] at h
    refine (h.congr_of_eventuallyEq (.of_forall (logLinearLogLik_def μ W C x))).congr_fderiv ?_
    ext w
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, logLinearScore_def]
  · have h := (hasFDerivAt_const (∑ u ∈ x, C u) θ).sub hS
    rw [zero_sub, ← logLinearFisher_def] at h
    exact h.congr_of_eventuallyEq (.of_forall (logLinearScore_def μ W C x))

end TauCeti
