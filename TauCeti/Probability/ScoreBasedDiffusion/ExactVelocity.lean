/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser.Basic

import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact velocity of a Gaussian interpolant

Let $`X` have law $`\mu_1` on {forward_lean}`EuclideanSpace ℝ ι`, let $`Z` be an independent
standard Gaussian vector and let $`\alpha \beta : \mathbb{R} \to \mathbb{R}` be a schedule, so that
at time $`t` the data are observed as $`\alpha t \cdot X + \beta t \cdot Z`. The _exact velocity_ of
this interpolant at time $`t` is the field

  $`u_t(x) = (\beta' / \beta) x + (\alpha' - \alpha \beta' / \beta) D_t(x)`,

with all coefficients at $`t` and $`D_t = \operatorname{denoiser}(\mu_1, \alpha(t), \beta(t))` the
posterior mean of $`X` given the observation $`x`. This denoiser form stays finite at
$`\alpha t = 0`, where the score form of the same field would divide by $`\alpha t`. The derivatives
are Mathlib's {name}`deriv`, so no differentiability of the schedule is assumed, and $`\beta t = 0`
gives the totalized value $`0` of $`\beta' / \beta`.

For a finite data measure the derivative of the denoiser is $`(\alpha / \beta^2)` times the
posterior covariance, a positive operator bounded by $`R^2` when the data lie in the ball of radius
$`R`. Hence the derivative of $`u_t` is a symmetric operator whose quadratic form on unit vectors
lies between $`\beta' / \beta` and $`\beta' / \beta + \kappa R^2`, with
$`\kappa = (\alpha' - \alpha \beta' / \beta) \alpha / \beta^2`, and $`u_t` is Lipschitz with
constant $`\max |\beta' / \beta| |\beta' / \beta + \kappa R^2|`, whatever the sign of $`\kappa`. A
measure of infinite mass in the ball has zero smoothed density, and its totalized denoiser vanishes.

## Main definitions

* {forward}`TauCeti.Probability.exactVelocity` applied to $`\mu_1, \alpha, \beta, t, x`: the exact
  velocity $`u_t(x)`.

## Main results

* {forward}`TauCeti.Probability.exactVelocity_dirac`: for a point mass $`\delta_{x_0}` and
  $`\beta t \ne 0`, the exact velocity is
  $`(\beta' / \beta) x + (\alpha' - \alpha \beta' / \beta) x_0`.
* {forward}`TauCeti.Probability.hasFDerivAt_exactVelocity`: for a finite data measure, the
  derivative of the exact velocity is
  $`(\beta' / \beta) \cdot 1 + ((\alpha' - \alpha \beta' / \beta) \alpha / \beta^2) \cdot \Sigma`,
  with $`\Sigma` the posterior covariance.
* {forward}`TauCeti.Probability.lipschitzWith_exactVelocity`: for data in the ball of radius $`R`,
  the exact velocity at time $`t` is Lipschitz with constant
  $`\max |\beta' / \beta| |\beta' / \beta + (\alpha' - \alpha \beta' / \beta) \alpha R^2 / \beta^2|`.

## References

* M. S. Albergo and E. Vanden-Eijnden, _Building normalizing flows with stochastic interpolants_,
  ICLR (2023), for the velocity of an interpolant.
* J. Benton, G. Deligiannidis and A. Doucet, _Error bounds for flow matching methods_, Trans.
  Mach. Learn. Res. (2024), arXiv:2305.16860, Theorem 2, for Lipschitz bounds on interpolant
  velocities under a regularity assumption; the constant for data in a ball is derived here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *exact velocity* at time {lean}`t` of the interpolant $`\alpha t \cdot X + \beta t \cdot Z`
of a data point $`X \sim \mu_1` and an independent standard Gaussian vector $`Z`, in denoiser form:
$`(\beta' / \beta) x + (\alpha' - \alpha \beta' / \beta) D(x)` at {lean}`t`, with
$`D = \operatorname{denoiser}(\mu_1, \alpha(t), \beta(t))`. The derivatives are Mathlib's
{name}`deriv`, with value $`0` where {lean}`α` or {lean}`β` is not differentiable, and
$`\beta' / \beta = 0` where {lean}`β t = 0`. -/
def exactVelocity (μ₁ : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • denoiser μ₁ (α t) (β t) x

/-- The defining formula of the exact velocity. -/
theorem exactVelocity_def (μ₁ : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    exactVelocity μ₁ α β t x =
      (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • denoiser μ₁ (α t) (β t) x :=
  (rfl)

variable {μ₁ : Measure (EuclideanSpace ℝ ι)}

/-- For a point mass $`\delta_{x_0}` and {lean}`β t ≠ 0` the denoiser is {lean}`x₀`, and the exact
velocity is the affine field $`(\beta' / \beta) x + (\alpha' - \alpha \beta' / \beta) x_0`. -/
@[simp]
theorem exactVelocity_dirac (x₀ : EuclideanSpace ℝ ι) {α β : ℝ → ℝ} {t : ℝ} (hβt : β t ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    exactVelocity (Measure.dirac x₀) α β t x =
      (deriv β t / β t) • x + (deriv α t - α t * deriv β t / β t) • x₀ := by
  rw [exactVelocity_def, denoiser_dirac x₀ hβt]

/-- *The derivative of the exact velocity.* For a finite data measure {lean}`μ₁`, the exact velocity
at time {lean}`t` has at every {lean}`x` the derivative
$`(\beta' / \beta) \cdot 1 + ((\alpha' - \alpha \beta' / \beta) \alpha / \beta^2) \cdot \Sigma(x)`,
with $`\Sigma = \operatorname{posteriorCov}(\mu_1, \alpha(t), \beta(t))`. At {lean}`β t = 0` both
coefficients vanish by the totalized division, and so does the derivative of the totalized field. -/
theorem hasFDerivAt_exactVelocity [IsFiniteMeasure μ₁] (α β : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (exactVelocity μ₁ α β t)
      ((deriv β t / β t) • ContinuousLinearMap.id ℝ _ +
        ((deriv α t - α t * deriv β t / β t) * α t / β t ^ 2) • posteriorCov μ₁ (α t) (β t) x)
      x := by
  have h := ((hasFDerivAt_id x).const_smul (deriv β t / β t)).add
    ((hasFDerivAt_denoiser (μ₀ := μ₁) (α t) (β t) x).const_smul
      (deriv α t - α t * deriv β t / β t))
  rw [funext (exactVelocity_def μ₁ α β t)]
  refine h.congr_fderiv ?_
  rw [smul_smul]
  simp only [mul_div_assoc]

/-- *The exact velocity is Lipschitz for data in a ball.* If $`\|x\| \le R` for {lean}`μ₁`-almost
every {lean}`x`, then at every time {lean}`t` the exact velocity is Lipschitz with constant
$`\max |\beta' / \beta| |\beta' / \beta + (\alpha' - \alpha \beta' / \beta) \alpha R^2 / \beta^2|`,
all at {lean}`t`. No differentiability of {lean}`α` or {lean}`β` and no sign of {lean}`β t` is
assumed; at {lean}`β t = 0` the totalized field is constant. -/
theorem lipschitzWith_exactVelocity {R : ℝ} (hR : ∀ᵐ x ∂μ₁, ‖x‖ ≤ R) (α β : ℝ → ℝ) {t : ℝ} :
    LipschitzWith
      (max |deriv β t / β t|
        |deriv β t / β t + (deriv α t - α t * deriv β t / β t) * α t * R ^ 2 / β t ^ 2|).toNNReal
      (exactVelocity μ₁ α β t) := by
  set a := deriv β t / β t
  set k := (deriv α t - α t * deriv β t / β t) * α t / β t ^ 2
  have hD (x : EuclideanSpace ℝ ι) : HasFDerivAt (exactVelocity μ₁ α β t)
      (a • ContinuousLinearMap.id ℝ _ + k • posteriorCov μ₁ (α t) (β t) x) x := by
    by_cases hμ : IsFiniteMeasure μ₁
    · exact hasFDerivAt_exactVelocity α β t x
    -- A measure of infinite mass in a ball has zero smoothed density: the denoiser vanishes.
    have h0 := smoothedDensity_eq_zero_of_not_isFiniteMeasure (c := α t) (s := β t) hR hμ
    have hv : exactVelocity μ₁ α β t = fun x ↦ a • x := funext fun x ↦ by
      simp [exactVelocity_def, denoiser_eq_zero_of_smoothedDensity_eq_zero (h0 x), a]
    rw [hv, posteriorCov_eq_zero_of_smoothedDensity_eq_zero (h0 x)]
    exact ((hasFDerivAt_id x).const_smul a).congr_fderiv (by ext; simp)
  have hK : 0 ≤ max |a| |a + (deriv α t - α t * deriv β t / β t) * α t * R ^ 2 / β t ^ 2| :=
    le_max_of_le_left (abs_nonneg a)
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hD x).differentiableAt) fun x ↦ ?_
  rw [Real.le_toNNReal_iff_coe_le hK, coe_nnNorm, (hD x).fderiv]
  have hsymm : (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) +
      k • posteriorCov μ₁ (α t) (β t) x).IsSymmetric := by
    rw [← ContinuousLinearMap.one_def]
    exact (((IsSelfAdjoint.all a).smul (IsSelfAdjoint.one _)).add
      ((IsSelfAdjoint.all k).smul (isPositive_posteriorCov μ₁ (α t) (β t) x).isSelfAdjoint)
      ).isSymmetric
  refine norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le _ hsymm hK fun w hw ↦ ?_
  have hq₀ := (isPositive_posteriorCov μ₁ (α t) (β t) x).inner_nonneg_left w
  have hq := inner_posteriorCov_le_of_ae_norm_le (c := α t) (s := β t) hR x w
  rw [hw, one_pow, mul_one] at hq
  have hM : (deriv α t - α t * deriv β t / β t) * α t * R ^ 2 / β t ^ 2 = k * R ^ 2 := by
    simp only [k]
    ring
  rw [hM]
  simp only [RCLike.re_to_real, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
  -- The quadratic form `a + k q`, `0 ≤ q ≤ R²`, lies between `a` and `a + k R²`.
  rcases le_total 0 k with hk | hk
  · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  · rw [max_comm]
    exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)

end TauCeti.Probability
