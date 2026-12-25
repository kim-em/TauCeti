/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.OwensT
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import scripts.DocRoles

set_option doc.verso true

/-!
# Owen's T function and the standard Gaussian law

Write $`\varphi = \operatorname{gaussianPDFReal}(0, 1)` and
$`\Phi = \operatorname{cdf}(\operatorname{gaussianReal}(0, 1))` for the standard Gaussian density
and cumulative distribution function. This file proves the identities that tie Owen's T function
{name}`Real.owensT` to them:

* the derivative in the first argument,
  $`\partial T(h, a)/\partial h = -\varphi(h) \cdot (\Phi(a \cdot h) - 1 / 2)`;
* the special value $`T(h, 1) = \Phi(h) (1 - \Phi(h)) / 2`;
* the derivative $`2 \cdot \varphi(x) \cdot \Phi(\alpha \cdot x)` of
  $`x \mapsto \Phi(x) - 2 \cdot T(x, \alpha)`, with limits $`0` and $`1` at $`-\infty` and
  $`+\infty`;
* the Gaussian integral identity
  $`\int_{-\infty}^{x} 2 \cdot \varphi(t) \cdot \Phi(\alpha \cdot t) \, dt = \Phi(x) - 2 \cdot T(x, \alpha)`
  and the normalization $`\int 2 \cdot \varphi(t) \cdot \Phi(\alpha \cdot t) \, dt = 1`.

The function $`t \mapsto 2 \cdot \varphi(t) \cdot \Phi(\alpha \cdot t)` is the density of the
standard skew-normal law with shape $`\alpha`, so these identities say that
$`\Phi(x) - 2 \cdot T(x, \alpha)` is its cumulative distribution function.

## Main declarations

* {forward}`Real.hasDerivAt_owensT_left` — the derivative of Owen's T function in $`h`.
* {forward}`Real.owensT_one_right` — Owen's T function at $`a = 1`.
* {forward}`TauCeti.Probability.hasDerivAt_cdf_gaussianReal_sub_two_mul_owensT` and
  {forward}`TauCeti.Probability.tendsto_cdf_gaussianReal_sub_two_mul_owensT_atBot`,
  {forward}`TauCeti.Probability.tendsto_cdf_gaussianReal_sub_two_mul_owensT_atTop` — derivative and
  limits of $`\Phi(x) - 2 \cdot T(x, \alpha)`.
* {forward}`TauCeti.Probability.integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal` and
  {forward}`TauCeti.Probability.integral_two_mul_gaussianPDFReal_mul_cdf_gaussianReal` — the
  Gaussian integral identity and the normalization.

## References

* D. B. Owen, _Tables for computing bivariate normal probabilities_, Annals of Mathematical
  Statistics 27 (1956), 1075–1090.
* A. Azzalini and A. Capitanio, _The Skew-Normal and Related Families_, Cambridge University
  Press, 2014.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal

namespace Real

/-- The derivative of Owen's T function in its first argument is
$`-\varphi(h) \cdot (\Phi(a \cdot h) - 1 / 2)`, where $`\varphi` and $`\Phi` are the standard
Gaussian density and cdf. -/
theorem hasDerivAt_owensT_left (h a : ℝ) :
    HasDerivAt (fun h => owensT h a)
      (-(gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (a * h) - 1 / 2))) h := by
  -- The derivative of the integrand factors as `-2π * φ(h) * (h * φ(h * t))`.
  have hsplit (t : ℝ) : -h * rexp (-h ^ 2 * (1 + t ^ 2) / 2) =
      -(2 * π * gaussianPDFReal 0 1 h) * (h * gaussianPDFReal 0 1 (h * t)) := by
    rw [exp_neg_sq_mul_one_add_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  -- Substituting `s = h * t` leaves the Gaussian mass of `[0, a * h]`.
  have hmass : h * ∫ t in (0 : ℝ)..a, gaussianPDFReal 0 1 (h * t) =
      cdf (gaussianReal 0 1) (a * h) - 1 / 2 := by
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_comm h a,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        (integrable_gaussianPDFReal 0 1).intervalIntegrable,
      cdf_gaussianReal_zero_one 0]
    simp
  convert (hasDerivAt_intervalIntegral_owensT h a).const_mul (2 * π)⁻¹ using 1
  · funext x
    exact owensT_def x a
  · simp only [hsplit, intervalIntegral.integral_const_mul, hmass]
    field_simp

/-- At $`a = 1`, Owen's T function is $`\Phi(h) (1 - \Phi(h)) / 2`, where $`\Phi` is the standard
Gaussian cdf. -/
@[simp]
theorem owensT_one_right (h : ℝ) :
    owensT h 1 = cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) h) / 2 := by
  -- Both sides have derivative `-φ(h) (Φ(h) - 1/2)` and agree at `h = 0`.
  have hD (x : ℝ) : HasDerivAt (fun x =>
      owensT x 1 - cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) x) / 2) 0 x := by
    have hΦ := hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    convert (hasDerivAt_owensT_left x 1).sub ((hΦ.mul (hΦ.const_sub 1)).div_const 2) using 1
    rw [one_mul]
    ring
  have h0 := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) h 0
  rw [owensT_zero_left, arctan_one, cdf_gaussianReal_self 0 one_ne_zero] at h0
  have hπ : π ≠ 0 := pi_ne_zero
  rw [← sub_eq_zero, h0]
  field_simp
  norm_num

end Real

namespace TauCeti.Probability

/-- The function $`x \mapsto \Phi(x) - 2 \cdot T(x, \alpha)` has derivative
$`2 \cdot \varphi(x) \cdot \Phi(\alpha \cdot x)`, the standard skew-normal density with shape
{lean}`α`. -/
theorem hasDerivAt_cdf_gaussianReal_sub_two_mul_owensT (α x : ℝ) :
    HasDerivAt (fun x => cdf (gaussianReal 0 1) x - 2 * Real.owensT x α)
      (2 * gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) (α * x)) x := by
  convert (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub
    ((Real.hasDerivAt_owensT_left x α).const_mul 2) using 1
  ring

/-- $`\Phi(x) - 2 \cdot T(x, \alpha)` tends to $`0` as $`x \to -\infty`. -/
theorem tendsto_cdf_gaussianReal_sub_two_mul_owensT_atBot (α : ℝ) :
    Tendsto (fun x => cdf (gaussianReal 0 1) x - 2 * Real.owensT x α) atBot (𝓝 0) := by
  simpa using (tendsto_cdf_atBot (gaussianReal 0 1)).sub ((Real.tendsto_owensT_atBot α).const_mul 2)

/-- $`\Phi(x) - 2 \cdot T(x, \alpha)` tends to $`1` as $`x \to \infty`. -/
theorem tendsto_cdf_gaussianReal_sub_two_mul_owensT_atTop (α : ℝ) :
    Tendsto (fun x => cdf (gaussianReal 0 1) x - 2 * Real.owensT x α) atTop (𝓝 1) := by
  simpa using (tendsto_cdf_atTop (gaussianReal 0 1)).sub ((Real.tendsto_owensT_atTop α).const_mul 2)

/-- The standard skew-normal density $`t \mapsto 2 \cdot \varphi(t) \cdot \Phi(\alpha \cdot t)` is
integrable. -/
theorem integrable_two_mul_gaussianPDFReal_mul_cdf_gaussianReal (α : ℝ) :
    Integrable fun t => 2 * gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (α * t) := by
  refine ((integrable_gaussianPDFReal 0 1).const_mul 2).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((measurable_const.mul (measurable_gaussianPDFReal 0 1)).mul
      ((monotone_cdf _).measurable.comp (measurable_const_mul α))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by
      have := gaussianPDFReal_nonneg 0 1 t
      have := cdf_nonneg (gaussianReal 0 1) (α * t)
      positivity)]
    have := gaussianPDFReal_nonneg 0 1 t
    exact mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)

/-- *The skew-normal cdf through Owen's T function.* The standard skew-normal density with shape
{lean}`α` integrates over $`(-\infty, x]` to $`\Phi(x) - 2 \cdot T(x, \alpha)`. -/
theorem integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal (α x : ℝ) :
    ∫ t in Iic x, 2 * gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (α * t) =
      cdf (gaussianReal 0 1) x - 2 * Real.owensT x α := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_cdf_gaussianReal_sub_two_mul_owensT α t)
    (integrable_two_mul_gaussianPDFReal_mul_cdf_gaussianReal α).integrableOn
    (tendsto_cdf_gaussianReal_sub_two_mul_owensT_atBot α), sub_zero]

/-- The standard skew-normal density with shape {lean}`α` has total integral $`1`. -/
theorem integral_two_mul_gaussianPDFReal_mul_cdf_gaussianReal (α : ℝ) :
    ∫ t, 2 * gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (α * t) = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_cdf_gaussianReal_sub_two_mul_owensT α)
    (integrable_two_mul_gaussianPDFReal_mul_cdf_gaussianReal α)
    (tendsto_cdf_gaussianReal_sub_two_mul_owensT_atBot α)
    (tendsto_cdf_gaussianReal_sub_two_mul_owensT_atTop α), sub_zero]

end TauCeti.Probability
