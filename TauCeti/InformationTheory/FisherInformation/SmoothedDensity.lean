/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fisher information of a law smoothed by Gaussian noise

Let $`X` have law $`\mu_0` on {forward_lean}`EuclideanSpace ℝ ι`, of dimension $`n`, and let $`Z` be
a standard Gaussian vector independent of $`X`. For $`s \ne 0` the observation
$`Y = c \cdot X + s \cdot Z` has the positive smooth density $`p` =
{name}`TauCeti.Probability.smoothedDensity` applied to $`\mu_0`, $`c` and $`s`, whatever $`\mu_0`
is, so its location Fisher information $`J(p) = \int \|\nabla p\|^2 / p` is always meaningful. This
file computes it in the basic cases.

* The Fisher information of $`Y` is the second moment of its score
  $`\operatorname{noisyScore}(\mu_0, c, s) = \nabla \log p` under the law of $`Y`. For $`c = 1` that
  law is the convolution $`\mu_0 * N(0, s^2 \cdot 1)`, the heat flow of $`\mu_0` at time $`s^2`.
* For a point mass, $`Y` is Gaussian with covariance $`s^2 \cdot 1` and $`J(p) = n / s^2`. More
  generally, for $`X \sim N(m, S)` and $`c = 1`, $`Y \sim N(m, S + s^2 \cdot 1)` and
  $`J(p) = \operatorname{trace}((S + s^2 \cdot 1)^{-1})`.
* Scaling $`X` and the noise level $`s` together by $`a \ne 0` scales $`Y` by $`a`, which divides
  the Fisher information by $`a^2`.

## Main results

* {forward}`TauCeti.locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore` and
  {forward}`TauCeti.locationFisherInformation_smoothedDensity_eq_lintegral_conv`: the score form
  $`J(p) = E\|\nabla \log p(Y)\|^2`.
* {forward}`TauCeti.locationFisherInformation_smoothedDensity_dirac`: $`J(p) = n / s^2` for
  $`\mu_0 = \delta_{x_0}`.
* {forward}`TauCeti.locationFisherInformation_smoothedDensity_multivariateGaussian`:
  $`J(p) = \operatorname{trace}((S + s^2 \cdot 1)^{-1})` for $`\mu_0 = N(m, S)` and $`c = 1`.
* {forward}`TauCeti.locationFisherInformation_smoothedDensity_map_smul`: the Fisher information of
  $`c \cdot (a \cdot X) + (a \cdot s) \cdot Z` is $`a^{-2}` times that of $`c \cdot X + s \cdot Z`.

## References

* O. Rioul, _Information theoretic proofs of entropy power inequalities_, IEEE Trans. Inform.
  Theory *57* (2011), 33–55, arXiv:0704.1751v2, equations (13), (14) and (16), p. 8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}

/-- *The score form of the Fisher information of a noisy observation.* For a finite measure
{lean}`μ₀` and $`s \ne 0`, the Fisher information of the density of $`Y = c \cdot X + s \cdot Z` is
the second moment of the score $`\nabla \log p` under the law of $`Y`, the mixture of the Gaussian
laws $`N(c \cdot x, s^2 \cdot 1)` over $`x \sim \mu_0`. -/
theorem locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity μ₀ c s) =
      ∫⁻ y, ‖noisyScore μ₀ c s y‖ₑ ^ 2
        ∂μ₀.bind fun x ↦ multivariateGaussian (c • x) (s ^ 2 • 1) := by
  rw [bind_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    locationFisherInformation_eq_lintegral_gradient_log
      ((contDiff_smoothedDensity hs).differentiable (by simp))]
  simp only [noisyScore_apply]

/-- *The Fisher information along the heat flow, in score form.* For a finite measure {lean}`μ₀` and
$`s \ne 0`, the Fisher information of the density of $`X + s \cdot Z` is the second moment of its
score under the convolution $`\mu_0 * N(0, s^2 \cdot 1)`. -/
theorem locationFisherInformation_smoothedDensity_eq_lintegral_conv [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity μ₀ 1 s) =
      ∫⁻ y, ‖noisyScore μ₀ 1 s y‖ₑ ^ 2 ∂(μ₀ ∗ multivariateGaussian 0 (s ^ 2 • 1)) := by
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore hs,
    bind_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    conv_multivariateGaussian_eq_withDensity_smoothedDensity hs]

/-- *The Fisher information of a smoothed Gaussian law.* For $`X \sim N(m, S)` with {lean}`S`
positive semidefinite and $`s \ne 0`, the observation $`X + s \cdot Z` has law
$`N(m, S + s^2 \cdot 1)` and Fisher information $`\operatorname{trace}((S + s^2 \cdot 1)^{-1})`. -/
theorem locationFisherInformation_smoothedDensity_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (multivariateGaussian m S) 1 s) =
      ENNReal.ofReal (S + s ^ 2 • 1)⁻¹.trace := by
  set S' := S + s ^ 2 • 1
  have hS' : S'.PosDef := hS.posDef_add_smul_one (by positivity)
  set A := S'⁻¹
  have hA : A.transpose = A := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hS'.isHermitian.eq]
  -- The score `-A (Y - m)` of `Y ∼ N(m, S')` has law `N(0, A S' Aᵀ) = N(0, A)`.
  have hmap : (multivariateGaussian m S').map (fun x ↦ A.toEuclideanLin x + -A.toEuclideanLin m) =
      multivariateGaussian 0 A := by
    rw [map_affine_multivariateGaussian m hS'.posSemidef, add_neg_cancel, hA, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hS'.det_pos.ne'.isUnit, Matrix.mul_one]
  have hL : Measurable fun x ↦ A.toEuclideanLin x + -A.toEuclideanLin m :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.add_const _
  have hscore : ∫⁻ y, ‖A.toEuclideanLin (y - m)‖ₑ ^ 2 ∂multivariateGaussian m S' =
      ∫⁻ z, ENNReal.ofReal (‖z - 0‖ ^ 2) ∂multivariateGaussian 0 A := by
    rw [← hmap, lintegral_map (by fun_prop) hL]
    simp only [map_sub, sub_zero, ← sub_eq_add_neg, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_conv hs,
    multivariateGaussian_conv_multivariateGaussian _ _ hS
      (Matrix.PosSemidef.one.smul (sq_nonneg s)), add_zero]
  simp_rw [noisyScore_multivariateGaussian m hS hs, one_pow, one_smul, eNorm_neg]
  rw [hscore, lintegral_ofReal_norm_sub_sq_multivariateGaussian hS'.inv.posSemidef]

/-- *The Fisher information of a Gaussian observation of a point.* For $`\mu_0 = \delta_{x_0}` the
observation $`c \cdot x_0 + s \cdot Z` has law $`N(c \cdot x_0, s^2 \cdot 1)`, and its Fisher
information is $`n / s^2`, with $`n` the dimension. This is the case $`S = 0` of
{name}`TauCeti.locationFisherInformation_smoothedDensity_multivariateGaussian`. -/
theorem locationFisherInformation_smoothedDensity_dirac (x₀ : EuclideanSpace ℝ ι) (c : ℝ)
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (Measure.dirac x₀) c s) =
      ENNReal.ofReal (Fintype.card ι / s ^ 2) := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  -- The point mass `δ_{c • x₀}` observed at signal level `1` is the Gaussian `N(c • x₀, 0)`.
  have hdirac : Measure.dirac (c • x₀) = (Measure.dirac x₀).map (c • ·) :=
    (Measure.map_dirac' (by fun_prop) x₀).symm
  have hinv : (s ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (s ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hs2,
      one_smul])
  rw [← one_mul c, ← smoothedDensity_map_smul, ← hdirac, ← multivariateGaussian_zero_right,
    locationFisherInformation_smoothedDensity_multivariateGaussian _ Matrix.PosSemidef.zero hs,
    zero_add, hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, div_eq_inv_mul]

/-- *Scaling of the Fisher information of a noisy observation.* For $`a \ne 0` and $`s \ne 0`, the
observation $`c \cdot (a \cdot X) + (a \cdot s) \cdot Z` is {lean}`a` times
$`c \cdot X + s \cdot Z`, and its Fisher information is $`a^{-2}` times that of
$`c \cdot X + s \cdot Z`. No assumption on {lean}`μ₀` is needed. -/
theorem locationFisherInformation_smoothedDensity_map_smul (μ₀ : Measure (EuclideanSpace ℝ ι))
    {a : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (μ₀.map (a • ·)) c (a * s)) =
      ENNReal.ofReal (a ^ 2)⁻¹ * locationFisherInformation (smoothedDensity μ₀ c s) := by
  have h : smoothedDensity (μ₀.map (a • ·)) c (a * s) =
      fun y ↦ |a|⁻¹ ^ Fintype.card ι * smoothedDensity μ₀ c s (a⁻¹ • y) := by
    funext y
    rw [smoothedDensity_map_smul, mul_comm c a, smoothedDensity_mul_mul ha hs]
  rw [h, locationFisherInformation_const_mul (by positivity),
    locationFisherInformation_comp_smul _ a⁻¹, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace]
  congr 2
  simp only [inv_pow, inv_inv, abs_pow]
  field_simp

end TauCeti
