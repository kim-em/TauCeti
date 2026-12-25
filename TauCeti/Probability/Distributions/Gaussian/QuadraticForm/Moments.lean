/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Moments.Covariance.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean and variance of Gaussian quadratic forms

Let $`X` have the multivariate Gaussian law $`N(m, S)` on $`\mathbb{R}^k` with $`S` positive
semidefinite, and let $`\Theta` be a real matrix. The centred quadratic form
$`(X - m)^T \Theta (X - m)` has mean $`tr(\Theta S)` and, for symmetric $`\Theta`, variance
$`2 tr((\Theta S)^2)`.

The mean is the trace formula for the mean of a quadratic form of a square-integrable vector. The
variance comes from the law of the form: it is that of $`\sum_j \lambda_j Z_j^2` with $`Z_j`
independent standard normal variables and $`\lambda_j` the eigenvalues of
$`\sqrt{S} \Theta \sqrt{S}`, so the variance is
$`2 \sum_j \lambda_j^2 = 2 \operatorname{tr}((\sqrt{S} \Theta \sqrt{S})^2) = 2 \operatorname{tr}((\Theta S)^2)`.

## Main results

* {forward}`TauCeti.Probability.variance_inner_toEuclideanLin_stdGaussian`: the variance
  $`2 tr(B^2)` of the quadratic form of a symmetric matrix $`B` under the standard Gaussian law;
* {forward}`TauCeti.Probability.integral_inner_toEuclideanLin_sub_multivariateGaussian`: the mean
  $`tr(\Theta S)`;
* {forward}`TauCeti.Probability.variance_inner_toEuclideanLin_sub_multivariateGaussian`: the
  variance $`2 tr((\Theta S)^2)`.

## References

* C. Gaetan, X. Guyon, _Spatial Statistics and Modeling_, Springer, 2010, Proposition 5.1,
  p. 153.

The variance computation is adapted from B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS) ({url}`https://github.com/bjbraams/lean-MSSS`),
file MSSS/Geostatistics/VariogramEstimation.lean (the source's lemma on the variance of a weighted
sum of squares of independent standard Gaussians, the source's lemma on the trace of
$`\sqrt{S} \Theta \sqrt{S}` and of its square, the source's lemma on the moments of the Matheron
estimator under a Gaussian law).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The variance of the quadratic form {lean}`fun u ↦ ⟪u, B.toEuclideanLin u⟫` of a real symmetric
matrix {lean}`B` under the standard Gaussian law is $`2 tr(B^2)`. -/
theorem variance_inner_toEuclideanLin_stdGaussian {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    Var[fun u ↦ ⟪u, B.toEuclideanLin u⟫; stdGaussian (EuclideanSpace ℝ ι)] =
      2 * (B ^ 2).trace := by
  rw [← variance_id_map (by fun_prop), map_inner_toEuclideanLin_stdGaussian hB,
    variance_id_map (Measurable.aemeasurable (by fun_prop)),
    variance_sum_mul_sq_pi_gaussianReal, hB.trace_pow_eq_sum_eigenvalues_pow]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Under $`N(m, S)` with {lean}`S` positive semidefinite, the centred quadratic form
{lean}`fun x ↦ ⟪x - m, Θ.toEuclideanLin (x - m)⟫` of a real matrix {lean}`Θ` has mean
$`tr(\Theta S)`. -/
theorem integral_inner_toEuclideanLin_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (Θ : Matrix ι ι ℝ) :
    ∫ x, ⟪x - m, Θ.toEuclideanLin (x - m)⟫ ∂multivariateGaussian m S = (Θ * S).trace := by
  have h := integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id Θ
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS] at h
  rw [← h]
  simp only [real_inner_comm]

/-- Under $`N(m, S)` with {lean}`S` positive semidefinite, the centred quadratic form
{lean}`fun x ↦ ⟪x - m, Θ.toEuclideanLin (x - m)⟫` of a real symmetric matrix {lean}`Θ` has variance
$`2 tr((\Theta S)^2)`. -/
theorem variance_inner_toEuclideanLin_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S Θ : Matrix ι ι ℝ} (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) :
    Var[fun x ↦ ⟪x - m, Θ.toEuclideanLin (x - m)⟫; multivariateGaussian m S] =
      2 * ((Θ * S) ^ 2).trace := by
  have hB := Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ
  rw [← variance_id_map (by fun_prop), map_inner_toEuclideanLin_sub_multivariateGaussian m S hB,
    ← map_inner_toEuclideanLin_stdGaussian hB,
    variance_id_map (Measurable.aemeasurable (by fun_prop)),
    variance_inner_toEuclideanLin_stdGaussian hB, pow_two, pow_two,
    hS.trace_sqrt_mul_mul_sqrt_mul_self Θ, Matrix.mul_assoc]

end TauCeti.Probability
