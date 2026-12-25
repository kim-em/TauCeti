/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian sampling from a precision matrix

{forward}`ProbabilityTheory.HasLaw.add_inv_transpose_multivariateGaussian` shows that if $`Z` is
standard multivariate Gaussian and $`Q = L \cdot L^T`, then $`\mu + L^{-T} Z` has mean $`\mu` and
covariance $`Q^{-1}`.
{forward}`ProbabilityTheory.HasLaw.add_inv_transpose_cholesky_multivariateGaussian` specializes this
to the lower Cholesky factor of a positive-definite precision matrix. In Gaussian Markov random
field sampling, one can solve a triangular system with this factor without forming $`Q^{-1}`.

## References

* H. Rue and L. Held, _Gaussian Markov Random Fields: Theory and Applications_,
  Chapman & Hall/CRC, 2005, Algorithm 2.4 and the covariance calculation on p. 34.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-- If {lean}`Z` is standard multivariate Gaussian and $`L \cdot L^T = Q`, applying the inverse
transpose of {lean}`L` and adding {lean}`μ` gives the multivariate Gaussian law with mean {lean}`μ`
and covariance $`Q^{-1}`. No invertibility hypothesis is required for the identity with the matrix
nonsingular inverse. -/
theorem HasLaw.add_inv_transpose_multivariateGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    {L Q : Matrix ι ι ℝ} (hL : L * Lᵀ = Q) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ μ + (Lᵀ⁻¹).toEuclideanLin (Z ω)) (multivariateGaussian μ Q⁻¹) P := by
  have hcov : Lᵀ⁻¹ * (Lᵀ⁻¹)ᵀ = Q⁻¹ := by
    rw [← hL, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hZ' : HasLaw Z (multivariateGaussian 0 1) P := by
    rwa [multivariateGaussian_zero_one]
  simpa only [map_zero, zero_add, add_zero, Matrix.mul_one, hcov, add_comm] using
    hZ'.affine_multivariateGaussian Matrix.PosSemidef.one (Lᵀ⁻¹) μ

/-- For a positive-definite precision matrix {lean}`Q`, applying the inverse transpose of its lower
Cholesky factor to a standard multivariate Gaussian {lean}`Z` and adding {lean}`μ` gives the law
{lean}`multivariateGaussian μ Q.val⁻¹` (Rue–Held, Algorithm 2.4). -/
theorem HasLaw.add_inv_transpose_cholesky_multivariateGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (Q : TauCeti.PosDefMatrix n)
    (μ : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ μ + ((TauCeti.cholesky Q).valᵀ⁻¹).toEuclideanLin (Z ω))
      (multivariateGaussian μ Q.val⁻¹) P :=
  hZ.add_inv_transpose_multivariateGaussian (TauCeti.cholesky_mul_transpose Q) μ

end ProbabilityTheory
