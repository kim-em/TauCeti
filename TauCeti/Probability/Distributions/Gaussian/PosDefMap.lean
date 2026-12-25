/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Probability.HasLaw
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard positive matrix between Gaussian laws

A Gaussian law of positive-definite covariance $`S` and a Gaussian law of positive-semidefinite
covariance $`T` are tied together by an affine map whose linear part is the unique nonnegative
matrix $`A` solving $`A \cdot S \cdot A = T` for the two covariance matrices. That matrix is
$`\operatorname{geometricMean}(S^{-1r}, T)`, the geometric mean of the inverse of $`S` and of $`T`;
it is Hermitian, so it also solves the congruence $`A \cdot S \cdot A^T = T` by
{name}`Matrix.PosDef.mul_mul_conjTranspose_geometricMean`, and the covariance of the image law is
therefore the target covariance. The matrix itself is written out through square roots by
{name}`Matrix.PosDef.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt`.

For two nondegenerate Gaussian laws this is the standard positive matrix formula for the Brenier
map between them.

## Main results

* {forward}`TauCeti.Probability.affineGeometricMean`,
  {forward}`TauCeti.Probability.affineGeometricMean_apply_m₁`,
  {forward}`TauCeti.Probability.affineGeometricMean_sub` and
  {forward}`TauCeti.Probability.measurable_affineGeometricMean`: the affine map in question, the
  mean it sends $`m_1` to, its action on the difference $`x - m_1`, and its measurability.
* {forward}`TauCeti.Probability.map_affineGeometricMean_multivariateGaussian`: that affine map sends
  the Gaussian law of mean $`m_1` and covariance $`S` to the Gaussian law of mean $`m_2` and
  covariance $`T`.
* {forward}`TauCeti.Probability.map_geometricMean_multivariateGaussian`: the linear version, between
  centred laws.
* {forward}`TauCeti.Probability.hasLaw_affineGeometricMean_multivariateGaussian`: the same statement
  for the law of a random variable.

## References

* M. L. Eaton, _Multivariate Statistics: A Vector Space Approach_.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Ring
open scoped MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The affine map between two Gaussian laws.* This is the affine map whose linear part is the
positive matrix {lean}`geometricMean S⁻¹ʳ T`, and which sends the mean {lean}`m₁` to the mean
{lean}`m₂`. For a positive-definite {lean}`S` and a positive-semidefinite {lean}`T` that linear part
is the unique nonnegative matrix $`A` solving $`A \cdot S \cdot A = T`; the definition itself needs
no positivity hypothesis. -/
def affineGeometricMean (S T : Matrix ι ι ℝ) (m₁ m₂ : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (geometricMean S⁻¹ʳ T).toEuclideanLin x + (m₂ - (geometricMean S⁻¹ʳ T).toEuclideanLin m₁)

/-- *The map sends the source mean to the target mean.* For any covariances {lean}`S` and {lean}`T`,
{lean}`affineGeometricMean S T m₁ m₂ m₁` is {lean}`m₂`. -/
@[simp]
theorem affineGeometricMean_apply_m₁ (S T : Matrix ι ι ℝ) (m₁ m₂ : EuclideanSpace ℝ ι) :
    affineGeometricMean S T m₁ m₂ m₁ = m₂ := by
  simp only [affineGeometricMean]
  rw [add_comm, sub_add_cancel]

/-- *The action on the difference from the source mean.* The linear part
{lean}`geometricMean S⁻¹ʳ T` acts on the difference $`x - m_1`, and the result is translated by
{lean}`m₂`. -/
@[simp]
theorem affineGeometricMean_sub (S T : Matrix ι ι ℝ) (m₁ m₂ x : EuclideanSpace ℝ ι) :
    affineGeometricMean S T m₁ m₂ x
      = (geometricMean S⁻¹ʳ T).toEuclideanLin (x - m₁) + m₂ := by
  have hA : (geometricMean S⁻¹ʳ T).toEuclideanLin (x - m₁)
      = (geometricMean S⁻¹ʳ T).toEuclideanLin x
        - (geometricMean S⁻¹ʳ T).toEuclideanLin m₁ := map_sub _ _ _
  simp only [affineGeometricMean]
  rw [hA]
  abel

/-- The affine map between two Gaussian laws is continuous, hence measurable. -/
@[fun_prop]
theorem measurable_affineGeometricMean (S T : Matrix ι ι ℝ) (m₁ m₂ : EuclideanSpace ℝ ι) :
    Measurable (affineGeometricMean S T m₁ m₂) := by
  unfold affineGeometricMean
  fun_prop

/-- *The standard positive matrix between two Gaussians.* For a positive-definite {lean}`S₁` and a
positive-semidefinite {lean}`S₂` the affine map {name}`affineGeometricMean` carries a Gaussian law
of mean {lean}`m₁` and covariance {lean}`S₁` onto the Gaussian law of mean {lean}`m₂` and covariance
{lean}`S₂`, because the covariance of the image law is the congruence $`A \cdot S_1 \cdot A^T = S_2`
solved by its linear part. -/
@[simp]
theorem map_affineGeometricMean_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian m₁ S₁).map (affineGeometricMean S₁ S₂ m₁ m₂) =
      multivariateGaussian m₂ S₂ := by
  unfold affineGeometricMean
  rw [map_affine_multivariateGaussian m₁ hS₁.posSemidef (geometricMean S₁⁻¹ʳ S₂),
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.PosDef.mul_mul_conjTranspose_geometricMean hS₁ hS₂, add_comm, sub_add_cancel]

/-- *The linear version, between centred laws.* The linear map of the standard positive matrix
carries the centred Gaussian law of covariance $`S` onto the centred Gaussian law of covariance
$`T`.  This is the linear part of the Brenier map between two nondegenerate Gaussians. -/
@[simp]
theorem map_geometricMean_multivariateGaussian {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef)
    (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian 0 S₁).map (geometricMean S₁⁻¹ʳ S₂).toEuclideanLin =
      multivariateGaussian 0 S₂ := by
  have hmap : (fun x : EuclideanSpace ℝ ι => (geometricMean S₁⁻¹ʳ S₂).toEuclideanLin x + 0)
      = (geometricMean S₁⁻¹ʳ S₂).toEuclideanLin := funext fun _ => by rw [add_zero]
  rw [← hmap]
  have h := map_affineGeometricMean_multivariateGaussian 0 0 hS₁ hS₂
  unfold affineGeometricMean at h
  simpa only [map_zero, sub_zero] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}

/-- *The law of the image of a random variable.* A random variable with a Gaussian law of mean
{lean}`m₁` and positive-definite covariance $`S`, mapped by {name}`affineGeometricMean`, has a
Gaussian law of mean {lean}`m₂` and covariance $`T`. -/
theorem hasLaw_affineGeometricMean_multivariateGaussian (m₁ m₂ : EuclideanSpace ℝ ι)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m₁ S₁) P) :
    HasLaw (fun ω => affineGeometricMean S₁ S₂ m₁ m₂ (X ω)) (multivariateGaussian m₂ S₂) P := by
  have hY : HasLaw (affineGeometricMean S₁ S₂ m₁ m₂) (multivariateGaussian m₂ S₂)
      (multivariateGaussian m₁ S₁) := by
    have hmeas : AEMeasurable (affineGeometricMean S₁ S₂ m₁ m₂)
        (multivariateGaussian m₁ S₁) :=
      (measurable_affineGeometricMean S₁ S₂ m₁ m₂).aemeasurable
    have h := hasLaw_map hmeas
    rwa [map_affineGeometricMean_multivariateGaussian m₁ m₂ hS₁ hS₂] at h
  exact hY.fun_comp hX

end TauCeti.Probability
