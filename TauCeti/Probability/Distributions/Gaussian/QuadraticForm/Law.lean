/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Laws of Gaussian quadratic forms

Let $`X` have the multivariate Gaussian law $`N(m, S)` on $`\mathbb{R}^k`. This file identifies the
laws of four quadratic statistics of $`X`.

* For positive-definite $`S`, the form $`X^T S^{-1} X` has the noncentral chi-squared law with $`k`
  degrees of freedom and noncentrality $`m^T S^{-1} m`. The inverse square root of $`S` carries $`X`
  to a Gaussian vector with identity covariance, whose squared norm is noncentral chi-squared.
* For positive-semidefinite $`S` and $`m = 0`, the form $`X^T S^+ X` in the Moore–Penrose inverse
  $`S^+` = {name}`Matrix.covariancePseudoInverse` $`S` has the chi-squared law with
  $`\operatorname{rank} S` degrees of freedom. $`X` has the same law as $`\sqrt{S} Z` for $`Z`
  standard Gaussian, and at $`\sqrt{S} Z` the form is $`\|P Z\|^2`, where $`P = S^+ S` is the
  orthogonal projection onto the range of $`S`.
* For any $`S` and $`m`, and $`\Theta` with $`\sqrt{S} \Theta \sqrt{S}` symmetric (for instance
  $`\Theta` symmetric), the centred form $`(X - m)^T \Theta (X - m)` has the law of
  $`\sum_j \lambda_j Z_j^2`, where $`\lambda_j` are the eigenvalues of $`\sqrt{S} \Theta \sqrt{S}`
  and the $`Z_j` are independent standard normal variables.
* For positive-semidefinite $`S` and $`m = 0`, the squared norm $`\|X\|^2` is the case
  $`\Theta = 1`: it has the law of $`\sum_j \lambda_j Z_j^2`, where $`\lambda_j` are the eigenvalues
  of $`S`.

The {name}`ProbabilityTheory.HasLaw` forms transfer the first two statements to random vectors on
any probability space.

The central case of the first statement is adapted from the lean-CKSD project
({url}`https://github.com/bjbraams/lean-CKSD`,
[CKSD/LinearModels/Multivariate/SampleLaws.lean](https://github.com/bjbraams/lean-CKSD/blob/HEAD/CKSD/LinearModels/Multivariate/SampleLaws.lean)).

The eigenbasis law of the centred quadratic form is adapted from B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`), file
[MSSS/Geostatistics/VariogramEstimation.lean](https://github.com/bjbraams/lean-MSSS/blob/HEAD/MSSS/Geostatistics/VariogramEstimation.lean)
(the source's lemma on the Gaussian law of the Matheron estimator).

## Main results

* {forward}`TauCeti.Probability.map_quadForm_inv_multivariateGaussian`: the noncentral chi-squared
  law of $`X^T S^{-1} X`;
* {forward}`TauCeti.Probability.map_quadForm_pseudoInverse_multivariateGaussian`: the chi-squared
  law of $`X^T S^+ X` for centred $`X` and any positive-semidefinite $`S`, singular or not;
* {forward}`TauCeti.Probability.map_inner_toEuclideanLin_stdGaussian`,
  {forward}`TauCeti.Probability.map_inner_toEuclideanLin_sub_multivariateGaussian`: the law of a
  quadratic form of a standard Gaussian vector, and of the centred quadratic form
  $`(X - m)^T \Theta (X - m)`, as a weighted sum of squares of independent standard normal
  variables;
* {forward}`TauCeti.Probability.map_norm_sq_multivariateGaussian_eq_map_sum_eigenvalues_mul_sq`: the
  law of $`\|X\|^2` as a weighted sum of squares of independent standard normal variables;
* {forward}`ProbabilityTheory.HasLaw.quadForm_inv_multivariateGaussian`,
  {forward}`ProbabilityTheory.HasLaw.quadForm_pseudoInverse_multivariateGaussian`: the first two
  laws for a random vector $`X` on any probability space, each with the hypotheses of its
  measure-level counterpart (law $`N(m, S)` with positive-definite $`S` for the first; centred law
  $`N(0, S)` with positive-semidefinite $`S` for the second).

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press (1998), Lemma 17.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over the reals, the coordinate quadratic form $`x^T A x` is the inner product
{lean}`⟪x, A.toEuclideanLin x⟫` on Euclidean space. -/
private theorem dotProduct_mulVec_eq_inner (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x) = ⟪x, A.toEuclideanLin x⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]

/-- *Gaussian quadratic form in the inverse covariance.* For positive-definite {lean}`S`, the
quadratic form $`x^T S^{-1} x` under $`N(m, S)` has the noncentral chi-squared law with
$`\operatorname{card} \iota` degrees of freedom and noncentrality $`m^T S^{-1} m`. -/
@[simp]
theorem map_quadForm_inv_multivariateGaussian (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (hS : S.PosDef) :
    (multivariateGaussian m S).map (fun x ↦ WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x)) =
      noncentralChiSquaredMeasure (Fintype.card ι)
        (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
  have hq (x : EuclideanSpace ℝ ι) :
      WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x) = ‖(CFC.sqrt S)⁻¹.toEuclideanLin x + 0‖ ^ 2 := by
    rw [add_zero, dotProduct_mulVec_eq_inner]
    simpa using (hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt x).symm
  have hnc : ‖(CFC.sqrt S)⁻¹.toEuclideanLin m + 0‖₊ ^ 2 =
      (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
    rw [hq m, ← coe_nnNorm, ← NNReal.coe_pow, Real.toNNReal_coe]
  calc (multivariateGaussian m S).map (fun x ↦ WithLp.ofLp x ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp x))
      _ = ((multivariateGaussian m S).map fun x ↦ (CFC.sqrt S)⁻¹.toEuclideanLin x + 0).map
            fun y ↦ ‖y‖ ^ 2 := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        exact congrArg (Measure.map · _) (funext hq)
      _ = (multivariateGaussian ((CFC.sqrt S)⁻¹.toEuclideanLin m + 0) 1).map fun y ↦ ‖y‖ ^ 2 := by
        rw [map_affine_multivariateGaussian m hS.posSemidef (CFC.sqrt S)⁻¹ 0,
          hS.inv_sqrt_mul_mul_transpose_inv_sqrt]
      _ = noncentralChiSquaredMeasure (Fintype.card ι)
            (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal := by
        rw [map_norm_sq_multivariateGaussian_noncentral, hnc]

/-- *Gaussian quadratic form in the pseudoinverse.* Under $`N(0, S)` with {lean}`S` positive
semidefinite, the quadratic form $`x^T S^+ x` in the Moore–Penrose inverse $`S^+` has the
chi-squared law with $`\operatorname{rank} S` degrees of freedom. Singular and zero {lean}`S` are
included. -/
@[simp]
theorem map_quadForm_pseudoInverse_multivariateGaussian (S : Matrix ι ι ℝ)
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun x ↦ WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)) =
      chiSquaredMeasure S.rank := by
  have hf : (fun x : EuclideanSpace ℝ ι ↦
        WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)) ∘
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) =
      fun z ↦ ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
    funext z
    calc WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) ⬝ᵥ
          (S.covariancePseudoInverse *ᵥ
            WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z))
        _ = ⟪z, (S.covariancePseudoInverse * S).toEuclideanLin z⟫ := by
          rw [dotProduct_mulVec_eq_inner, Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin,
            Matrix.sqrt_mul_covariancePseudoInverse_mul_sqrt]
        _ = ⟪(LinearMap.range S.toEuclideanLin).starProjection z, z⟫ := by
          rw [Matrix.toEuclideanLin_covariancePseudoInverse_mul hS, ContinuousLinearMap.coe_coe,
            real_inner_comm]
        _ = ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
          simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe]
            using (LinearMap.range S.toEuclideanLin).re_inner_starProjection_eq_normSq z
  set q : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ WithLp.ofLp x ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp x)
  calc (multivariateGaussian 0 S).map q
      _ = ((stdGaussian (EuclideanSpace ℝ ι)).map
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))).map q := by
        rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
      _ = (stdGaussian (EuclideanSpace ℝ ι)).map
            fun z ↦ ‖(LinearMap.range S.toEuclideanLin).starProjection z‖ ^ 2 := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), hf]
      _ = chiSquaredMeasure S.rank := by
        rw [Submodule.map_norm_sq_starProjection_stdGaussian,
          Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- *Quadratic form of a standard Gaussian vector.* For a real symmetric matrix {lean}`B`, the
quadratic form $`\langle u, B u \rangle` under the standard Gaussian law has the law of
$`\sum_j \lambda_j Z_j^2`, where $`\lambda` are the eigenvalues of {lean}`B` and the $`Z_j` are
independent standard normal variables. -/
theorem map_inner_toEuclideanLin_stdGaussian {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun u ↦ ⟪u, B.toEuclideanLin u⟫) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun z ↦ ∑ j, hB.eigenvalues j * z j ^ 2) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · _) (funext fun z ↦ ?_)
  simp only [Function.comp_apply, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]

/-- *Centred quadratic form of a Gaussian vector.* Under $`N(m, S)`, if
$`\sqrt{S} \cdot \Theta \cdot \sqrt{S}` is symmetric, the quadratic form
$`\langle x - m, \Theta (x - m) \rangle` has the law of $`\sum_j \lambda_j Z_j^2`, where $`\lambda`
are the eigenvalues of $`\sqrt{S} \cdot \Theta \cdot \sqrt{S}` and the $`Z_j` are independent
standard normal variables. No hypothesis on {lean}`S` is needed: for {lean}`S` not positive
semidefinite, $`\sqrt{S} = 0` and both laws are the point mass at $`0`. -/
theorem map_inner_toEuclideanLin_sub_multivariateGaussian
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hB : (CFC.sqrt S * Θ * CFC.sqrt S).IsHermitian) :
    (multivariateGaussian m S).map (fun x ↦ ⟪x - m, Θ.toEuclideanLin (x - m)⟫) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun z ↦ ∑ j, hB.eigenvalues j * z j ^ 2) := by
  rw [← map_inner_toEuclideanLin_stdGaussian hB,
    multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · _) (funext fun u ↦ ?_)
  rw [Function.comp_apply, add_sub_cancel_left, Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]

/-- *Squared norm of a centred Gaussian vector.* Under $`N(0, S)` with {lean}`S` positive
semidefinite, $`\|x\|^2` has the law of $`\sum_j \lambda_j Z_j^2`, where $`\lambda` are the
eigenvalues of {lean}`S` and the $`Z_j` are independent standard normal variables. -/
theorem map_norm_sq_multivariateGaussian_eq_map_sum_eigenvalues_mul_sq {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x ↦ ‖x‖ ^ 2) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun z ↦ ∑ j, hS.isHermitian.eigenvalues j * z j ^ 2) := by
  -- The case `Θ = 1`, `m = 0` of the centred quadratic form, with `√S * 1 * √S = S`.
  have key (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (h : M = CFC.sqrt S * 1 * CFC.sqrt S) :
      (multivariateGaussian 0 S).map
          (fun x ↦ ⟪x - 0, (1 : Matrix ι ι ℝ).toEuclideanLin (x - 0)⟫) =
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
          (fun z ↦ ∑ j, hM.eigenvalues j * z j ^ 2) := by
    subst h
    exact map_inner_toEuclideanLin_sub_multivariateGaussian 0 S hM
  rw [← key S hS.isHermitian (by rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg])]
  refine congrArg (Measure.map · _) (funext fun x ↦ ?_)
  simp

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι}

/-- For a random vector {lean}`X` with law $`N(m, S)` and positive-definite {lean}`S`, the quadratic
form $`X^T S^{-1} X` has the noncentral chi-squared law with noncentrality $`m^T S^{-1} m`. -/
theorem HasLaw.quadForm_inv_multivariateGaussian {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosDef) :
    HasLaw (fun ω ↦ WithLp.ofLp (X ω) ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp (X ω)))
      (noncentralChiSquaredMeasure (Fintype.card ι)
        (WithLp.ofLp m ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp m)).toNNReal) P :=
  (HasLaw.mk (by fun_prop) (map_quadForm_inv_multivariateGaussian m S hS)).fun_comp hX

/-- For a random vector {lean}`X` with law $`N(0, S)` and positive-semidefinite {lean}`S`, the
quadratic form $`X^T S^+ X` in the Moore–Penrose inverse has the chi-squared law with
$`\operatorname{rank} S` degrees of freedom. -/
theorem HasLaw.quadForm_pseudoInverse_multivariateGaussian {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.ofLp (X ω) ⬝ᵥ (S.covariancePseudoInverse *ᵥ WithLp.ofLp (X ω)))
      (chiSquaredMeasure S.rank) P :=
  (HasLaw.mk (by fun_prop) (map_quadForm_pseudoInverse_multivariateGaussian S hS)).fun_comp hX

end ProbabilityTheory
