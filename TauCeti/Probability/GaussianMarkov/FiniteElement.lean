/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.FiniteElementPrecision
public import TauCeti.Probability.Malliavin.Isonormal
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian laws of finite-element weights

In the finite-element approximation of the stochastic partial differential equation
$`(\kappa^2 - \Delta)^{\alpha/2} x = \mathcal{W}` driven by white noise $`\mathcal{W}`, the field is
approximated by $`\sum_i w_i \psi_i` for basis functions $`\psi_i`, and the weights $`w` solve the
linear system $`K w = (\mathcal{W} \psi_i)_i`, where $`K = \kappa^2 C + G` is built from the mass
matrix $`C` and the stiffness matrix $`G`. Modelling white noise as an isonormal process $`W` on a
real inner product space $`H`, the right-hand side $`(W \psi_i)_i` is centred Gaussian with the Gram
matrix of the $`\psi_i` as covariance, so the weights are Gaussian with an explicit precision.
Iterating the equation with the mass matrix multiplies the precision on the left by $`K C^{-1}` and
on the right by $`C^{-1} K`, $`Q_{\alpha+2} = K C^{-1} Q_{\alpha} C^{-1} K`, which is the recursion
defining $`\operatorname{femPrecision}(K, C, \alpha)`. This identifies
$`\operatorname{femPrecision}(K, C, \alpha)` as the precision of the weights of the order-$`\alpha`
approximation, the Gaussian Markov random field that replaces the Matérn field.

## Main results

* {forward}`TauCeti.IsIsonormal.hasLaw_galerkinWeights`: for symmetric $`K`, the weights
  $`K^{-1} (W \psi_i)_i` have law $`N(0, K^{-1} M K^{-1})`, where $`M` is the Gram matrix of
  $`\psi`.
* {forward}`TauCeti.IsIsonormal.hasLaw_galerkinWeights_gram`: when the system matrix is the Gram
  matrix $`M` of the test vectors themselves, the weights have law $`N(0, M^{-1})`, that is
  $`N(0, Q_1^{-1})` for $`Q_1 = K = M`. This is the least-squares approximation: take
  $`\psi_i = (\kappa^2 - \Delta)^{1/2} \varphi_i` for basis functions $`\varphi_i`, so that
  $`\operatorname{gram}(\mathbb{R}, \psi) = K`.
* {forward}`TauCeti.IsIsonormal.hasLaw_galerkinWeights_femPrecision_two`: for linearly independent
  $`\psi`, so that the mass matrix $`C = M` is invertible (the Galerkin approximation), the weights
  have law $`N(0, Q_2^{-1})` with $`Q_2 = K C^{-1} K`.
* {forward}`TauCeti.Probability.hasLaw_femPrecision_add_two`: *the iterated equation*. For symmetric
  $`K` and $`C` with $`C` invertible, if $`w \sim N(0, Q_{\alpha}^{-1})` then
  $`K^{-1} C w \sim N(0, Q_{\alpha+2}^{-1})`.

## References

* F. Lindgren, H. Rue and J. Lindström, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat.
  Soc. Ser. B* 73 (2011), 423–498, Theorem 2, p. 451.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsIsonormal

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {P : Measure Ω} {W : H → Ω → ℝ}

/-- *Galerkin weights are Gaussian.* For an isonormal process {lean}`W` on {lean}`H`, vectors
$`\psi i \in H` with Gram matrix $`M = \operatorname{gram}(\mathbb{R}, \psi)`, and a symmetric
matrix {lean}`K`, the weights $`K^{-1} (W (\psi i))_i` have law $`N(0, K^{-1} M K^{-1})`. For
singular {lean}`K` both sides are the point mass at $`0`, through Mathlib's junk inverse
$`K^{-1} = 0`. -/
theorem hasLaw_galerkinWeights (hW : IsIsonormal W P) (ψ : ι → H) {K : Matrix ι ι ℝ}
    (hK : K.IsSymm) :
    HasLaw (fun ω ↦ K⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (K⁻¹ * gram ℝ ψ * K⁻¹)) P := by
  simpa [transpose_nonsing_inv, hK.eq] using
    (hW.hasLaw_gaussianLaw_gram ψ).mulVec_gaussianLaw (posSemidef_gram ℝ ψ) K⁻¹

/-- *The least-squares weights.* When the system matrix is the Gram matrix $`M` of {lean}`ψ` itself,
the weights $`M^{-1} (W (\psi i))_i` have law $`N(0, M^{-1})`: their precision is $`Q_1 = K = M`. No
linear independence of {lean}`ψ` is needed, since for singular $`M` both sides are the point mass at
$`0`. -/
theorem hasLaw_galerkinWeights_gram (hW : IsIsonormal W P) (ψ : ι → H) :
    HasLaw (fun ω ↦ (gram ℝ ψ)⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (gram ℝ ψ)⁻¹) P := by
  have h := hW.hasLaw_galerkinWeights ψ (isHermitian_gram ℝ ψ).isSymm
  by_cases hM : IsUnit (gram ℝ ψ).det
  · rwa [nonsing_inv_mul _ hM, Matrix.one_mul] at h
  · simpa [nonsing_inv_apply_not_isUnit _ hM] using h

/-- *The Galerkin weights.* For linearly independent {lean}`ψ`, whose Gram matrix is the invertible
mass matrix $`C = \operatorname{gram}(\mathbb{R}, \psi)`, and a symmetric matrix {lean}`K`, the
weights $`K^{-1} (W (\psi i))_i` have law $`N(0, Q_2^{-1})`, where $`Q_2 = K C^{-1} K` is
{name}`TauCeti.femPrecision` applied to {lean}`K`, $`C` and $`2`. -/
theorem hasLaw_galerkinWeights_femPrecision_two (hW : IsIsonormal W P) {ψ : ι → H}
    (hψ : LinearIndependent ℝ ψ) {K : Matrix ι ι ℝ} (hK : K.IsSymm) :
    HasLaw (fun ω ↦ K⁻¹ *ᵥ fun i ↦ W (ψ i) ω)
      (Probability.gaussianLaw 0 (femPrecision K (gram ℝ ψ) 2)⁻¹) P := by
  have hC : IsUnit (gram ℝ ψ).det :=
    isUnit_iff_ne_zero.2 (det_gram_ne_zero_iff_linearIndependent.2 hψ)
  rw [femPrecision_two, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hC,
    ← Matrix.mul_assoc]
  exact hW.hasLaw_galerkinWeights ψ hK

end IsIsonormal

namespace Probability

/-- *The iterated equation.* For symmetric {lean}`K` and {lean}`C` with {lean}`C` invertible, if
{lean}`w` has law $`N(0, Q_{\alpha}^{-1})` for the finite-element precision $`Q_{\alpha}` =
{lean}`TauCeti.femPrecision K C α`, then $`K^{-1} C w` has law $`N(0, Q_{\alpha+2}^{-1})`. No
definiteness is assumed: when $`Q_{\alpha}^{-1}` is not positive semidefinite, both laws are the
point mass at $`0`. -/
theorem hasLaw_femPrecision_add_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K C : Matrix ι ι ℝ} (hK : K.IsSymm) (hC : C.IsSymm) (hCdet : IsUnit C.det) {α : ℕ}
    {w : Ω → ι → ℝ} (hw : HasLaw w (gaussianLaw 0 (femPrecision K C α)⁻¹) P) :
    HasLaw (fun ω ↦ (K⁻¹ * C) *ᵥ w ω) (gaussianLaw 0 (femPrecision K C (α + 2))⁻¹) P := by
  set S := (femPrecision K C α)⁻¹
  -- `(K C⁻¹ Q_α C⁻¹ K)⁻¹ = (K⁻¹ C) Q_α⁻¹ (K⁻¹ C)ᵀ`, since `K` and `C` are symmetric.
  have hcov : K⁻¹ * C * S * (K⁻¹ * C)ᵀ = (femPrecision K C (α + 2))⁻¹ := by
    simp only [femPrecision_add_two, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hCdet,
      transpose_mul, transpose_nonsing_inv, hK.eq, hC.eq, Matrix.mul_assoc, S]
  rw [← hcov]
  by_cases hS : S.PosSemidef
  · simpa using hw.mulVec_gaussianLaw hS (K⁻¹ * C)
  -- Otherwise `w` is the point mass at `0`, and so is the claimed law.
  rw [gaussianLaw_of_not_posSemidef _ hS] at hw
  have h0 : gaussianLaw 0 (K⁻¹ * C * S * (K⁻¹ * C)ᵀ) = Measure.dirac 0 := by
    by_cases hKdet : IsUnit K.det
    · refine gaussianLaw_of_not_posSemidef _ fun h ↦ hS ?_
      have hA : IsUnit (K⁻¹ * C) := (isUnit_iff_isUnit_det _).2
        (by simpa [det_mul] using (isUnit_nonsing_inv_det K hKdet).mul hCdet)
      exact hA.posSemidef_star_right_conjugate_iff.1 (by simpa [star_eq_conjTranspose] using h)
    · simp [nonsing_inv_apply_not_isUnit _ hKdet]
  have hA : Continuous fun x : ι → ℝ ↦ (K⁻¹ * C) *ᵥ x :=
    continuous_const.matrix_mulVec continuous_id
  rw [h0]
  refine (HasLaw.mk hA.aemeasurable ?_).comp hw
  rw [Measure.map_dirac' hA.measurable, mulVec_zero]

end Probability

end TauCeti
