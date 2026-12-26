/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Control.Isotropic
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The MAP estimator of a linear Gaussian inverse problem

For an observation $`y = G u + \eta` with Gaussian noise $`\eta \sim N(0, \Gamma)` and positive
definite $`\Gamma`, the negative log-likelihood is, up to an additive constant in $`u`, the
_Gaussian potential_ $`\Phi(u; y) = \frac{1}{2} \langle y - G u, \Gamma^{-1} (y - G u) \rangle`.
With a linear observation map $`A` and a Gaussian prior $`N(0, C)`, for positive definite $`C` and
$`\Gamma`, the negative log-density of the posterior with respect to Lebesgue measure is, up to an
additive constant in $`u`, the generalized Tikhonov functional
$`\frac{1}{2} \langle y - A u, \Gamma^{-1} (y - A u) \rangle + \frac{1}{2} \langle u, C^{-1} u \rangle`.
It has exactly one minimizer, the maximum a posteriori estimator, and this is $`K y` with the Kalman
gain $`K = C A^T (A C A^T + \Gamma)^{-1}`: the minimizer solves
$`(C^{-1} + A^T \Gamma^{-1} A) u = A^T \Gamma^{-1} y`, and the information form of the measurement
update rewrites $`(C^{-1} + A^T \Gamma^{-1} A)^{-1} A^T \Gamma^{-1}` as the gain. For isotropic
covariances $`C = c I` and $`\Gamma = \gamma I` with $`c > 0` and $`\gamma > 0`, the Kalman gain is
the Tikhonov operator of $`A` with parameter $`\gamma / c`.

## Main definitions

* {forward}`TauCeti.gaussianPotential` of $`\Gamma`, $`G`, $`u` and $`y`: the Gaussian potential
  $`\frac{1}{2} \langle y - G u, \Gamma^{-1} (y - G u) \rangle`.

## Main results

* {forward}`TauCeti.gaussianPotential_eq_dotProduct`, {forward}`TauCeti.gaussianPotential_nonneg`,
  {forward}`TauCeti.gaussianPotential_apply_self`: the potential as a quadratic form of the matrix
  $`\Gamma^{-1}`, its sign and its value at exact data.
* {forward}`TauCeti.minimizer_generalizedTikhonov_iff`: $`u` minimizes the generalized Tikhonov
  functional exactly when $`u = K y`.
* {forward}`TauCeti.kalmanGain_smul_one_eq_tikhonov`: for $`C = c I` and $`\Gamma = \gamma I` with
  $`c \ne 0` and $`\gamma \ne 0`, the Kalman gain is the Tikhonov operator
  $`\operatorname{tikhonov}(A, \gamma / c)`.

## References

* A. M. Stuart, Inverse problems: a Bayesian perspective, _Acta Numerica_ 19 (2010), 451–559,
  (2.12), p. 460, and Theorem 2.4, (2.17a), p. 464.
* K. Law, A. Stuart and K. Zygalakis, _Data Assimilation: A Mathematical Introduction_, Texts in
  Applied Mathematics 62, Springer, 2015, §3.3, p. 65.
-/

public section

noncomputable section

open Matrix ContinuousLinearMap WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- *The Gaussian potential*
$`\Phi(u; y) = \frac{1}{2} \langle y - G u, \Gamma^{-1} (y - G u) \rangle` of an observation map
{lean}`G` and a noise covariance {lean}`Γ`. -/
def gaussianPotential {X : Type*} (Γ : Matrix κ κ ℝ) (G : X → EuclideanSpace ℝ κ) (u : X)
    (y : EuclideanSpace ℝ κ) : ℝ :=
  ⟪y - G u, (Γ⁻¹).toEuclideanLin (y - G u)⟫ / 2

section GaussianPotential

variable {X : Type*} (Γ : Matrix κ κ ℝ) (G : X → EuclideanSpace ℝ κ) (u : X)
  (y : EuclideanSpace ℝ κ)

/-- The defining formula of {name}`TauCeti.gaussianPotential`. -/
theorem gaussianPotential_def :
    gaussianPotential Γ G u y = ⟪y - G u, (Γ⁻¹).toEuclideanLin (y - G u)⟫ / 2 :=
  (rfl)

/-- The Gaussian potential as the quadratic form of the matrix $`\Gamma^{-1}` at the residual
{lean}`y - G u`. -/
theorem gaussianPotential_eq_dotProduct :
    gaussianPotential Γ G u y = ofLp (y - G u) ⬝ᵥ Γ⁻¹ *ᵥ ofLp (y - G u) / 2 := by
  rw [gaussianPotential_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, Matrix.ofLp_toLpLin]

/-- The Gaussian potential vanishes at exact data $`y = G u`. -/
@[simp]
theorem gaussianPotential_apply_self : gaussianPotential Γ G u (G u) = 0 := by
  simp [gaussianPotential_def]

variable {Γ} in
/-- The Gaussian potential of a positive semidefinite noise covariance is nonnegative. For a
singular {lean}`Γ` the matrix inverse $`\Gamma^{-1}` is $`0` and the potential vanishes. -/
theorem gaussianPotential_nonneg (hΓ : Γ.PosSemidef) : 0 ≤ gaussianPotential Γ G u y := by
  rw [gaussianPotential_eq_dotProduct]
  have h := hΓ.inv.dotProduct_mulVec_nonneg (ofLp (y - G u))
  simp only [star_trivial] at h
  positivity

end GaussianPotential

section MAP

variable [DecidableEq ι]

/-- *The MAP estimator of a linear Gaussian problem.* For positive definite {lean}`C` and {lean}`Γ`,
the generalized Tikhonov functional
$`\frac{1}{2} \langle y - A u, \Gamma^{-1} (y - A u) \rangle + \frac{1}{2} \langle u, C^{-1} u \rangle`
has exactly one minimizer, $`K y` with $`K` the Kalman gain $`C A^T (A C A^T + \Gamma)^{-1}`. -/
theorem minimizer_generalizedTikhonov_iff (A : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (hΓ : Γ.PosDef)
    (C : Matrix ι ι ℝ) (hC : C.PosDef) (y : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ι) :
    (∀ v, gaussianPotential Γ A.toEuclideanLin u y + ⟪u, (C⁻¹).toEuclideanLin u⟫ / 2 ≤
        gaussianPotential Γ A.toEuclideanLin v y + ⟪v, (C⁻¹).toEuclideanLin v⟫ / 2) ↔
      u = (kalmanGain A Γ C).toEuclideanLin y := by
  have hsymm : (Γ⁻¹).IsSymm := by simpa using hΓ.inv.isHermitian
  have hJ (v : EuclideanSpace ℝ ι) :
      gaussianPotential Γ A.toEuclideanLin v y + ⟪v, (C⁻¹).toEuclideanLin v⟫ / 2 =
        ofLp v ⬝ᵥ (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ ofLp v / 2 - ((Aᵀ * Γ⁻¹) *ᵥ ofLp y) ⬝ᵥ ofLp v +
          ofLp y ⬝ᵥ Γ⁻¹ *ᵥ ofLp y / 2 := by
    simp only [gaussianPotential_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.ofLp_toLpLin, ofLp_sub]
    rw [dotProduct_comm (C⁻¹ *ᵥ _), hsymm.dotProduct_sub_mulVec_div_two_add]
  have hM : (C⁻¹ + Aᵀ * Γ⁻¹ * A).PosDef := by
    rw [← inv_measurementUpdate hC hΓ]
    exact (hC.measurementUpdate hΓ A).inv
  have hK : (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ (kalmanGain A Γ C *ᵥ ofLp y) = (Aᵀ * Γ⁻¹) *ᵥ ofLp y := by
    have h := inv_measurementUpdate_mulVec_add_kalmanGain (C := A) hC hΓ 0 (ofLp y)
    simpa [inv_measurementUpdate hC hΓ] using h
  have hsol : (C⁻¹ + Aᵀ * Γ⁻¹ * A) *ᵥ ofLp u = (Aᵀ * Γ⁻¹) *ᵥ ofLp y ↔
      u = (kalmanGain A Γ C).toEuclideanLin y := by
    calc
      _ ↔ ofLp u = kalmanGain A Γ C *ᵥ ofLp y := by
        rw [← hK, (mulVec_injective_of_isUnit hM.isUnit).eq_iff]
      _ ↔ u = (kalmanGain A Γ C).toEuclideanLin y := by
        rw [← Matrix.ofLp_toLpLin 2 2, (WithLp.ofLp_injective 2).eq_iff]
  simp only [hJ, add_le_add_iff_right, (WithLp.toLp_surjective 2).forall]
  exact (hM.posSemidef.forall_dotProduct_mulVec_div_two_sub_le_iff _ _).trans hsol

end MAP

section Tikhonov

variable [DecidableEq ι]

/-- *The Kalman gain of isotropic covariances is a Tikhonov operator.* For $`C = c I` and
$`\Gamma = \gamma I` with $`c \ne 0` and $`\gamma \ne 0`, the Kalman gain
$`c A^T (c A A^T + \gamma I)^{-1}` is the Tikhonov operator $`((\gamma / c) I + A^T A)^{-1} A^T` of
{lean}`A` with parameter $`\gamma / c`. When $`-\gamma / c` is an eigenvalue of $`A^T A` neither
inverse exists and both sides are $`0`. -/
theorem kalmanGain_smul_one_eq_tikhonov (A : Matrix κ ι ℝ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    LinearMap.toContinuousLinearMap
        (kalmanGain A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ))).toEuclideanLin =
      tikhonov (𝕜 := ℝ) (LinearMap.toContinuousLinearMap A.toEuclideanLin) (γ / c) := by
  set S := innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ))
  set T := LinearMap.toContinuousLinearMap A.toEuclideanLin
  -- The regularized normal operator of `T` is the map of the matrix `(γ / c) I + Aᵀ A`.
  have hbr : (RCLike.ofReal (γ / c) : ℝ) • (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) +
      adjoint T ∘L T = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((γ / c) • 1 + Aᵀ * A) := by
    rw [smul_one_add_adjoint_comp_eq_toEuclideanCLM, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, id_eq]
  have hU : IsUnit ((RCLike.ofReal (γ / c) : ℝ) •
      (1 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) + adjoint T ∘L T) ↔ IsUnit S := by
    rw [hbr, isUnit_map_iff, isUnit_innovationCov_smul_one_iff A hc hγ]
  by_cases hS : IsUnit S
  · ext y : 1
    refine eq_tikhonov_of_smul_add_adjoint_apply_eq (α := γ / c) _ (hU.mpr hS) ?_
    have happly := DFunLike.congr_fun hbr
      (LinearMap.toContinuousLinearMap (kalmanGain A (γ • 1) (c • 1)).toEuclideanLin y)
    rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at happly
    rw [happly, adjoint_toContinuousLinearMap_toEuclideanLin, conjTranspose_eq_transpose_of_trivial]
    refine (WithLp.ofLp_injective 2) ?_
    simp only [ofLp_toEuclideanCLM, LinearMap.coe_toContinuousLinearMap',
      Matrix.ofLp_toLpLin, mulVec_mulVec, smul_one_add_transpose_mul_self_mul_kalmanGain A hc hS]
  · rw [kalmanGain_of_not_isUnit hS, tikhonov_def,
      Ring.inverse_non_unit _ (fun h ↦ hS (hU.mp h)), map_zero, map_zero, zero_comp]

end Tikhonov

end TauCeti
