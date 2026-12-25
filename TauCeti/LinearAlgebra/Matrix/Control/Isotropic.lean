/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kalman gain of isotropic covariances

For the prior covariance $`c I` and the observation-noise covariance $`\gamma I`, the Kalman gain of
an observation matrix $`A` is $`K = c A^T (c A A^T + \gamma I)^{-1}`. The push-through identity
$`((\gamma / c) I + A^T A) (c A^T) = A^T (c A A^T + \gamma I)` shows that
$`((\gamma / c) I + A^T A) K = A^T` when the innovation covariance $`c A A^T + \gamma I` is
invertible, and for $`c \ne 0`, $`\gamma \ne 0` this matrix is invertible exactly when
$`(\gamma / c) I + A^T A` is, by Sylvester's determinant identity
$`\det(I + A(B)) = \det(I + B(A))`. So $`K` is $`((\gamma / c) I + A^T A)^{-1} A^T`, the matrix of
Tikhonov regularization with parameter $`\gamma / c`.

## Main results

* {forward}`Matrix.smul_one_add_transpose_mul_self_mul_kalmanGain`:
  $`((\gamma / c) I + A^T A) K = A^T`.
* {forward}`Matrix.isUnit_innovationCov_smul_one_iff`: $`c A A^T + \gamma I` is invertible exactly
  when $`(\gamma / c) I + A^T A` is.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]

/-- *The push-through identity for isotropic covariances.* For $`c \ne 0` and an invertible
innovation covariance $`c A A^T + \gamma I`, the Kalman gain $`K = c A^T (c A A^T + \gamma I)^{-1}`
satisfies $`((\gamma / c) I + A^T A) K = A^T`. -/
theorem smul_one_add_transpose_mul_self_mul_kalmanGain (A : Matrix κ ι ℝ) {c γ : ℝ} (hc : c ≠ 0)
    (hS : IsUnit (innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ)))) :
    ((γ / c) • (1 : Matrix ι ι ℝ) + Aᵀ * A) *
      kalmanGain A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ)) = Aᵀ := by
  have hpush : ((γ / c) • (1 : Matrix ι ι ℝ) + Aᵀ * A) * ((c • (1 : Matrix ι ι ℝ)) * Aᵀ) =
      Aᵀ * innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ)) := by
    simp only [innovationCov_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, Matrix.mul_assoc]
    rw [mul_div_cancel₀ _ hc]
    abel
  rw [kalmanGain_def, ← Matrix.mul_assoc, hpush, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one]

/-- For $`c \ne 0` and $`\gamma \ne 0` the innovation covariance $`c A A^T + \gamma I` is invertible
exactly when $`(\gamma / c) I + A^T A` is: both determinants are nonzero multiples of
$`\det (I + (c / \gamma) A^T A)`. -/
theorem isUnit_innovationCov_smul_one_iff (A : Matrix κ ι ℝ) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) :
    IsUnit (innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ))) ↔
      IsUnit ((γ / c) • (1 : Matrix ι ι ℝ) + Aᵀ * A) := by
  have h1 : innovationCov A (γ • (1 : Matrix κ κ ℝ)) (c • (1 : Matrix ι ι ℝ)) =
      γ • (1 + ((c / γ) • A) * Aᵀ) := by
    simp only [innovationCov_def, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_smul]
    rw [mul_div_cancel₀ _ hγ]
    abel
  have h2 : (γ / c) • (1 : Matrix ι ι ℝ) + Aᵀ * A = (γ / c) • (1 + Aᵀ * ((c / γ) • A)) := by
    simp only [smul_add, Matrix.mul_smul, smul_smul]
    rw [div_mul_div_comm, mul_comm γ c, div_self (mul_ne_zero hc hγ), one_smul]
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, h1, h2, det_smul, det_smul,
    det_one_add_mul_comm]
  simp [hc, hγ]

end Matrix
