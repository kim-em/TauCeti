/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.StdBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of $`X \mapsto A \cdot X \cdot B`

On the square matrices {forward_lean}`Matrix n n R` over a commutative ring, the $`R`-linear map
$`X \mapsto A \cdot X \cdot B` has the Kronecker product $`A \otimes_k B^{\mathsf{T}}` as its matrix
in the standard basis ({forward}`Matrix.toMatrix_stdBasis_mulLeft_comp_mulRight`), so its
determinant is $`\det A^n \cdot \det B^n` ({forward}`Matrix.det_mulLeft_comp_mulRight`). For
$`B = A^{\mathsf{H}}` this computes the determinant of the congruence action of
$`\operatorname{GL}_n` on matrices. In particular, unitary conjugation has determinant one,
including over the real scalars for complex matrices, and left multiplication by a complex matrix
$`P` has real determinant $`|\det P|^{2 n}` ({forward}`Matrix.det_mulLeft_complex`).
-/

public section

open scoped Kronecker Matrix

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- In the standard basis of $`n \times n` matrices, the {lean}`R`-linear map
$`X \mapsto A \cdot X \cdot B` has the Kronecker product {lean}`A ⊗ₖ Bᵀ` as its matrix. -/
theorem toMatrix_stdBasis_mulLeft_comp_mulRight (A B : Matrix n n R) :
    LinearMap.toMatrix (stdBasis R n n) (stdBasis R n n)
      (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) = A ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [LinearMap.toMatrix_apply, stdBasis_eq_single, Matrix.mul_apply,
    Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- *The determinant of two-sided multiplication*: the {lean}`R`-linear map
$`X \mapsto A \cdot X \cdot B` on $`n \times n` matrices has determinant $`\det A^n \cdot \det B^n`.
-/
theorem det_mulLeft_comp_mulRight (A B : Matrix n n R) :
    LinearMap.det (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      A.det ^ Fintype.card n * B.det ^ Fintype.card n := by
  rw [← LinearMap.det_toMatrix (stdBasis R n n), toMatrix_stdBasis_mulLeft_comp_mulRight,
    det_kronecker, det_transpose]

/-- Two-sided multiplication by inverse matrices has determinant one. -/
theorem det_mulLeft_comp_mulRight_of_mul_eq_one (A B : Matrix n n R) (h : A * B = 1) :
    LinearMap.det (LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) = 1 := by
  rw [det_mulLeft_comp_mulRight, ← mul_pow, ← det_mul, h, det_one, one_pow]

/-- *The real determinant of left multiplication* on complex matrices: $`X \mapsto P \cdot X` on
$`n \times n` complex matrices has real determinant $`|\det P|^{2 n}`, written
{lean}`Complex.normSq (det P) ^ Fintype.card n`.
-/
theorem det_mulLeft_complex (P : Matrix n n ℂ) :
    LinearMap.det (LinearMap.mulLeft ℝ P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) =
      Complex.normSq P.det ^ Fintype.card n := by
  have h : (LinearMap.mulLeft ℝ P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ) =
      (LinearMap.mulLeft ℂ P ∘ₗ LinearMap.mulRight ℂ 1).restrictScalars ℝ :=
    LinearMap.ext fun Z ↦ by simp
  rw [h, LinearMap.det_restrictScalars_eq_normSq, det_mulLeft_comp_mulRight, det_one, one_pow,
    mul_one, map_pow]

namespace UnitaryGroup

/-- The linear action of a unitary matrix by conjugation on all square matrices has
determinant one. -/
theorem det_conjStarAlgAut [StarRing R] (U : unitaryGroup n R) :
    (Unitary.conjStarAlgAut R _ U).toAlgEquiv.toLinearMap.det = 1 := by
  have h : (Unitary.conjStarAlgAut R _ U).toAlgEquiv.toLinearMap =
      LinearMap.mulLeft R (U : Matrix n n R) ∘ₗ
        LinearMap.mulRight R (star (U : Matrix n n R)) := by
    apply LinearMap.ext
    intro M
    simp [mul_assoc]
  rw [h, det_mulLeft_comp_mulRight_of_mul_eq_one _ _ (Unitary.mul_star_self_of_mem U.property)]

/-- Unitary conjugation of complex matrices has real determinant one. -/
theorem det_conjStarAlgAut_restrictScalars (U : unitaryGroup n ℂ) :
    ((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toLinearMap.restrictScalars ℝ).det = 1 := by
  rw [LinearMap.det_restrictScalars_eq_normSq, det_conjStarAlgAut, Complex.normSq_one]

end UnitaryGroup

end Matrix
