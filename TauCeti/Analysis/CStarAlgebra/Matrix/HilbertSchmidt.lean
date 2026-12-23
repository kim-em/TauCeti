/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized trace and 2-norm through Hilbert–Schmidt norms

For an operator a continuous $`\mathbb{C}`-linear map $`T` from $`\mathbb{C}^k` to $`K` out of
$`\mathbb{C}^k = \operatorname{EuclideanSpace}(\mathbb{C}, n)` into a Hilbert space, the matrix of
$`T^\dagger \circ T` has normalized trace
$`\operatorname{tr}_k(T^\star T) = k^{-1} \|T\|_{\mathrm{HS}}^2`
({forward}`CStarMatrix.normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self`), where
$`\|\cdot\|_{\mathrm{HS}}` is {name}`ContinuousLinearMap.hilbertSchmidtNorm`. Consequently the
normalized 2-norm of a matrix is $`k^{-1/2}` times the Hilbert–Schmidt norm of its operator
({forward}`CStarMatrix.normalizedTwoNorm_toEuclideanCLM_symm`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace CStarMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open ContinuousLinearMap in
/-- The normalized trace of the matrix of $`T^\dagger \circ T` is $`k^{-1} \|T\|_{\mathrm{HS}}^2`.
-/
theorem normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self
    (T : EuclideanSpace ℂ n →L[ℂ] K) :
    normalizedTrace (toEuclideanCLM.symm (T.adjoint ∘L T)) =
      (((Fintype.card n : ℝ)⁻¹ * T.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
  rw [normalizedTrace_eq_sum, T.sq_hilbertSchmidtNorm (EuclideanSpace.basisFun n ℂ).toHilbertBasis,
    hilbertSchmidtEnergy_def, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.pow_ne_top eNorm_ne_top]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_single_toEuclideanCLM_single (toEuclideanCLM.symm (T.adjoint ∘L T)) i i,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp [OrthonormalBasis.coe_toHilbertBasis, ENNReal.toReal_pow]

/-- The normalized 2-norm of a matrix is $`k^{-1/2}` times the Hilbert–Schmidt norm of its
operator. -/
theorem normalizedTwoNorm_toEuclideanCLM_symm
    (Z : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    normalizedTwoNorm (toEuclideanCLM.symm Z) =
      √(Fintype.card n : ℝ)⁻¹ * Z.hilbertSchmidtNorm := by
  rw [normalizedTwoNorm_def, ← toEuclideanCLM_symm_adjoint_comp,
    normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self, Complex.ofReal_re,
    Real.sqrt_mul (by positivity), Real.sqrt_sq Z.hilbertSchmidtNorm_nonneg]

end CStarMatrix
