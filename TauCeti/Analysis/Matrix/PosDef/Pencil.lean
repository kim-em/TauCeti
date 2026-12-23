/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.LDL
import scripts.DocRoles

set_option doc.verso true

/-!
# The pencil of a Hermitian and a positive definite matrix

Let $`A` be Hermitian and $`M` positive definite, as for a linear system $`A x = b` with the
preconditioner $`M`. The preconditioned operator $`M^{-1} A` is self-adjoint for the inner product
$`\langle x, y\rangle_M = y^* M x`, because $`M (M^{-1} A) = A`; it is positive for this inner
product when $`A` is positive definite. Its eigenvalues bound the pencil $`A - \gamma M` in the
Loewner order: $`\gamma M \le A` exactly when $`\gamma` is at most every eigenvalue of $`M^{-1} A`,
and $`A \le \gamma M` exactly when $`\gamma` is at least every eigenvalue. The proof writes
$`P^{H} M P = 1` with an invertible $`P`; then $`P^{H} (A - \gamma M) P = P^{H} A P - \gamma`, and
$`M^{-1} A = P (P^{H} A P) P^{-1}` is similar to the Hermitian matrix $`P^{H} A P`.

## Main results

* {forward}`Matrix.IsHermitian.inv_mul_isSelfAdjoint_inner`: $`M^{-1} A` is self-adjoint for
  $`\langle\cdot, \cdot\rangle_M`, and positive when $`A` is positive definite.
* {forward}`Matrix.IsHermitian.posSemidef_sub_smul_iff`: the Loewner bounds $`\gamma M \le A` and
  $`A \le \gamma M` in terms of the spectrum of $`M^{-1} A`.

## References

* Y. Saad, _Iterative Methods for Sparse Linear Systems_, 2nd ed., SIAM, 2003, §9.2.1, p. 277.
* W. Hackbusch, _Iterative Solution of Large Sparse Systems of Equations_, 2nd ed., Springer,
  2016, (10.23) and Theorem 10.17, p. 242.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A M : Matrix ι ι 𝕜}

/-- *The preconditioned operator.* For Hermitian {lean}`A` and an invertible Hermitian {lean}`M`,
the operator $`M^{-1} A` is self-adjoint for the form $`\langle x, y\rangle_M = y^* M x`, and it is
positive for this form when {lean}`A` is positive definite: $`y^* M (M^{-1} A x) = y^* A x`. -/
theorem IsHermitian.inv_mul_isSelfAdjoint_inner (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hMu : IsUnit M) :
    (∀ x y : ι → 𝕜, star y ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ x)) = star ((M⁻¹ * A) *ᵥ y) ⬝ᵥ (M *ᵥ x)) ∧
      (A.PosDef → ∀ x : ι → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ x)))) := by
  have hMd : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hMu
  have hMM : M * (M⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hMd, Matrix.one_mul]
  have hBM : (M⁻¹ * A)ᴴ * M = A := by
    simp [conjTranspose_nonsing_inv, hA.eq, hM.eq, Matrix.mul_assoc, nonsing_inv_mul _ hMd]
  refine ⟨fun x y ↦ ?_, fun hApos x hx ↦ ?_⟩
  · rw [mulVec_mulVec, hMM, star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
      hBM]
  · rw [mulVec_mulVec, hMM]
    exact (RCLike.pos_iff.1 (hApos.dotProduct_mulVec_pos hx)).1

/-- *The spectral constants of a pencil.* For Hermitian {lean}`A` and positive definite {lean}`M`,
$`\gamma M \le A` in the Loewner order exactly when {lean}`γ` is at most every eigenvalue of
$`M^{-1} A`, and $`A \le \gamma M` exactly when {lean}`γ` is at least every eigenvalue of
$`M^{-1} A`. -/
theorem IsHermitian.posSemidef_sub_smul_iff (hA : A.IsHermitian) (hM : M.PosDef) (γ : ℝ) :
    ((A - γ • M).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * A), (γ : 𝕜) ≤ μ) ∧
      ((γ • M - A).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * A), μ ≤ (γ : 𝕜)) := by
  obtain ⟨P, hP⟩ := hM.exists_conjTranspose_mul_mul_eq_one
  have hPM : M * (P * Pᴴ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hP)
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).2 (isUnit_det_of_left_inverse hP)
  suffices h : ∀ B : Matrix ι ι 𝕜, B.IsHermitian → ∀ c : ℝ,
      ((B - c • M).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * B), (c : 𝕜) ≤ μ) by
    refine ⟨h A hA γ, ?_⟩
    -- the second equivalence is the first one for `-A` and `-γ`
    have hneg : γ • M - A = -A - (-γ) • M := by simp [sub_eq_add_neg, add_comm]
    have hspec (μ : 𝕜) : μ ∈ spectrum 𝕜 (M⁻¹ * -A) ↔ -μ ∈ spectrum 𝕜 (M⁻¹ * A) := by
      simp [← spectrum.neg_eq]
    rw [hneg, h (-A) hA.neg (-γ)]
    refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
    · simpa using h (-μ) ((hspec (-μ)).2 (by simpa using hμ))
    · simpa using neg_le_neg (h (-μ) ((hspec μ).1 hμ))
  intro B hB c
  -- congruence by `P` turns the pencil into the Hermitian matrix `Pᴴ * B * P - c`
  have hcong : star P * (B - c • M) * P = Pᴴ * B * P - algebraMap 𝕜 (Matrix ι ι 𝕜) c := by
    simp [star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, hP,
      Algebra.algebraMap_eq_smul_one]
  have hherm : (Pᴴ * B * P - algebraMap 𝕜 (Matrix ι ι 𝕜) c).IsHermitian := by
    rw [← hcong]
    exact isHermitian_conjTranspose_mul_mul P
      (hB.sub (hM.isHermitian.smul (IsSelfAdjoint.all c)))
  -- `M⁻¹ * B = P * (Pᴴ * B * P) * P⁻¹` is similar to `Pᴴ * B * P`
  have hspec : spectrum 𝕜 (M⁻¹ * B) = spectrum 𝕜 (Pᴴ * B * P) := by
    rw [← spectrum.units_conjugate' (u := hPu.unit)]
    simp [Matrix.inv_eq_right_inv hPM, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det P).1 hPu)]
  rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hPu, hcong, hspec,
    posSemidef_iff_isHermitian_and_spectrum_nonneg, ← spectrum.sub_singleton_eq]
  simp [hherm, Set.subset_def, sub_nonneg]

end Matrix
