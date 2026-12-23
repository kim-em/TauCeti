/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Matrix.JacobiSOR
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.Matrix.DiscreteLyapunov
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# The theorem of Ostrowski and Reich

Let $`A` be a Hermitian positive definite matrix over $`\mathbb{R}` or $`\mathbb{C}` of size at
least one, and $`\omega` a real relaxation parameter. The successive over-relaxation (SOR) iterates
{name}`Matrix.sorIterate` converge to the solution $`A^{-1} b` of $`A x = b` for every right-hand
side $`b` and every starting vector if and only if $`0 < \omega < 2`. The theorem is due to Reich
for the Gauss–Seidel iteration $`\omega = 1` and to Ostrowski in general.

Write $`A = D + L + U` with $`D` the diagonal, $`L` the strictly lower and $`U` the strictly upper
triangular part, $`N = D + \omega \cdot L` and $`B = N^{-1} \cdot A`, so that the SOR matrix is
$`G = 1 - \omega \cdot B` ({name}`Matrix.sorMatrix_eq_one_sub_smul_nonsing_inv_mul`). For Hermitian
$`A` and self-adjoint $`\omega`, the energy identity of a relaxed splitting
({name}`IsSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul`) and $`U = L^{\mathsf{H}}` give
the identity

  $`A - G^{\mathsf{H}} A G = (\omega (2 - \omega)) \cdot (B^{\mathsf{H}} D B)`.

For positive definite $`A` and $`0 < \omega < 2` the right side is positive definite, so $`G`
strictly decreases the energy form $`x \mapsto \operatorname{re}(x^{*} \cdot A x)`, and its powers
tend to zero by {name}`Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`.
Conversely, if the powers of $`G` tend to zero then so do the powers of $`\det G = (1 - \omega)^n`,
which forces $`\|1 - \omega\| < 1` when $`n \ge 1`; this direction needs only nonzero diagonal
entries.

## Main results

* {forward}`Matrix.sub_conjTranspose_sorMatrix_mul_mul_sorMatrix`: the identity
  $`A - G^{\mathsf{H}} A G = (\omega (2 - \omega)) \cdot (B^{\mathsf{H}} D B)`.
* {forward}`Matrix.norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix`: if the powers of the
  SOR matrix tend to zero, then $`\|1 - \omega\| < 1`.
* {forward}`Matrix.isTopologicallyNilpotent_sorMatrix_iff`: for positive definite $`A` of size at
  least one, the powers of the SOR matrix tend to zero if and only if $`0 < \omega < 2`.
* {forward}`Matrix.tendsto_sorIterate_of_posDef`: for positive definite $`A` and $`0 < \omega < 2`,
  the SOR iterates tend to $`A^{-1} b`.
* {forward}`Matrix.forall_tendsto_sorIterate_iff`: the theorem of Ostrowski and Reich.

## References

* Yousef Saad, _Iterative Methods for Sparse Linear Systems_, second edition, SIAM, 2003:
  Theorem 4.10, p. 122, for the direction from $`0 < \omega < 2` to convergence.
* A. M. Ostrowski, _On the linear iteration procedures for symmetric matrices_, Rend. Mat. e
  Appl. (5) 14 (1954), 140–163.
* E. Reich, *On the convergence of the classical iterative method of solving linear simultaneous
  equations*, Ann. Math. Statistics 20 (1949), 448–451.
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section StarRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- The energy identity of the SOR iteration: for a Hermitian matrix {lean}`A` whose diagonal
entries are units and a self-adjoint relaxation parameter {lean}`ω`, the SOR matrix
$`G = \operatorname{sorMatrix}(A, \omega)` satisfies
$`A - G^{\mathsf{H}} A G = (\omega (2 - \omega)) \cdot (B^{\mathsf{H}} D B)`, where $`D` and $`L`
are the diagonal and the strictly lower triangular parts of {lean}`A` and
$`B = (D + \omega \cdot L)^{-1} \cdot A`. -/
theorem sub_conjTranspose_sorMatrix_mul_mul_sorMatrix {A : Matrix ι ι R} (hA : A.IsHermitian)
    (hAd : ∀ i, IsUnit (A i i)) {ω : R} (hω : IsSelfAdjoint ω) :
    A - (sorMatrix A ω)ᴴ * A * sorMatrix A ω =
      (ω * (2 - ω)) • (((diagonal A.diag + ω • strictLowerPart A)⁻¹ * A)ᴴ * diagonal A.diag *
        ((diagonal A.diag + ω • strictLowerPart A)⁻¹ * A)) := by
  rw [sorMatrix_eq_one_sub_smul_nonsing_inv_mul hAd]
  set N := diagonal A.diag + ω • strictLowerPart A
  set B := N⁻¹ * A
  have hNB : N * B = A :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_diagonal_add_smul_strictLowerPart hAd ω)
  -- `Nᴴ = D + ω • U`, since `D` is self-adjoint and `Lᴴ = U` for Hermitian `A`.
  have hND : N + Nᴴ = 2 • diagonal A.diag + ω • (strictLowerPart A + strictUpperPart A) := by
    simp only [N, conjTranspose_add, conjTranspose_smul, hω.star_eq, hA.diagonal_diag.eq,
      conjTranspose_strictLowerPart, hA.eq]
    module
  have hA' : A = diagonal A.diag + (strictLowerPart A + strictUpperPart A) := by
    rw [← add_assoc, diagonal_diag_add_strictLowerPart_add_strictUpperPart]
  -- The energy identity of the relaxed splitting gives `Bᴴ * (ω • (N + Nᴴ) - (ω * ω) • A) * B`.
  have hE := hA.isSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul hNB hω
  -- `star X` is `Xᴴ` for a matrix `X`, by `Matrix.star_eq_conjTranspose`.
  simp only [star_eq_conjTranspose] at hE
  -- The middle factor is `(ω * (2 - ω)) • D`, by `A = D + (L + U)`.
  have hmid : ω • (N + Nᴴ) - (ω * ω) • A = (ω * (2 - ω)) • diagonal A.diag := by
    rw [hND, congrArg (fun X : Matrix ι ι R ↦ (ω * ω) • X) hA']
    module
  rw [hE, congrArg (fun X : Matrix ι ι R ↦ Bᴴ * X * B) hmid, Matrix.mul_smul, Matrix.smul_mul]

end StarRing

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [Nonempty ι]

/-- If the powers of the SOR matrix of a matrix {lean}`A` of size at least one with nonzero diagonal
entries tend to zero, then $`\|1 - \omega\| < 1`: the powers of
$`\det(\operatorname{sorMatrix}(A, \omega)) = (1 - \omega)^n` tend to zero. -/
theorem norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix {A : Matrix ι ι 𝕜}
    (hA : ∀ i, A i i ≠ 0) {ω : 𝕜} (h : IsTopologicallyNilpotent (sorMatrix A ω)) :
    ‖1 - ω‖ < 1 := by
  have hdet := ((continuous_id.matrix_det).tendsto 0).comp h
  simp only [Function.comp_def, id, det_pow, det_zero,
    det_sorMatrix fun i ↦ (hA i).isUnit] at hdet
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α := ι)), ← norm_pow]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 hdet

end NormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- For a positive definite matrix {lean}`A` and a real relaxation parameter $`0 < \omega < 2`, the
matrix $`A - G^{\mathsf{H}} A G` is positive definite, where
$`G = \operatorname{sorMatrix}(A, \omega)`: the SOR matrix strictly contracts the energy form
$`x \mapsto \operatorname{re}(x^{*} \cdot A x)`. -/
theorem posDef_sub_conjTranspose_sorMatrix_mul_mul_sorMatrix (hA : A.PosDef) {ω : ℝ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) :
    (A - (sorMatrix A ω)ᴴ * A * sorMatrix A ω).PosDef := by
  have hAd (i : ι) : IsUnit (A i i) := hA.diag_pos.ne'.isUnit
  rw [sub_conjTranspose_sorMatrix_mul_mul_sorMatrix hA.isHermitian hAd
    (RCLike.conj_ofReal ω), ← RCLike.ofReal_ofNat, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul,
    ← RCLike.real_smul_eq_coe_smul]
  refine PosDef.smul ?_ (mul_pos hω₀ (sub_pos.2 hω₂))
  refine (posDef_diagonal_iff.2 fun i ↦ hA.diag_pos).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ?_)
  exact (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2
    (isUnit_det_diagonal_add_smul_strictLowerPart hAd (ω : 𝕜)))).mul hA.isUnit

/-- For a positive definite matrix {lean}`A` and a real relaxation parameter $`0 < \omega < 2`, the
powers of the SOR matrix tend to zero. -/
theorem isTopologicallyNilpotent_sorMatrix_of_posDef (hA : A.PosDef) {ω : ℝ} (hω₀ : 0 < ω)
    (hω₂ : ω < 2) : IsTopologicallyNilpotent (sorMatrix A ω) :=
  isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hA.posSemidef
    (posDef_sub_conjTranspose_sorMatrix_mul_mul_sorMatrix hA hω₀ hω₂)

/-- For a positive definite matrix {lean}`A` of size at least one and a real relaxation parameter
{lean}`ω`, the powers of the SOR matrix tend to zero if and only if $`0 < \omega < 2`. -/
theorem isTopologicallyNilpotent_sorMatrix_iff [Nonempty ι] (hA : A.PosDef) {ω : ℝ} :
    IsTopologicallyNilpotent (sorMatrix A ω) ↔ 0 < ω ∧ ω < 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isTopologicallyNilpotent_sorMatrix_of_posDef hA h.1 h.2⟩
  have h₁ := norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix
    (fun i ↦ hA.diag_pos.ne') h
  rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_lt_iff] at h₁
  constructor <;> linarith

/-- The direction of the theorem of Ostrowski and Reich from $`0 < \omega < 2` to convergence: for a
positive definite matrix {lean}`A` and a real relaxation parameter $`0 < \omega < 2`, the SOR
iterates converge to the solution {lean}`A⁻¹ *ᵥ b` of $`A x = b` from every starting vector
{lean}`x₀` (Saad, Theorem 4.10). -/
theorem tendsto_sorIterate_of_posDef (hA : A.PosDef) {ω : ℝ} (hω₀ : 0 < ω) (hω₂ : ω < 2)
    (b x₀ : ι → 𝕜) : Tendsto (sorIterate A ω b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  rw [sorIterate_def]
  refine tendsto_stationaryIterate_of_isFixedPt _ _ _
    (isTopologicallyNilpotent_sorMatrix_of_posDef hA hω₀ hω₂) ?_
  rw [isFixedPt_sorMatrix_iff (fun i ↦ hA.diag_pos.ne'.isUnit)
    (mem_nonZeroDivisors_of_ne_zero (RCLike.ofReal_ne_zero.2 hω₀.ne')), mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), one_mulVec]

/-- The theorem of Ostrowski and Reich: for a positive definite matrix {lean}`A` of size at least
one and a real relaxation parameter {lean}`ω`, the SOR iterates converge to the solution $`A^{-1} b`
of $`A x = b` for every right-hand side $`b` and every starting vector $`x_0` if and only if
$`0 < \omega < 2`. -/
theorem forall_tendsto_sorIterate_iff [Nonempty ι] (hA : A.PosDef) {ω : ℝ} :
    (∀ b x₀ : ι → 𝕜, Tendsto (sorIterate A ω b x₀) atTop (𝓝 (A⁻¹ *ᵥ b))) ↔ 0 < ω ∧ ω < 2 := by
  refine ⟨fun h ↦ (isTopologicallyNilpotent_sorMatrix_iff hA).1 ?_,
    fun h b x₀ ↦ tendsto_sorIterate_of_posDef hA h.1 h.2 b x₀⟩
  -- With `b = 0` the iterates are `sorMatrix A ω ^ k *ᵥ x₀`, and they tend to `0`.
  refine tendsto_iff_forall_tendsto_mulVec.2 fun x₀ ↦ ?_
  have h₀ := h 0 x₀
  simp only [sorIterate_def, mulVec_zero, smul_zero] at h₀
  rw [zero_mulVec]
  exact h₀.congr fun k ↦ by simp [stationaryIterate_eq]

end RCLike

end Matrix
