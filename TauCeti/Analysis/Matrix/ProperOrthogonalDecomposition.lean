/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted proper orthogonal decomposition

For a snapshot matrix $`S` with $`n_s` columns $`u_i \in \mathbb{R}^{N_h}`, a weight $`X` and a
basis matrix $`W` with $`N` columns, {forward_lean}`Matrix.podError X S W` is the weighted residual
trace $`\operatorname{trace}(D^T(X, D))` with $`D = S - W W^T X S`. For positive definite $`X` it is
the sum $`\sum_i \|u_i - W W^T X u_i\|_X^2` of squared $`X`-norms, and for $`X`-orthonormal $`W`
($`W^T X W = 1`) the matrix $`W W^T X` is the $`X`-orthogonal projection onto the column space of
$`W`, so that {forward_lean (ns := Matrix)}`podError X S W` is the snapshot projection error. For
$`X = R^T R` with $`R` invertible and $`N \le N_h`, the least error over $`X`-orthonormal $`W` is
the squared singular-value tail $`\sum_{i \ge N} \sigma_i(R S)^2`. For $`R` invertible and
$`N \le \operatorname{rank} S` it is attained by the POD basis {forward_lean}`Matrix.podBasis R S`,
which applies $`R^{-1}` to the first $`N` left singular vectors of $`R S`.

## Main results

* {forward}`Matrix.podError`, {forward}`Matrix.podBasis`: the weighted residual trace and the POD
  basis, with {forward}`Matrix.podError_def` and {forward}`Matrix.podBasis_apply`.
* {forward}`Matrix.podError_transpose_mul_self_eq`:
  $`\operatorname{podError}(R^T R, S, W) = \|R S - (R W)(R W)^T (R S)\|_F^2`, for any (also
  rectangular) $`R`.
* {forward}`Matrix.tailSq_le_podError`: the lower bound
  $`\sum_{i \ge N} \sigma_i(R S)^2 \le \operatorname{podError}(R^T R, S, W)`, for every $`R` and
  every $`W`.
* {forward}`Matrix.isLeast_podError`: *weighted POD*, for $`R` invertible and $`N \le N_h` the least
  error over $`X`-orthonormal $`W` is {name}`Matrix.tailSq` of $`R S` and $`N`.
* {forward}`Matrix.podBasis_spec`: for $`R` invertible and $`N \le \operatorname{rank} S`, the POD
  basis is $`X`-orthonormal and attains the least error.

## Implementation notes

Since $`R (S - W W^T X S) = R S - (R W)(R W)^T (R S)`, the error is a squared Frobenius distance
from $`R S` to a matrix of rank at most $`N`, so Eckart–Young–Mirsky
({name}`Matrix.isLeast_rankApproximation_frobenius_sq`) gives the lower bound, for every $`W`. For
the attainment, a matrix $`Q` with $`N` orthonormal columns adapted to the left singular vectors of
$`R S` has $`Q(Q^T, R(S)) = \operatorname{truncSVD}(R(S), N)`
({name}`Matrix.exists_columns_leftSingularVector`), and $`W = R^{-1} Q` is $`X`-orthonormal with
$`R W = Q`. Below the rank of $`S` the POD basis is this $`W`.

The unweighted statement and its proof through Eckart–Young–Mirsky follow the file
NASC/ModelReduction/ReducedModels.lean of B. Braams,
[lean-NASC](https://github.com/bjbraams/lean-NASC) ({url}`https://github.com/bjbraams/lean-NASC`).

## References

* A. Quarteroni, A. Manzoni, F. Negri, *Reduced Basis Methods for Partial Differential
  Equations*, Springer, 2016, Propositions 6.1 and 6.2, pp. 125–127.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace Matrix

variable {Nh ns N : ℕ}

/-- The weighted residual trace {tactic}`trace(Dᵀ X D)`, $`D = S - W W^T X S`, of a basis matrix
{lean}`W` for the snapshot matrix {lean}`S` and the weight {lean}`X`. For positive definite
{lean}`X` and {lean}`X`-orthonormal {lean}`W` it is the snapshot projection error
$`\sum_i \|u_i - W W^T X u_i\|_X^2` over the columns $`u_i` of {lean}`S`. -/
def podError (X : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (W : Matrix (Fin Nh) (Fin N) ℝ) : ℝ :=
  ((S - W * Wᵀ * X * S)ᵀ * X * (S - W * Wᵀ * X * S)).trace

/-- Unfolds {name}`podError` to its trace formula, for any weight {lean}`X` and basis matrix
{lean}`W`. -/
theorem podError_def (X : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (W : Matrix (Fin Nh) (Fin N) ℝ) :
    podError X S W = ((S - W * Wᵀ * X * S)ᵀ * X * (S - W * Wᵀ * X * S)).trace :=
  (rfl)

/-- The POD basis $`R^{-1} [\zeta_0 | \cdots | \zeta_{N-1}]`, from the left singular vectors
$`\zeta_i` of $`R S` (zero at the indices with zero singular value). For {lean}`R` invertible and
{lean}`N ≤ rank S` it attains the least weighted error ({forward}`Matrix.podBasis_spec`). -/
def podBasis (R : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ) (hN : N ≤ ns) :
    Matrix (Fin Nh) (Fin N) ℝ :=
  Matrix.of fun a i ↦ (R⁻¹ *ᵥ (fun b ↦ (toEuclideanLin (R * S)).leftSingularVector
    ((Fin.castLE hN i).cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) b)) a

/-- The {lean}`i`-th column of the POD basis is $`R^{-1}` applied to the {lean}`i`-th left singular
vector of $`R S`. -/
theorem podBasis_apply (R : Matrix (Fin Nh) (Fin Nh) ℝ) (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (hN : N ≤ ns) (a : Fin Nh) (i : Fin N) :
    podBasis R S hN a i = (R⁻¹ *ᵥ (fun b ↦ (toEuclideanLin (R * S)).leftSingularVector
      ((Fin.castLE hN i).cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) b)) a :=
  (rfl)

open scoped Matrix.Norms.Frobenius in
/-- The weighted residual trace for the weight $`R^T R` is a squared Frobenius distance:
$`\operatorname{podError}(R^T R, S, W) = \|R S - (R W)(R W)^T (R S)\|_F^2`, for any (also
rectangular) {lean}`R`. -/
theorem podError_transpose_mul_self_eq {p : ℕ} (R : Matrix (Fin p) (Fin Nh) ℝ)
    (S : Matrix (Fin Nh) (Fin ns) ℝ) (W : Matrix (Fin Nh) (Fin N) ℝ) :
    podError (Rᵀ * R) S W = ‖R * S - (R * W) * (R * W)ᵀ * (R * S)‖ ^ 2 := by
  have hD : R * (S - W * Wᵀ * (Rᵀ * R) * S) = R * S - (R * W) * (R * W)ᵀ * (R * S) := by
    simp only [Matrix.mul_sub, transpose_mul, Matrix.mul_assoc]
  have h := frobenius_norm_sq_eq_trace (R * (S - W * Wᵀ * (Rᵀ * R) * S))ᵀ
  simp only [frobenius_norm_transpose, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [podError, ← hD, h, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The lower bound of weighted POD holds for every factor {lean}`R` and every basis matrix
{lean}`W`, orthonormal or not: the weighted residual trace for the weight $`R^T R` is at least the
squared singular-value tail of $`R S` from index {lean}`N`. -/
theorem tailSq_le_podError {p : ℕ} (S : Matrix (Fin Nh) (Fin ns) ℝ)
    (R : Matrix (Fin p) (Fin Nh) ℝ) (W : Matrix (Fin Nh) (Fin N) ℝ) :
    tailSq (R * S) N ≤ podError (Rᵀ * R) S W := by
  have hr : ((R * W) * (R * W)ᵀ * (R * S)).rank ≤ N :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_le_width _))
  open scoped Matrix.Norms.Frobenius in
  exact podError_transpose_mul_self_eq R S W ▸
    (isLeast_rankApproximation_frobenius_sq (R * S) N).2 ⟨_, hr, rfl⟩

/-- For {lean}`R` invertible and a matrix {lean}`Q` with orthonormal columns that projects $`R S`
onto its truncated singular value expansion, $`W = R^{-1} Q` is $`R^T R`-orthonormal and attains the
squared singular-value tail. -/
private theorem inv_mul_isOrthonormal_and_podError_eq (S : Matrix (Fin Nh) (Fin ns) ℝ)
    {R : Matrix (Fin Nh) (Fin Nh) ℝ} (hR : IsUnit R) {Q : Matrix (Fin Nh) (Fin N) ℝ}
    (hQ : Qᴴ * Q = 1) (hQA : Q * Qᴴ * (R * S) = truncSVD (R * S) N) :
    (R⁻¹ * Q)ᵀ * (Rᵀ * R) * (R⁻¹ * Q) = 1 ∧
      podError (Rᵀ * R) S (R⁻¹ * Q) = tailSq (R * S) N := by
  rw [conjTranspose_eq_transpose_of_trivial] at hQ hQA
  have hW : R * (R⁻¹ * Q) = Q :=
    mul_nonsing_inv_cancel_left R Q ((isUnit_iff_isUnit_det R).mp hR)
  have hG : (R⁻¹ * Q)ᵀ * (Rᵀ * R) * (R⁻¹ * Q) = (R * (R⁻¹ * Q))ᵀ * (R * (R⁻¹ * Q)) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  refine ⟨by rw [hG, hW, hQ], ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rw [podError_transpose_mul_self_eq, hW, hQA, frobenius_norm_sub_truncSVD_sq]

/-- *Weighted POD* (Quarteroni–Manzoni–Negri, Proposition 6.2): for $`X = R^T R` with {lean}`R`
invertible and $`N \le N_h`, the least snapshot projection error over $`X`-orthonormal $`W` is the
squared singular-value tail of $`R S` from index {lean}`N`. -/
theorem isLeast_podError (S : Matrix (Fin Nh) (Fin ns) ℝ) (R : Matrix (Fin Nh) (Fin Nh) ℝ)
    (hR : IsUnit R) (hN : N ≤ Nh) :
    IsLeast {e : ℝ | ∃ W : Matrix (Fin Nh) (Fin N) ℝ, Wᵀ * (Rᵀ * R) * W = 1 ∧
      e = podError (Rᵀ * R) S W} (tailSq (R * S) N) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQA, -⟩ := exists_columns_leftSingularVector (R * S)
      (hN.trans (Fintype.card_fin Nh).ge)
    obtain ⟨hW, he⟩ := inv_mul_isOrthonormal_and_podError_eq S hR hQ hQA
    exact ⟨R⁻¹ * Q, hW, he.symm⟩
  · rintro _ ⟨W, -, rfl⟩
    exact tailSq_le_podError S R W

/-- The POD basis is $`X`-orthonormal and attains the least error, for $`X = R^T R` with {lean}`R`
invertible and {lean}`N` at most the rank of {lean}`S`. -/
theorem podBasis_spec (S : Matrix (Fin Nh) (Fin ns) ℝ) (R : Matrix (Fin Nh) (Fin Nh) ℝ)
    (hR : IsUnit R) (hN : N ≤ S.rank) :
    (podBasis R S (hN.trans (S.rank_le_width)))ᵀ * (Rᵀ * R) *
        podBasis R S (hN.trans (S.rank_le_width)) = 1 ∧
      podError (Rᵀ * R) S (podBasis R S (hN.trans (S.rank_le_width))) = tailSq (R * S) N := by
  have hrank : (R * S).rank = S.rank :=
    rank_mul_eq_right_of_isUnit_det R S ((isUnit_iff_isUnit_det R).mp hR)
  obtain ⟨Q, hQ, hQA, hcol⟩ := exists_columns_leftSingularVector (R * S)
    (hN.trans (S.rank_le_card_height))
  -- below the rank of `S`, the POD basis is `R⁻¹ Q`
  have hpod : podBasis R S (hN.trans (S.rank_le_width)) = R⁻¹ * Q := by
    ext a j
    let i := (Fin.castLE (hN.trans S.rank_le_width) j).cast
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
    have hi : (i : ℕ) = j := by simp only [i, Fin.val_cast, Fin.val_castLE]
    have hσ : (toEuclideanLin (R * S)).singularValues i ≠ 0 := by
      rw [Ne, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin, hrank, hi, not_le]
      exact j.isLt.trans_le hN
    rw [podBasis_apply, Matrix.mul_apply, ← hcol i j hi hσ]
    simp only [mulVec, dotProduct]
  rw [hpod]
  exact inv_mul_isOrthonormal_and_podError_eq S hR hQ hQA

end Matrix
