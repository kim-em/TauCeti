/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of block-column matrices with fixed columns

Let $`Z \in \operatorname{Matrix}(L, N, R)` be a block of fixed columns and
$`e : L \simeq a \oplus N` an ordering of the columns of the square matrix $`(X \mid Z)`, with
variable columns $`X \in \operatorname{Matrix}(L, a, R)`. If a square matrix $`U` reordered by $`e`
has a first row block annihilating $`Z`, then $`U \cdot (X \mid Z)` is block triangular, and
$`\det U \cdot \det (X \mid Z)` is the product of the two diagonal block determinants; when
$`U \cdot V = 1`, $`\det (X \mid Z)` is $`\det V` times that product. Over a field, choosing $`U` as
the inverse of one nonsingular completion $`(X_0 | Z)` shows that $`X \mapsto \det (X | Z)` is a
constant multiple of a single determinant $`\det (Y \cdot X)`.

## Main results

* {forward}`Matrix.det_mul_det_fromCols_submatrix`: if the first row block of $`U` with rows
  reordered by $`e^{-1}` annihilates $`Z`, then $`\det U \cdot \det (X \mid Z)` is the product of
  the diagonal block determinants.
* {forward}`Matrix.det_fromCols_submatrix_eq_of_mul_eq_one`: the same with $`U \cdot V = 1`, solved
  for $`\det (X \mid Z)`.
* {forward}`Matrix.exists_det_fromCols_submatrix_eq_mul_det`: over a field there are $`\gamma` and
  $`Y` with $`\det (X \mid Z) = \gamma \cdot \det (Y \cdot X)` for every $`X`.

## References

Adapted from the source's determinant product lemma and the source's field existence lemma in
[src/New/OneLift/ComparisonOperator/DeterminantProducts.lean][DeterminantProducts] of
{url}`https://github.com/leanprover-community/riemann-hypothesis` at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from
{url}`https://github.com/lsernau/grh-lean`. There the field version clears the columns of $`Z` with
a unimodular matrix; here it inverts one nonsingular completion of $`Z`, and the factorisation is
stated without the transpose.

[DeterminantProducts]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/OneLift/ComparisonOperator/DeterminantProducts.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace Matrix

variable {L a N : Type*} [Fintype L] [DecidableEq L] [Fintype a] [DecidableEq a]

/-- If the first row block of {lean}`U`, with rows reordered by {lean}`e`, annihilates {lean}`Z`,
then $`U \cdot (X \mid Z)` is block lower triangular after reordering, so
$`\det U \cdot \det (X \mid Z)` is the product of the determinants of its two diagonal blocks. -/
theorem det_mul_det_fromCols_submatrix {R : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (e : L ≃ a ⊕ N) (U : Matrix L L R) (X : Matrix L a R) (Z : Matrix L N R)
    (h : (U.submatrix e.symm id).toRows₁ * Z = 0) :
    U.det * ((fromCols X Z).submatrix id e).det =
      ((U.submatrix e.symm id).toRows₁ * X).det * ((U.submatrix e.symm id).toRows₂ * Z).det := by
  let Q := U.submatrix e.symm id
  have h_blocks : U * (fromCols X Z).submatrix id e =
      (fromBlocks (Q.toRows₁ * X) 0 (Q.toRows₂ * X) (Q.toRows₂ * Z)).submatrix e e := by
    rw [← h, ← fromRows_mul_fromCols, fromRows_toRows, ← submatrix_mul_equiv Q _ e (.refl L) e]
    simp [Q]
  rw [← det_mul, h_blocks, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- If $`U \cdot V = 1` and the first row block of {lean}`U`, with rows reordered by {lean}`e`,
annihilates {lean}`Z`, then $`\det (X \mid Z)` is {lean}`det V` times the product of the
determinants of the two diagonal blocks of $`U \cdot (X \mid Z)`. -/
theorem det_fromCols_submatrix_eq_of_mul_eq_one {R : Type*} [CommRing R] [Fintype N]
    [DecidableEq N] (e : L ≃ a ⊕ N) {U V : Matrix L L R} (hUV : U * V = 1) (X : Matrix L a R)
    (Z : Matrix L N R) (h : (U.submatrix e.symm id).toRows₁ * Z = 0) :
    ((fromCols X Z).submatrix id e).det =
      V.det * ((U.submatrix e.symm id).toRows₁ * X).det *
        ((U.submatrix e.symm id).toRows₂ * Z).det := by
  have h_unit : V.det * U.det = 1 := by rw [← det_mul, mul_eq_one_comm.mp hUV, det_one]
  linear_combination V.det * det_mul_det_fromCols_submatrix e U X Z h -
    ((fromCols X Z).submatrix id e).det * h_unit

/-- Over a field, the determinant of $`(X \mid Z)` with fixed columns {lean}`Z`, columns ordered by
{lean}`e`, is $`\gamma \cdot \det (Y \cdot X)` for one scalar $`\gamma` and one matrix $`Y`
independent of $`X`. -/
theorem exists_det_fromCols_submatrix_eq_mul_det {K : Type*} [Field K] (e : L ≃ a ⊕ N)
    (Z : Matrix L N K) :
    ∃ (γ : K) (Y : Matrix a L K), ∀ X : Matrix L a K,
      ((fromCols X Z).submatrix id e).det = γ * (Y * X).det := by
  classical
  have : Fintype N :=
    .ofInjective (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  by_cases h_zero : ∀ X : Matrix L a K, ((fromCols X Z).submatrix id e).det = 0
  · exact ⟨0, 0, fun X ↦ by rw [h_zero X, zero_mul]⟩
  obtain ⟨X₀, hX₀⟩ := not_forall.mp h_zero
  let M₀ := (fromCols X₀ Z).submatrix id e
  -- The rows of `M₀⁻¹`, reordered by `e`, are dual to the columns of `(X₀ | Z)`.
  let Q := M₀⁻¹.submatrix e.symm id
  have hQ : Q * fromCols X₀ Z = 1 := calc
    Q * fromCols X₀ Z = (M₀⁻¹ * M₀).submatrix e.symm e.symm := by
      rw [← submatrix_mul_equiv _ _ _ (.refl L)]
      simp [Q, M₀]
    _ = 1 := by rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX₀), submatrix_one_equiv]
  have hQ₁ : Q.toRows₁ * Z = 0 := by
    rw [← toRows₁_fromRows (Q.toRows₁ * Z) (Q.toRows₂ * Z), ← fromRows_mul, fromRows_toRows]
    ext i j
    simpa using congrFun (congrFun hQ (.inl i)) (.inr j)
  refine ⟨M₀.det * (Q.toRows₂ * Z).det, Q.toRows₁, fun X ↦ ?_⟩
  rw [det_fromCols_submatrix_eq_of_mul_eq_one e
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX₀)) X Z hQ₁]
  ring

end Matrix
