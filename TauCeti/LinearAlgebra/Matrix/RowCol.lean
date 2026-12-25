/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.RowCol
import scripts.DocRoles

set_option doc.verso true

/-!
# Rows and columns of matrices

{forward}`Matrix.updateCol_mul_updateCol_apply_self` computes the replaced column of a product of
matrices with the same column replaced, when the new column of the right factor is $`1` at that
index and supported on a set of rows together with it. {forward}`Matrix.eq_transpose_of_fin_one`
writes a matrix with one column as the transpose of the row matrix of that column.
{forward}`Matrix.submatrix_zero_succAbove_of_vecCons` and
{forward}`Matrix.submatrix_succ_succAbove_of_vecCons` delete a column of the matrix $`(v, A)`
obtained by prepending a column $`v` to $`A`. {forward}`Matrix.mul_of_label_eq_of_label_mul`
assembles an intertwining identity row by row when the left multiplier preserves the row labels.

For the single column $`vc = \operatorname{replicateCol}(\iota, v)` of a vector $`v` ($`\iota` with
one element) and a square matrix $`A`,
{forward}`Matrix.conjTranspose_replicateCol_mul_mul_replicateCol` computes the $`1 \times 1` matrix
$`vc^{\mathsf{H}} A \, vc` as the scalar $`\operatorname{star}(v) \cdot_{v} (A \ast_{v} v)`, the
value at $`v` of the sesquilinear form of $`A`, and
{forward}`Matrix.replicateCol_mul_conjTranspose_replicateCol_mul` the rank-one matrix
$`vc \, (vc^{\mathsf{H}} A)` as
$`\operatorname{vecMulVec}(v, \operatorname{vecMul}(\operatorname{star}(v), A))`.
-/

public section

namespace Matrix

/-- Replacing column {lean}`i` of {lean}`P` by {lean}`v` makes the {lean}`i`-th diagonal entry of
the congruence of {lean}`b` equal to the value of its form at {lean}`v`. -/
@[simp]
theorem conjTranspose_mul_mul_updateCol_apply_self {m n R : Type*} [Fintype m]
    [DecidableEq n] [NonUnitalSemiring R] [Star R]
    (P : Matrix m n R) (b : Matrix m m R) (i : n) (v : m → R) :
    ((updateCol P i v)ᴴ * b * updateCol P i v) i i = star v ⬝ᵥ b *ᵥ v := by
  rw [mul_mul_apply, ← updateRow_conjTranspose, updateRow_self,
    ← updateRow_transpose, updateRow_self]

/-- The column {lean}`a` of a product of matrices with replaced columns {lean}`a`, when the new
column {lean}`y` of the right factor is $`1` at {lean}`a` and supported on {lean}`S ∪ {a}`. -/
theorem updateCol_mul_updateCol_apply_self {l p T : Type*} [NonAssocSemiring T] [Fintype p]
    [DecidableEq p] {J : Matrix l p T} {H : Matrix p p T} (a : p) (x : l → T) (y : p → T)
    (S : Finset p) (haS : a ∉ S) (hya : y a = 1) (hy : ∀ k, k ∉ S → k ≠ a → y k = 0) (i : l) :
    (J.updateCol a x * H.updateCol a y) i a = x i + ∑ k ∈ S, J i k * y k := by
  simp only [Matrix.mul_apply, updateCol_self, updateCol_apply]
  have hterm (k : p) : (if k = a then x i else J i k) * y k =
      (if k = a then x i else 0) + if k ∈ S then J i k * y k else 0 := by
    by_cases hka : k = a
    · subst hka
      simp [hya, haS]
    · by_cases hk : k ∈ S
      · simp [hka, hk]
      · simp [hka, hk, hy k hk hka]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

/-- A matrix with one column is the transpose of the row matrix of its column $`0`. -/
theorem eq_transpose_of_fin_one {m R : Type*} (A : Matrix m (Fin 1) R) :
    A = (of ![fun r => A r 0])ᵀ := by
  ext r c
  fin_cases c
  rfl

/-- Deleting the first column of the matrix $`(v, A)`, with first column {lean}`v` followed by the
columns of {lean}`A`, gives back {lean}`A`. -/
theorem submatrix_zero_succAbove_of_vecCons {m R : Type*} (v : m → R) {p : ℕ}
    (A : Matrix m (Fin p) R) :
    (of fun r ↦ vecCons (v r) (A r)).submatrix id (0 : Fin (p + 1)).succAbove = A := by
  ext r c
  simp

/-- Deleting the column $`i + 1` of the matrix $`(v, A)` gives $`(v, A')`, where $`A'` is {lean}`A`
with its column {lean}`i` deleted. -/
theorem submatrix_succ_succAbove_of_vecCons {m R : Type*} (v : m → R) {p : ℕ}
    (A : Matrix m (Fin (p + 1)) R) (i : Fin (p + 1)) :
    (of fun r ↦ vecCons (v r) (A r)).submatrix id i.succ.succAbove =
      of fun r ↦ vecCons (v r) (A.submatrix id i.succAbove r) := by
  ext r c
  cases c using Fin.cases <;> simp

/-- Row selection preserves a matrix intertwining identity if the left multiplier has no
entries between distinct row labels and zero absorbs multiplication on the left. The right
multiplier can be rectangular and need not preserve labels. -/
theorem mul_of_label_eq_of_label_mul {R m n p ι : Type*} [AddCommMonoid R] [Mul R]
    [Fintype m] [Fintype p] (L : Matrix m m R) (Q : Matrix p n R)
    (label : m → ι) (A : ι → Matrix m n R) (B : ι → Matrix m p R)
    (hzero : ∀ a : R, 0 * a = 0)
    (hL : ∀ i j, label i ≠ label j → L i j = 0) (h : ∀ t, L * A t = B t * Q) :
    L * of (fun i j ↦ A (label i) i j) = of (fun i j ↦ B (label i) i j) * Q := by
  refine Matrix.ext fun i j ↦ ?_
  calc
    (L * of (fun i j ↦ A (label i) i j)) i j = (L * A (label i)) i j := by
      simp only [Matrix.mul_apply, of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : label i = label k
      · rw [hk]
      · simp only [hL i k hk, hzero]
    _ = (B (label i) * Q) i j := by rw [h]
    _ = (of (fun i j ↦ B (label i) i j) * Q) i j := by
      simp only [Matrix.mul_apply, of_apply]

section Form

variable {ι m R : Type*} [Unique ι] [Fintype m] [Semiring R] [StarRing R]

/-- For the column $`vc = \operatorname{replicateCol}(\iota, v)` of a vector {lean}`v`, the
$`1 \times 1` matrix $`vc^{\mathsf{H}} A \, vc` is the scalar {lean}`star v ⬝ᵥ A *ᵥ v`, the value at
{lean}`v` of the sesquilinear form of {lean}`A`. -/
theorem conjTranspose_replicateCol_mul_mul_replicateCol [DecidableEq ι] (v : m → R)
    (A : Matrix m m R) :
    (replicateCol ι v)ᴴ * A * replicateCol ι v = (star v ⬝ᵥ A *ᵥ v) • (1 : Matrix ι ι R) := by
  ext i i'
  obtain rfl := Subsingleton.elim i i'
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, conjTranspose_replicateCol]
  simp [Matrix.mul_apply, dotProduct]

/-- For the column $`vc = \operatorname{replicateCol}(\iota, v)` of a vector {lean}`v`, the rank-one
matrix $`vc \, (vc^{\mathsf{H}} A)` is {lean}`vecMulVec v (star v ᵥ* A)`. -/
theorem replicateCol_mul_conjTranspose_replicateCol_mul (v : m → R) (A : Matrix m m R) :
    replicateCol ι v * ((replicateCol ι v)ᴴ * A) = vecMulVec v (star v ᵥ* A) := by
  rw [vecMulVec_eq ι, replicateRow_vecMul, conjTranspose_replicateCol]

end Form

end Matrix
