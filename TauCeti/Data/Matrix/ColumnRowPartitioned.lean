/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Fin.Tuple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Partitioned matrices indexed by {forward_lean}`Fin (m + n)`

Mathlib's {name}`Matrix.fromRows`, {name}`Matrix.fromCols` and {name}`Matrix.fromBlocks` are indexed
by sum types. Reindexed along {name}`finSumFinEquiv`, they become matrices indexed by
{forward_lean}`Fin (m + n)`, and their products with a vector are read off with {name}`Fin.append`,
{name}`Fin.castAdd` and {name}`Fin.natAdd` instead of {name}`Sum.elim`, {name}`Sum.inl` and
{name}`Sum.inr`.

## Main results

* {forward}`Matrix.reindex_fromRows_mulVec`: stacking the rows of $`A_1` above those of $`A_2`
  stacks the products $`A_1 v` and $`A_2 v`.
* {forward}`Matrix.reindex_fromCols_mulVec`: placing the columns of $`B_1` before those of $`B_2`
  sends $`v` to $`B_1 v_1 + B_2 v_2`, for the two parts $`v_1` and $`v_2` of $`v`.
* {forward}`Matrix.reindex_fromBlocks_mulVec`: the product of a $`2 \times 2` block matrix with a
  vector.
* {forward}`Matrix.reindex_fromBlocks_zero_zero_mulVec_append`: a block diagonal matrix acts
  blockwise on a concatenated vector.

A $`3 \times 3` block matrix on $`(l \oplus m) \oplus n` whose off-diagonal parts are given by
{name}`Matrix.fromRows` and {name}`Matrix.fromCols` is regrouped as a block matrix on
$`l \oplus (m \oplus n)` along {name}`Equiv.sumAssoc`.

* {forward}`Matrix.fromBlocks_fromBlocks_submatrix_sumAssoc_symm`: the regrouped blocks.

Taking blocks of rows or columns commutes with {name}`Matrix.map` ({forward}`Matrix.toCols₁_map` and
its variants).
-/

public section

namespace Matrix

variable {R : Type*}

/-- Stacking the rows of {lean}`A₁` above those of {lean}`A₂`, indexed by {lean}`Fin (m₁ + m₂)`,
stacks the products of {lean}`A₁` and {lean}`A₂` with a vector. -/
theorem reindex_fromRows_mulVec [Semiring R] {m₁ m₂ : ℕ} {n : Type*} [Fintype n]
    (A₁ : Matrix (Fin m₁) n R) (A₂ : Matrix (Fin m₂) n R) (v : n → R) :
    reindex finSumFinEquiv (Equiv.refl n) (fromRows A₁ A₂) *ᵥ v =
      Fin.append (A₁ *ᵥ v) (A₂ *ᵥ v) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.coe_refl,
    Function.comp_id, fromRows_mulVec, Fin.sumElim_comp_finSumFinEquiv_symm]

/-- Placing the columns of {lean}`B₁` before those of {lean}`B₂`, indexed by {lean}`Fin (n₁ + n₂)`,
sends {lean}`v` to $`B_1 v_1 + B_2 v_2`, where $`v_1` and $`v_2` are the first {lean}`n₁` and the
last {lean}`n₂` entries of {lean}`v`. -/
theorem reindex_fromCols_mulVec [Semiring R] {m : Type*} {n₁ n₂ : ℕ}
    (B₁ : Matrix m (Fin n₁) R) (B₂ : Matrix m (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex (Equiv.refl m) finSumFinEquiv (fromCols B₁ B₂) *ᵥ v =
      B₁ *ᵥ (v ∘ Fin.castAdd n₂) + B₂ *ᵥ (v ∘ Fin.natAdd n₁) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, fromCols_mulVec]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The product of the $`2 \times 2` block matrix with blocks {lean}`A`, {lean}`B`, {lean}`C`,
{lean}`D`, indexed by {lean}`Fin (m₁ + m₂)` and {lean}`Fin (n₁ + n₂)`, with a vector {lean}`v` whose
first {lean}`n₁` and last {lean}`n₂` entries are $`v_1` and $`v_2` stacks $`A v_1 + B v_2` above
$`C v_1 + D v_2`. -/
theorem reindex_fromBlocks_mulVec [NonUnitalNonAssocSemiring R] {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) (v : Fin (n₁ + n₂) → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D) *ᵥ v =
      Fin.append (A *ᵥ (v ∘ Fin.castAdd n₂) + B *ᵥ (v ∘ Fin.natAdd n₁))
        (C *ᵥ (v ∘ Fin.castAdd n₂) + D *ᵥ (v ∘ Fin.natAdd n₁)) := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec,
    Fin.sumElim_comp_finSumFinEquiv_symm]
  simp only [Function.comp_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The block diagonal matrix with blocks {lean}`A` and {lean}`D`, indexed by {lean}`Fin (n₁ + n₂)`,
sends the concatenation of {lean}`x` and {lean}`y` to the concatenation of {lean}`A *ᵥ x` and
{lean}`D *ᵥ y`. -/
theorem reindex_fromBlocks_zero_zero_mulVec_append [NonUnitalNonAssocSemiring R] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) R) (D : Matrix (Fin n₂) (Fin n₂) R) (x : Fin n₁ → R)
    (y : Fin n₂ → R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D) *ᵥ Fin.append x y =
      Fin.append (A *ᵥ x) (D *ᵥ y) := by
  rw [reindex_fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

/-- Reassociating the row index type $`(l \oplus m) \oplus n` and the column index type
$`(l' \oplus m') \oplus n'` of a $`3 \times 3` block matrix to $`l \oplus (m \oplus n)` and
$`l' \oplus (m' \oplus n')` regroups its nine blocks. -/
theorem fromBlocks_fromBlocks_submatrix_sumAssoc_symm {l m n l' m' n' : Type*}
    (K : Matrix l l' R) (F₁ : Matrix l m' R) (G₁ : Matrix m l' R) (N : Matrix m m' R)
    (Fₗ : Matrix l n' R) (Fₘ : Matrix m n' R) (Gₗ : Matrix n l' R) (Gₘ : Matrix n m' R)
    (H : Matrix n n' R) :
    (fromBlocks (fromBlocks K F₁ G₁ N) (fromRows Fₗ Fₘ) (fromCols Gₗ Gₘ) H).submatrix
        (Equiv.sumAssoc l m n).symm (Equiv.sumAssoc l' m' n').symm =
      fromBlocks K (fromCols F₁ Fₗ) (fromRows G₁ Gₗ) (fromBlocks N Fₘ Gₘ H) := by
  ext (_ | _ | _) (_ | _ | _) <;> simp

section Blocks

variable {S m n m₁ m₂ n₁ n₂ : Type*}

/-- The first columns of {lean}`A.map f` are the first columns of {lean}`A`, mapped by {lean}`f`. -/
theorem toCols₁_map (A : Matrix m (n₁ ⊕ n₂) R) (f : R → S) :
    (A.map f).toCols₁ = A.toCols₁.map f := by
  ext; rfl

/-- The last columns of {lean}`A.map f` are the last columns of {lean}`A`, mapped by {lean}`f`. -/
theorem toCols₂_map (A : Matrix m (n₁ ⊕ n₂) R) (f : R → S) :
    (A.map f).toCols₂ = A.toCols₂.map f := by
  ext; rfl

/-- The first rows of {lean}`A.map f` are the first rows of {lean}`A`, mapped by {lean}`f`. -/
theorem toRows₁_map (A : Matrix (m₁ ⊕ m₂) n R) (f : R → S) :
    (A.map f).toRows₁ = A.toRows₁.map f := by
  ext; rfl

/-- The last rows of {lean}`A.map f` are the last rows of {lean}`A`, mapped by {lean}`f`. -/
theorem toRows₂_map (A : Matrix (m₁ ⊕ m₂) n R) (f : R → S) :
    (A.map f).toRows₂ = A.toRows₂.map f := by
  ext; rfl

end Blocks

end Matrix
