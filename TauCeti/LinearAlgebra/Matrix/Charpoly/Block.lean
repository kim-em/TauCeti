/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a block-diagonal matrix

The characteristic polynomial of the block-diagonal matrix {name}`Matrix.blockDiagonal'` of $`A`,
whose blocks $`A(i)` may have different sizes, is the product of the characteristic polynomials of
the blocks ({forward}`Matrix.charpoly_blockDiagonal'`), and likewise for
{name}`Matrix.blockDiagonal` of $`A` with blocks of one size
({forward}`Matrix.charpoly_blockDiagonal`). This extends Mathlib's
{name}`Matrix.charpoly_fromBlocks_zero₁₂` from two blocks to finitely many. The characteristic
polynomial of a block matrix $`[[A, B], [B, A]]` with square blocks is that of $`A + B` times that
of $`A - B` ({forward}`Matrix.charpoly_fromBlocks_eq_charpoly_add_mul_charpoly_sub`).

If a square matrix $`M` is block triangular for the splitting of the indices along a predicate, its
characteristic polynomial is the product of those of the two diagonal blocks
({forward}`Matrix.twoBlockTriangular_charpoly`). In particular, if the column $`i` of $`M` vanishes
off the diagonal, its characteristic polynomial is $`(X - M(i, i))` times that of the square block
on the other indices ({forward}`Matrix.charpoly_eq_X_sub_C_mul_charpoly_toBlock`), and a matrix over
a commutative ring with irreducible characteristic polynomial has a nonzero entry across every
nontrivial bipartition of its index set ({forward}`Matrix.exists_ne_zero_of_irreducible_charpoly`).

For a constant block map, the only diagonal block is the whole matrix, up to reindexing along
{forward_lean}`{i // a = a} ≃ n`, so it has the same characteristic polynomial
({forward}`Matrix.charpoly_toSquareBlock_const`).

If the entries of $`M` vanish between different fibres of a map $`b` from the indices to a finite
type, then $`M` is block diagonal along $`b` and its characteristic polynomial is the product of
those of its diagonal blocks ({forward}`Matrix.charpoly_eq_prod_toSquareBlock`); no order on the
values of $`b` enters.

## Provenance

{forward}`Matrix.exists_ne_zero_of_irreducible_charpoly` adapts the source's lemma of the same name
in its namespace New.Variety from [src/Lib/GaloisRep/Main/CuspidalTypes.lean][CuspidalTypes] in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
fields to arbitrary commutative rings.

[CuspidalTypes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/CuspidalTypes.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
  [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- The characteristic polynomial of a block-diagonal matrix, whose blocks may have different
sizes, is the product of the characteristic polynomials of its blocks. -/
@[simp]
theorem charpoly_blockDiagonal' (A : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' A).charpoly = ∏ i, (A i).charpoly := by
  have h : charmatrix (blockDiagonal' A) = blockDiagonal' fun i ↦ charmatrix (A i) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rcases eq_or_ne i j with rfl | h
    · simp [charmatrix_apply, blockDiagonal'_apply_eq, diagonal_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ h, h]
  simp only [charpoly, h, det_blockDiagonal']

/-- The characteristic polynomial of a block-diagonal matrix is the product of the characteristic
polynomials of its blocks. -/
@[simp]
theorem charpoly_blockDiagonal {p : Type*} [Fintype p] [DecidableEq p] (A : o → Matrix p p R) :
    (blockDiagonal A).charpoly = ∏ i, (A i).charpoly := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← charpoly_blockDiagonal' A]
  exact charpoly_reindex ((Equiv.sigmaEquivProd o p).trans (Equiv.prodComm o p))
    (blockDiagonal' A)

section FromBlocks

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The characteristic polynomial of a block matrix $`[[A, B], [B, A]]` with square blocks is that
of $`A + B` times that of $`A - B`. -/
theorem charpoly_fromBlocks_eq_charpoly_add_mul_charpoly_sub (A B : Matrix l l R) :
    (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  rw [charpoly, charmatrix_fromBlocks, det_fromBlocks_eq_det_add_mul_det_sub, charpoly, charpoly]
  congr 2 <;> ext i j : 1 <;> simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    charmatrix_apply, map_apply, map_add, map_sub] <;> abel

end FromBlocks

section ColumnBlock

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If {lean}`M` is block triangular for the splitting of the indices along a predicate {lean}`p`,
its characteristic polynomial is the product of those of the two diagonal blocks. This is the
characteristic polynomial analogue of Mathlib's {name}`Matrix.twoBlockTriangular_det`. -/
theorem twoBlockTriangular_charpoly (M : Matrix n n R) (p : n → Prop) [DecidablePred p]
    (h : ∀ i, ¬p i → ∀ j, p j → M i j = 0) :
    M.charpoly = (M.toBlock p p).charpoly * (M.toBlock (¬p ·) (¬p ·)).charpoly := by
  -- The characteristic matrix is block triangular as well, as its diagonal lies in the blocks.
  have h_tri : ∀ i, ¬p i → ∀ j, p j → M.charmatrix i j = 0 := fun i hi j hj ↦ by
    have hij : i ≠ j := fun hij ↦ hi (hij ▸ hj)
    rw [charmatrix_apply_ne _ _ _ hij, h i hi j hj, C_0, neg_zero]
  rw [charpoly, twoBlockTriangular_det _ p h_tri]
  congr 1 <;> rw [charpoly] <;> congr 1 <;> ext <;>
    simp [charmatrix_apply, diagonal_apply, Subtype.ext_iff]

/-- If the column {lean}`i` of {lean}`M` vanishes off the diagonal, the characteristic polynomial of
{lean}`M` is {lean}`X - C (M i i)` times that of the square block of {lean}`M` on the indices other
than {lean}`i`. -/
theorem charpoly_eq_X_sub_C_mul_charpoly_toBlock {M : Matrix n n R} {i : n}
    (hM : ∀ j ≠ i, M j i = 0) :
    M.charpoly = (X - C (M i i)) * (M.toBlock (· ≠ i) (· ≠ i)).charpoly := by
  rw [twoBlockTriangular_charpoly M (· = i) fun r hr c hc ↦ hc ▸ hM r hr]
  congr 1
  -- The block on `i` alone is the square block of `id` at `i`.
  change (M.toSquareBlock id i).charpoly = _
  rw [charpoly, charmatrix_toSquareBlock, det_toSquareBlock_id, charmatrix_apply_eq]

/-- If column {lean}`i` of a matrix vanishes off the diagonal, its characteristic roots consist of
the diagonal entry {lean}`M i i` and the roots of the square block omitting {lean}`i`, with
multiplicity. -/
theorem roots_charpoly_eq_cons_of_column [IsDomain R] (M : Matrix n n R) {i : n}
    (hM : ∀ j ≠ i, M j i = 0) :
    M.charpoly.roots = M i i ::ₘ (M.toBlock (· ≠ i) (· ≠ i)).charpoly.roots := by
  have h := charpoly_eq_X_sub_C_mul_charpoly_toBlock hM
  rw [h, roots_mul (h ▸ (charpoly_monic M).ne_zero), roots_X_sub_C, Multiset.singleton_add]

/-- A matrix over a commutative ring with irreducible characteristic polynomial is not block
triangular: for every nontrivial bipartition {lean}`p` of its index set, some entry in a row
satisfying {lean}`p` and a column not satisfying {lean}`p` is nonzero. -/
theorem exists_ne_zero_of_irreducible_charpoly {A : Matrix n n R} (hA : Irreducible A.charpoly)
    {p : n → Prop} (h₁ : ∃ j : n, p j) (h₂ : ∃ i : n, ¬ p i) :
    ∃ j i : n, p j ∧ ¬ p i ∧ A j i ≠ 0 := by
  classical
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hA.not_isUnit (isUnit_of_subsingleton _)
  by_contra! h_zero
  have h_factor := twoBlockTriangular_charpoly A (¬ p ·) fun j hj i hi ↦
    h_zero j i (not_not.mp hj) hi
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨i, hi⟩ := h₂
  rcases hA.isUnit_or_isUnit h_factor with h_unit | h_unit
  · have : Nonempty {x : n // ¬ p x} := ⟨⟨i, hi⟩⟩
    exact not_isUnit_charpoly _ h_unit
  · have : Nonempty {x : n // ¬ ¬ p x} := ⟨⟨j, not_not.mpr hj⟩⟩
    exact not_isUnit_charpoly _ h_unit

end ColumnBlock

/-- For a constant block map, the only diagonal block has the characteristic polynomial of the
whole matrix: it is the matrix reindexed along {lean}`{i // a = a} ≃ n`. -/
theorem charpoly_toSquareBlock_const {n α : Type*} [Fintype n] [DecidableEq n] [DecidableEq α]
    (M : Matrix n n R) (a : α) : (M.toSquareBlock (fun _ ↦ a) a).charpoly = M.charpoly := by
  rw [← charpoly_reindex (Equiv.subtypeUnivEquiv fun _ ↦ rfl)]
  exact congrArg charpoly (ext fun i j ↦ by simp [toSquareBlock_def])

/-- If the entries of {lean}`M` vanish between different fibres of {lean}`b`, the characteristic
polynomial of {lean}`M` is the product of the characteristic polynomials of its diagonal blocks. -/
theorem charpoly_eq_prod_toSquareBlock {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    [DecidableEq α] (M : Matrix n n R) {b : n → α} (h : ∀ i j, b i ≠ b j → M i j = 0) :
    M.charpoly = ∏ a, (M.toSquareBlock b a).charpoly := by
  rw [← charpoly_blockDiagonal', ← charpoly_reindex (Equiv.sigmaFiberEquiv b),
    reindex_blockDiagonal'_toSquareBlock M h]

end Matrix
