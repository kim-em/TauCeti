/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of block matrices

Mathlib computes the determinant of a block triangular matrix $`[[A, B], [0, D]]` or
$`[[A, 0], [C, D]]` ({name}`Matrix.det_fromBlocks_zero₂₁`, {name}`Matrix.det_fromBlocks_zero₁₂`).
This file adds the antidiagonal case: with square blocks of size $`n`,
$`\det [[0, B], [C, 0]] = (-1)^n \det B \det C`. It follows by factoring
$`[[0, B], [C, 0]] = [[B, 0], [0, C]] \cdot J \cdot [[1, 0], [0, -1]]`, where the standard
symplectic matrix $`J` has determinant $`1`. A block matrix $`[[A, B], [B, A]]` is conjugate by the
unipotent $`[[1, 0], [1, 1]]` to $`[[A + B, B], [0, A - B]]`, so its determinant is
$`\det (A + B) \cdot \det (A - B)`; this computes the spectra of 2-lifts of graphs.

Schur's formula for commuting blocks: if $`A \cdot C = C \cdot A`, then
$`\det [[A, B], [C, D]] = \det (A \cdot D - C \cdot B)`, with no invertible block. Block
multiplication gives
$`[[1, 0], [-C, A]] \cdot [[A, B], [C, D]] = [[A, B], [0, A \cdot D - C \cdot B]]`, so
$`\det A \cdot \det [[A, B], [C, D]] = \det A \cdot \det (A \cdot D - C \cdot B)`. To cancel
$`\det A`, replace $`A` by $`X \cdot 1 + A` over $`R[X]`: it still commutes with $`C`, and its
determinant is monic, so it is not a zero divisor. The evaluation at $`X = 0` then gives the formula
for $`A`.

It also computes two block determinants in which one pair of opposite blocks has a single nonzero
entry. If the off-diagonal blocks of $`[[Z, C], [C', W]]` have the single entries $`c` and $`c'` at
the same diagonal position $`(i, i)`, splitting the two rows through these entries gives
$`\det Z \det W - c c' \operatorname{adj}(Z)_{ii} \operatorname{adj}(W)_{ii}`. Exchanging the two
block columns turns $`[[S_a, Z], [W, S_b]]`, whose diagonal blocks have single entries $`a` and $`b`
at the last corner of {forward_lean}`Fin (n + 1)`, into a matrix of that shape, and the corner
entries of the adjugates are the leading principal minors of order $`n`.

## Main results

* {forward}`Matrix.det_fromBlocks_zero₁₁_zero₂₂`: the determinant of an antidiagonal block matrix
  $`[[0, B], [C, 0]]` with square blocks of size $`n` is $`(-1)^n \det B \det C`.
* {forward}`Matrix.det_fromBlocks_eq_det_add_mul_det_sub`:
  $`\det [[A, B], [B, A]] = \det (A + B) \det (A - B)`.
* {forward}`Matrix.det_mul_det_fromBlocks_of_commute`: $`\det A \cdot \det [[A, B], [C, D]]` equals
  $`\det A \cdot \det (A \cdot D - C \cdot B)` if $`A` and $`C` commute.
* {forward}`Matrix.det_fromBlocks_of_commute`:
  $`\det [[A, B], [C, D]] = \det (A \cdot D - C \cdot B)` if $`A` and $`C` commute.
* {forward}`Matrix.det_fromBlocks_one_one_one_neg_one`: $`\det [[1, 1], [1, -1]] = (-2)^n` with
  square blocks of size $`n`.
* {forward}`Matrix.det_fromBlocks_single₁₂_single₂₁`: the determinant of a block matrix whose
  off-diagonal blocks each have a single entry on the diagonal.
* {forward}`Matrix.det_fromBlocks_single₁₁_single₂₂`: the determinant of a block matrix whose
  diagonal blocks each have a single entry at the last corner, in terms of the determinants and the
  leading principal minors of the off-diagonal blocks.
* {forward}`Matrix.det_comp_map_of_eq_reindex_fromBlocks_diagonal`: if every $`\chi c` is, up to
  reindexing, the block sum of $`\psi c` and the diagonal matrix of the $`\eta t c`, then the
  determinant of the block matrix $`(\chi (M i j))_{i,j}` is that of $`(\psi (M i j))_{i,j}` times
  the determinants of the $`(\eta t (M i j))_{i,j}`.
* {forward}`Matrix.det_eq_prod_mul_det_submatrix_inr_inr`: a matrix on $`l \oplus m \oplus n` whose
  rows on $`l` are multiples $`d i \cdot e_i` of unit rows, whose $`m \times m` block is the
  identity and whose $`n \times m` block vanishes has determinant $`\prod_i d(i)` times the
  determinant of its $`n \times n` block.

## References

* G. P. H. Styan, _Schur complements and linear statistical models_, in Proceedings of the
  First International Tampere Seminar on Linear Statistical Models and their Applications
  (1983), Department of Mathematical Sciences, University of Tampere (1985), 37-75, (1.6),
  pp. 39-40.

## Provenance

{forward}`Matrix.det_fromBlocks_single₁₂_single₂₁` is adapted from the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/New/Spanning/Bessel/Basic.lean][Basic], declaration the source's lemma on block determinants
with single entries. {forward}`Matrix.det_comp_map_of_eq_reindex_fromBlocks_diagonal` follows the
source's lemma on the determinant of a composed map in grh-lean, file
[src/New/Congruences/FirstOrder/RibetMethod.lean][RibetMethod].
{forward}`Matrix.det_eq_prod_mul_det_submatrix_inr_inr` follows the source's lemma on determinants
of matrices with prescribed rows in grh-lean (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]), file
[src/New/Congruences/FirstOrder/FittingBlock.lean][FittingBlock].

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
[RibetMethod]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMethod.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
-/

public section

namespace Matrix

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

/-- *The determinant of an antidiagonal block matrix.* With square blocks of size $`n`,
$`\det [[0, B], [C, 0]] = (-1)^n \det B \det C`. -/
@[simp]
theorem det_fromBlocks_zero₁₁_zero₂₂ (B C : Matrix l l R) :
    (fromBlocks 0 B C 0).det = (-1) ^ Fintype.card l * B.det * C.det := by
  -- `[[0, B], [C, 0]] = [[B, 0], [0, C]] * J * [[1, 0], [0, -1]]`, and `det J = 1`.
  have h : fromBlocks 0 B C 0 = fromBlocks B 0 0 C * (J l R * fromBlocks 1 0 0 (-1)) := by
    simp [J, fromBlocks_multiply]
  rw [h]
  simp [det_J, det_fromBlocks_zero₂₁, det_neg]
  ring

/-- The determinant of a block matrix $`[[A, B], [B, A]]` with square blocks is
{lean}`det (A + B) * det (A - B)`. -/
theorem det_fromBlocks_eq_det_add_mul_det_sub (A B : Matrix l l R) :
    (fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  -- `[[A, B], [B, A]] = [[1, 0], [1, 1]] * [[A + B, B], [0, A - B]] * [[1, 0], [-1, 1]]`.
  have h : fromBlocks A B B A =
      fromBlocks 1 0 1 1 * fromBlocks (A + B) B 0 (A - B) * fromBlocks 1 0 (-1) 1 := by
    simp only [fromBlocks_multiply, fromBlocks_inj, one_mul, zero_mul, add_zero, mul_one,
      mul_zero, mul_neg]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
  rw [h, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp

/-- If the square blocks {lean}`A` and {lean}`C` commute, then
$`\det A \cdot \det [[A, B], [C, D]] = \det A \cdot \det (A \cdot D - C \cdot B)`. This gives
Schur's formula directly when {lean}`det A` is regular. -/
theorem det_mul_det_fromBlocks_of_commute {A B C D : Matrix l l R} (hAC : Commute A C) :
    A.det * (fromBlocks A B C D).det = A.det * (A * D - C * B).det := by
  -- `[[1, 0], [-C, A]] * [[A, B], [C, D]] = [[A, B], [0, A * D - C * B]]`.
  have hM : fromBlocks 1 0 (-C) A * fromBlocks A B C D = fromBlocks A B 0 (A * D - C * B) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [hAC.eq, neg_add_eq_sub]
  have hdet := congrArg det hM
  rwa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul] at hdet

/-- *Schur's determinant formula for commuting blocks.* Over a commutative ring, if the square
blocks {lean}`A` and {lean}`C` commute, then
$`\det [[A, B], [C, D]] = \det (A \cdot D - C \cdot B)`. No block needs to be invertible. -/
theorem det_fromBlocks_of_commute {A B C D : Matrix l l R} (hAC : Commute A C) :
    (fromBlocks A B C D).det = (A * D - C * B).det := by
  -- Over `R[X]`, `X • 1 + A` commutes with `C` and has a monic determinant, so it cancels.
  have hcomm : Commute
      ((Polynomial.X : Polynomial R) • (1 : Matrix l l (Polynomial R)) + A.map Polynomial.C)
      (C.map Polynomial.C) :=
    ((Commute.one_left _).smul_left _).add_left (hAC.map Polynomial.C.mapMatrix)
  have hreg := (Polynomial.Monic.def.2 (Polynomial.leadingCoeff_det_X_one_add_C A)).isRegular
  have hpoly := hreg.left
    (det_mul_det_fromBlocks_of_commute (B := B.map Polynomial.C) (D := D.map Polynomial.C) hcomm)
  -- Evaluate at `X = 0`.
  have hA :
      ((Polynomial.X : Polynomial R) • (1 : Matrix l l (Polynomial R)) + A.map Polynomial.C).map
        (Polynomial.evalRingHom 0) = A := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hmap (M : Matrix l l R) : (M.map Polynomial.C).map (Polynomial.evalRingHom 0) = M := by
    ext i j
    simp
  have heval := congrArg (Polynomial.evalRingHom 0) hpoly
  rw [RingHom.map_det, RingHom.map_det, map_sub, map_mul, map_mul] at heval
  simpa only [RingHom.mapMatrix_apply, fromBlocks_map, hA, hmap] using heval

/-- The determinant of the block matrix $`[[1, 1], [1, -1]]` with square blocks of size $`n` is
$`(-2)^n`. -/
theorem det_fromBlocks_one_one_one_neg_one :
    (fromBlocks 1 1 1 (-1) : Matrix (l ⊕ l) (l ⊕ l) R).det = (-2 : R) ^ Fintype.card l := by
  have hblock : (1 : Matrix l l R) * (-1) - 1 * 1 = (-2 : R) • 1 := by
    rw [Matrix.one_mul, Matrix.one_mul, neg_smul, two_smul, neg_add_rev, sub_eq_add_neg]
  rw [det_fromBlocks_of_commute (Commute.refl _), hblock, det_smul, det_one, mul_one]

/-! ### Block matrices with single-entry blocks -/

section Block

open _root_.Fin

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- *Determinant of a block matrix with single off-diagonal entries.* For square matrices {lean}`Z`,
{lean}`W` and scalars {lean}`c`, {lean}`c'`, the block matrix whose off-diagonal blocks have the
single entries {lean}`c` and {lean}`c'` at $`(i, i)` has determinant
$`\det Z \cdot \det W - c \cdot c' \cdot \operatorname{adj}(Z)_{ii} \cdot \operatorname{adj}(W)_{ii}`.
-/
theorem det_fromBlocks_single₁₂_single₂₁ (Z W : Matrix m m R) (i : m) (c c' : R) :
    (fromBlocks Z (single i i c) (single i i c') W).det =
      Z.det * W.det - c * c' * (Z.adjugate i i * W.adjugate i i) := by
  set C : Matrix m m R := single i i c
  set C' : Matrix m m R := single i i c'
  have h_zero (X : Matrix m m R) : (X.updateRow i 0).det = 0 :=
    det_eq_zero_of_row_eq_zero i (by simp)
  have h_minor (X : Matrix m m R) (d : R) :
      (X.updateRow i (Pi.single i d)).det = d * X.adjugate i i := by
    simp [adjugate_apply, ← det_updateRow_smul, ← Pi.single_smul']
  -- Split the row `inl i` and then the row `inr i` into its two blocks.
  have h_split_inl : (fromBlocks Z C C' W).det =
      (fromBlocks Z 0 C' W).det + (fromBlocks (Z.updateRow i 0) C C' W).det := by
    refine det_eq_add_of_row_eq_add (.inl i) (by ext (b | b) <;> simp [C, updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C, updateRow_apply, eq_comm]
  have h_split_inr : (fromBlocks (Z.updateRow i 0) C C' W).det =
      (fromBlocks (Z.updateRow i 0) C 0 W).det +
        (fromBlocks (Z.updateRow i 0) C C' (W.updateRow i 0)).det := by
    refine det_eq_add_of_row_eq_add (.inr i) (by ext (b | b) <;> simp [C', updateRow_apply]) ?_ ?_
    all_goals rintro (a | a) ha <;> ext (b | b) <;>
      simp_all [C', updateRow_apply, eq_comm]
  -- In the last term, exchange the two rows.
  have h_swap : fromBlocks (Z.updateRow i 0) C C' (W.updateRow i 0) =
      (fromBlocks (Z.updateRow i (Pi.single i c')) 0 0
        (W.updateRow i (Pi.single i c))).submatrix (Equiv.swap (.inl i) (.inr i)) id := by
    ext (a | a) (b | b) <;> by_cases ha : a = i <;>
      simp [C, C', updateRow_apply, single_apply, Pi.single_apply, ha, eq_comm (a := i),
        Equiv.swap_apply_of_ne_of_ne]
  rw [h_split_inl, h_split_inr, h_swap, det_permute, Equiv.Perm.sign_swap Sum.inl_ne_inr,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, h_zero, h_minor, h_minor]
  push_cast
  ring

variable {n : ℕ}

/-- *Determinant of a block matrix with single diagonal entries.* For matrices {lean}`Z`, {lean}`W`
indexed by {lean}`Fin (n + 1)` and scalars {lean}`a`, {lean}`b`, the block matrix
$`[[S_a, Z], [W, S_b]]`, whose diagonal blocks have the single entries {lean}`a` and {lean}`b` at
the last corner, has determinant
$`(-1)^{n + 1} \cdot (\det Z \cdot \det W - a \cdot b \cdot D(Z) \cdot D(W))`, where $`D` is the
leading principal minor of order {lean}`n`. -/
theorem det_fromBlocks_single₁₁_single₂₂ (Z W : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a b : R) :
    (fromBlocks (single (last n) (last n) a) Z W (single (last n) (last n) b)).det =
      (-1) ^ (n + 1) * (Z.det * W.det - a * b *
        ((Z.submatrix castSucc castSucc).det * (W.submatrix castSucc castSucc).det)) := by
  -- Exchanging the two block columns gives a matrix of the shape of
  -- `det_fromBlocks_single₁₂_single₂₁`.
  have h : fromBlocks (single (last n) (last n) a) Z W (single (last n) (last n) b) =
      fromBlocks Z (single (last n) (last n) a) (single (last n) (last n) b) W *
        fromBlocks 0 1 1 0 := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_fromBlocks_zero₁₁_zero₂₂, det_fromBlocks_single₁₂_single₂₁,
    adjugate_last_last_eq_det_submatrix_castSucc, adjugate_last_last_eq_det_submatrix_castSucc]
  simp only [Fintype.card_fin, det_one, mul_one]
  ring

end Block

/-- Suppose that every matrix $`\chi c` is, after reindexing along $`e : r \oplus T \simeq \sigma`,
the block sum of $`\psi c` and of the diagonal matrix of the scalars $`\eta t c`. Then for a square
matrix {lean}`M` over {lean}`A`, the determinant of the block matrix $`(\chi (M i j))_{i,j}` is the
determinant of $`(\psi (M i j))_{i,j}` times the product over $`t` of the determinants of
$`(\eta t (M i j))_{i,j}`. -/
theorem det_comp_map_of_eq_reindex_fromBlocks_diagonal {ι r T σ A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype r] [DecidableEq r] [Fintype T] [DecidableEq T] [Fintype σ]
    [DecidableEq σ] {e : r ⊕ T ≃ σ} {χ : A → Matrix σ σ R} {ψ : A → Matrix r r R}
    {η : T → A → R} (M : Matrix ι ι A)
    (hχ : ∀ c, χ c = reindex e e (fromBlocks (ψ c) 0 0 (diagonal fun t ↦ η t c))) :
    (comp ι ι σ σ R (M.map χ)).det =
      (comp ι ι r r R (M.map ψ)).det * ∏ t, (M.map (η t)).det := by
  let e' : ι × r ⊕ ι × T ≃ ι × σ :=
    (Equiv.prodSumDistrib ι r T).symm.trans (.prodCongr (.refl ι) e)
  have h : (comp ι ι σ σ R (M.map χ)).submatrix e' e' =
      fromBlocks (comp ι ι r r R (M.map ψ)) 0 0 (blockDiagonal fun t ↦ M.map (η t)) := by
    ext1 (a | a) (b | b) <;> simp [e', hχ, blockDiagonal, diagonal]
  rw [← det_submatrix_equiv_self e', h, det_fromBlocks_zero₂₁, det_blockDiagonal]

/-- *A block triangular determinant.* Let {lean}`P` be a square matrix on $`l \oplus m \oplus n`
whose rows on {lean}`l` are the multiples $`d i \cdot e_i` of the unit rows, whose $`m \times m`
block is the identity and whose $`n \times m` block is zero. Then {lean}`det P` is {lean}`∏ i, d i`
times the determinant of the $`n \times n` block. -/
theorem det_eq_prod_mul_det_submatrix_inr_inr {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix (l ⊕ m ⊕ n) (l ⊕ m ⊕ n) R) (d : l → R)
    (hl : ∀ i, P (.inl i) = Pi.single (.inl i) (d i))
    (hm : ∀ i j, P (.inr (.inl i)) (.inr (.inl j)) = (1 : Matrix m m R) i j)
    (hnm : ∀ k j, P (.inr (.inr k)) (.inr (.inl j)) = 0) :
    P.det = (∏ i, d i) * (P.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).det := by
  have h : P = fromBlocks (diagonal d) 0 P.toBlocks₂₁ (fromBlocks 1 P.toBlocks₂₂.toBlocks₁₂ 0
      (P.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr))) := by
    ext (v | i | k) (v' | j | k')
    · simp [hl, diagonal_apply, Pi.single_apply, eq_comm]
    · simp [hl]
    · simp [hl]
    · simp [toBlocks₂₁]
    · simp [hm]
    · simp [toBlocks₁₂, toBlocks₂₂]
    · simp [toBlocks₂₁]
    · simp [hnm]
    · simp
  rw [congrArg det h, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_diagonal, det_one, one_mul]

end Matrix
