/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import scripts.DocRoles

set_option doc.verso true

/-!
# Block-triangular reduction over pre-valuation rings

Over a pre-valuation ring $`A` (a commutative ring in which divisibility is total, including
valuation domains and their quotients such as $`\mathbb{Z} / p^n`), some
$`W : \operatorname{GL}(n, A)` clears a single entry against a distinct pivot row while preserving
rows outside that pair and columns where both rows vanish. Iterating this clearing step along an
embedding $`\iota : k \hookrightarrow n` in order of column weight $`wt : k \to \alpha` yields a
decomposition $`y = U_{\iota} \cdot D` with $`U \in \operatorname{GL} n A`, $`D` block upper
triangular for $`wt`, and $`U^{-1}_{\iota} \cdot y = D`. The decomposition depends on the chosen
weight and is noncanonical. Transposing the row reduction gives a matrix
$`V \in \operatorname{GL} n A` that clears all columns of $`M \cdot V` outside
{forward_lean}`Set.range ι`. All of these specialize the reductions over the valuation pair
$`\top \subseteq A` ({name}`Subring.isValuationPair_top`) of
{module}`TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair`.

## Main results

* {forward}`Matrix.exists_gl_mul_apply_eq_zero_of_preValuationRing`: some
  $`W : \operatorname{GL}(n, A)` clears a single entry $`(i, a)` using a distinct pivot row $`i_0`.
* {forward}`Matrix.exists_gl_mul_eq_zero_on_of_preValuationRing`: clears an arbitrary finite set
  $`t` of rows in column $`a` against a pivot row $`i_0 \notin t`.
* {forward}`Matrix.exists_eq_submatrix_mul_blockTriangular_of_preValuationRing`: block-triangular
  decomposition $`y = \operatorname{submatrix}(U, \operatorname{id}, \iota) \cdot D` with
  {name}`Matrix.BlockTriangular` of $`D` for $`wt` and
  $`\operatorname{submatrix}(U^{-1}, \iota, \operatorname{id}) \cdot y = D`.
* {forward}`Matrix.exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing`: clears all columns of
  $`M \cdot V` outside {forward_lean}`Set.range ι`.

## References

* N. Bourbaki, _Commutative Algebra_, Chapter VI, §1 (valuation rings and divisibility).
* Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  ({url}`https://github.com/lsernau/grh-lean`, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
  [grh/src/Lib/General/LinearAlgebra/HermiteForm.lean][HermiteForm], the source's Hermite form
  theorem for valuation pairs and the source's column-clearing lemma for valuation pairs, Copyright
  2026 Anthropic, PBC, Apache 2.0).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HermiteForm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/HermiteForm.lean
-/

public section

open Finset Matrix

namespace Matrix

section PreValuationRing

variable {A n k : Type*} [CommRing A] [PreValuationRing A] [Fintype n] [DecidableEq n]

/-- Over a pre-valuation ring, given distinct rows $`i_0 \ne i` of a matrix {lean}`y` and a column
{lean}`a`, some $`W : \operatorname{GL}(n, A)` clears the entry $`(i, a)` of $`W \cdot y`, leaves
every row other than {lean}`i₀` and {lean}`i` unchanged, and leaves every column where both rows
{lean}`i₀` and {lean}`i` vanish unchanged. -/
theorem exists_gl_mul_apply_eq_zero_of_preValuationRing (y : Matrix n k A) {i₀ i : n}
    (hne : i₀ ≠ i) (a : k) :
    ∃ W : GL n A,
      (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by
  obtain ⟨W, hW, hother, hfix⟩ :=
    Subring.isValuationPair_top.exists_mulVec_apply_eq_zero hne (y.col a)
  refine ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype W, ?_, fun r j hr₀ hr ↦ ?_,
    fun r j hj₀ hj ↦ ?_⟩ <;> rw [← col_apply (_ * y), col_mul_eq_mulVec_col]
  · exact hW
  · exact hother (y.col j) r hr₀ hr
  · rw [hfix (y.col j) hj₀ hj, col_apply]

/-- Over a pre-valuation ring, for a matrix {lean}`y`, a column {lean}`a`, a pivot row {lean}`i₀`,
and a finite set {lean}`t` of rows with $`i_0 \notin t`, some $`W : \operatorname{GL}(n, A)` clears
column {lean}`a` in all rows of {lean}`t` and leaves every column in which {lean}`i₀` and all rows
of {lean}`t` vanish unchanged. -/
theorem exists_gl_mul_eq_zero_on_of_preValuationRing (y : Matrix n k A) (a : k) {i₀ : n}
    {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W : GL n A, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  obtain ⟨W, hW, hfix⟩ := Subring.isValuationPair_top.exists_mulVec_eq_zero_on (y.col a) hi₀
  refine ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype W, fun i hi ↦ ?_, fun j hj₀ hjt r ↦ ?_⟩ <;>
    rw [← col_apply (_ * y), col_mul_eq_mulVec_col]
  · exact hW i hi
  · rw [hfix (y.col j) hj₀ hjt, col_apply]

/-- A single row reduction makes the rows indexed by {lean}`ι` block upper triangular and clears
all rows outside the range of {lean}`ι`. -/
private theorem exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing
    {α : Type*} [Preorder α] (y : Matrix n k A) (ι : k ↪ n) (wt : k → α) :
    ∃ U : GL n A, ((U.val * y).submatrix ι id).BlockTriangular wt ∧
      ∀ (i : n), i ∉ Set.range ι → ∀ j : k, (U.val * y) i j = 0 := by
  obtain ⟨U, hU⟩ := Subring.isValuationPair_top.exists_blockTriangular_and_eq_zero_off_range y ι wt
  exact ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype U, hU⟩

/-- Given an embedding $`\iota : k \hookrightarrow n`, an $`n \times k` matrix {lean}`y` over a
pre-valuation ring {lean}`A`, and a column weight $`wt : k \to \alpha` into a preorder {lean}`α`,
there exist $`U : \operatorname{GL}(n, A)` and $`D` of type {lean}`Matrix k k A` such that $`D` is
block upper triangular for {lean}`wt`,
$`y = \operatorname{submatrix}(U, \operatorname{id}, \iota) \cdot D`, and
$`\operatorname{submatrix}(U^{-1}, \iota, \operatorname{id}) \cdot y = D`. -/
theorem exists_eq_submatrix_mul_blockTriangular_of_preValuationRing
    [Fintype k] {α : Type*} [Preorder α] (y : Matrix n k A) (ι : k ↪ n) (wt : k → α) :
    ∃ (U : GL n A) (D : Matrix k k A),
      D.BlockTriangular wt ∧
      y = U.val.submatrix id ι * D ∧
      U⁻¹.val.submatrix ι id * y = D := by
  obtain ⟨U, htri, hrows⟩ :=
    y.exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing ι wt
  refine ⟨U⁻¹, (U.val * y).submatrix ι id, htri, ?_, ?_⟩
  · calc
      y = (U⁻¹.val * (U.val * y)).submatrix id id := by simp [← Matrix.mul_assoc]
      _ = U⁻¹.val.submatrix id ι * (U.val * y).submatrix ι id :=
        submatrix_mul_of_injective_right U⁻¹.val (U.val * y) id ι id ι.injective
          fun i j hij ↦ by_contra fun hi ↦ hij (hrows i hi j)
  · ext i j
    simp [Matrix.mul_apply]

/-- For a $`k \times n` matrix {lean}`M` over a pre-valuation ring {lean}`A` and an embedding
$`\iota : k \hookrightarrow n`, some $`V : \operatorname{GL}(n, A)` clears all columns of
$`M \cdot V` outside {lean}`Set.range ι`. -/
theorem exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing (M : Matrix k n A) (ι : k ↪ n) :
    ∃ V : GL n A, ∀ (a : k) (j : n), j ∉ Set.range ι → (M * V.val) a j = 0 := by
  obtain ⟨U, -, hrows⟩ :=
    Mᵀ.exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing ι (fun _ ↦ ())
  let V : GL n A := (GeneralLinearGroup.transposeMulEquiv n U).unop
  refine ⟨V, fun a j hj ↦ ?_⟩
  have hV : V.val = U.valᵀ := GeneralLinearGroup.coe_unop_transposeMulEquiv n U
  rw [← transpose_apply (M * V.val), Matrix.transpose_mul, hV, transpose_transpose]
  exact hrows j hj a

end PreValuationRing

end Matrix
