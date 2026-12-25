/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Algebra.Order.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# Lindsey's lemma for Hadamard matrices

A Hadamard matrix $`H` of order $`N` has orthogonal columns of squared length $`N`
($`H^{\mathsf{H}} H = N \cdot 1`). Lindsey's lemma says that such a matrix cannot be heavily biased
on any submatrix: for all sets $`A` of rows and $`B` of columns, the sum of the entries of $`H` over
$`A \times B` has absolute value at most $`\sqrt{|A| \cdot |B| \cdot N}`. For the whole matrix this
is the bound $`N^{3/2}`, far below the trivial bound $`N^2` from the entries being of absolute value
$`1`.

The bound is the source of the discrepancy bounds for the inner product function in
communication complexity, whose sign matrix is a Hadamard matrix.

## Main results

* {forward}`Matrix.IsHadamard.norm_sum_sum_le_sqrt`: Lindsey's lemma, over any {name}`RCLike` field,
  so for real and complex Hadamard matrices.

## References

* Paul Erdős and Joel Spencer, _Probabilistic Methods in Combinatorics_, Academic Press, 1974,
  where the lemma is attributed to J. H. Lindsey.
* Sanjeev Arora and Boaz Barak, _Computational Complexity: A Modern Approach_, draft of January
  2007, Example 12.14.
* Mark Bun, _Lecture Notes 5: Discrepancy_, CAS CS 591 B (Communication Complexity), Boston
  University, Fall 2019, Lemma 5.
-/

public section

open Finset

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The sum of the squared norms of the partial row sums {lean}`fun i => ∑ j ∈ B, H i j` of a
Hadamard matrix of order $`N` is $`|B| \cdot N`. -/
theorem IsHadamard.sum_norm_sum_sq {H : Matrix n n 𝕜} (hH : H.IsHadamard) (B : Finset n) :
    ∑ i, ‖∑ j ∈ B, H i j‖ ^ 2 = #B * Fintype.card n := by
  have key (j k : n) :
      ∑ i, starRingEnd 𝕜 (H i j) * H i k = if j = k then (Fintype.card n : 𝕜) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hH.conjTranspose_mul j k
  have h : ((∑ i, ‖∑ j ∈ B, H i j‖ ^ 2 : ℝ) : 𝕜) = #B * Fintype.card n := by
    push_cast
    simp_rw [← RCLike.conj_mul, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl fun j _ => sum_comm).trans ?_
    simp [key]
  exact_mod_cast h

/-- *Lindsey's lemma.* In a Hadamard matrix of order $`N` over $`\mathbb{R}` or $`\mathbb{C}`, the
entries over a submatrix with rows {lean}`A` and columns {lean}`B` add up to at most
$`\sqrt{|A| \cdot |B| \cdot N}` in norm. -/
theorem IsHadamard.norm_sum_sum_le_sqrt {H : Matrix n n 𝕜} (hH : H.IsHadamard)
    (A B : Finset n) :
    ‖∑ i ∈ A, ∑ j ∈ B, H i j‖ ≤ √(#A * #B * Fintype.card n) := by
  rw [← abs_norm]
  refine Real.abs_le_sqrt ?_
  calc ‖∑ i ∈ A, ∑ j ∈ B, H i j‖ ^ 2
      ≤ (∑ i ∈ A, ‖∑ j ∈ B, H i j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ #A * ∑ i ∈ A, ‖∑ j ∈ B, H i j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ #A * ∑ i, ‖∑ j ∈ B, H i j‖ ^ 2 := by
        gcongr
        exact subset_univ A
    _ = #A * #B * Fintype.card n := by rw [hH.sum_norm_sum_sq, mul_assoc]

end Matrix
