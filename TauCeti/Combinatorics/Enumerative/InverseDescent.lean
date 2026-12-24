/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.Combinatorics.Enumerative.MarginMatrix
import Mathlib.Data.Fintype.Perm
import TauCeti.GroupTheory.Perm.LevelMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutations by the descents of the permutation and of its inverse

A composition $`\alpha = (a_0, \ldots, a_{k-1})` of $`n` cuts the positions $`0, \ldots, n - 1` into
consecutive blocks of sizes $`a_0, \ldots, a_{k-1}`. A word of length $`n` is weakly increasing on
every block of $`\alpha` exactly when each of its descents is at the end of a block, that is, when
$`i + 1` is one of the partial sums $`a_0 + \cdots + a_{j-1}` of $`\alpha` for every descent $`i` of
the word ({name}`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le`). In terms
of compositions, the boundaries of the composition {forward_lean}`Composition.ofDescentSet n D` of
the descent set $`D` of the word are boundaries of $`\alpha`.

Let $`\alpha` and $`\beta` be compositions of $`n`. The permutations $`w` of {forward_lean}`Fin n`
such that every descent of $`w` is at the end of a block of $`\alpha` and every descent of $`w^{-1}`
is at the end of a block of $`\beta` are as many as the matrices of natural numbers with row sums
the parts of $`\alpha` and column sums the parts of $`\beta`
({forward}`Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`). The bijection sends
$`w` to the matrix whose entry at $`(i, j)` is the number of positions in the block $`i` of
$`\alpha` that $`w` sends into the block $`j` of $`\beta`. It is {name}`TauCeti.levelMatrixEquiv`;
its inverse, from matrices to permutations, is the classical construction of Stanley, _Enumerative
Combinatorics_, Volume 2, §7.11.

For instance, for $`\alpha = \beta = (1, \ldots, 1)` there is no condition on $`w`, and the matrices
are the permutation matrices; for $`\alpha = (n)` only the identity qualifies, and the only matrix
is the row $`\beta`.

Requiring the descents to be exactly the ends of the blocks, that is, $`w` to have descent
composition $`\alpha` and $`w^{-1}` descent composition $`\beta`, gives a finer count. By inclusion
and exclusion over the compositions coarser than $`\alpha` and $`\beta`, it is the alternating sum
of the coarse counts ({forward}`Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`). The
signs are the Möbius function of the refinement order
({name}`Composition.sum_neg_one_pow_length_sub_length_right`).

## Main results

* {forward}`Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`: the number of
  permutations $`w` with the descents of $`w`, and those of $`w^{-1}`, among the ends of blocks of
  two compositions.
* {forward}`Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`: the number of permutations
  $`w` such that $`w` has descent composition $`\alpha` and $`w^{-1}` has descent composition
  $`\beta`, as an alternating sum of the numbers above.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.11 (matrices and permutations) and §7.23
  (the count by descents).
-/

public section

open Finset TauCeti

namespace Composition

variable {n : ℕ} (α β : Composition n)

/-- *The number of permutations whose descents, and whose inverse's descents, lie at allowed
positions.* For compositions {lean}`α` and {lean}`β` of {lean}`n`, the permutations $`w` of
{lean}`Fin n` such that the descent set of $`w` is contained in the positions allowed by {lean}`α`,
and that of $`w^{-1}` in those allowed by {lean}`β`, are as many as the matrices of natural numbers
whose row sums are the parts of {lean}`α` and whose column sums are the parts of {lean}`β`. The
positions allowed by {lean}`α` are the $`i` with $`i + 1` a partial sum of {lean}`α`; the
containment is stated as the inclusion of the boundaries of the composition of the descent set in
the boundaries of {lean}`α`. Not every allowed position has to be a descent. -/
theorem natCard_perm_descentSet_subset_and_inv_subset_eq_card :
    Nat.card {w : Equiv.Perm (Fin n) //
        (ofDescentSet n (descentSet w)).boundaries ⊆ α.boundaries ∧
          (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ β.boundaries} =
      #(marginMatrices α.blocksFun β.blocksFun) := by
  simp only [ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_lt, Equiv.injective]
  rw [natCard_perm_and_inv_strictMonoOn_levels_eq_card α.index_mono β.index_mono]
  simp only [card_filter_index_eq]

/-- *Permutations by the descent compositions of the permutation and of its inverse, by inclusion
and exclusion.* For compositions {lean}`α` and {lean}`β` of {lean}`n`, the number of permutations
$`w` of {lean}`Fin n` such that $`w` has descent composition {lean}`α` and $`w^{-1}` has descent
composition {lean}`β` is, in any ring, the alternating sum
$`\sum_{\gamma, \delta} (-1)^{\mathcal{l}(\alpha) - \mathcal{l}(\gamma)} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\delta)} N(\gamma, \delta)`
over the compositions $`\gamma` coarser than {lean}`α` and $`\delta` coarser than {lean}`β`. Here
$`N(\gamma, \delta)` is the number of permutations $`w` whose descents are among the positions
allowed by $`\gamma`, and those of $`w^{-1}` among the positions allowed by $`\delta`, as in
{name}`Composition.natCard_perm_descentSet_subset_and_inv_subset_eq_card`. -/
theorem natCast_natCard_perm_descentSet_eq_and_inv_eq {R : Type*} [Ring R] :
    (Nat.card {w : Equiv.Perm (Fin n) //
        ofDescentSet n (descentSet w) = α ∧ ofDescentSet n (descentSet ⇑w⁻¹) = β} : R) =
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
        ∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          (-1 : R) ^ (α.length - γ.length) * (-1) ^ (β.length - δ.length) *
            Nat.card {w : Equiv.Perm (Fin n) //
              (ofDescentSet n (descentSet w)).boundaries ⊆ γ.boundaries ∧
                (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ δ.boundaries} := by
  classical
  -- For a composition `θ`, the signed sum over the `γ` coarser than `α` with `θ` finer than `γ`
  -- detects `θ = α`.
  have key (θ α : Composition n) :
      ∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
        (if θ.boundaries ⊆ γ.boundaries then (-1 : R) ^ (α.length - γ.length) else 0) =
          if θ = α then 1 else 0 := by
    rw [← sum_neg_one_pow_length_sub_length_right θ α, ← sum_filter, filter_filter]
    exact sum_congr (filter_congr fun _ _ => and_comm) fun _ _ => rfl
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, natCast_card_filter]
  calc _ = ∑ w : Equiv.Perm (Fin n),
        (∑ γ : Composition n with γ.boundaries ⊆ α.boundaries,
          if (ofDescentSet n (descentSet w)).boundaries ⊆ γ.boundaries then
            (-1 : R) ^ (α.length - γ.length) else 0) *
        (∑ δ : Composition n with δ.boundaries ⊆ β.boundaries,
          if (ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ δ.boundaries then
            (-1 : R) ^ (β.length - δ.length) else 0) := by
        simp only [key, ite_zero_mul_ite_zero, mul_one]
    _ = _ := by
        -- Expand the product and move the sum over `w` inside the sums over `γ` and `δ`.
        simp only [sum_mul_sum]
        refine sum_comm.trans (sum_congr rfl fun γ _ => sum_comm.trans
          (sum_congr rfl fun δ _ => ?_))
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by rw [ite_zero_mul_ite_zero, mul_ite_zero, mul_one]

end Composition
