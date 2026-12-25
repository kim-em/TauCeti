/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import TauCeti.LinearAlgebra.Multilinear.Polarization
import scripts.DocRoles

set_option doc.verso true

/-!
# Ryser's formula for the permanent

Ryser's formula writes the permanent of a square matrix $`A` over a commutative ring, with $`n`
indices, as an alternating sum over the subsets $`S` of the column indices:
$`\operatorname{perm}(A) = \sum_S (-1)^{n - |S|} \prod_i \sum_{j \in S} A(i, j)`. Each of the $`2^n`
terms is a product of row sums, while the definition of the permanent has $`n!` terms.

The complement form is the polarization identity
{name}`MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl` for the multilinear map
$`x \mapsto \prod_i x(i, i)` of the columns of $`A`. That identity expands each product of row sums
as a sum over all maps $`\varphi` of the index type to itself. The coefficient of $`\varphi` is an
alternating sum over the subsets of the complement of its image
({name (scope := "TauCeti.Data.Finset.Basic")}`Finset.sum_powerset_neg_one_pow_card_of_ring`), so
only the permutations remain, and their sum is $`\operatorname{perm}(A^T) = \operatorname{perm}(A)`.

## Main declarations

* {forward}`Matrix.permanent_eq_sum_powerset_compl`: the permanent is
  $`\sum_T (-1)^{|T|} \prod_i \sum_{j \notin T} A(i, j)`.
* {forward}`Matrix.permanent_eq_sum_powerset`: Ryser's formula.

## References

* H. J. Ryser, _Combinatorial Mathematics_.
* P. Bürgisser, _Completeness classes in algebraic complexity theory_, arXiv:2406.06217v1
  (2024), (2.3), p. 12, states the formula with complements.
* A. Shpilka and A. Yehudayoff, *Arithmetic circuits: a survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5 (2010), Fact 1.1, p. 4.
-/

public section

open Finset

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The permanent as an alternating sum over the subsets $`T` of the column indices, with the row
sums taken over the complement of $`T`:
$`\operatorname{perm}(A) = \sum_T (-1)^{|T|} \prod_i \sum_{j \notin T} A(i, j)`. -/
theorem permanent_eq_sum_powerset_compl (A : Matrix n n R) :
    A.permanent = ∑ T : Finset n, (-1) ^ #T * ∏ i, ∑ j ∈ Tᶜ, A i j := by
  -- Polarization for the multilinear map `x ↦ ∏ i, x i i` at the columns `j ↦ (i ↦ A i j)`.
  have h := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl
    ((MultilinearMap.mkPiAlgebra R n R).compLinearMap
      fun i ↦ LinearMap.proj (R := R) (φ := fun _ : n ↦ R) i)
    fun j i ↦ A i j
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.coe_proj, Function.eval, Finset.sum_apply, smul_eq_mul] at h
  rw [h, ← permanent_transpose, permanent]
  simp only [transpose_apply]

/-- *Ryser's formula*: for a square matrix {lean}`A` over a commutative ring with {lean}`n` indices,
$`\operatorname{perm}(A) = \sum_S (-1)^{n - |S|} \prod_i \sum_{j \in S} A(i, j)`. -/
theorem permanent_eq_sum_powerset (A : Matrix n n R) :
    A.permanent = ∑ S : Finset n, (-1) ^ (Fintype.card n - #S) * ∏ i, ∑ j ∈ S, A i j := by
  rw [permanent_eq_sum_powerset_compl, ← Equiv.sum_comp (compl_involutive.toPerm _)]
  simp [card_compl, compl_compl]

end Matrix
