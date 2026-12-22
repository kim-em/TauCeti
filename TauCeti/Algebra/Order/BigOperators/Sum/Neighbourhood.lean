/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.SumComm
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over symmetric neighbourhoods of bounded size

Let $`N : \iota \to \operatorname{Finset}(\iota)` be a symmetric family of neighbourhoods
($`j \in N i \leftrightarrow i \in N j`) with at most $`D` elements each. Summing a nonnegative
$`a(i) + a(j)` over the pairs $`(i, j)` with $`j \in N i` counts each $`a(i)` at most $`2 D` times:
{forward}`Finset.sum_sum_add_le_of_symm`. This bounds, for instance, a sum over the edges of a
dependency graph of per-vertex quantities such as $`E X_i^4 + E X_j^4` by $`2 D` times their total.
-/

public section

namespace Finset

/-- For symmetric neighbourhoods {lean}`N` with at most {lean}`D` elements and nonnegative
{lean}`a`, summing $`a(i) + a(j)` over $`i` and $`j \in N i` gives at most {lean}`2 * D * ∑ i, a i`.
-/
theorem sum_sum_add_le_of_symm {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {N : ι → Finset ι} (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) {a : ι → R} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, ∑ j ∈ N i, (a i + a j) ≤ 2 * D * ∑ i, a i := by
  have hle : ∑ i, (N i).card • a i ≤ ∑ i, D • a i :=
    sum_le_sum fun i _ ↦ nsmul_le_nsmul_left (ha i) (hD i)
  rw [two_mul, add_mul, ← nsmul_eq_mul, ← sum_nsmul]
  simp only [sum_add_distrib, sum_const]
  rw [sum_sum_eq_sum_card_nsmul_of_symm hN]
  exact add_le_add hle hle

end Finset
