/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a sum along a set and its complement

In a complete canonically ordered additive monoid such as $`\mathbb{R}\ge0\infty`, every family is
summable, so a sum over the indices $`i \ne j`, for $`j \in A`, is the sum over the indices
$`i \ne j` in $`A` plus the sum over $`A^c`, which does not contain $`j`.

## Main results

* {forward}`TauCeti.tsum_ite_eq_add_tsum_indicator_compl`.
-/

public section

namespace TauCeti

variable {ι α : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
  [TopologicalSpace α] [SupConvergenceClass α] [T2Space α] [ContinuousAdd α] [DecidableEq ι]

/-- For $`j \in A`, a sum over the indices $`i \ne j` in a complete canonically ordered additive
monoid splits into the sum over the indices $`i \ne j` in {lean}`A` and the sum over $`A^c`; the
second sum never meets {lean}`j`. -/
theorem tsum_ite_eq_add_tsum_indicator_compl {A : Set ι} {j : ι} (hj : j ∈ A) (f : ι → α) :
    (∑' i, if i = j then 0 else f i) =
      (∑' i, if i = j then 0 else A.indicator f i) + ∑' i, Aᶜ.indicator f i := by
  rw [← tsum_add]
  refine tsum_congr fun i ↦ ?_
  split_ifs with hij
  · rw [zero_add, Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hij ▸ hj))]
  · rw [Set.indicator_self_add_compl_apply]

end TauCeti
