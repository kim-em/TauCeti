/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely supported functions on a sigma type, block by block

Mathlib's {name}`Finsupp.split` takes the block $`k` of a finitely supported function
$`l : (\Sigma_k \iota(k)) \to_0 M`, and {name}`Finsupp.embSigma` carries a function on $`\iota k`
into the summand $`k`. With finitely many summands, $`l` is the sum of its blocks carried back to
their summands. Conversely, the block $`k` of a sum of carried functions
$`\operatorname{embSigma}(a(j))` is $`a(k)`. A sum over $`l` is the sum over all summands of the
sums over their blocks, and a block vanishing away from one point is a single.

## Main results

* {forward}`Finsupp.split_sum_embSigma`: the block $`k` of
  $`\sum_{j \in s} \operatorname{embSigma}(a(j))` is $`a(k)` for $`k \in s`.
* {forward}`Finsupp.sum_embSigma_split`:
  $`\sum_k \operatorname{embSigma}(\operatorname{split}(l, k)) = l`.
* {forward}`Finsupp.sigma_sum_univ`: with finitely many summands,
  $`\operatorname{sum}(l, f) = \sum_k \operatorname{sum}(\operatorname{split}(l, k), \_)`.
* {forward}`Finsupp.split_eq_single`: a block vanishing away from $`a` is
  $`\operatorname{single}(a, l(\langle k, a \rangle))`.
-/

public section

namespace Finsupp

variable {κ M : Type*} {ι : κ → Type*}

section AddCommMonoid

variable [AddCommMonoid M]

/-- The block {lean}`k` of the sum over $`j \in s` of the functions $`a(j)`, each carried to the
summand $`j` of the sigma type, is {lean}`a k` when $`k \in s`. -/
theorem split_sum_embSigma {s : Finset κ} (a : ∀ k, ι k →₀ M) {k : κ} (hk : k ∈ s) :
    (∑ j ∈ s, embSigma (a j)).split k = a k := by
  ext x
  rw [split_apply, _root_.sum_apply, Finset.sum_eq_single_of_mem k hk
    fun j _ hj ↦ embSigma_apply_of_ne (a j) hj.symm x, embSigma_apply_self]

/-- With finitely many summands, a finitely supported function on the sigma type is the sum of its
blocks, each carried back to its summand. -/
@[simp]
theorem sum_embSigma_split [Fintype κ] (l : (Σ k, ι k) →₀ M) : ∑ k, embSigma (l.split k) = l := by
  ext ⟨k, x⟩
  rw [← split_apply, split_sum_embSigma (fun k ↦ l.split k) (Finset.mem_univ k), split_apply]

end AddCommMonoid

section Zero

variable [Zero M]

/-- With finitely many summands, a sum over a finitely supported function on the sigma type is the
sum over all summands of the sums over their blocks. -/
theorem sigma_sum_univ [Fintype κ] {N : Type*} [AddCommMonoid N] (l : (Σ k, ι k) →₀ M)
    (f : (Σ k, ι k) → M → N) : l.sum f = ∑ k, (l.split k).sum fun a m ↦ f ⟨k, a⟩ m := by
  rw [sigma_sum]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [mem_splitSupport_iff_ne_zero, not_not] at hk
  rw [hk, sum_zero_index]

/-- A block of a finitely supported function on the sigma type that vanishes away from {lean}`a` is
the single function at {lean}`a`. -/
theorem split_eq_single {l : (Σ k, ι k) →₀ M} {k : κ} {a : ι k}
    (h : ∀ b, b ≠ a → l ⟨k, b⟩ = 0) : l.split k = single a (l ⟨k, a⟩) := by
  ext b
  rcases eq_or_ne b a with rfl | hb
  · rw [split_apply, single_eq_same]
  · rw [split_apply, h b hb, single_eq_of_ne hb]

end Zero

end Finsupp
