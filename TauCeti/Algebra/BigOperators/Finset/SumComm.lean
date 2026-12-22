/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Exchanging two pairs of nested products and sums

Mathlib exchanges two nested products ({name}`Finset.prod_comm`) and cyclically permutes three
({name}`Finset.prod_comm_cycle`), with the additive versions {name}`Finset.sum_comm` and
{name}`Finset.sum_comm_cycle`. A fourfold sum over a box often has to be read with its last two
indices outside, for instance when the inner pair of indices labels one factor of a product of
coefficients and the outer pair the other: {forward}`Finset.prod_comm_pairs` and
{forward}`Finset.sum_comm_pairs` exchange the two pairs.

For a symmetric family of neighbourhoods $`N : \iota \to \operatorname{Finset}(\iota)`
($`j \in N i \leftrightarrow i \in N j`), exchanging the two sums in
$`\sum_i \sum_{j \in N(i)} f(j)` counts each $`f(j)` once for every element of $`N(j)`:
{forward}`Finset.sum_sum_eq_sum_card_nsmul_of_symm` and its multiplicative version
{forward}`Finset.prod_prod_eq_prod_pow_card_of_symm`.
-/

public section

namespace Finset

/-- *Exchanging two pairs of nested products*: the outer pair of indices of a fourfold product
moves inside the inner pair. -/
@[to_additive /-- *Exchanging two pairs of nested sums*: the outer pair of indices of a fourfold
sum moves inside the inner pair. -/]
theorem prod_comm_pairs {α β γ δ M : Type*} [CommMonoid M] {s : Finset α} {t : Finset β}
    {u : Finset γ} {v : Finset δ} {f : α → β → γ → δ → M} :
    ∏ a ∈ s, ∏ b ∈ t, ∏ c ∈ u, ∏ d ∈ v, f a b c d =
      ∏ c ∈ u, ∏ d ∈ v, ∏ a ∈ s, ∏ b ∈ t, f a b c d := by
  rw [prod_comm_cycle]
  exact prod_congr rfl fun _ _ ↦ prod_comm_cycle

/-- For symmetric neighbourhoods {lean}`N`, the product of $`f(j)` over $`j \in N i` and then over
all $`i` contains each $`f(j)` once for every element of $`N(j)`. -/
@[to_additive sum_sum_eq_sum_card_nsmul_of_symm /-- For symmetric neighbourhoods {lean}`N`, the sum
of $`f(j)` over $`j \in N i` and then over all $`i` counts each $`f(j)` once for every element of
$`N(j)`.
-/]
theorem prod_prod_eq_prod_pow_card_of_symm {ι M : Type*} [Fintype ι] [CommMonoid M]
    {N : ι → Finset ι} (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) (f : ι → M) :
    ∏ i, ∏ j ∈ N i, f j = ∏ j, f j ^ (N j).card := by
  rw [prod_comm' (t' := univ) (s' := N) fun i j ↦ by simp [hN i j]]
  simp

end Finset
