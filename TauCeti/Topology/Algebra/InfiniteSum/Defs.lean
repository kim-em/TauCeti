/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely supported products and sums in T1 spaces

Let $`L` be a summation filter whose sets are eventually contained in
{name}`SummationFilter.support` of $`L` ({name}`SummationFilter.HasSupport`). A family that is $`1`
(or $`0`) on {name}`SummationFilter.support` of $`L` outside a finite set $`s` has the finite
product (or sum) over $`s \cap \operatorname{support}(L)` as an $`L`-product (or $`L`-sum), by
{name}`hasProd_prod_support_of_ne_finset_one`. Mathlib deduces that it is the only one from
{name}`HasProd.unique`, which needs a Hausdorff target. A T1 target suffices when $`L` is nontrivial
({name}`SummationFilter.NeBot`): the partial products are eventually constant, and in a T1 space a
constant net along a nontrivial filter converges only to that constant.

## Main results

* {forward}`HasProd.eq_prod_support_of_ne_finset_one`,
  {forward}`HasSum.eq_sum_support_of_ne_finset_zero`: in a T1 space, for a nontrivial summation
  filter $`L` with {name}`SummationFilter.HasSupport` for $`L`, an $`L`-product (or $`L`-sum) of a
  family that is $`1` (or $`0`) on {name}`SummationFilter.support` of $`L` outside $`s` equals the
  finite product (or sum) over $`s \cap \operatorname{support}(L)`.
* {forward}`HasProd.eq_prod_of_ne_finset_one`, {forward}`HasSum.eq_sum_of_ne_finset_zero`: the
  special case of a nontrivial summation filter that eventually contains every finite set
  ({name}`SummationFilter.LeAtTop`), such as unconditional summation, where the finite product (or
  sum) is over $`s`.
-/

public section

open Filter

variable {α β : Type*} [CommMonoid α] [TopologicalSpace α] [T1Space α] {f : β → α} {a : α}
  {s : Finset β} {L : SummationFilter β} [L.NeBot]

/-- In a T1 space, for a nontrivial summation filter {lean}`L` whose sets are eventually contained
in {lean}`L.support`, an {lean}`L`-product of a family that is $`1` on {lean}`L.support` outside a
finite set {lean}`s` equals the finite product over {lean}`↑s ∩ L.support`. -/
@[to_additive /-- In a T1 space, for a nontrivial summation filter {lean}`L` whose sets are
eventually contained in {lean}`L.support`, an {lean}`L`-sum of a family that vanishes on
{lean}`L.support` outside a finite set {lean}`s` equals the finite sum over {lean}`↑s ∩ L.support`.
-/]
theorem HasProd.eq_prod_support_of_ne_finset_one [L.HasSupport] [DecidablePred (· ∈ L.support)]
    (ha : HasProd f a L) (hf : ∀ b ∈ L.support, b ∉ s → f b = 1) :
    a = ∏ b ∈ (↑s ∩ L.support).toFinset, f b := by
  -- In the discrete topology, `hasProd_prod_support_of_ne_finset_one` says that the partial
  -- products are eventually equal to the finite product.
  have h : ∀ᶠ t in L.filter, ∏ b ∈ t, f b = ∏ b ∈ (↑s ∩ L.support).toFinset, f b := by
    let : TopologicalSpace α := ⊥
    have := discreteTopology_bot α
    simpa only [HasProd, nhds_discrete, tendsto_pure] using
      hasProd_prod_support_of_ne_finset_one hf
  unfold HasProd at ha
  exact (tendsto_const_nhds_iff.1 (ha.congr' h)).symm

/-- In a T1 space, for a nontrivial summation filter that eventually contains every finite set, a
product of a family that is $`1` outside a finite set {lean}`s` equals the finite product over
{lean}`s`. -/
@[to_additive /-- In a T1 space, for a nontrivial summation filter that eventually contains every
finite set, a sum of a family that vanishes outside a finite set {lean}`s` equals the finite sum
over {lean}`s`. -/]
theorem HasProd.eq_prod_of_ne_finset_one [L.LeAtTop] (ha : HasProd f a L)
    (hf : ∀ b ∉ s, f b = 1) : a = ∏ b ∈ s, f b := by
  simpa using ha.eq_prod_support_of_ne_finset_one fun b _ ↦ hf b
