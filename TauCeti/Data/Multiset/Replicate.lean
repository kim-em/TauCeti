/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite sums of replicated multisets

Given a finite set $`s : \operatorname{Finset}(\alpha)` and a multiplicity function
$`f : \alpha \to \mathbb{N}`, the finite sum
$`\sum_{a \in s} \operatorname{Multiset.replicate}(f(a), a)` builds the multiset with support
contained in $`s` in which each $`a \in s` occurs with multiplicity $`f(a)`.
This arises whenever a divisor, zero multiset, or weighted collection of points is specified on a
finite set with prescribed multiplicities.

## Main results

* {forward}`Multiset.mem_sum_replicate`: an element $`b` belongs to
  $`\sum_{a \in s} \operatorname{replicate}(f(a), a)` if and only if $`b \in s` and $`f b \ne 0`.
* {forward}`Multiset.mem_sum_replicate_of_pos`:
  $`a(i) \in \sum_{j} \operatorname{replicate}(N(j), a(j))` when $`0 < N(i)`.
* {forward}`Multiset.map_univ_val_fst_equiv_eq_sum_replicate`: listing $`a(i)` along an enumeration
  of the sigma type $`\Sigma_{i} \operatorname{Fin}(N(i))` gives
  $`\sum_{i} \operatorname{replicate}(N(i), a(i))`.
* {forward}`Multiset.count_sum_replicate`: the multiplicity of $`b` in
  $`\sum_{a \in s} \operatorname{replicate}(f(a), a)` is $`f(b)` when $`b \in s` and $`0` otherwise.
* {forward}`Multiset.mem_sum_nsmul_singleton`, {forward}`Multiset.count_sum_nsmul_singleton`,
  {forward}`Multiset.toFinset_sum_nsmul_singleton`: the same for a family, the multiset
  $`\sum_{i \in s} l(i) \bullet \{u(i)\}` listing the values $`u(i)` with multiplicities $`l(i)`. A
  value of positive multiplicity belongs to it, its multiplicity is $`l(i)` when $`u` is injective
  on $`s`, and its underlying finite set is the image of $`s` when every $`l(i)` is positive.
* {forward}`Multiset.eq_replicate_sum_div_of_forall_eq`: a multiset of positive naturals all equal
  to $`k` is $`\operatorname{replicate}(\operatorname{sum}(s) / k, k)`, its number of parts being
  read off from its sum.
-/

public section

namespace Multiset

variable {α : Type*}

-- Not `@[simp]`: `Multiset.mem_sum` already simplifies the LHS, so `simpNF` rejects it.
/-- An element {lean}`b` belongs to {lean}`∑ a ∈ s, replicate (f a) a` if and only if $`b \in s` and
{lean}`f b ≠ 0`. -/
theorem mem_sum_replicate {s : Finset α} {f : α → ℕ} {b : α} :
    b ∈ ∑ a ∈ s, replicate (f a) a ↔ b ∈ s ∧ f b ≠ 0 := by
  simp [mem_replicate]

/-- A value {lean}`a i` of positive multiplicity {lean}`N i` lies in
{lean}`∑ j, replicate (N j) (a j)`. -/
theorem mem_sum_replicate_of_pos {ι : Type*} [Fintype ι] {N : ι → ℕ} {a : ι → α} {i : ι}
    (hN : 0 < N i) : a i ∈ ∑ j, replicate (N j) (a j) :=
  mem_sum.2 ⟨i, Finset.mem_univ i, mem_replicate.2 ⟨hN.ne', rfl⟩⟩

/-- Listing $`a(i)` once for each point of $`\operatorname{Fin}(N(i))`, through any enumeration
{lean}`e` of the sigma type {lean}`Σ i, Fin (N i)`, gives the multiset
{lean}`∑ i, replicate (N i) (a i)`. -/
theorem map_univ_val_fst_equiv_eq_sum_replicate {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : ι → ℕ} (e : κ ≃ Σ i, Fin (N i)) (a : ι → α) :
    (Finset.univ.val.map fun j ↦ a (e j).1) = ∑ i, replicate (N i) (a i) :=
  calc Finset.univ.val.map (fun j ↦ a (e j).1) = ∑ j, {a (e j).1} := by
        simpa [Finset.sum_eq_multiset_sum, -Finset.sum_map_val] using
          (sum_map_singleton (Finset.univ.val.map fun j ↦ a (e j).1)).symm
    _ = ∑ p : Σ i, Fin (N i), {a p.1} := e.sum_comp fun p ↦ {a p.1}
    _ = ∑ i, replicate (N i) (a i) := by
        simp [Fintype.sum_sigma, nsmul_singleton]

/-- The multiplicity of {lean}`b` in {lean}`∑ a ∈ s, replicate (f a) a` is {lean}`f b` when
$`b \in s` and $`0` otherwise. -/
@[simp]
theorem count_sum_replicate [DecidableEq α] (s : Finset α) (f : α → ℕ) (b : α) :
    (∑ a ∈ s, replicate (f a) a).count b = if b ∈ s then f b else 0 := by
  simp [count_sum', count_replicate]

/-- A value {lean}`u i`, $`i \in s`, of nonzero multiplicity {lean}`l i` belongs to
{lean}`∑ j ∈ s, l j • ({u j} : Multiset α)`. -/
theorem mem_sum_nsmul_singleton {ι : Type*} {s : Finset ι} {u : ι → α} {l : ι → ℕ} {i : ι}
    (hi : i ∈ s) (hl : l i ≠ 0) : u i ∈ ∑ j ∈ s, l j • ({u j} : Multiset α) :=
  mem_sum.2 ⟨i, hi, mem_nsmul.2 ⟨hl, mem_singleton_self _⟩⟩

/-- When {lean}`u` is injective on {lean}`s`, the value {lean}`u i`, $`i \in s`, occurs {lean}`l i`
times in {lean}`∑ j ∈ s, l j • ({u j} : Multiset α)`. -/
theorem count_sum_nsmul_singleton [DecidableEq α] {ι : Type*} {s : Finset ι} {u : ι → α}
    (l : ι → ℕ) (hu : Set.InjOn u s) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, l j • ({u j} : Multiset α)).count (u i) = l i := by
  rw [count_sum', Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ count_eq_zero.2 fun h ↦
    hji (hu hj hi (mem_singleton.1 (mem_of_mem_nsmul h)).symm)]
  simp

/-- When every multiplicity $`l(i)`, $`i \in s`, is nonzero, the values occurring in
{lean}`∑ j ∈ s, l j • ({u j} : Multiset α)` are those of {lean}`u` on {lean}`s`. -/
theorem toFinset_sum_nsmul_singleton [DecidableEq α] {ι : Type*} {s : Finset ι} {u : ι → α}
    {l : ι → ℕ} (hl : ∀ i ∈ s, l i ≠ 0) :
    (∑ j ∈ s, l j • ({u j} : Multiset α)).toFinset = s.image u := by
  ext w
  simp only [mem_toFinset, mem_sum, mem_nsmul, mem_singleton, Finset.mem_image]
  exact ⟨fun ⟨i, hi, _, hw⟩ ↦ ⟨i, hi, hw.symm⟩, fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hl i hi, hw.symm⟩⟩

/-- A multiset of positive naturals all of whose elements equal {lean}`k` consists of
{lean}`s.sum / k` copies of {lean}`k`: the number of parts is read off from their sum. -/
theorem eq_replicate_sum_div_of_forall_eq {s : Multiset ℕ} {k : ℕ} (h : ∀ n ∈ s, n = k)
    (h0 : 0 ∉ s) : s = replicate (s.sum / k) k := by
  refine eq_replicate.mpr ⟨?_, h⟩
  conv_rhs => rw [eq_replicate_card.mpr h, sum_replicate, smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.div_zero, card_eq_zero, eq_zero_iff_forall_notMem]
    exact fun n hn ↦ h0 (h n hn ▸ hn)
  · rw [Nat.mul_div_cancel _ hk]

end Multiset
