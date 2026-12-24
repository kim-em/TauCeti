/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Boxes of singletons

For a family $`x` and a set $`s` of indices, the box $`\prod_{i \in s} \{x(i)\}` consists of the
families that agree with $`x` on $`s`. Agreement on $`s` is symmetric, and two families that agree
on $`s` have the same box over $`s`.

A property of sequences that depends only on the first $`n` terms is the preimage of a set of
$`n`-tuples under restriction to {forward_lean}`Fin n`.

A property of arbitrary functions can be checked on functions factoring through a fixed map
and functions with a value outside that map's range.

## Main statements

* {forward}`Set.mem_pi_singleton_comm`: $`y` agrees with $`x` on $`s` exactly when $`x` agrees with
  $`y` on $`s`.
* {forward}`Set.pi_singleton_eq_of_mem`: if $`y` agrees with $`x` on $`s`, the boxes of $`x` and
  $`y` over $`s` coincide.
* {forward}`Set.pi_compl_singleton_eq_range_update`: the families that agree with $`x` off an index
  $`i` are the updates of $`x` at $`i`.
* {forward}`Set.setOf_eq_preimage_restrict`: a property of sequences determined by the first $`n`
  terms is the preimage of a set of $`n`-tuples.
-/

public section

namespace Set

variable {ι : Type*} {α : ι → Type*} {s : Set ι} {x y : ∀ i, α i}

/-- Agreement with {lean}`x` off {lean}`i` is the box of singletons over the complement of
{lean}`({i} : Set ι)`. -/
theorem setOf_forall_ne_eq_pi_compl_singleton (i : ι) (x : ∀ j, α j) :
    {y | ∀ j, j ≠ i → y j = x j} = ({i}ᶜ : Set ι).pi fun j ↦ {x j} := by
  ext y
  simp [mem_pi]

/-- A family {lean}`y` agrees with {lean}`x` on {lean}`s` exactly when {lean}`x` agrees with
{lean}`y` on {lean}`s`. -/
theorem mem_pi_singleton_comm : (y ∈ s.pi fun i ↦ {x i}) ↔ x ∈ s.pi fun i ↦ {y i} := by
  simp only [mem_pi, mem_singleton_iff]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- If {lean}`y` agrees with {lean}`x` on {lean}`s`, then the families agreeing with {lean}`y` on
{lean}`s` are exactly those agreeing with {lean}`x` on {lean}`s`. -/
theorem pi_singleton_eq_of_mem (h : y ∈ s.pi fun i ↦ {x i}) :
    (s.pi fun i ↦ {y i}) = s.pi fun i ↦ {x i} :=
  pi_congr rfl fun i hi ↦ by rw [mem_singleton_iff.1 (h i hi)]

/-- The families that agree with {lean}`x` off the index {lean}`i` are exactly the families obtained
from {lean}`x` by changing its value at {lean}`i`. -/
theorem pi_compl_singleton_eq_range_update [DecidableEq ι] (x : ∀ i, α i) (i : ι) :
    (({i}ᶜ : Set ι).pi fun j ↦ {x j}) = range (Function.update x i) := by
  ext y
  simp only [mem_pi, mem_compl_iff, mem_singleton_iff, mem_range, Function.update_eq_iff,
    exists_eq_left, ne_eq]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- A property of sequences that depends only on the first {lean}`n` terms is the preimage, under
restriction to the first {lean}`n` terms, of the set of {lean}`n`-tuples extending to a sequence
with the property. -/
theorem setOf_eq_preimage_restrict {β : Type*} {n : ℕ} {p : (ℕ → β) → Prop}
    (hp : ∀ x y, (∀ i < n, x i = y i) → p x → p y) :
    {x | p x} = (fun x (i : Fin n) ↦ x i) ⁻¹' {v | ∃ x, (∀ i : Fin n, x i = v i) ∧ p x} := by
  ext y
  exact ⟨fun h ↦ ⟨y, fun _ ↦ rfl, h⟩, fun ⟨x, hx, hpx⟩ ↦ hp x y (fun i hi ↦ hx ⟨i, hi⟩) hpx⟩

end Set

namespace Function

/-- To prove a property of every function, it suffices to treat functions factoring through
{lean}`f` and functions with a value outside the range of {lean}`f`. -/
theorem forall_of_comp_of_exists_notMem_range {ι α β : Type*} (f : α → β)
    {p : (ι → β) → Prop} (hcomp : ∀ j, p (f ∘ j))
    (hnot : ∀ i, (∃ r, i r ∉ Set.range f) → p i) (i : ι → β) : p i := by
  by_cases hi : ∃ r, i r ∉ Set.range f
  · exact hnot i hi
  · obtain ⟨j, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp
      (Set.range_subset_iff.mpr (not_exists_not.mp hi))
    exact hcomp j

end Function
