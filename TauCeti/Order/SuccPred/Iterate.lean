/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Order.Iterate

set_option doc.verso true

/-!
# Comparing iterated successors

In a successor order, $`\operatorname{succ}^{[n]}(a)` is the element $`n` steps above $`a`. This
file compares such iterates and characterizes membership in the iterated successor orbit
{name}`Set.range` of $`n \mapsto \operatorname{succ}^{[n]}(a)`. Away from maximal elements, applying
the same number of further steps preserves and reflects the order, and an element at least $`n`
steps above $`a` lies strictly above every iterate $`\operatorname{succ}^{[m]}(a)` with $`m < n`. An
element $`b \ge a` that is none of
$`a, \operatorname{succ}(a), \ldots, \operatorname{succ}^{[n - 1]}(a)` lies at least $`n` steps
above $`a`; consequently the iterated successor orbit of $`a` is downward closed above $`a` and
closed under taking predecessors above $`a`. The orbit has a greatest element exactly when one of
the iterates is maximal.

These comparisons measure how far apart two elements of a discrete order are, up to a bound, as in
the Ehrenfeucht–Fraïssé analysis of discrete linear orders.
-/

public section

namespace Order

variable {α : Type*}

/-- If {lean}`b` lies at least {lean}`n` successor steps above {lean}`a`, then every iterate
{lean}`succ^[m] a` with $`m < n` that is not maximal lies strictly below any number of steps above
{lean}`b`. -/
theorem succ_iterate_lt_succ_iterate_of_succ_iterate_le [Preorder α] [SuccOrder α] {a b : α}
    {n m : ℕ} (h : succ^[n] a ≤ b) (hm : m < n) (ha : ¬IsMax (succ^[m] a)) (k : ℕ) :
    succ^[m] a < succ^[k] b :=
  calc succ^[m] a < succ^[m + 1] a := by
        rw [Function.iterate_succ_apply']
        exact lt_succ_of_not_isMax ha
    _ ≤ succ^[n] a := succ_mono.monotone_iterate_of_le_map (le_succ a) hm
    _ ≤ succ^[k] b := h.trans (le_succ_iterate k b)

/-- In a linear order, taking {lean}`k` further successor steps on both sides preserves and reflects
the order, provided each of the {lean}`k` steps on the left-hand side starts at a non-maximal
element, that is, none of
$`\operatorname{succ}^{[m]}(a), \ldots, \operatorname{succ}^{[m + k - 1]}(a)` is maximal. -/
theorem succ_iterate_add_le_succ_iterate_add_iff [LinearOrder α] [SuccOrder α] {a b : α}
    (m n k : ℕ) (ha : ∀ j < k, ¬IsMax (succ^[m + j] a)) :
    succ^[m + k] a ≤ succ^[n + k] b ↔ succ^[m] a ≤ succ^[n] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
      Function.iterate_succ_apply', succ_le_succ_iff_of_not_isMax (ha k k.lt_succ_self),
      ih fun j hj => ha j (hj.trans k.lt_succ_self)]

/-- An element $`b \ge a` that is none of
$`a, \operatorname{succ}(a), \ldots, \operatorname{succ}^{[n - 1]}(a)` lies at least {lean}`n`
successor steps above {lean}`a`. -/
theorem succ_iterate_le_of_forall_ne [PartialOrder α] [SuccOrder α] {a b : α} (hab : a ≤ b)
    {n : ℕ} (hne : ∀ k < n, succ^[k] a ≠ b) : succ^[n] a ≤ b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact succ_le_of_lt ((ih fun k hk => hne k (by omega)).lt_of_ne (hne n n.lt_succ_self))

end Order

namespace TauCeti.Order

open _root_.Order

/-- The iterated successor range of {lean}`a` is downward closed above {lean}`a`: if
$`a \le b \le c` and {lean}`c` lies in the iterated successor range of {lean}`a`, then so does
{lean}`b`. -/
theorem mem_range_succ_iterate_of_le_of_mem {α : Type*} [PartialOrder α] [SuccOrder α]
    {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ∈ Set.range (fun n : ℕ => succ^[n] a)) :
    b ∈ Set.range (fun n : ℕ => succ^[n] a) := by
  obtain ⟨n, rfl⟩ := hc
  rcases eq_or_lt_of_le hbc with rfl | hlt
  · exact ⟨n, rfl⟩
  · by_contra hmem
    exact hlt.not_ge (succ_iterate_le_of_forall_ne hab fun k _ hk => hmem ⟨k, hk⟩)

/-- For $`b \ge a`, {lean}`succ b` lies in the iterated successor range of {lean}`a` if and only if
{lean}`b` does. -/
theorem succ_mem_range_succ_iterate_iff {α : Type*} [PartialOrder α] [SuccOrder α] {a b : α}
    (hab : a ≤ b) :
    succ b ∈ Set.range (fun n : ℕ => succ^[n] a) ↔
      b ∈ Set.range (fun n : ℕ => succ^[n] a) :=
  ⟨mem_range_succ_iterate_of_le_of_mem hab (le_succ b),
    fun ⟨n, hn⟩ => ⟨n + 1, hn ▸ Function.iterate_succ_apply' _ _ _⟩⟩

/-- The iterated successor range of {lean}`a` has a greatest element if and only if some iterate
$`\operatorname{succ}^{[n]}(a)` is maximal. -/
theorem exists_isGreatest_range_succ_iterate_iff {α : Type*} [Preorder α] [SuccOrder α]
    {a : α} :
    (∃ b, IsGreatest (Set.range (fun n : ℕ => succ^[n] a)) b) ↔ ∃ n : ℕ, IsMax (succ^[n] a) := by
  refine ⟨?_, fun ⟨n, hn⟩ => ⟨_, ⟨n, rfl⟩, ?_⟩⟩
  · rintro ⟨b, ⟨n, rfl⟩, hmax⟩
    refine ⟨n, max_of_succ_le ?_⟩
    rw [← Function.iterate_succ_apply' succ]
    exact hmax ⟨n + 1, rfl⟩
  · rintro _ ⟨m, rfl⟩
    have hmono := succ_mono.monotone_iterate_of_le_map (le_succ a)
    rcases le_total m n with hmn | hnm
    · exact hmono hmn
    · exact hn (hmono hnm)

end TauCeti.Order
