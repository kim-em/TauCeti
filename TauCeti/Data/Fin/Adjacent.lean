/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjacent positions of {forward_lean}`Fin n`

The pairs of adjacent positions $`t` and $`t + 1` of {forward_lean}`Fin n` are indexed by $`i` in
{forward_lean}`Fin (n - 1)`, read as the pair $`i`, $`i + 1` ({forward}`Fin.forall_adjacent_iff`). A
tuple {forward_lean}`Fin n → α` is monotone exactly when it weakly increases between adjacent
positions ({forward}`Fin.monotone_iff_forall_adjacent`); this is Mathlib's
{name}`Fin.monotone_iff_le_succ` with the two positions given by their values, so that it also
covers $`n = 0`.

## Main results

* {forward}`Fin.forall_adjacent_iff`: a statement about all adjacent pairs of positions of
  {forward_lean}`Fin n` is a statement about all $`i` in {forward_lean}`Fin (n - 1)`.
* {forward}`Fin.monotone_iff_forall_adjacent`: a tuple is monotone exactly when it weakly increases
  between adjacent positions.
-/

public section

namespace Fin

variable {n : ℕ}

/-- A statement about all pairs of adjacent positions $`t` and $`t + 1` of {lean}`Fin n` is a
statement about all $`i` in {forward_lean}`Fin (n - 1)`, read as the pair $`i`, $`i + 1`. -/
theorem forall_adjacent_iff {p : Fin n → Fin n → Prop} :
    (∀ t t' : Fin n, (t' : ℕ) = t + 1 → p t t') ↔
      ∀ i : Fin (n - 1), p ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  refine ⟨fun h i => h _ _ rfl, fun h t t' ht => ?_⟩
  obtain ⟨m, hm⟩ := t'
  obtain rfl : m = t + 1 := ht
  exact h ⟨t, by omega⟩

/-- A tuple {lean}`u : Fin n → α` is monotone exactly when it weakly increases between adjacent
positions. -/
theorem monotone_iff_forall_adjacent {α : Type*} [Preorder α] {u : Fin n → α} :
    Monotone u ↔ ∀ t t' : Fin n, (t' : ℕ) = t + 1 → u t ≤ u t' := by
  cases n with
  | zero => exact ⟨fun _ t => t.elim0, fun _ t => t.elim0⟩
  | succ n =>
    rw [Fin.monotone_iff_le_succ, forall_adjacent_iff]
    -- `Fin (n + 1 - 1)` is `Fin n`, and `i.castSucc`, `i.succ` are by definition the positions
    -- with values `i` and `i + 1`.
    exact forall_congr' fun i => Iff.rfl

end Fin
