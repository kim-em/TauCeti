/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.DropRight
import scripts.DocRoles

set_option doc.verso true

/-!
# Last entries of a list and its suffixes

The last $`n` entries of $`l` form a suffix of $`l` ({forward}`List.rtake_suffix`) of length
$`\min(n, \operatorname{length}(l))` ({forward}`List.length_rtake`). A suffix $`l_1` of $`l_2` has
the same last $`n` entries as $`l_2` when $`n \le \operatorname{length}(l_1)`
({forward}`List.IsSuffix.rtake_eq`).
-/

public section

namespace List

variable {α : Type*} {l₁ l₂ : List α} {n : ℕ}

/-- The last {lean}`n` entries of {lean}`l` are the entries of {lean}`l` after the first
{lean}`l.length - n`. -/
theorem rtake_eq_drop (l : List α) (n : ℕ) : l.rtake n = l.drop (l.length - n) := by
  rw [rtake]

/-- The last {lean}`n` entries of {lean}`l` form a suffix of {lean}`l`. -/
theorem rtake_suffix (l : List α) (n : ℕ) : l.rtake n <:+ l := by
  rw [rtake_eq_drop]
  exact drop_suffix _ _

/-- The list of the last {lean}`n` entries of {lean}`l` has length {lean}`min n l.length`. -/
@[simp]
theorem length_rtake (l : List α) (n : ℕ) : (l.rtake n).length = min n l.length := by
  rw [rtake, length_drop]
  omega

/-- If {lean}`l₁` is a suffix of {lean}`l₂` and {lean}`n ≤ l₁.length`, then {lean}`l₂` and
{lean}`l₁` have the same last {lean}`n` entries. -/
theorem IsSuffix.rtake_eq (h : l₁ <:+ l₂) (hn : n ≤ l₁.length) : l₂.rtake n = l₁.rtake n := by
  obtain ⟨t, rfl⟩ := h
  rw [rtake, rtake, length_append, Nat.add_sub_assoc hn, drop_length_add_append]

end List
