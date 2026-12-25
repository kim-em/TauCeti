/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Init

set_option doc.verso true

/-!
# The non-strict relation induced by a strict relation

{name}`LE.ofLT` defines the non-strict comparison by negating the reverse strict comparison.
-/

public section

/-- For the relation induced by {name}`LE.ofLT`, $`a \le b` means that $`b < a` is false. -/
@[simp]
theorem LE.ofLT_le_iff {α : Type*} [LT α] {a b : α} : (LE.ofLT α).le a b ↔ ¬ b < a :=
  Iff.rfl
