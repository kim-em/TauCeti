/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unordered pairs as elements of $`\operatorname{Sym} \alpha 2`

An unordered pair $`s : \operatorname{Sym} \alpha 2` containing two distinct points $`a` and $`b` is
the pair {forward_lean}`a ::ₛ b ::ₛ .nil` ({forward}`Sym.mem_and_mem_iff`), as for
{name (scope := "Mathlib.Data.Sym.Sym2")}`Sym2`
({name (scope := "Mathlib.Data.Sym.Sym2")}`Sym2.mem_and_mem_iff`). This is how a fibre of a
two-to-one map, known to contain two distinct points, is identified with them.
-/

public section

namespace Sym

variable {α : Type*}

/-- An unordered pair contains the two distinct points {lean}`a` and {lean}`b` exactly when it is
the pair {lean}`a ::ₛ b ::ₛ .nil`. -/
theorem mem_and_mem_iff {s : Sym α 2} {a b : α} (hab : a ≠ b) :
    a ∈ s ∧ b ∈ s ↔ s = a ::ₛ b ::ₛ .nil := by
  refine ⟨fun ⟨ha, hb⟩ => Sym.coe_injective (Multiset.eq_of_le_of_card_le ?_ (by simp)).symm,
    by rintro rfl; simp⟩
  rw [Multiset.le_iff_subset (by simp [Sym.coe_cons, hab])]
  intro w hw
  simp only [Sym.coe_cons, Sym.coe_nil, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
  rcases hw with rfl | rfl
  exacts [ha, hb]

end Sym
