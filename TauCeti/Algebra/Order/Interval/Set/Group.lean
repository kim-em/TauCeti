/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflection of a closed interval in an ordered additive group

The reflection $`x \mapsto a + b - x` maps the closed interval $`[a, b]` to itself
({forward}`Set.add_sub_mem_Icc`); in particular $`x \mapsto b - x` maps
{forward_lean (ns := Set)}`Icc 0 b` to itself ({forward}`Set.mapsTo_const_sub_Icc_zero`).
-/

public section

namespace Set

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] {a b x : α}

/-- The reflection $`x \mapsto a + b - x` maps {lean}`Icc a b` to itself. -/
theorem add_sub_mem_Icc (hx : x ∈ Icc a b) : a + b - x ∈ Icc a b := by
  rwa [sub_mem_Icc_iff_right, add_sub_cancel_right, add_sub_cancel_left]

/-- The reflection $`x \mapsto b - x` maps {lean}`Icc 0 b` to itself. -/
theorem mapsTo_const_sub_Icc_zero (b : α) : MapsTo (b - ·) (Icc 0 b) (Icc 0 b) :=
  fun _ hx ↦ sub_mem_Icc_zero_iff_right.mpr hx

end Set
