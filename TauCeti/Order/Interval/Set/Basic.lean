/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Interval sets in a preorder

This file collects intersection identities for intervals in a preorder, and consequences of
membership in the preimage of an {name}`Set.Ioo`, extending
{module}`Mathlib.Order.Interval.Set.Basic`.

* {forward}`Set.Ioi_inter_Icc_of_le`: when $`b \le a`, the part of $`(a, \infty)` inside $`[b, c]`
  is $`(a, c]`.
* {forward}`Set.ne_of_mem_preimage_Ioo`: a level $`c(i)` strictly between $`f(y)` and $`f(x)`
  separates $`x` and $`y`.
-/

public section

namespace Set

/-- When $`b \le a`, the part of {lean}`Ioi a` inside {lean}`Icc b c` is {lean}`Ioc a c`. -/
theorem Ioi_inter_Icc_of_le {α : Type*} [Preorder α] {a b c : α} (h : b ≤ a) :
    Ioi a ∩ Icc b c = Ioc a c := by
  rw [← Ici_inter_Iic, ← inter_assoc, inter_eq_left.2 (Ioi_subset_Ici h), Ioi_inter_Iic]

/-- A level {lean}`c i` strictly between {lean}`f y` and {lean}`f x` separates {lean}`x` and
{lean}`y`. -/
theorem ne_of_mem_preimage_Ioo {α β ι : Type*} [Preorder β] {f : α → β} {c : ι → β} {x y : α}
    (i : c ⁻¹' Ioo (f y) (f x)) : x ≠ y :=
  ne_of_apply_ne f (i.property.1.trans i.property.2).ne'

end Set
