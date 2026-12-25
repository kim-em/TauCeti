/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Monotone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondecreasing orbits of self-maps of a set

A self-map of a set $`s` in a preorder which moves no point of $`s` down has nondecreasing orbits
from every point of $`s`. Unlike
{name (scope := "Mathlib.Order.Iterate")}`Monotone.monotone_iterate_of_le_map`, the map need not be
monotone.

## Main statements

* {forward}`Set.MapsTo.monotone_iterate_of_le_map`: if $`f` maps $`s` to itself and $`y \le f y` on
  $`s`, the orbit of a point of $`s` is monotone.
-/

public section

namespace Set.MapsTo

variable {α : Type*} [Preorder α] {f : α → α} {s : Set α} {x : α}

/-- If {lean}`f` maps {lean}`s` to itself and moves no point of {lean}`s` down, then the orbit of
every point of {lean}`s` is monotone. -/
theorem monotone_iterate_of_le_map (hf : MapsTo f s s) (hle : ∀ y ∈ s, y ≤ f y) (hx : x ∈ s) :
    Monotone fun n ↦ f^[n] x :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hle _ (hf.iterate n hx)

end Set.MapsTo
