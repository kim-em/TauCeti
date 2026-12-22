/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of indicator functions of disjoint sets

For disjoint sets $`U` and $`V`, the function
{forward_lean}`(U : Set X).indicator (f : X → ℕ) + (V : Set X).indicator (g : X → ℕ)` is $`f` on
$`U` and $`g` on $`V`.

## Main results

* {forward}`Disjoint.indicator_add_indicator_apply_of_mem_left`: on $`U`,
  {forward_lean}`(U : Set X).indicator (f : X → ℕ) + (V : Set X).indicator (g : X → ℕ)` is $`f`.
* {forward}`Disjoint.indicator_add_indicator_apply_of_mem_right`: on $`V`,
  {forward_lean}`(U : Set X).indicator (f : X → ℕ) + (V : Set X).indicator (g : X → ℕ)` is $`g`.
-/

public section

open Set

variable {X β : Type*} [AddZeroClass β] {U V : Set X}

/-- On the first of two disjoint sets {lean}`U` and {lean}`V`, the function
{lean}`U.indicator f + V.indicator g` is {lean}`f`. -/
theorem Disjoint.indicator_add_indicator_apply_of_mem_left (hd : Disjoint U V) (f g : X → β)
    {x : X} (hx : x ∈ U) : (U.indicator f + V.indicator g) x = f x := by
  rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem (hd.notMem_of_mem_left hx), add_zero]

/-- On the second of two disjoint sets {lean}`U` and {lean}`V`, the function
{lean}`U.indicator f + V.indicator g` is {lean}`g`. -/
theorem Disjoint.indicator_add_indicator_apply_of_mem_right (hd : Disjoint U V) (f g : X → β)
    {x : X} (hx : x ∈ V) : (U.indicator f + V.indicator g) x = g x := by
  rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem (hd.notMem_of_mem_right hx), zero_add]
