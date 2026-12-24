/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Opposite
import scripts.DocRoles

set_option doc.verso true

/-!
# Heterogeneous equality through taking opposites

{name}`Opposite.op` sends any heterogeneous equality {forward_lean}`x ≍ y` to
{forward_lean (ns := Opposite)}`op x ≍ op y`. This applies to opposite objects and opposite arrows
({name (scope := "Mathlib.CategoryTheory.Opposites")}`Quiver.Hom.op`).
-/

public section

universe u

namespace Opposite

/-- Taking opposites preserves heterogeneous equality of elements:
if {lean}`x ≍ y`, then {lean}`op x ≍ op y`. -/
theorem op_heq {α β : Sort u} {x : α} {y : β} (h : x ≍ y) : op x ≍ op y := by
  cases h
  rfl

end Opposite
