/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.SubtypeNeLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition, scalar multiplication, and zero-extension with {name}`Function.subtypeNeLift`

Complements to {module}`Mathlib.Data.SubtypeNeLift`: composing {name}`Function.subtypeNeLift`
applied to $`i`, $`x` and $`a` on the left with a map $`f` ({forward}`Function.comp_subtypeNeLift`),
distributing scalar multiplication or vector addition over {name}`Function.subtypeNeLift`
({forward}`Function.smul_subtypeNeLift`, {forward}`Function.vadd_subtypeNeLift`), and identifying
{name}`Function.subtypeNeLift` applied to $`i`, $`0` and $`a` with {name}`Pi.single` applied to $`i`
and $`a` ({forward}`Function.subtypeNeLift_zero`).
-/

public section

namespace Function

/-- Composing {name}`Function.subtypeNeLift` applied to $`i`, $`x` and $`a` on the left with
{lean}`f` lifts $`f \circ x` and {lean}`f a`. -/
theorem comp_subtypeNeLift {ι α β : Type*} [DecidableEq ι] (f : α → β) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    f ∘ Function.subtypeNeLift i x a = Function.subtypeNeLift i (f ∘ x) (f a) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.subtypeNeLift_of_neq _ _ _ _ h]

/-- Scalar multiplication distributes over {name}`Function.subtypeNeLift`. -/
@[to_additive /-- Vector addition distributes over {name}`Function.subtypeNeLift`. -/]
theorem smul_subtypeNeLift {ι M α : Type*} [DecidableEq ι] [SMul M α] (c : M) (i : ι)
    (x : {j : ι // j ≠ i} → α) (a : α) :
    c • Function.subtypeNeLift i x a = Function.subtypeNeLift i (c • x) (c • a) :=
  comp_subtypeNeLift (c • ·) i x a

/-- Extending the zero function on {lean}`{j // j ≠ i}` by {lean}`a` at {lean}`i` gives
{lean}`Pi.single i a`. -/
@[simp]
theorem subtypeNeLift_zero {ι : Type*} {M : ι → Type*} [DecidableEq ι] [∀ j, Zero (M j)]
    (i : ι) (a : M i) :
    Function.subtypeNeLift i (0 : ∀ j : {j : ι // j ≠ i}, M j) a = Pi.single i a := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.subtypeNeLift_of_neq _ _ _ _ h, Pi.single_eq_of_ne h]

end Function
