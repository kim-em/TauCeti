/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# The isomorphism between a magma and its universe lift

The multiplicative isomorphism {name}`MulEquiv.ulift`, of type
{lean}`∀ {α : Type _} [Mul α], ULift α ≃* α` is {name}`ULift.down`, with inverse {name}`ULift.up`.
This file records both as simplification rules.

## Main results

* {forward}`MulEquiv.ulift_apply`:
  {lean}`∀ {α : Type _} [Mul α] (x : ULift α), MulEquiv.ulift x = x.down`.
* {forward}`MulEquiv.ulift_symm_apply`:
  {lean}`∀ {α : Type _} [Mul α] (x : α), MulEquiv.ulift.symm x = ULift.up x`.
-/

public section

universe u v

namespace MulEquiv

variable {α : Type u} [Mul α]

/-- The isomorphism {lean}`MulEquiv.ulift : ULift α ≃* α` evaluates by {name}`ULift.down`. -/
@[to_additive (attr := simp) /-- The isomorphism {lean}`AddEquiv.ulift : ULift α ≃+ α` evaluates by
{name}`ULift.down`. -/]
theorem ulift_apply (x : ULift.{v} α) : MulEquiv.ulift x = x.down :=
  (rfl)

/-- The inverse of the isomorphism {lean}`MulEquiv.ulift : ULift α ≃* α` evaluates by
{name}`ULift.up`. -/
@[to_additive (attr := simp) /-- The inverse of the isomorphism
{lean}`AddEquiv.ulift : ULift α ≃+ α` evaluates by {name}`ULift.up`. -/]
theorem ulift_symm_apply (x : α) : (MulEquiv.ulift : ULift.{v} α ≃* α).symm x = ULift.up x :=
  (rfl)

end MulEquiv
