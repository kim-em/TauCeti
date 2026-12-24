/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The OR and the AND functions

This file defines the OR and the AND functions on $`n` Boolean variables.

## Main definitions

* {forward_lean (ns := TauCeti)}`orFn n`: the OR function on $`n` variables.
* {forward_lean (ns := TauCeti)}`andFn n`: the AND function on $`n` variables.

## Main statements

* {forward (full := TauCeti.orFn_eq_true_iff)}`orFn_eq_true_iff`: the value of
  {forward_lean (ns := TauCeti)}`orFn n` is {name}`true` if and only if some variable is
  {name}`true`.
* {forward (full := TauCeti.andFn_eq_true_iff)}`andFn_eq_true_iff`: the value of
  {forward_lean (ns := TauCeti)}`andFn n` is {name}`true` if and only if each variable is
  {name}`true`.
-/

public section

namespace TauCeti

variable {n : ℕ} {x : Fin n → Bool}

variable (n) in
/-- The OR function on {lean}`n` variables: its value is {name}`true` if and only if some variable
is {name}`true`. -/
def orFn (x : Fin n → Bool) : Bool :=
  decide (∃ i, x i = true)

/-- The value of {lean}`orFn n` at {lean}`x` is {name}`true` if and only if some variable is
{name}`true`. -/
@[simp]
theorem orFn_eq_true_iff : orFn n x = true ↔ ∃ i, x i = true :=
  decide_eq_true_iff

/-- The value of {lean}`orFn n` at {lean}`x` is {name}`false` if and only if each variable is
{name}`false`. -/
@[simp]
theorem orFn_eq_false_iff : orFn n x = false ↔ ∀ i, x i = false := by
  simp only [← Bool.not_eq_true, orFn_eq_true_iff, not_exists]

variable (n) in
/-- The AND function on {lean}`n` variables: its value is {name}`true` if and only if each variable
is {name}`true`. -/
def andFn (x : Fin n → Bool) : Bool :=
  decide (∀ i, x i = true)

/-- The value of {lean}`andFn n` at {lean}`x` is {name}`true` if and only if each variable is
{name}`true`. -/
@[simp]
theorem andFn_eq_true_iff : andFn n x = true ↔ ∀ i, x i = true :=
  decide_eq_true_iff

/-- The value of {lean}`andFn n` at {lean}`x` is {name}`false` if and only if some variable is
{name}`false`. -/
@[simp]
theorem andFn_eq_false_iff : andFn n x = false ↔ ∃ i, x i = false := by
  simp only [← Bool.not_eq_true, andFn_eq_true_iff, not_forall]

end TauCeti
