/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic operations on appended tuples

A tuple {forward_lean}`Fin.snoc v x` is zero exactly when $`v` and $`x` are both zero. This is the
{name}`Fin.snoc` counterpart of Mathlib's
{name (scope := "Mathlib.Algebra.Group.Fin.Tuple")}`Matrix.cons_eq_zero_iff` and
{name (scope := "Mathlib.Algebra.Group.Fin.Tuple")}`Matrix.cons_ne_zero_iff`. Inverting (negating) a
tuple {forward_lean}`Fin.snoc p x` entrywise inverts (negates) both the initial tuple $`p` and the
appended last entry $`x`. Prepending $`1` ($`0`) to the tuple {name}`Pi.mulSingle` at $`i` with
value $`x` ({name}`Pi.single` at $`i` with value $`x`) gives {name}`Pi.mulSingle` at
$`i + 1` with value $`x` ({name}`Pi.single` at $`i + 1` with value $`x`), the Pi counterpart of
Mathlib's {name (scope := "Mathlib.Data.Finsupp.Fin")}`Finsupp.cons_zero_single_eq_single_succ`.

## Main results

* {forward}`Fin.snoc_eq_zero_iff`: {forward_lean}`Fin.snoc v x` is zero if and only if
  $`v = 0` and $`x = 0`.
* {forward}`Fin.snoc_ne_zero_iff`: {forward_lean}`Fin.snoc v x` is nonzero if and
  only if $`v \ne 0` or $`x \ne 0`.
* {forward}`Fin.inv_snoc`, {forward}`Fin.neg_snoc`: inversion and negation commute with appending a
  last entry.
* {forward}`Fin.cons_one_mulSingle_eq_mulSingle_succ`,
  {forward}`Fin.cons_zero_single_eq_single_succ`: prepending $`1` ($`0`) to {name}`Pi.mulSingle` at
  $`i` with value $`x` ({name}`Pi.single` at $`i` with value $`x`) gives {name}`Pi.mulSingle` at
  $`i + 1` with value $`x` ({name}`Pi.single` at $`i + 1` with value $`x`).
-/

public section

namespace Fin

variable {n : ℕ} {α : Fin (n + 1) → Type*}

section Zero

variable [∀ i, Zero (α i)]

/-- Appending {lean}`x` to {lean}`v` gives the zero tuple if and only if {lean}`v` and {lean}`x` are
both zero. -/
@[simp]
theorem snoc_eq_zero_iff {v : ∀ i : Fin n, α i.castSucc} {x : α (last n)} :
    snoc v x = 0 ↔ v = 0 ∧ x = 0 := by
  rw [← snoc_init_self (0 : ∀ i, α i), snoc_inj]
  simp [init_def, Pi.zero_def]

/-- Appending {lean}`x` to {lean}`v` gives a nonzero tuple if and only if {lean}`v` or {lean}`x` is
nonzero. -/
theorem snoc_ne_zero_iff {v : ∀ i : Fin n, α i.castSucc} {x : α (last n)} :
    snoc v x ≠ 0 ↔ v ≠ 0 ∨ x ≠ 0 := by
  rw [Ne, snoc_eq_zero_iff, not_and_or]

end Zero

/-- Inverting an appended tuple inverts the initial tuple and the last entry. -/
@[to_additive (attr := simp)
  /-- Negating an appended tuple negates the initial tuple and the last entry. -/]
theorem inv_snoc [∀ j, Inv (α j)] (p : ∀ i : Fin n, α i.castSucc) (x : α (last n)) :
    (snoc p x)⁻¹ = snoc p⁻¹ x⁻¹ := by
  funext i
  refine lastCases ?_ (fun i ↦ ?_) i <;> simp

/-- Prepending $`1` to the tuple {name}`Pi.mulSingle` at $`i` with value $`x` gives
{lean}`Pi.mulSingle i.succ x`. -/
@[to_additive (attr := simp)
  /-- Prepending `0` to the tuple `Pi.single i x` gives `Pi.single i.succ x`. -/]
theorem cons_one_mulSingle_eq_mulSingle_succ [∀ j, One (α j)] (i : Fin n) (x : α i.succ) :
    cons (1 : α 0) (Pi.mulSingle i x) = Pi.mulSingle i.succ x := by
  funext j
  refine cases ?_ (fun k ↦ ?_) j
  · simp
  · obtain rfl | hki := eq_or_ne k i
    · simp
    · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne ((succ_injective n).ne hki)]

end Fin
