/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric weights on {forward_lean}`Fin m` from an upper-triangular specification

A symmetric function on {forward_lean}`Fin m × Fin m` with zero diagonal is determined by its values
at pairs $`i < j`. {forward}`TauCeti.symmFinWeight` applied to $`f` builds such a function from a
specification $`f : \mathbb{N} \to \mathbb{N} \to \alpha` read at the index values $`f(i, j)` for
$`i < j`. This is convenient for families of weighted graphs on {forward_lean}`Fin m` described by
formulas in the indices, such as the affine Dynkin trees.

## Main definitions

* {forward}`TauCeti.symmFinWeight` applied to $`f`: the symmetric function on {forward_lean}`Fin m`
  with zero diagonal whose value at $`i < j` is $`f(i, j)`.

## Main results

* {forward}`TauCeti.symmFinWeight_def`: the defining case split of {forward}`TauCeti.symmFinWeight`
  applied to $`f`.
* {forward}`TauCeti.symmFinWeight_symm`: {forward}`TauCeti.symmFinWeight` applied to $`f` is
  symmetric.
* {forward}`TauCeti.symmFinWeight_self`: {forward}`TauCeti.symmFinWeight` applied to $`f` vanishes
  on the diagonal.
* {forward}`TauCeti.symmFinWeight_of_lt`: $`\operatorname{symmFinWeight}(f, i, j) = f(i, j)` when
  $`i < j`.
-/

public section

namespace TauCeti

variable {α : Type*} [Zero α] {m : ℕ}

/-- The symmetric function on {lean}`Fin m` with zero diagonal determined by its upper-triangular
values: at $`i < j` it is {lean}`f i j`, at $`j < i` it is {lean}`f j i`, and on the diagonal it is
$`0`. -/
def symmFinWeight (f : ℕ → ℕ → α) (i j : Fin m) : α :=
  if i.val < j.val then f i.val j.val
  else if j.val < i.val then f j.val i.val
  else 0

/-- Unfolding {lean}`symmFinWeight f`: it is {lean}`f i j` above the diagonal, {lean}`f j i` below
it, and $`0` on the diagonal. -/
theorem symmFinWeight_def (f : ℕ → ℕ → α) (i j : Fin m) :
    symmFinWeight f i j =
      if i.val < j.val then f i.val j.val
      else if j.val < i.val then f j.val i.val
      else 0 :=
  (rfl)

/-- {lean}`symmFinWeight f` is symmetric. -/
theorem symmFinWeight_symm (f : ℕ → ℕ → α) (i j : Fin m) :
    symmFinWeight f j i = symmFinWeight f i j := by
  dsimp [symmFinWeight]
  split_ifs <;> first | rfl | omega

/-- {lean}`symmFinWeight f` vanishes on the diagonal. -/
@[simp]
theorem symmFinWeight_self (f : ℕ → ℕ → α) (i : Fin m) : symmFinWeight f i i = 0 := by
  simp [symmFinWeight]

/-- Above the diagonal, {lean}`symmFinWeight f` is the specification {lean}`f`. -/
theorem symmFinWeight_of_lt (f : ℕ → ℕ → α) {i j : Fin m} (h : i.val < j.val) :
    symmFinWeight f i j = f i.val j.val := by
  simp [symmFinWeight, h]

end TauCeti
