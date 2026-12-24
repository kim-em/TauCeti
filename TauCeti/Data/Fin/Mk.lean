/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Rotate
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite ordinal maps at explicit points

This file evaluates {name}`finRotate` and {name}`Fin.succAbove` at points written
$`\langle k, h\rangle`. The corresponding Mathlib lemmas are not usable by {tactic}`simp` on such
points: {name}`finRotate_of_lt` uses its hypothesis in the bound proof of its left-hand side,
{name}`finRotate_last'` needs the index to be syntactically the last one, and
{name}`Fin.succAbove_of_castSucc_lt` and {name}`Fin.succAbove_of_le_castSucc` compare {name}`Fin`
values. Here every side condition is an inequality or equation of natural numbers that does not
occur in the left-hand side, so {tactic}`simp (disch := omega)` can use the lemmas to compute these
maps on explicit points of a {name}`Fin` type of variable size.

The {forward_lean (ns := Fin)}`succAbove` lemmas are {attr}`@[simp]`. The {name}`finRotate` lemmas
are not: Mathlib's simp lemma {name}`finRotate_apply` already rewrites their left-hand side to
$`\langle k, \_ \rangle + 1`, so they are passed to {tactic}`simp only` explicitly.

## Main results

* {forward}`Fin.finRotate_mk` and {forward}`Fin.finRotate_mk_of_eq`: the cyclic successor of
  $`\langle k, \_ \rangle` below and at the last index.
* {forward}`Fin.finRotate_inv_mk`: the inverse cyclic rotation at an explicit positive index.
* {forward}`Fin.succAbove_mk_of_lt` and {forward}`Fin.succAbove_mk_of_le`:
  {forward_lean (ns := Fin)}`succAbove` on points written $`\langle i, \_ \rangle`.
-/

public section

namespace Fin

/-- The cyclic successor of $`\langle k, \_ \rangle` is $`\langle k + 1, \_ \rangle` away from the
last index. Unlike {name}`finRotate_of_lt`, the hypothesis does not occur in the left-hand side, so
{tactic}`simp` can discharge it. -/
theorem finRotate_mk {n k : ℕ} (h : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, h⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact finRotate_of_lt (by omega)

/-- The inverse cyclic rotation sends an explicit positive index to its predecessor. -/
theorem finRotate_inv_mk {n k : ℕ} (h : k + 1 < n) :
    (finRotate n)⁻¹ ⟨k + 1, h⟩ = ⟨k, by omega⟩ := by
  rw [← finRotate_mk h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The cyclic successor of the last index $`\langle k, \_ \rangle`, with $`k = n`, is
$`\langle 0, \_ \rangle`. -/
theorem finRotate_mk_of_eq {n k : ℕ} (h : k = n) :
    finRotate (n + 1) ⟨k, by omega⟩ = ⟨0, by omega⟩ := by
  subst h
  exact finRotate_last'

/-- {name}`succAbove` fixes the values below the skipped point. -/
@[simp]
theorem succAbove_mk_of_lt {n p i : ℕ} (hp : p < n + 1) (hi : i < n) (h : i < p) :
    (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i, hi⟩ = ⟨i, by omega⟩ :=
  succAbove_of_castSucc_lt _ _ h

/-- {name}`succAbove` shifts the values at or above the skipped point up by one. -/
@[simp]
theorem succAbove_mk_of_le {n p i : ℕ} (hp : p < n + 1) (hi : i < n) (h : p ≤ i) :
    (⟨p, hp⟩ : Fin (n + 1)).succAbove ⟨i, hi⟩ = ⟨i + 1, by omega⟩ :=
  succAbove_of_le_castSucc _ _ h

end Fin
