/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Ring.Cast
import scripts.DocRoles

set_option doc.verso true

/-!
# The least positive integer multiple

In a linearly ordered ring, the least positive integer multiple of a positive element $`c` is $`c`
itself. This reads off least periods from a description of all periods as the multiples $`n c`,
$`n \in \mathbb{Z}`. Whatever the sign of $`c`, a positive integer multiple of $`c` is at least $`c`
({forward}`TauCeti.le_intCast_mul_of_mul_pos`); this gives area gaps from areas that are integer
multiples of a fixed area.
-/

public section

namespace TauCeti

/-- *The least positive integer multiple* of a positive element {lean}`c` of a linearly ordered ring
is {lean}`c`. -/
theorem isLeast_pos_int_mul {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {c : R}
    (hc : 0 < c) : IsLeast {x : R | 0 < x ∧ ∃ n : ℤ, x = n * c} c := by
  refine ⟨⟨hc, 1, by simp⟩, ?_⟩
  rintro x ⟨hx, n, rfl⟩
  have hn : (0 : R) < n := pos_of_mul_pos_left hx hc.le
  have hn' : (1 : R) ≤ n := by exact_mod_cast Int.cast_pos.1 hn
  simpa using mul_le_mul_of_nonneg_right hn' hc.le

/-- A positive integer multiple {lean}`m * c` of an element {lean}`c` of a linearly ordered ring is
at least {lean}`c`, whatever the sign of {lean}`c`. -/
theorem le_intCast_mul_of_mul_pos {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℤ} {c : R} (h : 0 < m * c) : c ≤ m * c := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans h.le
  · exact (isLeast_pos_int_mul hc).2 ⟨h, m, rfl⟩

end TauCeti
