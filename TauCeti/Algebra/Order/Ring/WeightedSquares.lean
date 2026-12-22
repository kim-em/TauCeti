/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of a weighted sum of two squares

In a linearly ordered ring, the weighted sum of squares $`c_1^2 s_1 + c_2^2 s_2` is positive as soon
as each weight $`s_i` is positive unless its coefficient $`c_i` vanishes, and not both $`c_i`
vanish. This is the scalar by which the external product of two elliptic symbols, with coefficients
$`c_i` and normalizations $`s_i`, is inverted up to a scalar.

## Main results

* {forward}`TauCeti.sq_mul_add_sq_mul_pos`: the positivity above.
-/

public section

namespace TauCeti

/-- If for each $`i` either $`c_i = 0` or $`0 < s_i`, and one of the $`c_i` is nonzero, then
$`0 < c_1^2 s_1 + c_2^2 s_2`. -/
theorem sq_mul_add_sq_mul_pos {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {c₁ c₂ s₁ s₂ : R} (h₁ : c₁ = 0 ∨ 0 < s₁) (h₂ : c₂ = 0 ∨ 0 < s₂) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    0 < c₁ ^ 2 * s₁ + c₂ ^ 2 * s₂ := by
  have hle {c s : R} (h : c = 0 ∨ 0 < s) : 0 ≤ c ^ 2 * s := by
    rcases h with rfl | h
    · simp
    · exact mul_nonneg (sq_nonneg c) h.le
  rcases hc with hc | hc
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero hc) (h₁.resolve_left hc)) (hle h₂)
  · exact add_pos_of_nonneg_of_pos (hle h₁)
      (mul_pos (sq_pos_of_ne_zero hc) (h₂.resolve_left hc))

end TauCeti
