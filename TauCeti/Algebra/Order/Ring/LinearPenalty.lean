/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing two choices under two linear penalties

Suppose that the choice $`(a_0, d_0)` is at least as good as $`(a_1, d_1)` for the objective
$`a + s \cdot d`, and $`(a_1, d_1)` is at least as good as $`(a_0, d_0)` for the objective
$`a + t \cdot d`, with a smaller penalty $`0 \le t < s`. Then $`d_0 \le d_1` and $`a_1 \le a_0`:
lowering the penalty on $`d` can only increase $`d` and decrease $`a`. This is the exchange argument
behind the monotonicity of minimizers of a linearly penalized objective in the penalty, for instance
of resolvent steps in the time step.

## Main results

* {forward}`TauCeti.le_and_le_of_add_mul_le_add_mul`: the comparison above.
-/

public section

namespace TauCeti

variable {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]

/-- *Exchange argument for two linear penalties.* If $`a_0 + s d_0 \le a_1 + s d_1` and
$`a_1 + t d_1 \le a_0 + t d_0` with $`0 \le t < s`, then $`d_0 \le d_1` and $`a_1 \le a_0`. -/
theorem le_and_le_of_add_mul_le_add_mul {a₀ a₁ d₀ d₁ s t : R} (ht : 0 ≤ t) (hts : t < s)
    (h₀ : a₀ + s * d₀ ≤ a₁ + s * d₁) (h₁ : a₁ + t * d₁ ≤ a₀ + t * d₀) : d₀ ≤ d₁ ∧ a₁ ≤ a₀ := by
  have hd : d₀ ≤ d₁ := le_of_not_gt fun h ↦
    (add_lt_add_of_le_of_lt (add_le_add h₀ h₁) (mul_add_mul_lt_mul_add_mul hts h)).not_ge
      (le_of_eq (by ac_rfl))
  refine ⟨hd, le_of_add_le_add_right (h₁.trans ?_)⟩
  gcongr

end TauCeti
