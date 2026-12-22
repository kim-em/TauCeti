/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Order.WithTop.Untop0
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaling elements of {name}`WithTop`

Left multiplication by $`c` acts on {forward_lean}`WithTop α` through {name}`WithTop.map` applied to
$`x \mapsto c x`, fixing $`\top`. This file records how this scaling interacts with
{name}`WithTop.untop₀` and that scaling by a nonzero $`c` in a group with zero is undone by scaling
by $`c^{-1}`.

## Main results

* {forward}`WithTop.untop₀_map_mul`:
  $`\operatorname{untop}_0(\operatorname{map}(y \mapsto c y, x)) = c \cdot \operatorname{untop}_0(x)`.
* {forward}`WithTop.map_mul_map_inv_mul`, {forward}`WithTop.map_inv_mul_map_mul`: scaling by
  $`c^{-1}` and by a nonzero $`c` are mutually inverse.
-/

public section

namespace WithTop

/-- Scaling an element by a factor scales its real part; $`\top` keeps the real part zero. -/
@[simp]
theorem untop₀_map_mul {α : Type*} [MulZeroClass α] (c : α) (x : WithTop α) :
    (x.map (c * ·)).untop₀ = c * x.untop₀ := by
  cases x <;> simp

/-- Scaling an element by $`c^{-1}` and then by a nonzero {lean}`c` gives back the element. -/
theorem map_mul_map_inv_mul {α : Type*} [GroupWithZero α] {c : α} (hc : c ≠ 0)
    (x : WithTop α) : (x.map (c⁻¹ * ·)).map (c * ·) = x := by
  cases x <;> simp [hc]

/-- Scaling an element by a nonzero {lean}`c` and then by $`c^{-1}` gives back the element. -/
theorem map_inv_mul_map_mul {α : Type*} [GroupWithZero α] {c : α} (hc : c ≠ 0)
    (x : WithTop α) : (x.map (c * ·)).map (c⁻¹ * ·) = x := by
  cases x <;> simp [hc]

end WithTop
