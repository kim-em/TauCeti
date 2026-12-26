/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Associated elements congruent modulo the Jacobson radical

If $`z` lies in the Jacobson radical of a ring and $`y \equiv x` modulo $`x z`, then $`x` and
$`y` are associated: $`y = x (1 + z c)`, and $`1 + z c` is a unit. A typical use is an element $`x`
of the Jacobson radical and $`y \equiv x` modulo $`x^n` with $`n \ge 2`, taking $`z = x^{n - 1}`.

## Main results

* {forward}`TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson`: $`x \cdot z \mid y - x` with $`z` in
  the Jacobson radical makes $`x` and $`y` associated.
-/

public section

namespace TauCeti

/-- If {lean}`z` lies in the Jacobson radical and $`x \cdot z \mid y - x`, then {lean}`x` and
{lean}`y` are associated: $`y = x (1 + z c)`, and $`1 + z c` is a unit. -/
theorem associated_of_mul_dvd_sub_of_mem_jacobson {R : Type*} [Ring R] {x y z : R}
    (hz : z ∈ Ring.jacobson R) (h : x * z ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hz c).unit, ?_⟩
  rw [IsUnit.unit_spec, mul_add, mul_one, ← mul_assoc, ← hc, add_sub_cancel]

end TauCeti
