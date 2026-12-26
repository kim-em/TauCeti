/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.OrderClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict bounds on affine functions near zero

In a linearly ordered semiring with continuous addition and multiplication and an order-closed
topology, a strict bound on the value $`a` at $`\varepsilon = 0` of an affine function
$`\varepsilon \mapsto a + b \varepsilon` persists for all $`\varepsilon` near $`0`.

## Main results

* {forward}`TauCeti.tendsto_add_mul_nhds_zero`: $`a + b \varepsilon` tends to $`a` as $`\varepsilon`
  tends to $`0`.
* {forward}`TauCeti.eventually_add_mul_lt`: if $`a < c`, then $`a + b \varepsilon < c` for
  $`\varepsilon` near $`0`.
* {forward}`TauCeti.eventually_lt_add_mul`: if $`c < a`, then $`c < a + b \varepsilon` for
  $`\varepsilon` near $`0`.

These give the sides of a point on a straight arc in a torus: moving a small distance $`\varepsilon`
off the arc in a fixed direction changes each linear coordinate affinely in $`\varepsilon`.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousAdd R]
  [ContinuousMul R]

/-- The affine function $`\varepsilon \mapsto a + b \varepsilon` tends to its value {lean}`a` at
$`0`. -/
theorem tendsto_add_mul_nhds_zero (a b : R) :
    Tendsto (fun ε ↦ a + b * ε) (𝓝 0) (𝓝 a) :=
  (continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 a (by simp)

variable [LinearOrder R] [OrderClosedTopology R] {a b c : R}

/-- An affine function $`a + b \varepsilon` of $`\varepsilon` that is below {lean}`c` at
$`\varepsilon = 0` stays below {lean}`c` near $`0`. -/
theorem eventually_add_mul_lt (h : a < c) : ∀ᶠ ε in 𝓝 (0 : R), a + b * ε < c :=
  (tendsto_add_mul_nhds_zero a b).eventually_lt_const h

/-- An affine function $`a + b \varepsilon` of $`\varepsilon` that is above {lean}`c` at
$`\varepsilon = 0` stays above {lean}`c` near $`0`. -/
theorem eventually_lt_add_mul (h : c < a) : ∀ᶠ ε in 𝓝 (0 : R), c < a + b * ε :=
  (tendsto_add_mul_nhds_zero a b).eventually_const_lt h

end TauCeti
