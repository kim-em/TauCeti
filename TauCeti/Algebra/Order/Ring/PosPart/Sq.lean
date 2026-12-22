/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# The second-order remainder of the squared positive part

In a linearly ordered commutative ring, the function $`x \mapsto (\max x 0)^2` is convex with
derivative $`2 \max(x, 0)`, and this derivative is $`2`-Lipschitz. Its first-order Taylor remainder
is therefore nonnegative and at most quadratic: for all $`x` and $`y`,

$`0 \le (\max (x + y) 0)^2 - (\max x 0)^2 - 2 (\max x 0) y \le y^2`

({forward}`TauCeti.max_add_sq_sub_bounds`). On real $`L^2` this is the pointwise estimate behind the
differentiability of $`g \mapsto \|g^+\|^2`
({name (scope := "TauCeti.MeasureTheory.Function.L2Space")}`MeasureTheory.Lp.hasFDerivAt_norm_posPart_sq`).
-/

public section

namespace TauCeti

/-- The remainder $`(x + y)^{+2} - x^{+2} - 2 x^+ y` of the square of the positive part lies between
$`0` and $`y^2`. -/
theorem max_add_sq_sub_bounds {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x y : R) :
    0 ≤ max (x + y) 0 ^ 2 - max x 0 ^ 2 - 2 * max x 0 * y ∧
      max (x + y) 0 ^ 2 - max x 0 ^ 2 - 2 * max x 0 * y ≤ y ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 (x + y) with hxy | hxy <;>
    simp only [max_eq_left, max_eq_right, hx, hxy] <;> constructor <;>
    nlinarith [sq_nonneg y, sq_nonneg (x + y), sq_nonneg x]

end TauCeti
