/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# A square root of $`-7` from a seventh root of unity

For a primitive seventh root of unity $`\zeta` in a domain, the powers $`1, \zeta, \ldots, \zeta^6`
sum to zero, and the Gauss period $`\zeta + \zeta^2 + \zeta^4` gives the square root
$`1 + 2 \cdot (\zeta + \zeta^2 + \zeta^4)` of $`-7`. This is an explicit generator of the quadratic
subfield $`\mathbb{Q}(\sqrt{-}7)` of the seventh cyclotomic field. The identities hold in arbitrary
characteristic.

## Main results

* {forward}`IsPrimitiveRoot.geom_sum_eq_zero_of_seven`:
  $`1 + \zeta + \zeta^2 + \cdots + \zeta^6 = 0`.
* {forward}`IsPrimitiveRoot.one_add_two_mul_add_sq_add_pow_four_sq_of_seven`:
  $`(1 + 2 \cdot (\zeta + \zeta^2 + \zeta^4))^2 = -7`.

## Reference

* L. C. Washington, _Introduction to Cyclotomic Fields_, Chapter 2.
-/

public section

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R] {ζ : R}

/-- The powers $`1, \zeta, \ldots, \zeta^6` of a primitive seventh root of unity {lean}`ζ` sum to
zero. This is {name}`IsPrimitiveRoot.geom_sum_eq_zero` with the sum written out. -/
theorem geom_sum_eq_zero_of_seven (hζ : IsPrimitiveRoot ζ 7) :
    1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
  simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)

/-- *A primitive seventh root of unity gives a square root of $`-7`*: for the Gauss period
$`\zeta + \zeta^2 + \zeta^4`, $`(1 + 2 \cdot (\zeta + \zeta^2 + \zeta^4))^2 = -7`. -/
theorem one_add_two_mul_add_sq_add_pow_four_sq_of_seven (hζ : IsPrimitiveRoot ζ 7) :
    (1 + 2 * (ζ + ζ ^ 2 + ζ ^ 4)) ^ 2 = -7 := by
  linear_combination (4 * ζ ^ 2 - 4 * ζ + 8) * hζ.geom_sum_eq_zero_of_seven

end IsPrimitiveRoot
