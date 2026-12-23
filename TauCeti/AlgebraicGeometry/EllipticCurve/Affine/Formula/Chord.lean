/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import scripts.DocRoles

set_option doc.verso true

/-!
# Chord identities on a Weierstrass curve

For two points $`(x_1, y_1)` and $`(x_2, y_2)` on a Weierstrass curve $`W` over a commutative ring,
subtracting the two equations of $`W` factors $`y_1 - y_2` against $`x_1 - x_2`. This file records
the resulting identity in two forms, which differ by swapping the two points: the second factor of
$`y_1 - y_2` is $`y_1 + y_2 + a_1 x_1 + a_3` in one and
$`y_1 - \operatorname{negY}(x_2, y_2) = y_1 + y_2 + a_1(x_2) + a_3` in the other. They say how fast
$`y_1 - y_2` vanishes as $`x_1 - x_2` does, which is what the slope of the chord through the two
points measures.

## Main results

* {forward}`WeierstrassCurve.Affine.Y_sub_Y_mul_Y_add_Y_eq`:
  $`(y_1 - y_2) (y_1 + y_2 + a_1 x_1 + a_3) = (x_1 - x_2) (x_1^2 + x_1 x_2 + x_2^2 + a_2 (x_1 + x_2) + a_4 - a_1 y_2)`.
* {forward}`WeierstrassCurve.Affine.Y_sub_Y_mul_Y_sub_negY_eq`:
  $`(y_1 - y_2)(y_1 - \operatorname{negY}(x_2, y_2)) = (x_1 - x_2)(x_1^2 + x_1(x_2) + x_2^2 + a_2(x_1 + x_2) + a_4 - a_1(y_1))`,
  whose $`x_1 = x_2` case over a field is Mathlib's
  {name (full := WeierstrassCurve.Affine.Y_eq_of_X_eq)}`Y_eq_of_X_eq`: the two points over $`x_2`
  are $`(x_2, y_2)` and its negative.
-/

public section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W : Affine R} {x₁ y₁ x₂ y₂ : R}

/-- The chord identity for two points $`(x_1, y_1)` and $`(x_2, y_2)` on {lean}`W`, with second
factor $`y_1 + y_2 + a_1 x_1 + a_3`. -/
theorem Y_sub_Y_mul_Y_add_Y_eq (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂) := by
  rw [equation_iff] at h₁ h₂
  linear_combination h₁ - h₂

/-- The chord identity with second factor $`y_1 - \operatorname{negY}(x_2, y_2)`: this is
{name}`Y_sub_Y_mul_Y_add_Y_eq` with the two points swapped. Over a field, its case $`x_1 = x_2` says
that the only points over {lean}`x₂` are $`(x_2, y_2)` and $`-(x_2, y_2)`. -/
theorem Y_sub_Y_mul_Y_sub_negY_eq (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    (y₁ - y₂) * (y₁ - W.negY x₂ y₂) =
      (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) := by
  rw [negY]
  linear_combination -Y_sub_Y_mul_Y_add_Y_eq h₂ h₁

end WeierstrassCurve.Affine
