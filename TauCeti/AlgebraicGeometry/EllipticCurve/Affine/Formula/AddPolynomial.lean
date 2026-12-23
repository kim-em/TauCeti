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
# The addition polynomial of a line

For a Weierstrass curve $`W` and a line $`y = \mathcal{l} x + \nu` through $`(x_1, y_1)`, Mathlib's
addition polynomial $`\operatorname{addPolynomial}_W(x_1, y_1, \mathcal{l})`
({name}`WeierstrassCurve.Affine.addPolynomial`) is the Weierstrass polynomial restricted to the
line, $`W(X, \mathcal{l} X + \nu)`. This file records that substitution in terms of the line's
intercept, and the coefficients it forces when it factors as $`-(X - x_1) (X - x_2) (X - x_3)`. Over
a field, it also records that the line through two points with Mathlib's slope passes through both
of them.

## Main results

* {forward}`WeierstrassCurve.Affine.addPolynomial_eq_eval`: if $`y_1 = \mathcal{l} x_1 + \nu`, then
  $`\operatorname{addPolynomial}_W(x_1, y_1, \mathcal{l}) = W(X, \mathcal{l} X + \nu)`.
* {forward}`WeierstrassCurve.Affine.coeffs_of_addPolynomial_eq`: a factorisation
  $`\operatorname{addPolynomial}_W(x_1, y_1, \mathcal{l}) = -(X - x_1) (X - x_2) (X - x_3)`
  determines $`x_1 + x_2 + x_3`, $`x_1 x_2 + x_1 x_3 + x_2 x_3` and $`x_1 x_2 x_3` from
  $`\mathcal{l}`, $`x_1`, $`y_1` and the coefficients of $`W`.
* {forward}`WeierstrassCurve.Affine.Y_eq_slope_mul_add`: the line through $`(x_1, y_1)` with slope
  $`\operatorname{slope}_W(x_1, x_2, y_1, y_2)` ({name}`WeierstrassCurve.Affine.slope`) passes
  through $`(x_2, y_2)`.
-/

public section

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : Affine R} {x₁ x₂ x₃ y₁ ℓ ν : R}

/-- Substituting the line $`y = \mathcal{l} x + \nu` through $`(x_1, y_1)` into the Weierstrass
polynomial gives the addition polynomial of $`(x_1, y_1)` with slope {lean}`ℓ`. -/
theorem addPolynomial_eq_eval (hy₁ : y₁ = ℓ * x₁ + ν) :
    W.addPolynomial x₁ y₁ ℓ = W.polynomial.eval (C ℓ * X + C ν) := by
  rw [addPolynomial, linePolynomial, hy₁, C_add, C_mul]
  congr 1
  ring

/-- Comparing the coefficients of $`X^2`, {name}`X` and $`1` in a factorisation of the addition
polynomial. -/
theorem coeffs_of_addPolynomial_eq
    (h : W.addPolynomial x₁ y₁ ℓ = -((X - C x₁) * (X - C x₂) * (X - C x₃))) :
    ℓ ^ 2 + W.a₁ * ℓ - W.a₂ = x₁ + x₂ + x₃ ∧
      2 * x₁ * ℓ ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + (-W.a₁ * y₁ + W.a₄) =
        x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ∧
      x₁ ^ 2 * ℓ ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ + (y₁ ^ 2 + W.a₃ * y₁ - W.a₆) =
        x₁ * x₂ * x₃ := by
  rw [addPolynomial_eq, Cubic.prod_X_sub_C_eq, neg_inj] at h
  have h' := (Cubic.toPoly_injective _ _).1 h
  exact ⟨by linear_combination -congrArg Cubic.b h', congrArg Cubic.c h',
    by linear_combination -congrArg Cubic.d h'⟩

section Field

variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {x₁ x₂ y₁ y₂ : F}

/-- The line through $`(x_1, y_1)` with slope {lean}`W.slope x₁ x₂ y₁ y₂` passes through
$`(x_2, y_2)`, for two points of {lean}`W` that are not negatives of each other. When the points
coincide, this is the tangent line. -/
theorem Y_eq_slope_mul_add (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    y₂ = W.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - W.slope x₁ x₂ y₁ y₂ * x₁) := by
  by_cases hx : x₁ = x₂
  · rw [← Y_eq_of_Y_ne h₁ h₂ hx fun hy ↦ hxy ⟨hx, hy⟩, hx]
    ring
  · rw [slope_of_X_ne hx]
    field_simp [sub_ne_zero.2 hx]
    ring

end Field

end WeierstrassCurve.Affine
