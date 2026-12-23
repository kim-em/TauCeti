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
# Points of order two on the Weierstrass equation

Let $`W` be a Weierstrass curve over a field $`F`, and let $`T = (e, t)` be a solution of the
Weierstrass equation at which $`\psi_2(e, t) = 2t + a_1e + a_3` vanishes, so that $`T` is its own
negative. Write

$`c_T = -W_X(e, t) = 3e^2 + 2a_2e + a_4 - a_1t`

for the value at $`T` of minus the partial derivative of the Weierstrass polynomial in $`X`. It is
nonzero when $`T` is nonsingular, since the other partial derivative $`\psi_2(e, t)` vanishes; when
the equation is $`y^2 = (x - e)(x - e')(x - e'')`, it is $`(e - e')(e - e'')`.

This file records the facts about such solutions that do not involve the group law, valid in every
characteristic. At every pair $`(x, y)` the $`y`-coordinates of the point and of its negative differ
by $`\psi_2(x, y)`, so $`\psi_2` vanishes exactly at the points that are their own negatives.
Moreover $`(e, t)` is the only solution over $`e`, and two of them $`T = (e, t)` and
$`T_0 = (e_0, t_0)` with $`e_0 \ne e` have $`c_T + c_{T_0} = (e - e_0)^2`. The identity for
$`y - \operatorname{negY}(x, y)` and the characterization of $`\psi_2 = 0` hold over any commutative
ring, the injectivity of $`y \mapsto y - \operatorname{negY}(x, y)` holds whenever $`2` is
left-regular, uniqueness over $`e` holds over any reduced commutative ring, and the identity for
$`c_T + c_{T_0}` holds over any commutative ring without zero divisors. The formulas for translation
by a point of order two are in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion`.

## Main results

* {forward}`WeierstrassCurve.Affine.sub_negY`: $`y - \operatorname{negY}(x, y) = \psi_2(x, y)`.
* {forward}`WeierstrassCurve.Affine.evalEval_polynomialY_eq_zero_iff`: $`\psi_2(x, y) = 0` exactly
  when $`y = \operatorname{negY}(x, y)`.
* {forward}`WeierstrassCurve.Affine.sub_negY_injective`: when $`2` is left-regular,
  $`y \mapsto y - \operatorname{negY}(x, y)` is injective.
* {forward}`WeierstrassCurve.Affine.Y_eq_of_evalEval_polynomialY_eq_zero`: if $`\psi_2(e, t) = 0`,
  the only solution over $`e` is $`(e, t)`.
* {forward}`WeierstrassCurve.Affine.evalEval_polynomialX_add_evalEval_polynomialX`: for two distinct
  points of order two, $`c_T + c_{T_0} = (e - e_0)^2`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.1.4.
-/

public section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- *The {lean}`y`-coordinates of a point and of its negative differ by $`\psi_2`*:
$`y - \operatorname{negY}(x, y) = \psi_2(x, y)`. -/
theorem sub_negY (W : Affine R) (x y : R) : y - W.negY x y = W.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY, negY]
  ring

variable {W : Affine R} {e t x y : R}

/-- *$`\psi_2` vanishes exactly at the points that are their own negatives*:
$`\psi_2(x, y) = 0 \leftrightarrow y = \operatorname{negY}(x, y)`. -/
theorem evalEval_polynomialY_eq_zero_iff : W.polynomialY.evalEval x y = 0 ↔ y = W.negY x y := by
  rw [← W.sub_negY, sub_eq_zero]

/-- *The vertical gap determines the $`y`-coordinate*: when $`2` is left-regular,
{lean}`fun y : R ↦ y - W.negY x y` is injective, since it is $`y \mapsto 2y + a_1x + a_3`. -/
theorem sub_negY_injective (h2 : IsLeftRegular (2 : R)) (x : R) :
    Function.Injective fun y ↦ y - W.negY x y := by
  intro y₁ y₂ h
  simp only [negY] at h
  exact h2 (by linear_combination h)

/-- *The only point over a point of order two is itself*: if $`\psi_2(e, t) = 0` and $`(e, t_0)`
lies on the curve, then $`t_0 = t`. -/
theorem Y_eq_of_evalEval_polynomialY_eq_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) {t₀ : R} (hT₀ : W.Equation e t₀) : t₀ = t := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ
  refine sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := 2) ?_)
  linear_combination hT₀ - hT - (t₀ - t) * hψ

/-- *A point with $`\psi_2 \ne 0` does not lie over a point of order two*: if $`\psi_2(e, t) = 0`
and $`\psi_2(x, y) \ne 0`, then $`x \ne e`, since the only point over {lean}`e` is $`(e, t)`. -/
theorem X_ne_of_evalEval_polynomialY_ne_zero [IsReduced R] (hT : W.Equation e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Equation x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) : x ≠ e := by
  rintro rfl
  obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT hψ h
  exact hy hψ

/-- *Two distinct points of order two*: if $`(e, t)` and $`(e_0, t_0)` both have $`\psi_2 = 0` and
$`e_0 \ne e`, then $`W_X(e, t) + W_X(e_0, t_0) = -(e - e_0)^2`, that is
$`c_T + c_{T_0} = (e - e_0)^2`. When the equation is $`y^2 = (x - e)(x - e_0)(x - e'')`, this is
$`(e - e_0)(e - e'') + (e_0 - e)(e_0 - e'') = (e - e_0)^2`. -/
theorem evalEval_polynomialX_add_evalEval_polynomialX [NoZeroDivisors R] {e₀ t₀ : R}
    (hT : W.Equation e t) (hψ : W.polynomialY.evalEval e t = 0) (hT₀ : W.Equation e₀ t₀)
    (hψ₀ : W.polynomialY.evalEval e₀ t₀ = 0) (he : e₀ ≠ e) :
    W.polynomialX.evalEval e t + W.polynomialX.evalEval e₀ t₀ = -(e - e₀) ^ 2 := by
  rw [equation_iff] at hT hT₀
  rw [evalEval_polynomialY] at hψ hψ₀
  rw [evalEval_polynomialX, evalEval_polynomialX]
  apply mul_left_cancel₀ (sub_ne_zero.2 he)
  linear_combination 2 * hT₀ - 2 * hT - (t₀ - t) * hψ - (t₀ - t) * hψ₀

end WeierstrassCurve.Affine
