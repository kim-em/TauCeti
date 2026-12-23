/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.GammaOneThreeForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The point of order three on $`Y^2 + a_1XY + a_3Y = X^3`

On the curve $`Y^2 + a_1XY + a_3Y = X^3` ({name}`WeierstrassCurve.gammaOneThreeForm` applied to
$`a_1` and $`a_3`) the point $`(0, 0)` is nonsingular as soon as $`a_3 \ne 0`, since the partial
derivative in $`Y` there is $`a_3`. Its tangent line is $`Y = 0`, which meets the curve only at
$`(0, 0)`, so $`(0, 0)` is a flex: over a field, $`2 \cdot (0, 0) = (0, -a_3) = -(0, 0)` and
$`(0, 0)` has exact order $`3`. This holds in every characteristic, whether or not the curve is
elliptic.

For example $`Y^2 + Y = X^3` ($`a_1 = 0`, $`a_3 = 1`, of discriminant $`-27`) is an elliptic curve
over $`\mathbb{Q}` with the rational point $`(0, 0)` of order $`3`.

## Main results

* {forward}`WeierstrassCurve.nonsingular_gammaOneThreeForm_zero`: $`(0, 0)` is a nonsingular point
  of $`Y^2 + a_1XY + a_3Y = X^3` when $`a_3 \ne 0`.
* {forward}`WeierstrassCurve.addOrderOf_gammaOneThreeForm_zero`: $`(0, 0)` has order $`3`, by the
  division-polynomial criterion {name}`WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], §III.2 (the chord
  and tangent group law).
-/

public section

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R] (a₁ : R) {a₃ : R}

/-- The point $`(0, 0)` lies on $`Y^2 + a_1XY + a_3Y = X^3`. -/
theorem equation_gammaOneThreeForm_zero (a₃ : R) :
    (gammaOneThreeForm a₁ a₃).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (gammaOneThreeForm_a₆ a₁ a₃)

/-- The point $`(0, 0)` of $`Y^2 + a_1XY + a_3Y = X^3` is nonsingular when $`a_3 \ne 0`. -/
theorem nonsingular_gammaOneThreeForm_zero (ha₃ : a₃ ≠ 0) :
    (gammaOneThreeForm a₁ a₃).toAffine.Nonsingular 0 0 :=
  Affine.nonsingular_zero.mpr ⟨gammaOneThreeForm_a₆ a₁ a₃, .inl (by simpa using ha₃)⟩

end CommRing

section Field

variable {F : Type*} [Field F] [DecidableEq F] (a₁ : F) {a₃ : F} (ha₃ : a₃ ≠ 0)

/-- On $`Y^2 + a_1XY + a_3Y = X^3` with $`a_3 \ne 0`, the point $`(0, 0)` has order $`3`: the third
division polynomial {name}`Ψ₃` vanishes at $`x = 0`, since its constant term {name}`b₈` is zero on
this form. -/
@[simp]
theorem addOrderOf_gammaOneThreeForm_zero :
    addOrderOf (Affine.Point.some _ _ (nonsingular_gammaOneThreeForm_zero a₁ ha₃)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine addOrderOf_eq_prime ((eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ _).mp ?_)
    (Affine.Point.some_ne_zero _)
  simp [Ψ₃, b₈]

end Field

end WeierstrassCurve
