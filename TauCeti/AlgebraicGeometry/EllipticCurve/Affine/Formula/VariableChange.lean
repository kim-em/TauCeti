/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine group-law formulae under a change of variables

An admissible change of variables {name}`WeierstrassCurve.VariableChange` $`C` over $`R` carries a
point $`(x, y)` of $`C \cdot W` to the point $`(u^2x + r, u^3y + u^2sx + t)` of $`W`. This file
records what that substitution does to each formula Mathlib's
{module}`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula` defines —
{name (full := WeierstrassCurve.Affine.negY)}`negY`,
{name (full := WeierstrassCurve.Affine.addX)}`addX`,
{name (full := WeierstrassCurve.Affine.negAddY)}`negAddY`,
{name (full := WeierstrassCurve.Affine.addY)}`addY` and
{name (full := WeierstrassCurve.Affine.slope)}`slope` — to the two partial derivatives
{name (full := WeierstrassCurve.Affine.polynomialX)}`polynomialX` and
{name (full := WeierstrassCurve.Affine.polynomialY)}`polynomialY`, and to the two predicates
{name (full := WeierstrassCurve.Affine.Equation)}`Equation` and
{name (full := WeierstrassCurve.Affine.Nonsingular)}`Nonsingular` that cut the curve out.

## Main statements

* {forward}`WeierstrassCurve.Affine.variableChange_negY`,
  {forward (full := WeierstrassCurve.Affine.variableChange_addX)}`variableChange_addX`,
  {forward (full := WeierstrassCurve.Affine.variableChange_negAddY)}`variableChange_negAddY` and
  {forward (full := WeierstrassCurve.Affine.variableChange_addY)}`variableChange_addY`: each formula
  transforms by an explicit power of $`u`, together with the shear and translation the change of
  variables applies to the coordinate concerned.
* {forward}`WeierstrassCurve.Affine.variableChange_evalEval_polynomialX` and
  {forward (full := WeierstrassCurve.Affine.variableChange_evalEval_polynomialY)}`variableChange_evalEval_polynomialY`:
  the two
  partial derivatives transform by the matrix
  $`\begin{pmatrix} u^4 & -su^3 \\ 0 & u^3 \end{pmatrix}` — the $`Y`-partial simply scales by
  $`u^3`, while the $`X`-partial scales by $`u^4` and is sheared by an $`s`-multiple of the
  $`Y`-partial. Invertibility of that matrix is what
  {forward (full := WeierstrassCurve.Affine.variableChange_nonsingular)}`variableChange_nonsingular`
  runs on.
* {forward}`WeierstrassCurve.Affine.variableChange_equation` and
  {forward (full := WeierstrassCurve.Affine.variableChange_nonsingular)}`variableChange_nonsingular`:
  $`(x, y)` lies on
  $`C \cdot W`, respectively is a smooth point of it, exactly when its image lies on $`W`. Both are
  {attr}`@[simp]`. These are what make the change of variables carry points to points.
* {forward}`WeierstrassCurve.Affine.baseChange_variableChange_equation`: the criterion of
  {forward (full := WeierstrassCurve.Affine.variableChange_equation)}`variableChange_equation` for a
  pair $`(x, y)` of elements of an $`R`-algebra. It is {attr}`@[simp]`.
* {forward}`WeierstrassCurve.Affine.variableChange_slope`: the slope of the chord or tangent scales
  by $`u` and translates by $`s`.
* {forward}`WeierstrassCurve.variableChange_translate_a₃`,
  {forward (full := WeierstrassCurve.variableChange_translate_a₄)}`variableChange_translate_a₄` and
  {forward (full := WeierstrassCurve.variableChange_translate_a₆)}`variableChange_translate_a₆`: the
  coefficients of the model translated to a point $`(x, y)`, namely, up to sign, the values there of
  the two partial derivatives and of the Weierstrass polynomial.

## Implementation notes

The file is in two halves, split exactly where division starts. Everything except the slope is a
polynomial identity in the coefficients and the unit $`u`, so it is stated over a commutative ring;
{forward (full := WeierstrassCurve.Affine.variableChange_slope)}`variableChange_slope` is a quotient
and needs a field.

Mathlib writes the coefficients of $`C \cdot W` with powers of $`u^{-1}`. The five private lemmas
{forward (full := WeierstrassCurve.Affine.u_mul_variableChange_a₁)}`u_mul_variableChange_a₁`,
{forward (full := WeierstrassCurve.Affine.u_pow_mul_variableChange_a₂)}`u_pow_mul_variableChange_a₂`,
{forward (full := WeierstrassCurve.Affine.u_pow_mul_variableChange_a₃)}`u_pow_mul_variableChange_a₃`,
{forward (full := WeierstrassCurve.Affine.u_pow_mul_variableChange_a₄)}`u_pow_mul_variableChange_a₄`
and
{forward (full := WeierstrassCurve.Affine.u_pow_mul_variableChange_a₆)}`u_pow_mul_variableChange_a₆`
clear those denominators once, as
$`u^i \cdot a_i(C \cdot W) = \ldots`, and every identity in the first half is then a
{tactic}`linear_combination` of them which treats $`a_i(C \cdot W)` as an atom and mentions no
inverse at all. Multiplying an inverse away where it appears is what needs a field; multiplying by
$`u` to cancel it does not.

The point-group isomorphism these identities are for is
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange")}`WeierstrassCurve.Affine.Point.equivVariableChange`,
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange`. The split
between the two files follows Mathlib's own: the formulae live in
{module}`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula` and the point type in
{module -checked}`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`, and nothing here mentions
{name (scope := "Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point")}`WeierstrassCurve.Affine.Point`.

Adapted from the FLT project
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean)
at commit
[bc2fe8ff7396](https://github.com/ImperialCollegeLondon/FLT/commit/bc2fe8ff7396469a16c2a6d51d6117f5825d93a0),
FLT PR #1088, Apache 2.0). That file's own header lists its authors as Michael Stoll and Claude.
Following this
repository's convention for adapted material, the upstream authorship is credited here rather than
in the copyright header. FLT states these identities over a field, as part of the file that builds
the point map; stating the polynomial ones over a commutative ring, and separating them from the
point map, is this repository's.
-/

public section

namespace WeierstrassCurve.Affine

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (C : VariableChange R)

/-! ### The polynomial identities

Throughout, the change of variables carries a point $`(x, y)` of $`C \cdot W` to the point
$`(u^2x + r, u^3y + u^2sx + t)` of $`W`. -/

-- Mathlib's `variableChange_aᵢ` state the coefficients of `C • W` with a factor of `u⁻¹ ^ i`.
-- These five clear that factor, and are the only place `u⁻¹` is mentioned in this half of the
-- file: every identity below is a `linear_combination` of them over `R`, with `(C • W).aᵢ` left
-- as an atom. They are `private` because the `variableChange_aᵢ` themselves are the public way to
-- ask what the coefficients are.
private lemma u_mul_variableChange_a₁ : (C.u : R) * (C • W).a₁ = W.a₁ + 2 * C.s := by
  simp only [variableChange_a₁, Units.mul_inv_cancel_left]

private lemma u_pow_mul_variableChange_a₂ :
    (C.u : R) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
  simp only [variableChange_a₂, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]

private lemma u_pow_mul_variableChange_a₃ :
    (C.u : R) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
  simp only [variableChange_a₃, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]

private lemma u_pow_mul_variableChange_a₄ :
    (C.u : R) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂
      - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
  simp only [variableChange_a₄, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]

private lemma u_pow_mul_variableChange_a₆ :
    (C.u : R) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3
      - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
  simp only [variableChange_a₆, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left]

/-- *{name}`negY` under the change of variables.* The negation of the {lean}`y`-coordinate scales by
$`u^3` and picks up the same shear and translation the change of variables applies to {lean}`y`. -/
lemma variableChange_negY (x y : R) :
    W.toAffine.negY ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.negY x y + (C.u : R) ^ 2 * C.s * x + C.t := by
  simp only [negY]
  linear_combination (C.u : R) ^ 2 * x * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₃ W C

/-- *{name}`addX` under the change of variables.* The $`x`-coordinate of a sum scales by $`u^2` and
translates by $`r`, the same law the change of variables applies to any $`x`. -/
lemma variableChange_addX (x₁ x₂ ℓ : R) :
    W.toAffine.addX ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp only [addX]
  linear_combination (-(C.u : R) * ℓ) * u_mul_variableChange_a₁ W C
    + u_pow_mul_variableChange_a₂ W C

/-- *{name}`negAddY` under the change of variables*, scaling by $`u^3` with the shear and
translation of the $`y`-coordinate. -/
lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.negAddY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [negAddY, variableChange_addX]
  ring

/-- *{name}`addY` under the change of variables*, scaling by $`u^3` with the shear and translation
of the $`y`-coordinate, plus the shear applied to {name}`addX`. -/
lemma variableChange_addY (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.addY ((C.u : R) ^ 2 * x₁ + C.r) ((C.u : R) ^ 2 * x₂ + C.r)
        ((C.u : R) ^ 3 * y₁ + (C.u : R) ^ 2 * C.s * x₁ + C.t) ((C.u : R) * ℓ + C.s)
      = (C.u : R) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : R) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

/-- A point $`(x, y)` lies on $`C \cdot W` if and only if $`(u^2x + r, u^3y + u^2sx + t)` lies on
{lean}`W`: the change of variables scales the Weierstrass polynomial by $`u^6`, and $`u` is a unit.
-/
@[simp] lemma variableChange_equation (x y : R) :
    W.toAffine.Equation ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  rw [equation_iff', equation_iff']
  refine (Eq.congr_left ?_).trans (C.u.isUnit.pow 6).mul_right_eq_zero
  linear_combination -(C.u : R) ^ 5 * x * y * u_mul_variableChange_a₁ W C
    + (C.u : R) ^ 4 * x ^ 2 * u_pow_mul_variableChange_a₂ W C
    - (C.u : R) ^ 3 * y * u_pow_mul_variableChange_a₃ W C
    + (C.u : R) ^ 2 * x * u_pow_mul_variableChange_a₄ W C + u_pow_mul_variableChange_a₆ W C

/-- A pair $`(x, y)` of elements of an {lean}`R`-algebra {lean}`A` satisfies the Weierstrass
equation of the base change of $`C \cdot W` to {lean}`A` if and only if
$`(u^2x + r, u^3y + u^2sx + t)` satisfies that of the base change of {lean}`W`, where $`u`, $`r`,
$`s` and $`t` are mapped to {lean}`A`. -/
@[simp] lemma baseChange_variableChange_equation {A : Type*} [CommRing A] [Algebra R A] (x y : A) :
    (W.baseChange A).toAffine.Equation (algebraMap R A C.u ^ 2 * x + algebraMap R A C.r)
        (algebraMap R A C.u ^ 3 * y + algebraMap R A C.u ^ 2 * algebraMap R A C.s * x
          + algebraMap R A C.t)
      ↔ ((C • W).baseChange A).toAffine.Equation x y := by
  -- the base change of `C • W` is that of `W` acted on by the image of `C` over `A`
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, ← map_variableChange,
    ← variableChange_equation]
  -- the components of the image of `C` over `A` are the images of `u`, `r`, `s` and `t`
  simp only [VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass, VariableChange.map_r,
    VariableChange.map_s, VariableChange.map_t]

/-- *{name}`polynomialY` under the change of variables*, scaling by $`u^3`. The $`Y`-partial
derivative of the Weierstrass polynomial, evaluated at the image point, is $`u^3` times the
corresponding derivative of $`C \cdot W` evaluated at the source point. This is the second row
$`(0, u^3)` of the matrix in {forward}`variableChange_nonsingular` below. -/
lemma variableChange_evalEval_polynomialY (x y : R) :
    W.toAffine.polynomialY.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y := by
  simp only [evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 2 * x) * u_mul_variableChange_a₁ W C
    - u_pow_mul_variableChange_a₃ W C

/-- *{name}`polynomialX` under the change of variables*, scaling by $`u^4` and picking up a shear.
The $`X`-partial derivative, evaluated at the image point, is $`u^4` times the corresponding
derivative of $`C \cdot W` at the source point, _minus_ $`s` times the $`u^3`-scaled $`Y`-partial
there. That extra shear term is the one asymmetry between the two derivative laws, and it makes this
the first row $`(u^4, -su^3)` of the matrix in {forward}`variableChange_nonsingular` below. -/
lemma variableChange_evalEval_polynomialX (x y : R) :
    W.toAffine.polynomialX.evalEval ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      = (C.u : R) ^ 4 * (C • W).toAffine.polynomialX.evalEval x y
        - C.s * ((C.u : R) ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  simp only [evalEval_polynomialX, evalEval_polynomialY]
  linear_combination (-(C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x) * u_mul_variableChange_a₁ W C
    + (2 * (C.u : R) ^ 2 * x) * u_pow_mul_variableChange_a₂ W C
    + C.s * u_pow_mul_variableChange_a₃ W C + u_pow_mul_variableChange_a₄ W C

/-- *Nonsingularity transfers across the change of variables.* The two partial derivatives transform
by the matrix $`\begin{pmatrix} u^4 & -su^3 \\ 0 & u^3 \end{pmatrix}` — the two lemmas just above —
which is invertible because $`u` is, so $`W_X \ne 0 \lor W_Y \ne 0` holds at the image exactly when
it holds at the source.

This is what lets the point map of
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange` avoid
{lean}`[W.IsElliptic]`: {name}`equation_iff_nonsingular` would supply nonsingularity from the
equation, but only for an elliptic curve, whereas carrying a point to a point needs no such
hypothesis. -/
@[simp] lemma variableChange_nonsingular (x y : R) :
    W.toAffine.Nonsingular ((C.u : R) ^ 2 * x + C.r)
        ((C.u : R) ^ 3 * y + (C.u : R) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Nonsingular x y := by
  rw [Nonsingular, Nonsingular, variableChange_equation, variableChange_evalEval_polynomialX,
    variableChange_evalEval_polynomialY, ← not_and_or, ← not_and_or,
    (C.u.isUnit.pow 3).mul_right_eq_zero]
  refine and_congr_right fun _ ↦ not_congr (and_congr_left fun hY ↦ ?_)
  rw [hY, mul_zero, mul_zero, sub_zero, (C.u.isUnit.pow 4).mul_right_eq_zero]

end CommRing

section Field

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

/-! ### The slope

The slope of the chord or tangent is a quotient, so this is the first statement that needs to
divide, and the only one here that asks for a field. -/

/-- *The tangent case of {forward}`variableChange_slope`*: at a single point that is not its own
negation, the tangent slope scales by $`u` and translates by $`s`. The curve equations are not
needed — they are what {forward}`variableChange_slope` uses to reach this case. -/
private lemma variableChange_slope_of_Y_ne [DecidableEq F] {x y : F}
    (hy : y ≠ (C • W).toAffine.negY x y) :
    W.toAffine.slope ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) * (C • W).toAffine.slope x x y y + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦy : (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
      ≠ W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
    rw [variableChange_negY]
    exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
  have hY : (C • W).toAffine.polynomialY.evalEval x y ≠ 0 :=
    mt evalEval_polynomialY_eq_zero_iff.1 hy
  rw [slope_of_Y_ne_eq_evalEval rfl hΦy, slope_of_Y_ne_eq_evalEval rfl hy,
    variableChange_evalEval_polynomialX, variableChange_evalEval_polynomialY]
  field

/-- *The chord case of {forward}`variableChange_slope`*: through two points with distinct
$`x`-coordinates, which stay distinct after the change of variables because $`u` is a unit. The
curve equations are not needed here either. -/
private lemma variableChange_slope_of_X_ne [DecidableEq F] {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
    simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
  rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
  have h1 := sub_ne_zero.mpr hΦx
  have h2 := sub_ne_zero.mpr hx
  field

/-- *The slope under the change of variables*, scaling by $`u` and translating by $`s` — the law the
change of variables applies to a slope, as $`y` scales by $`u^3` and $`x` by $`u^2`. Stated for two
points of $`C \cdot W` on the curve, excluding the degenerate case
$`x_1 = x_2 \land y_1 = \operatorname{negY}(x_2, y_2)` — where the two points are inverse to one
another and the chord through them is vertical. -/
lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    exact variableChange_slope_of_Y_ne W C hy
  · exact variableChange_slope_of_X_ne W C hx

end Field

end WeierstrassCurve.Affine

/-! ### Translating a point to the origin

The translation $`x \mapsto x + x_0`, $`y \mapsto y + y_0` carries a solution $`(x_0, y_0)` to the
origin. The translated model's $`a_3`, $`a_4` and $`a_6` are, up to sign, the values at
$`(x_0, y_0)` of the two partial derivatives and of the Weierstrass polynomial. -/

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

section Translate

variable (W : WeierstrassCurve R) (x y : R)

/-- *{name}`a₃` of the model translated to $`(x, y)`* is the value there of the $`Y`-partial
derivative of the Weierstrass polynomial. -/
theorem variableChange_translate_a₃ :
    (VariableChange.mk 1 x 0 y • W).a₃ = W.toAffine.polynomialY.evalEval x y := by
  simp only [variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialY]
  ring

/-- *{name}`a₄` of the model translated to $`(x, y)`* is minus the value there of the $`X`-partial
derivative of the Weierstrass polynomial. -/
theorem variableChange_translate_a₄ :
    (VariableChange.mk 1 x 0 y • W).a₄ = -W.toAffine.polynomialX.evalEval x y := by
  simp only [variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomialX]
  ring

/-- *{name}`a₆` of the model translated to $`(x, y)`* is minus the value there of the Weierstrass
polynomial, so it vanishes exactly when $`(x, y)` satisfies the Weierstrass equation. -/
theorem variableChange_translate_a₆ :
    (VariableChange.mk 1 x 0 y • W).a₆ = -W.toAffine.polynomial.evalEval x y := by
  simp only [variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul,
    Affine.evalEval_polynomial]
  ring

end Translate

end WeierstrassCurve

end
