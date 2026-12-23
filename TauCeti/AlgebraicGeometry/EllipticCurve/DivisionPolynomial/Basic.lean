/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
import scripts.DocRoles

set_option doc.verso true

/-!
# Identities among the division polynomials

Two identities the Nagell–Lutz route needs and Mathlib lacks — one univariate, one bivariate — and
the consumer the univariate one exists for, followed by three evaluations of $`\Psi_3` that reduce a
Weierstrass curve to Tate normal form, Mathlib's projective doubling formula
{name (full := WeierstrassCurve.Projective.dblXYZ)}`dblXYZ` at $`[x : y : 1]` written through
$`\psi_2` and $`\Psi_3`, and the transformation of {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` and
$`\Psi_3` under a change of variables.

Mathlib gives the univariate polynomials $`\Phi_n` in two registers.
{name (full := WeierstrassCurve.Φ_three)}`Φ_three` and
{name (full := WeierstrassCurve.Φ_four)}`Φ_four` are stated through the division polynomials
$`\Psi_3`, {name (full := WeierstrassCurve.preΨ₄)}`preΨ₄` and
{name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq`; {name (full := WeierstrassCurve.Φ_two)}`Φ_two` is
stated through the $`b`-invariants, as $`X^4 - C(b_4) \cdot X^2 - C(2 \cdot b_6) \cdot X - C(b_8)`.
This file supplies the $`n = 2` member of the first register, which Mathlib does not have, together
with the one evaluation identity that the same Nagell–Lutz route needs and Mathlib likewise lacks:
what $`\psi_2` reduces to on a curve in characteristic-≠-2 normal form.

## Main results

* {forward}`WeierstrassCurve.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃`:
  $`\Phi_2 = X \cdot \Psi_2\mathrm{Sq} - \Psi_3`.
* {forward}`WeierstrassCurve.eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff`: its consumer — the factorisation
  $`\Psi_3(x) = (x - x') \cdot \Psi_2\mathrm{Sq}(x)` holds exactly when the cleared doubling
  relation $`x' \cdot \Psi\mathrm{Sq}_2(x) = \Phi_2(x)` does.
* {forward}`WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF`: $`\psi_2(x, y) = 2y` whenever
  $`a_1 = a_3 = 0`. The two-division polynomial is $`2y + a_1x + a_3`, so Mathlib's
  {name (full := WeierstrassCurve.IsCharNeTwoNF)}`IsCharNeTwoNF` collapses it.
* {forward}`WeierstrassCurve.Ψ₂Sq_of_isCharNeTwoNF` and
  {forward}`WeierstrassCurve.eval_Ψ₂Sq_of_isCharNeTwoNF`:
  $`\Psi_2\mathrm{Sq} = 4 (X^3 + a_2X^2 + a_4X + a_6)` whenever $`a_1 = a_3 = 0`.
* {forward}`WeierstrassCurve.eval_Ψ₃`: $`\Psi_3(x) = 3x^4 + b_2x^3 + 3b_4x^2 + 3b_6x + b_8`, the
  value of $`\Psi_3` at a point through the $`b`-invariants.
* {forward}`WeierstrassCurve.variableChange_b₈_eq_eval_Ψ₃`: after a change of variables $`C`, the
  invariant $`b_8` is $`u^{-8} \Psi_3(r)`.
* {forward}`WeierstrassCurve.a₂_mul_ψ₂_sq_eq_eval_Ψ₃`: if $`(x, y)` lies on $`W` and
  $`s\psi_2 = a_4 + 2a_2x - a_1y + 3x^2`, where $`\psi_2 = 2y + a_1x + a_3`, then
  $`(a_2 - sa_1 + 3x - s^2) \psi_2^2 = \Psi_3(x)`. The factor $`a_2 - sa_1 + 3x - s^2` is the
  coefficient $`a_2` of $`W` after the change of variables $`(1, x, s, y)`.
* {forward}`WeierstrassCurve.Projective.dblXYZ_some`: the cleared form of the same computation in
  projective coordinates. If $`(x, y)` lies on $`W`, Mathlib's doubling formula at $`[x : y : 1]` is
  $`\psi_2^3 \cdot [x : -y - a_1x - a_3 : 1] - \Psi_3(x) \cdot [\psi_2 : W_X - a_1\psi_2 : 0]`,
  where $`W_X` is the partial derivative of the Weierstrass equation in $`x`. So, when $`\psi_2` is
  a unit, twice $`(x, y)` is $`-(x, y)` exactly when $`\Psi_3(x) = 0`.
* {forward}`WeierstrassCurve.eval_variableChange_Ψ₂Sq`: after a change of variables $`C`, the
  polynomial {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` becomes
  $`u^{-6} \Psi_2\mathrm{Sq}(u^2x + r)`.
* {forward}`WeierstrassCurve.eval_variableChange_Ψ₃`: after a change of variables $`C`, the
  polynomial $`\Psi_3` becomes $`u^{-8} \Psi_3(u^2x + r)`.
* {forward}`WeierstrassCurve.eval_baseChange_Ψ₂Sq`: the value of
  {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` at the image of $`x` under base change is the image
  of $`\Psi_2\mathrm{Sq}(x)`.

Everything here holds over an arbitrary commutative ring, with no ellipticity and no division. Of
the first three, the first has no hypothesis at all; the second is an equivalence of equations
between ring elements; the third's hypothesis is Mathlib's
{name (full := WeierstrassCurve.IsCharNeTwoNF)}`IsCharNeTwoNF` instance, which is a condition on the
curve's coefficients rather than on a point. The first two are statements about univariate
polynomials and mention no point at all; the third evaluates the bivariate $`\psi_2`, but at an
arbitrary $`(x, y)` — it does not ask that the pair lie on the curve.

The next three evaluate $`\Psi_3` and $`\psi_2` at a point and are what reduces a Weierstrass curve
to Tate normal form ({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm`):
once the point is moved to $`(0, 0)` with horizontal tangent, $`b_8 = a_2a_3^2`, so the
normalisation $`a_2 = a_3` is read off $`\Psi_3`. Of these three, only
{forward (full := WeierstrassCurve.a₂_mul_ψ₂_sq_eq_eval_Ψ₃)}`a₂_mul_ψ₂_sq_eq_eval_Ψ₃` asks that the
point lie on the curve.

{forward (full := WeierstrassCurve.Projective.dblXYZ_some)}`Projective.dblXYZ_some` is not part of
that route. It is the projective doubling formula at an affine point of the curve, and it is what
identifies the sections of the projective model killed by $`3` over an arbitrary base ring
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy.ThreeTorsion`).

The change-of-variables formula for {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` is what the real
period of a Weierstrass curve over $`\mathbb{R}`, an integral of $`\Psi_2\mathrm{Sq}(x)^{-1/2}`,
needs in order to scale by $`|u|` under a change of variables
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic`). The one for $`\Psi_3`
transports the condition that a point has order $`3` along a change of variables
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm`). The base-change
evaluation of {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` computes, over the base, its value at a
coordinate defined there
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant`,
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint`).

Declarations here are stated in the root {name}`WeierstrassCurve` namespace, not under TauCeti,
because they extend Mathlib's own division-polynomial API and mention nothing of this repository's,
so that dot notation such as {forward}`WeierstrassCurve.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃` applied to a
curve $`W` elaborates.

## Use in Nagell–Lutz

The discriminant half of the Nagell–Lutz theorem is its $`\kappa^2 \mid 4\Delta` form,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant")}`WeierstrassCurve.evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ`
in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant`.
The $`\Phi 2` identity is the step that turns the doubling formula for the $`x`-coordinate into the
factorisation $`\Psi_3(x) = (x - x') \cdot \Psi_2\mathrm{Sq}(x)` that argument runs on, and
{forward (full := WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF)}`evalEval_ψ₂_of_isCharNeTwoNF` is
what turns $`\psi_2` into $`2y` once the model is short
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz`). The
rest of that route is the point-level doubling formula in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent` and the
integrality theorem
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz")}`WeierstrassCurve.isInteger_or_order_two_of_torsion`.
Nothing in this file assumes them: every declaration here is an identity among polynomials, their
evaluations, or Mathlib's projective formulas.

## Provenance

The $`\Phi 2` identity and the factorisation of $`\Psi_3` are ported from AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb], from its
[projects/NagellLutz](https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba7652/projects/NagellLutz).
The other declarations of this file are not from that source.

The $`\Phi 2` identity is *unnamed* in the source. It appears only as the inner {tactic}`show` of
the {name (full := Polynomial.eval)}`eval`-level wrapper Phi2\_eval\_eq, in two files and with
byte-identical proofs: [LutzNagell/LutzNagellTheorem/PIDMain.lean:305][PIDMain-305] and
[LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean:89][GeneralDiscriminant-89]. Naming it at
polynomial level is the adaptation; the proof follows the source's.

The factorisation is also unnamed there: it is the anonymous
{tactic}`have hPsi3_eq : eval x Ψ₃ = (x - x') * eval x Ψ₂Sq := by linarith` inside
kappa\_sq\_dvd\_four\_Psi3 ([GeneralDiscriminant.lean:153][GeneralDiscriminant-153]), stated over
$`\mathbb{Q}` after both {name (full := Polynomial.eval)}`eval`-level wrappers have fired.
[PIDMain.lean:390][PIDMain-390] carries a variant of the same step with $`\kappa_0^2` already
substituted for $`\Psi_2\mathrm{Sq}(x)`. Here it is stated over any commutative ring, since nothing
in it needs a field, and as an equivalence with the doubling relation rather than reconstructing
that relation.

The source's two {name (full := Polynomial.eval)}`eval`-level wrappers themselves are deliberately
not ported. Phi2\_eval\_eq is the $`\Phi 2` identity followed by {name}`Polynomial.eval_sub`,
{name}`Polynomial.eval_mul`, {name}`Polynomial.eval_X`, and PsiSq\_two\_eval\_eq is Mathlib's
{name (full := WeierstrassCurve.ΨSq_two)}`ΨSq_two` under {name (full := Polynomial.eval)}`eval`;
neither earns a declaration once the polynomial identity has one.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[PIDMain-305]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L305
[GeneralDiscriminant-89]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean#L89
[GeneralDiscriminant-153]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean#L153
[PIDMain-390]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L390
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- *$`\Phi 2` through the division polynomials*: $`\Phi_2 = X \cdot \Psi_2\mathrm{Sq} - \Psi_3`.

The index-$`2` companion to Mathlib's {name}`Φ_three` and {name}`Φ_four`, which are stated in the
division polynomials where {name}`Φ_two` is stated in the $`b`-invariants. It is the shape the
$`x`-coordinate of a doubled point is read in, that coordinate being $`\Phi_2 / \Psi\mathrm{Sq}_2`.
-/
theorem Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃ : W.Φ 2 = X * W.Ψ₂Sq - W.Ψ₃ := by
  -- `Φ n = X * ΨSq n - preΨ (n + 1) * preΨ (n - 1) * (if Even n then 1 else Ψ₂Sq)`; at `n = 2` the
  -- three division polynomials involved are `ΨSq 2 = Ψ₂Sq`, `preΨ 3 = Ψ₃` and `preΨ 1 = 1`.
  rw [WeierstrassCurve.Φ, ΨSq_two]
  simp only [Int.reduceAdd, preΨ_three, Int.reduceSub, preΨ_one, mul_one, even_two, ↓reduceIte]

/-- *{name}`Ψ₃` factorises through the doubling formula*:
$`\Psi_3(x) = (x - x') \cdot \Psi_2\mathrm{Sq}(x)` if and only if {lean}`x'` and {lean}`x` satisfy
the {lean}`x`-coordinate doubling relation in its cleared form
$`x' \cdot \Psi\mathrm{Sq}_2(x) = \Phi_2(x)`.

The doubling relation is an equation between ring elements rather than the quotient
$`x' = \Phi_2(x) / \Psi\mathrm{Sq}_2(x)`, so this holds over an arbitrary commutative ring, with no
division and no hypothesis that $`\Psi\mathrm{Sq}_2(x)` is a non-zero-divisor. -/
theorem eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff {x x' : R} :
    (W.Ψ₃).eval x = (x - x') * (W.Ψ₂Sq).eval x ↔ x' * (W.ΨSq 2).eval x = (W.Φ 2).eval x := by
  rw [ΨSq_two, W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, eval_sub, eval_mul, eval_X]
  constructor <;> intro h <;> linear_combination h

/-- *In characteristic-≠-2 normal form, {name}`ψ₂` is $`2y`.* The two-division polynomial is
$`2y + a_1x + a_3`, so $`a_1 = a_3 = 0` collapses it — and that collapse is what turns the long
model's order-two exception into the classical $`y = 0`.

No $`a_2 = 0` is needed, so this applies to every model $`y^2 = x^3 + a_2x^2 + a_4x + a_6`; short
models are covered through Mathlib's {name}`isCharNeTwoNF_of_isShortNF`. -/
@[simp] lemma evalEval_ψ₂_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : R) :
    W.ψ₂.evalEval x y = 2 * y := by
  simp [WeierstrassCurve.ψ₂, Affine.polynomialY, evalEval]

/-- *In characteristic-≠-2 normal form, {name}`Ψ₂Sq` is four times the cubic*:
$`\Psi_2\mathrm{Sq} = 4 (X^3 + a_2X^2 + a_4X + a_6)` whenever $`a_1 = a_3 = 0`, since then
$`b_2 = 4a_2`, $`b_4 = 2a_4` and $`b_6 = 4a_6`. -/
theorem Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] :
    W.Ψ₂Sq = C 4 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [Ψ₂Sq, b₂_of_isCharNeTwoNF, b₄_of_isCharNeTwoNF, b₆_of_isCharNeTwoNF]
  simp only [map_mul, map_ofNat]
  ring

/-- $`\Psi_2\mathrm{Sq}(x) = 4 (x^3 + a_2x^2 + a_4x + a_6)` for a model in characteristic-≠-2 normal
form. -/
@[simp] theorem eval_Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x : R) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp [W.Ψ₂Sq_of_isCharNeTwoNF]

/-- The $`3`-division polynomial $`\Psi_3 = 3X^4 + b_2X^3 + 3b_4X^2 + 3b_6X + b_8` at a point. -/
theorem eval_Ψ₃ (x : R) :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp [Ψ₃]

/-- After a change of variables {name}`C`, the invariant {name}`b₈` is $`u^{-8} \Psi_3(r)`. -/
theorem variableChange_b₈_eq_eval_Ψ₃ (C : VariableChange R) :
    (C • W).b₈ = C.u⁻¹ ^ 8 * W.Ψ₃.eval C.r := by
  rw [variableChange_b₈, eval_Ψ₃]
  ring

/-- If $`(x, y)` lies on {lean}`W` and $`s\psi_2 = a_4 + 2a_2x - a_1y + 3x^2`, where
$`\psi_2 = 2y + a_1x + a_3`, then $`(a_2 - sa_1 + 3x - s^2) \psi_2^2 = \Psi_3(x)`. The factor
$`a_2 - sa_1 + 3x - s^2` is the coefficient {name}`a₂` of {lean}`W` after the change of variables
$`(u, r, s, t) = (1, x, s, y)`, and the hypothesis on {lean}`s` says that this change of variables
makes {name}`a₄` vanish. -/
theorem a₂_mul_ψ₂_sq_eq_eval_Ψ₃ {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y)
    {s : R} (hs : s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) :
    (W.a₂ - s * W.a₁ + 3 * x - s ^ 2) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.Ψ₃.eval x := by
  rw [Affine.equation_iff] at h
  rw [eval_Ψ₃, b₂, b₄, b₆, b₈]
  linear_combination (-W.a₁ * (2 * y + W.a₁ * x + W.a₃) - (s * (2 * y + W.a₁ * x + W.a₃) +
    (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2))) * hs + (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * h

/-- *The projective doubling formula at an affine point, through {name}`Ψ₃`.* If $`(x, y)` lies on
{lean}`W`, then Mathlib's doubling formula
{name (full := WeierstrassCurve.Projective.dblXYZ)}`dblXYZ` at the point representative
$`[x : y : 1]` is

$`\psi_2^3 \cdot [x : -y - a_1x - a_3 : 1] - \Psi_3(x) \cdot [\psi_2 : W_X - a_1\psi_2 : 0]`,

where $`\psi_2 = 2y + a_1x + a_3` and $`W_X = a_1y - (3x^2 + 2a_2x + a_4)` are the two partial
derivatives of the Weierstrass equation at $`(x, y)`. The first term is $`\psi_2^3` times the
representative of $`-(x, y)`. -/
theorem Projective.dblXYZ_some {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y) :
    W.toProjective.dblXYZ ![x, y, 1] =
      W.ψ₂.evalEval x y ^ 3 • ![x, W.toAffine.negY x y, 1] +
        (-W.Ψ₃.eval x) • ![W.ψ₂.evalEval x y,
          W.toAffine.polynomialX.evalEval x y - W.a₁ * W.ψ₂.evalEval x y, 0] := by
  have hE : W.toProjective.Equation ![x, y, 1] := (Projective.equation_some _ _).mpr h
  have hX := Projective.dblX_eq' hE
  have hY := Projective.negDblY_eq' hE
  have h' := (Affine.equation_iff' x y).mp h
  simp only [Projective.eval_polynomialX, Projective.negY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hX hY
  simp only [ψ₂, Affine.evalEval_polynomialY, Affine.evalEval_polynomialX, eval_Ψ₃, b₂, b₄, b₆, b₈]
  -- `(-(a₁² + 4a₂) - 12x) · h'` exhibits `W_X² - a₁W_Xψ₂ - a₂ψ₂² - 3xψ₂²` as `-Ψ₃(x)` on the
  -- curve, and `dblX_eq'`, `negDblY_eq'` give the coordinates of `dblXYZ` through that combination
  ext i
  fin_cases i
  · simp [Projective.dblXYZ]
    linear_combination hX + (2 * y + W.a₁ * x + W.a₃) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblY, Projective.dblZ, Projective.negY]
    linear_combination -hY - W.a₁ * hX + (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) -
      W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblZ, Projective.negY]
    ring

/-- After a change of variables {name}`C`, the polynomial {name}`Ψ₂Sq`, which agrees with
$`(2y + a_1x + a_3)^2` on the curve, transforms as
$`\Psi_2\mathrm{Sq}'(x) = u^{-6} \Psi_2\mathrm{Sq}(u^2x + r)`. -/
theorem eval_variableChange_Ψ₂Sq (C : VariableChange R) (x : R) :
    (C • W).Ψ₂Sq.eval x = C.u⁻¹ ^ 6 * W.Ψ₂Sq.eval (C.u ^ 2 * x + C.r) := by
  -- write `x` as `u⁻² (u² x)`, after which both sides are the same polynomial in `u² x`
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, ← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- After a change of variables {name}`C`, the $`3`-division polynomial transforms as
$`\Psi_3'(x) = u^{-8} \Psi_3(u^2x + r)`. -/
theorem eval_variableChange_Ψ₃ (C : VariableChange R) (x : R) :
    (C • W).Ψ₃.eval x = C.u⁻¹ ^ 8 * W.Ψ₃.eval (C.u ^ 2 * x + C.r) := by
  -- write `x` as `u⁻² (u² x)`, after which both sides are the same polynomial in `u² x`
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [eval_Ψ₃, variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_b₈,
    ← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- The value of {name}`Ψ₂Sq` at the image of {lean}`x` commutes with base change. -/
@[simp]
theorem eval_baseChange_Ψ₂Sq (A : Type*) [CommRing A] [Algebra R A] (x : R) :
    (W.baseChange A).Ψ₂Sq.eval (algebraMap R A x) = algebraMap R A (W.Ψ₂Sq.eval x) := by
  rw [baseChange, map_Ψ₂Sq, eval_map, eval₂_at_apply]

end WeierstrassCurve
