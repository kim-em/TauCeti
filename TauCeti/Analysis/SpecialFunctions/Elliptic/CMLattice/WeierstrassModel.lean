/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.RingTheory.PowerSeries.Cubic.Parametrization
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weierstrass model $`y^2 + a_1xy = x^3 + x` of a normalised pointed lattice

Let $`(\Lambda, t, a_1)` be a normalised pointed lattice ({name}`PeriodPair.IsNormalizedPointed`):
$`t` is a point of order two of $`\Lambda`, $`g_2(\Lambda) = 12 \mathcal{P}(t)^2 - 4` and
$`a_1^2 = 12 \mathcal{P}(t)`. Write $`e = \mathcal{P}(t)`. As $`\mathcal{P}'(t) = 0`, the value $`e`
is a root of $`4 X^3 - g_2 X - g_3`, so $`g_3 = 4 e^3 - g_2 e`, and the change of variables

  $`X = x + e`, $`Y = y + a_1 x / 2`

carries the Weierstrass curve $`Y^2 = X^3 - (g_2 / 4) X - g_3 / 4` of $`\Lambda`
({name}`PeriodPair.weierstrassCurve`) to the curve $`W_C : y^2 + a_1xy = x^3 + x`
({name}`WeierstrassCurve.orderTwoForm` at $`a_1`). The point $`P_C = (0, 0)` of $`W_C`
corresponds to the point $`(e, 0)` of order two, the image of $`t`. So $`W_C` is the complex
elliptic curve $`\mathbb{C} / \Lambda` with origin $`0` and with the marked point $`t` placed at
$`(0, 0)`, and its discriminant $`a_1^4 - 64` is the discriminant $`g_2^3 - 27 g_3^2` of $`\Lambda`.

## Main definitions

* {forward}`PeriodPair.IsNormalizedPointed.pointAddEquiv`: the isomorphism
  $`W_C(\mathbb{C}) \simeq_{+} E_{\Lambda}(\mathbb{C})`, $`(x, y) \mapsto (x + e, y + a_1 x / 2)`.
* {forward}`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv`: the uniformization
  $`\varphi_C : \mathbb{C} / \Lambda \simeq_{+} W_C(\mathbb{C})`, the complex uniformization
  {name}`PeriodPair.weierstrassPointEquiv` of $`\Lambda` followed by the inverse of
  {forward (full := PeriodPair.IsNormalizedPointed.pointAddEquiv)}`pointAddEquiv`.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.twelve_mul_g₂`: $`12 g_2 = a_1^4 - 48`, and
  {forward}`PeriodPair.IsNormalizedPointed.two_hundred_sixteen_mul_g₃`:
  $`216 g_3 = 72 a_1^2 - a_1^6`.
* {forward}`PeriodPair.IsNormalizedPointed.weierstrassCurve_Δ`: $`g_2^3 - 27 g_3^2 = a_1^4 - 64`.
* {forward}`PeriodPair.IsNormalizedPointed.variableChange_weierstrassCurve`: the change of variables
  $`(u, r, s, t) = (1, e, a_1 / 2, 0)` carries the Weierstrass curve of $`\Lambda` to $`W_C`.
* {forward}`PeriodPair.IsNormalizedPointed.isElliptic_orderTwoForm`: $`W_C` is an elliptic curve,
  and {forward}`PeriodPair.IsNormalizedPointed.orderTwoForm_j_eq`: its $`j`-invariant is that of
  $`\Lambda`, which is $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` ({name}`PeriodPair.weierstrassCurve_j`).
* {forward}`PeriodPair.IsNormalizedPointed.pointAddEquiv_some` and
  {forward}`PeriodPair.IsNormalizedPointed.pointAddEquiv_symm_some`: the coordinate formulas of
  {forward (full := PeriodPair.IsNormalizedPointed.pointAddEquiv)}`pointAddEquiv` and of its
  inverse.
* {forward}`PeriodPair.IsNormalizedPointed.pointAddEquiv_orderTwoFormPoint`: $`P_C` is sent to the
  point $`(e, 0)` of $`t`.
* {forward}`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_self`: $`\varphi_C(t) = P_C`,
  and {forward}`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_of_notMem`: for
  $`z \notin \Lambda`,
  $`\varphi_C(z) = (\mathcal{P}(z) - e, \mathcal{P}'(z) / 2 - a_1 (\mathcal{P}(z) - e) / 2)`.
* {name}`PeriodPair.translatedX`, {name}`PeriodPair.translatedY`: the translated coordinates
  $`x(z) = \mathcal{P}(z + t) - \mathcal{P}(t)` and $`y(z) = (\mathcal{P}'(z + t) - a_1 x(z)) / 2`.
* {forward}`PeriodPair.IsNormalizedPointed.derivWeierstrassP_sq_eq`,
  {forward}`PeriodPair.IsNormalizedPointed.equation_orderTwoForm`: for any $`w \notin \Lambda`,
  $`\mathcal{P}'(w)^2 = (\mathcal{P}(w) - \mathcal{P}(t)) (4 (\mathcal{P}(w) - \mathcal{P}(t))^2 + a_1^2 (\mathcal{P}(w) - \mathcal{P}(t)) + 4)`
  and
  $`(\mathcal{P}(w) - \mathcal{P}(t), (\mathcal{P}'(w) - a_1 (\mathcal{P}(w) - \mathcal{P}(t))) / 2)`
  lies on $`\operatorname{orderTwoForm}(a_1)`.
* {name}`PeriodPair.hasDerivAt_translatedX`, {name}`PeriodPair.deriv_translatedX`,
  {forward}`PeriodPair.IsNormalizedPointed.deriv_translatedX_sq`,
  {forward}`PeriodPair.IsNormalizedPointed.hasDerivAt_translatedY`,
  {forward}`PeriodPair.IsNormalizedPointed.deriv_translatedY`, and
  {forward}`PeriodPair.IsNormalizedPointed.deriv_translatedY_zero`: $`x' = 2 y + a_1 x`,
  $`x'^2 = x (4 x^2 + a_1^2 x + 4)`, $`y' = 1 + 3 x^2 - a_1 y` for $`z + t \notin \Lambda`, and
  $`y'(0) = 1`.
* {forward}`PeriodPair.IsNormalizedPointed.X_sq_dvd_taylorSeries_translatedY_sub_X` and
  {forward}`PeriodPair.IsNormalizedPointed.X_pow_three_dvd_taylorSeries_translatedX_sub_X_sq`: the
  Taylor series at $`0` satisfy $`y = z + O(z^2)` and $`x = z^2 + O(z^3)`.
* {forward}`PeriodPair.derivative_taylorSeries_translatedX`,
  {forward}`PeriodPair.IsNormalizedPointed.derivative_taylorSeries_translatedY`, and
  {forward}`PeriodPair.IsNormalizedPointed.equation_orderTwoForm_taylorSeries`: the Taylor series at
  $`0` satisfy the formal differential equations $`x' = 2 y + a_1 x` (for any $`t \notin \Lambda`)
  and $`y' = 1 + 3 x^2 - a_1 y`, and the curve equation $`y^2 + a_1 x y = x^3 + x`; so they form the
  normalized formal parametrization of the curve at $`(0, 0)`
  ({forward}`PeriodPair.IsNormalizedPointed.isNormalizedCubicParametrization_taylorSeries`).
* {forward}`PeriodPair.IsNormalizedPointed.taylorSeries_translatedX_mem_substSubring` and
  {forward}`PeriodPair.IsNormalizedPointed.derivative_mem_substSubring_taylorSeries_translatedY`:
  $`x` is a series in $`y` over a subring containing $`\iota a_1`, and so is the derivative of every
  such series.
* {forward}`PeriodPair.IsNormalizedPointed.nonsingular_orderTwoForm` and
  {forward}`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_add`: for
  $`z + t \notin \Lambda`, $`(x(z), y(z))` is nonsingular on $`\operatorname{orderTwoForm}(a_1)` and
  $`\varphi_C(z + t) = (x(z), y(z))`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1 and Table 3.1
  (the change of variables and its effect on the invariants), VI.3, Proposition 3.6 (the complex
  uniformization $`\mathbb{C} / \Lambda \simeq E_{\Lambda}(\mathbb{C})`).
* Coordinate differential and curve equations adapted from the source's lemma on the square of the
  derivative of the translated $`x`, the source's Weierstrass equation lemma, and the source's lemma
  on the derivative of the translated $`y` in
  [grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections] in
  [grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized from the source's CM lattices of discriminant $`d` to
  any {name}`PeriodPair.IsNormalizedPointed`.
* Taylor expansions at $`0` adapted from the source's lemma that the translated $`y` is a series
  generator in [grh/src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] and from the
  source's lemma that $`X^2` divides the Taylor series of the translated $`x` and its
  [lemma that the coefficient of $`X^2` is $`1`][LogTheta-258] in
  [grh/src/Lib/CM/Integrality/LogTheta.lean][LogTheta] in
  [grh-lean](https://github.com/lsernau/grh-lean) (same commit and license), generalized from the
  $`p`-adic Taylor series of the source's [CMLattice][CMLattice-694] $`d` to the complex Taylor
  series of any {name}`PeriodPair.IsNormalizedPointed`.
* The formal differential equations and curve equation of the Taylor series adapted from the
  source's lemma on the derivative of the Taylor series of the translated $`x`, the source's lemma
  on the derivative of the Taylor series of the translated $`y`, and the source's curve equation for
  the Taylor series in [grh/src/Lib/CM/Sigma/ThetaSections.lean][ThetaSections] in
  [grh-lean](https://github.com/lsernau/grh-lean) (same commit and license), generalized in the same
  way.
* The membership of $`x` and of derivatives in the series in $`y` follows the source's lemma that
  the Taylor series of the translated $`x` lies in the integral series ring and the source's lemma
  that derivatives preserve the integral series ring in
  [grh/src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] in
  [grh-lean](https://github.com/lsernau/grh-lean) (same commit and license), generalized from the
  $`p`-adic integers to any subring containing $`\iota a_1`.

[ThetaSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/ThetaSections.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IntegralParameter]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean
[LogTheta]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean
[LogTheta-258]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean#L258
[CMLattice-694]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean#L694
-/

public section

open WeierstrassCurve
open Filter Topology TauCeti

namespace PeriodPair

variable {L : PeriodPair} {t a₁ : ℂ}

namespace IsNormalizedPointed

/-! ### The lattice invariants -/

/-- For a normalised pointed lattice, $`12 g_2 = a_1^4 - 48`. -/
theorem twelve_mul_g₂ (h : L.IsNormalizedPointed t a₁) : 12 * L.g₂ = a₁ ^ 4 - 48 := by
  linear_combination 12 * h.g₂_eq - (a₁ ^ 2 + 12 * ℘[L] t) * h.a₁_sq

/-- For a normalised pointed lattice, $`216 g_3 = 72 a_1^2 - a_1^6`: the cubic
$`4 \mathcal{P}(t)^3 - g_2 \mathcal{P}(t) - g_3 = 0` at the point of order two {lean}`t`, with
{name}`g₂` and $`\mathcal{P}(t)` written through {name}`a₁`. -/
theorem two_hundred_sixteen_mul_g₃ (h : L.IsNormalizedPointed t a₁) :
    216 * L.g₃ = 72 * a₁ ^ 2 - a₁ ^ 6 := by
  linear_combination -216 * L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem -
    216 * ℘[L] t * h.g₂_eq + (a₁ ^ 4 + 12 * ℘[L] t * a₁ ^ 2 + 144 * ℘[L] t ^ 2 - 72) * h.a₁_sq

/-- *The discriminant of a normalised pointed lattice* is $`g_2^3 - 27 g_3^2 = a_1^4 - 64`. -/
theorem weierstrassCurve_Δ (h : L.IsNormalizedPointed t a₁) :
    L.weierstrassCurve.Δ = a₁ ^ 4 - 64 := by
  rw [L.weierstrassCurve_Δ]
  linear_combination
    ((12 * L.g₂) ^ 2 + 12 * L.g₂ * (a₁ ^ 4 - 48) + (a₁ ^ 4 - 48) ^ 2) / 1728 * h.twelve_mul_g₂ -
      (216 * L.g₃ + 72 * a₁ ^ 2 - a₁ ^ 6) / 1728 * h.two_hundred_sixteen_mul_g₃

/-! ### The change of variables -/

/-- *The Weierstrass model of a normalised pointed lattice.* The change of variables
$`X = x + \mathcal{P}(t)`, $`Y = y + a_1 x / 2`, that is
$`(u, r, s, t) = (1, \mathcal{P}(t), a_1 / 2, 0)`, carries the Weierstrass curve
$`Y^2 = X^3 - (g_2 / 4) X - g_3 / 4` of $`\Lambda` to $`y^2 + a_1xy = x^3 + x`. -/
theorem variableChange_weierstrassCurve (h : L.IsNormalizedPointed t a₁) :
    (⟨1, ℘[L] t, a₁ / 2, 0⟩ : VariableChange ℂ) • L.weierstrassCurve = orderTwoForm a₁ := by
  ext
  · simp [variableChange_a₁, mul_div_cancel₀ a₁ two_ne_zero]
  · simp only [variableChange_a₂, weierstrassCurve_a₁, weierstrassCurve_a₂, inv_one,
      Units.val_one, one_pow, one_mul, orderTwoForm_a₂]
    linear_combination -h.a₁_sq / 4
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
      weierstrassCurve_a₄, inv_one, Units.val_one, one_pow, one_mul, orderTwoForm_a₄]
    linear_combination -h.g₂_eq / 4
  · simp only [variableChange_a₆, weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃,
      weierstrassCurve_a₄, weierstrassCurve_a₆, inv_one, Units.val_one, one_pow, one_mul,
      orderTwoForm_a₆]
    linear_combination L.weierstrassP_cubic_eq_zero h.notMem h.two_mul_mem / 4

/-- The Weierstrass model $`y^2 + a_1xy = x^3 + x` of a normalised pointed lattice is an elliptic
curve. -/
theorem isElliptic_orderTwoForm (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm a₁).IsElliptic := by
  rw [← h.variableChange_weierstrassCurve]
  infer_instance

/-- The {name}`j`-invariant of the Weierstrass model $`y^2 + a_1xy = x^3 + x` of a normalised
pointed lattice is the {name}`j`-invariant $`1728 g_2^3 / (g_2^3 - 27 g_3^2)` of the lattice. -/
theorem orderTwoForm_j_eq (h : L.IsNormalizedPointed t a₁) [(orderTwoForm a₁).IsElliptic] :
    (orderTwoForm a₁).j = L.weierstrassCurve.j := by
  have hg₂ : 1728 * L.g₂ ^ 3 = (a₁ ^ 4 - 48) ^ 3 := by
    rw [← h.twelve_mul_g₂]
    ring
  rw [orderTwoForm_j, weierstrassCurve_j, ← L.weierstrassCurve_Δ, h.weierstrassCurve_Δ, hg₂]

/-! ### Points -/

/-- The isomorphism $`W_C(\mathbb{C}) \simeq_{+} E_{\Lambda}(\mathbb{C})` from the points of the
Weierstrass model $`y^2 + a_1xy = x^3 + x` of a normalised pointed lattice to the points of the
Weierstrass curve of the lattice, given by the change of variables
$`(x, y) \mapsto (x + \mathcal{P}(t), y + a_1 x / 2)`
({forward}`PeriodPair.IsNormalizedPointed.pointAddEquiv_some`). -/
noncomputable def pointAddEquiv (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm a₁).toAffine.Point ≃+ L.weierstrassCurve.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    h.variableChange_weierstrassCurve.symm).trans
    (Affine.Point.addEquivVariableChange L.weierstrassCurve _)

/-- On affine points, {name}`PeriodPair.IsNormalizedPointed.pointAddEquiv` is
$`(x, y) \mapsto (x + \mathcal{P}(t), y + a_1 x / 2)`. -/
theorem pointAddEquiv_some (h : L.IsNormalizedPointed t a₁) {x y x' y' : ℂ}
    (hxy : (orderTwoForm a₁).toAffine.Nonsingular x y)
    (hxy' : L.weierstrassCurve.toAffine.Nonsingular x' y') (hx : x' = x + ℘[L] t)
    (hy : y' = y + a₁ / 2 * x) :
    h.pointAddEquiv (.some x y hxy) = .some x' y' hxy' := by
  simp [pointAddEquiv, Affine.Point.cast_some h.variableChange_weierstrassCurve.symm, hx, hy]

/-- On affine points, the inverse of {name}`PeriodPair.IsNormalizedPointed.pointAddEquiv` is
$`(X, Y) \mapsto (X - \mathcal{P}(t), Y - a_1 (X - \mathcal{P}(t)) / 2)`. -/
theorem pointAddEquiv_symm_some (h : L.IsNormalizedPointed t a₁) {x y x' y' : ℂ}
    (hxy : L.weierstrassCurve.toAffine.Nonsingular x y)
    (hxy' : (orderTwoForm a₁).toAffine.Nonsingular x' y') (hx : x' = x - ℘[L] t)
    (hy : y' = y - a₁ / 2 * x') :
    h.pointAddEquiv.symm (.some x y hxy) = .some x' y' hxy' := by
  rw [AddEquiv.symm_apply_eq]
  refine (h.pointAddEquiv_some _ _ ?_ ?_).symm
  · rw [hx]
    ring
  · rw [hy]
    ring

/-- The isomorphism $`W_C(\mathbb{C}) \simeq_{+} E_{\Lambda}(\mathbb{C})` sends the point
$`P_C = (0, 0)` of $`y^2 + a_1xy = x^3 + x` to the point $`(\mathcal{P}(t), 0)` of {lean}`t`. -/
@[simp]
theorem pointAddEquiv_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁) :
    h.pointAddEquiv (orderTwoFormPoint a₁) = L.weierstrassPoint t := by
  rw [L.weierstrassPoint_of_notMem h.notMem, orderTwoFormPoint_def]
  refine h.pointAddEquiv_some _ _ (zero_add _).symm ?_
  rw [(L.derivWeierstrassP_eq_zero_iff t).mpr h.two_mul_mem]
  ring

/-- The uniformization $`\varphi_C : \mathbb{C} / \Lambda \simeq_{+} W_C(\mathbb{C})` of the
Weierstrass model $`y^2 + a_1xy = x^3 + x` of a normalised pointed lattice: the complex
uniformization $`\mathbb{C} / \Lambda \simeq_{+} E_{\Lambda}(\mathbb{C})` of the lattice followed by
the change of variables $`(X, Y) \mapsto (X - \mathcal{P}(t), Y - a_1 (X - \mathcal{P}(t)) / 2)`. It
sends {lean}`t` to the point $`(0, 0)`
({forward}`PeriodPair.IsNormalizedPointed.weierstrassPointEquiv_mk_self`). -/
noncomputable def weierstrassPointEquiv (h : L.IsNormalizedPointed t a₁) :
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ (orderTwoForm a₁).toAffine.Point :=
  L.weierstrassPointEquiv.trans h.pointAddEquiv.symm

/-- The uniformization $`\varphi_C` is the complex uniformization of the lattice followed by the
inverse of {name}`PeriodPair.IsNormalizedPointed.pointAddEquiv`. -/
theorem weierstrassPointEquiv_apply (h : L.IsNormalizedPointed t a₁)
    (z : ℂ ⧸ L.lattice.toAddSubgroup) :
    h.weierstrassPointEquiv z = h.pointAddEquiv.symm (L.weierstrassPointEquiv z) :=
  (rfl)

/-- $`\varphi_C(t) = P_C`: the uniformization of the Weierstrass model sends the class of {lean}`t`
to the point $`(0, 0)` of $`y^2 + a_1xy = x^3 + x`. -/
@[simp]
theorem weierstrassPointEquiv_mk_self (h : L.IsNormalizedPointed t a₁) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk t) = orderTwoFormPoint a₁ := by
  rw [weierstrassPointEquiv_apply, weierstrassPointEquiv_mk, AddEquiv.symm_apply_eq,
    pointAddEquiv_orderTwoFormPoint]

/-- For $`z \notin \Lambda`, the uniformization of the Weierstrass model sends the class of
{lean}`z` to the point
$`(\mathcal{P}(z) - \mathcal{P}(t), \mathcal{P}'(z) / 2 - a_1 (\mathcal{P}(z) - \mathcal{P}(t)) / 2)`
of $`y^2 + a_1xy = x^3 + x`. -/
theorem weierstrassPointEquiv_mk_of_notMem (h : L.IsNormalizedPointed t a₁) {z x y : ℂ}
    (hz : z ∉ L.lattice) (hxy : (orderTwoForm a₁).toAffine.Nonsingular x y)
    (hx : x = ℘[L] z - ℘[L] t) (hy : y = ℘'[L] z / 2 - a₁ / 2 * (℘[L] z - ℘[L] t)) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk z) = .some x y hxy := by
  rw [weierstrassPointEquiv_apply, weierstrassPointEquiv_mk, L.weierstrassPoint_of_notMem hz]
  exact h.pointAddEquiv_symm_some _ _ hx (by rw [hy, hx])

/-- The inverse of the uniformization of the Weierstrass model sends the point $`(0, 0)` of
$`y^2 + a_1xy = x^3 + x` to the class of {lean}`t`. -/
@[simp]
theorem weierstrassPointEquiv_symm_orderTwoFormPoint (h : L.IsNormalizedPointed t a₁) :
    h.weierstrassPointEquiv.symm (orderTwoFormPoint a₁) = QuotientAddGroup.mk t := by
  rw [AddEquiv.symm_apply_eq, weierstrassPointEquiv_mk_self]

/-! ### Coordinates -/

/-- For any $`w \notin \Lambda`,
$`\mathcal{P}'(w)^2 = (\mathcal{P}(w) - \mathcal{P}(t)) (4 (\mathcal{P}(w) - \mathcal{P}(t))^2 + a_1^2 (\mathcal{P}(w) - \mathcal{P}(t)) + 4)`.
-/
theorem derivWeierstrassP_sq_eq (h : L.IsNormalizedPointed t a₁) {w : ℂ} (hw : w ∉ L.lattice) :
    ℘'[L] w ^ 2 =
      (℘[L] w - ℘[L] t) *
        (4 * (℘[L] w - ℘[L] t) ^ 2 + a₁ ^ 2 * (℘[L] w - ℘[L] t) + 4) := by
  rw [L.derivWeierstrassP_sq_eq_sub_mul h.notMem h.two_mul_mem hw, h.g₂_eq, h.a₁_sq]
  ring

/-- For any $`w \notin \Lambda`,
$`(\mathcal{P}(w) - \mathcal{P}(t), (\mathcal{P}'(w) - a_1 (\mathcal{P}(w) - \mathcal{P}(t))) / 2)`
satisfies the curve equation $`y^2 + a_1 x y = x^3 + x` of {lean}`orderTwoForm a₁`. -/
theorem equation_orderTwoForm (h : L.IsNormalizedPointed t a₁) {w : ℂ} (hw : w ∉ L.lattice) :
    (orderTwoForm a₁).toAffine.Equation (℘[L] w - ℘[L] t)
      ((℘'[L] w - a₁ * (℘[L] w - ℘[L] t)) / 2) := by
  rw [orderTwoForm_equation_iff]
  linear_combination (h.derivWeierstrassP_sq_eq hw) / 4

/-- For $`z + t \notin \Lambda`, $`x` = {lean}`L.translatedX t` satisfies
$`x'^2 = x (4 x^2 + a_1^2 x + 4)`. -/
theorem deriv_translatedX_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedX t) z ^ 2 =
      L.translatedX t z * (4 * L.translatedX t z ^ 2 + a₁ ^ 2 * L.translatedX t z + 4) := by
  rw [L.deriv_translatedX a₁ hzt]
  simp only [translatedY_apply, translatedX_apply]
  linear_combination h.derivWeierstrassP_sq_eq hzt

/-- For $`z + t \notin \Lambda`, $`y` = {lean}`L.translatedY t a₁` has derivative
$`1 + 3 x^2 - a_1 y` at {lean}`z`. -/
theorem hasDerivAt_translatedY (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (L.translatedY t a₁)
      (1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z) z :=
  L.hasDerivAt_translatedY h.g₂_eq h.a₁_sq hzt

/-- For $`z + t \notin \Lambda`, $`y` = {lean}`L.translatedY t a₁` satisfies
$`y' = 1 + 3 x^2 - a_1 y`. -/
theorem deriv_translatedY (h : L.IsNormalizedPointed t a₁) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    deriv (L.translatedY t a₁) z =
      1 + 3 * L.translatedX t z ^ 2 - a₁ * L.translatedY t a₁ z :=
  (h.hasDerivAt_translatedY hzt).deriv

/-- For a normalised pointed lattice, {lean}`deriv (L.translatedY t a₁) 0 = 1`. -/
theorem deriv_translatedY_zero (h : L.IsNormalizedPointed t a₁) :
    deriv (L.translatedY t a₁) 0 = 1 :=
  (L.hasDerivAt_translatedY_zero h.notMem h.two_mul_mem h.g₂_eq).deriv

/-- $`y = z + O(z^2)`: the Taylor series of $`y` = {lean}`L.translatedY t a₁` at $`0` is $`X` modulo
$`X^2`.
-/
theorem X_sq_dvd_taylorSeries_translatedY_sub_X (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.X ^ 2 ∣ taylorSeries (L.translatedY t a₁) 0 - PowerSeries.X := by
  have hy := L.analyticAt_translatedY a₁ (z := 0) (by simpa using h.notMem)
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  interval_cases m
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries,
      L.translatedY_zero a₁ h.two_mul_mem]
    simp
  · rw [map_sub, hy.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_one,
      h.deriv_translatedY_zero, PowerSeries.coeff_X]
    simp

/-- $`x = z^2 + O(z^3)`: the Taylor series of $`x` = {lean}`L.translatedX t` at $`0` is $`X^2`
modulo $`X^3`.
-/
theorem X_pow_three_dvd_taylorSeries_translatedX_sub_X_sq (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.X ^ 3 ∣ taylorSeries (L.translatedX t) 0 - PowerSeries.X ^ 2 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  -- the coefficient of `z²` is `x''(0) / 2`; near `0`, `x' = 2 y + a₁ x`, so
  -- `x''(0) = 2 y'(0) + a₁ x'(0) = 2` with `y'(0) = 1` and `x'(0) = 0`
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), z + t ∉ L.lattice :=
    (L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0
  have hderiv : deriv (L.translatedX t) =ᶠ[𝓝 0]
      fun z ↦ 2 * L.translatedY t a₁ z + a₁ * L.translatedX t z :=
    hnhds.mono fun z hz ↦ L.deriv_translatedX a₁ hz
  have hsecond : deriv (deriv (L.translatedX t)) 0 = 2 := by
    rw [hderiv.deriv_eq, (((h.hasDerivAt_translatedY h0).const_mul 2).fun_add
      ((L.hasDerivAt_translatedX a₁ h0).const_mul a₁)).deriv, L.translatedX_zero,
      L.translatedY_zero a₁ h.two_mul_mem]
    ring
  refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
  interval_cases m
  · simp
  · rw [map_sub, hx.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_one,
      L.deriv_translatedX_zero h.notMem h.two_mul_mem, PowerSeries.coeff_X_pow]
    simp
  · rw [map_sub, hx.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_succ,
      iteratedDeriv_one, hsecond, PowerSeries.coeff_X_pow]
    norm_num

/-- The Taylor series at $`0` of $`x` = {lean}`L.translatedX t` and $`y` =
{lean}`L.translatedY t a₁` satisfy the formal differential equation $`y' = 1 + 3 x^2 - a_1 y`. -/
theorem derivative_taylorSeries_translatedY (h : L.IsNormalizedPointed t a₁) :
    PowerSeries.derivative (taylorSeries (L.translatedY t a₁) 0) =
      1 + 3 * taylorSeries (L.translatedX t) 0 ^ 2 -
        PowerSeries.C a₁ * taylorSeries (L.translatedY t a₁) 0 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : deriv (L.translatedY t a₁) =ᶠ[𝓝 0] (fun _ ↦ (1 : ℂ)) +
      (fun _ ↦ (3 : ℂ)) * L.translatedX t ^ 2 - (fun _ ↦ a₁) * L.translatedY t a₁ := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    exact h.deriv_translatedY hz
  rw [derivative_taylorSeries hy, taylorSeries_congr hev,
    taylorSeries_sub (analyticAt_const.add (analyticAt_const.mul (hx.pow 2)))
      (analyticAt_const.mul hy),
    taylorSeries_add analyticAt_const (analyticAt_const.mul (hx.pow 2)),
    taylorSeries_mul analyticAt_const (hx.pow 2), taylorSeries_mul analyticAt_const hy,
    taylorSeries_pow hx, taylorSeries_const, taylorSeries_const, taylorSeries_const, map_one,
    map_ofNat]

/-- For $`z + t \notin \Lambda`, the translated point $`(x(z), y(z))` is nonsingular on
{lean}`orderTwoForm a₁`. -/
theorem nonsingular_orderTwoForm (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    (orderTwoForm a₁).toAffine.Nonsingular (L.translatedX t z) (L.translatedY t a₁ z) := by
  have := h.isElliptic_orderTwoForm
  simpa only [translatedX_apply, translatedY_apply] using
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (h.equation_orderTwoForm hzt)

/-- The Taylor series at $`0` of $`x` = {lean}`L.translatedX t` and $`y` =
{lean}`L.translatedY t a₁` satisfy the curve equation $`y^2 + a_1 x y = x^3 + x` of
{lean}`orderTwoForm a₁`, over $`\mathbb{C}[[X]]`. -/
theorem equation_orderTwoForm_taylorSeries (h : L.IsNormalizedPointed t a₁) :
    (orderTwoForm (PowerSeries.C a₁)).toAffine.Equation (taylorSeries (L.translatedX t) 0)
      (taylorSeries (L.translatedY t a₁) 0) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : L.translatedY t a₁ ^ 2 + (fun _ ↦ a₁) * L.translatedX t * L.translatedY t a₁ =ᶠ[𝓝 0]
      L.translatedX t ^ 3 + L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    exact (orderTwoForm_equation_iff _ _ _).1 (h.nonsingular_orderTwoForm hz).1
  have hseries := taylorSeries_congr hev
  rw [taylorSeries_add (hy.pow 2) ((analyticAt_const.mul hx).mul hy), taylorSeries_pow hy,
    taylorSeries_mul (analyticAt_const.mul hx) hy, taylorSeries_mul analyticAt_const hx,
    taylorSeries_const] at hseries
  rw [taylorSeries_add (hx.pow 3) hx, taylorSeries_pow hx] at hseries
  exact (orderTwoForm_equation_iff _ _ _).2 hseries

/-- The Taylor series at $`0` of $`x` = {lean}`L.translatedX t` and $`y` =
{lean}`L.translatedY t a₁` form the normalized formal parametrization of $`y^2 + a_1 x y = x^3 + x`
at $`(0, 0)`: both vanish at $`0`, they satisfy the curve equation, and $`y' = 1 + 3 x^2 - a_1 y`.
-/
theorem isNormalizedCubicParametrization_taylorSeries (h : L.IsNormalizedPointed t a₁) :
    IsNormalizedCubicParametrization a₁ (taylorSeries (L.translatedX t) 0)
      (taylorSeries (L.translatedY t a₁) 0) where
  constantCoeff_x := by rw [constantCoeff_taylorSeries, L.translatedX_zero]
  constantCoeff_y := by rw [constantCoeff_taylorSeries, L.translatedY_zero a₁ h.two_mul_mem]
  equation := (orderTwoForm_equation_iff _ _ _).1 h.equation_orderTwoForm_taylorSeries
  derivative_y := h.derivative_taylorSeries_translatedY

/-- *The coordinate $`x` is a series in $`y` over a subring containing {lean}`ι a₁`.* For a
normalised pointed lattice, the Taylor series at $`0` of {lean}`L.translatedX t`, with coefficients
mapped by {lean}`ι`, is a series in the mapped Taylor series of {lean}`L.translatedY t a₁` with
coefficients in {lean}`𝒪`. -/
theorem taylorSeries_translatedX_mem_substSubring
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) :
    (taylorSeries (L.translatedX t) 0).map ι ∈
      PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).mem_substSubring ha

/-- *$`d/dz` preserves the series in $`y` over a subring containing {lean}`ι a₁`.* For a normalised
pointed lattice, the derivative of a series in the mapped Taylor series of
{lean}`L.translatedY t a₁` with coefficients in {lean}`𝒪` is again such a series. -/
theorem derivative_mem_substSubring_taylorSeries_translatedY
    (h : L.IsNormalizedPointed t a₁) {R : Type*} [CommRing R] (ι : ℂ →+* R) {𝒪 : Subring R}
    (ha : ι a₁ ∈ 𝒪) {f : PowerSeries R}
    (hf : f ∈ PowerSeries.substSubring 𝒪 ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y) :
    PowerSeries.derivative f ∈ PowerSeries.substSubring 𝒪
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).derivative_mem_substSubring ha hf

/-- For $`z + t \notin \Lambda`, the uniformization $`\varphi_C` sends the class of $`z + t` to
$`(x(z), y(z))`. -/
theorem weierstrassPointEquiv_mk_add (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    h.weierstrassPointEquiv (QuotientAddGroup.mk (z + t)) =
      .some (L.translatedX t z) (L.translatedY t a₁ z) (h.nonsingular_orderTwoForm hzt) := by
  refine h.weierstrassPointEquiv_mk_of_notMem hzt (h.nonsingular_orderTwoForm hzt)
    (L.translatedX_apply t z) ?_
  simp only [translatedY_apply, translatedX_apply]
  ring

end IsNormalizedPointed

/-- For $`t \notin \Lambda`, the Taylor series at $`0` of $`x` = {lean}`L.translatedX t` and
$`y` = {lean}`L.translatedY t a₁` satisfy the formal differential equation $`x' = 2 y + a_1 x`. -/
theorem derivative_taylorSeries_translatedX (ht : t ∉ L.lattice) :
    PowerSeries.derivative (taylorSeries (L.translatedX t) 0) =
      2 * taylorSeries (L.translatedY t a₁) 0 +
        PowerSeries.C a₁ * taylorSeries (L.translatedX t) 0 := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using ht
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hev : deriv (L.translatedX t) =ᶠ[𝓝 0]
      (fun _ ↦ (2 : ℂ)) * L.translatedY t a₁ + (fun _ ↦ a₁) * L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0] with z hz
    simp only [Pi.add_apply, Pi.mul_apply]
    exact L.deriv_translatedX a₁ hz
  rw [derivative_taylorSeries hx, taylorSeries_congr hev,
    taylorSeries_add (analyticAt_const.mul hy) (analyticAt_const.mul hx),
    taylorSeries_mul analyticAt_const hy, taylorSeries_mul analyticAt_const hx,
    taylorSeries_const, taylorSeries_const, map_ofNat]

end PeriodPair
