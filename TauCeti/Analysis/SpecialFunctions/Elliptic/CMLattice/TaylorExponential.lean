/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.FormalExponential
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.WeierstrassModel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Taylor series of a normalised pointed lattice and the formal exponential

Let $`(\Lambda, t, a_1)` be a normalised pointed lattice ({name}`PeriodPair.IsNormalizedPointed`),
with coordinates $`x(z) = \mathcal{P}(z + t) - \mathcal{P}(t)` and
$`y(z) = (\mathcal{P}'(z + t) - a_1 x(z)) / 2` ({name}`PeriodPair.translatedX`,
{name}`PeriodPair.translatedY`), and let $`W` be the curve $`y^2 + a_1xy = x^3 + x`
({name}`WeierstrassCurve.orderTwoForm` at $`a_1`), with formal group law {forward_lean}`Ê` in
the parameter $`\xi = -x / y` at the point at infinity and $`\hat{E}^y` the same law written in
the parameter $`y` at the point $`(0, 0)`. Read the Taylor series at $`0` through a ring
homomorphism $`\iota` from $`\mathbb{C}` to $`R` into a $`\mathbb{Q}`-algebra (for instance
{forward_lean}`ι = RingHom.id ℂ`). Then:

* the Taylor series of $`y` is the formal exponential of $`\hat{E}^y`, and so
  $`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))`;
* the formal exponential $`\hat{\xi}` of {forward_lean}`Ê` satisfies
  $`\hat{\xi} \cdot (y + a_1 x) = x`: it is the Taylor series of $`x / (y + a_1 x)`.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.map_taylorSeries_translatedY_eq_exp`: the Taylor series
  of $`y` is the exponential of $`\hat{E}^y`.
* {forward}`PeriodPair.IsNormalizedPointed.subst_X_add_X_map_taylorSeries_translatedY`: the addition
  law $`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))`.
* {forward}`PeriodPair.IsNormalizedPointed.exp_formalGroup_mul_map_taylorSeries`:
  $`\hat{\xi} \cdot (y + a_1 x) = x` for the exponential $`\hat{\xi}` of {forward_lean}`Ê`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1, IV.5 and VI.3.
-/

public section

open PowerSeries TauCeti WeierstrassCurve

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- *The Taylor series of $`y` is the formal exponential of the formal group law in $`y`*: for a
normalised pointed lattice $`(\Lambda, t, a_1)` and a ring homomorphism {lean}`ι : ℂ →+* R` into a
$`\mathbb{Q}`-algebra, the Taylor series at $`0` of $`y` = {lean}`L.translatedY t a₁`, with
{lean}`ι` applied to its coefficients, is the formal exponential of the formal group law of
$`y^2 + \iota(a_1)xy = x^3 + x` written in the parameter $`y` at $`(0, 0)`. -/
theorem map_taylorSeries_translatedY_eq_exp (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) :
    (taylorSeries (L.translatedY t a₁) 0).map ι =
      ((orderTwoForm (ι a₁)).formalTranslate (isUnit_orderTwoForm_a₄ _) •
        (orderTwoForm (ι a₁)).formalGroup).exp :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).eq_exp

/-- *The addition law of $`y`*: for a normalised pointed lattice $`(\Lambda, t, a_1)` and a ring
homomorphism {lean}`ι : ℂ →+* R` into a $`\mathbb{Q}`-algebra, the Taylor series $`y(z)` at $`0` of
{lean}`L.translatedY t a₁`, with {lean}`ι` applied to its coefficients, satisfies
$`y(z_0 + z_1) = \hat{E}^y(y(z_0), y(z_1))`, where $`\hat{E}^y` is the formal group law of
$`y^2 + \iota(a_1)xy = x^3 + x` written in the parameter $`y` at $`(0, 0)`. -/
theorem subst_X_add_X_map_taylorSeries_translatedY (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* R) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.subst (fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).toMvPowerSeries i)
        ((orderTwoForm (ι a₁)).formalTranslate (isUnit_orderTwoForm_a₄ _) •
          (orderTwoForm (ι a₁)).formalGroup).toPowerSeries :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).subst_X_add_X

/-- *The exponential of {forward_lean}`Ê` is the Taylor series of $`x / (y + a_1 x)`*: for a
normalised pointed lattice $`(\Lambda, t, a_1)` and a ring homomorphism {lean}`ι : ℂ →+* R` into a
$`\mathbb{Q}`-algebra, the formal exponential $`\hat{\xi}` of the formal group law of
$`y^2 + \iota(a_1)xy = x^3 + x` (in the parameter $`-x / y` at the point at infinity) satisfies
$`\hat{\xi} \cdot (y + \iota(a_1) x) = x`, where $`x` and $`y` are the Taylor series at $`0` of
{lean}`L.translatedX t` and {lean}`L.translatedY t a₁` with {lean}`ι` applied to their coefficients.
-/
theorem exp_formalGroup_mul_map_taylorSeries (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) :
    (orderTwoForm (ι a₁)).formalGroup.exp *
        ((taylorSeries (L.translatedY t a₁) 0).map ι +
          C (ι a₁) * (taylorSeries (L.translatedX t) 0).map ι) =
      (taylorSeries (L.translatedX t) 0).map ι :=
  (h.isNormalizedCubicParametrization_taylorSeries.map ι).exp_formalGroup_mul_add

end PeriodPair.IsNormalizedPointed
