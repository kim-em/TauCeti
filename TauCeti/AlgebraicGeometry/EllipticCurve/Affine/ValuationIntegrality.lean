/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
import TauCeti.RingTheory.Valuation.Root.Monic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral points of a Weierstrass curve over a valued field

Let $`F` be a field, let $`v` be a valuation on $`F`, let $`O` be the valuation subring of $`v`, and
let $`W` be a Weierstrass curve over $`F` admitting a model over $`O`. This file records the
valuation estimates that such a model forces, and the dichotomy they produce for the coordinates
of an affine point.

The dichotomy is the sharp one: $`v(x)` is never $`\exp 1`. Either the point is integral,
$`v(x) \le 1` and $`v(y) \le 1`, or it is a pole of order at least two in $`x`, $`\exp 2 \le v(x)`.
There is nothing in between: at a pole $`v(y)^2 = v(x)^3`, and $`\exp 3` is not a square, which
rules out the one intermediate value. Only pole order one is excluded here — the general statement
that every pole order is even is not proved.

The two halves need different hypotheses, and are stated that way. The coefficient bounds — and the
estimates on the two sides of the Weierstrass equation — never look at the value group, so they are
stated for an arbitrary $`\Gamma_0`. Only the dichotomy needs $`\Gamma_0 = \mathbb{Z}^{m0}`, because
the parity argument that rules out $`v(x) = \exp 1` is about the exponent being an integer.

The valuation is taken as an explicit argument rather than through
$`\operatorname{Valued}(F, \Gamma_0)`. Nothing here uses a topology, and a fixed field carries many
valuations at once — the intended consumers are the
{name}`IsDedekindDomain.HeightOneSpectrum.valuation` of a varying prime, which cannot all be
$`\operatorname{Valued}` instances on $`F` simultaneously.

## Main results

* {forward}`WeierstrassCurve.Affine.valuation_a₁_le_one` and its $`a_2`, $`a_3`, $`a_4`, $`a_6`
  companions: the coefficients of a curve with an integral model are integral, over any value group.
* {forward}`WeierstrassCurve.Affine.coe_integralModel_a₁` through
  {forward (full := WeierstrassCurve.Affine.coe_integralModel_a₆)}`coe_integralModel_a₆`: the
  coefficients of the integral model, coerced to $`F`, are those of $`W`.
* {forward}`WeierstrassCurve.Affine.valuation_x_lt_valuation_y`: at a pole of $`x`, the
  $`y`-coordinate strictly dominates.
* {forward}`WeierstrassCurve.Affine.valuation_y_sq_eq_valuation_x_cube`: at a pole of $`x`, the two
  coordinates have poles in ratio two to three, over any value group.
* {forward}`WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one`: an integral
  $`x`-coordinate forces an integral $`y`-coordinate, over any value group.
* {forward}`WeierstrassCurve.Affine.equation_integralModel_iff` and
  {forward}`WeierstrassCurve.Affine.nonsingular_integralModel_iff`: an integral pair solves $`W`, or
  is a nonsingular point of $`W`, exactly when the same holds for the integral model.
* {forward}`WeierstrassCurve.Affine.valuation_le_one_of_valuation_addX_le_one`: a chord whose two
  points and third intersection point have integral $`x`-coordinates has an integral slope.
* {forward}`WeierstrassCurve.Affine.valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two`:
  an affine point whose $`x`-coordinate has a pole of order less than two has both coordinates
  integral.

## Implementation notes

The hypothesis "$`W` has a model over $`O`" is Mathlib's {name}`WeierstrassCurve.IsIntegral` for
$`O` and $`W`, and the model itself is {name}`WeierstrassCurve.integralModel` for $`O` and $`W`.
Its coefficients, coerced to $`F`, are those of $`W`
({forward}`WeierstrassCurve.Affine.coe_integralModel_aᵢ`, Mathlib's
{name}`WeierstrassCurve.integralModel_a₁_eq` through
{name (full := WeierstrassCurve.integralModel_a₆_eq)}`integralModel_a₆_eq` restated for the coercion
out of $`O`), and the coefficient bounds are these composed with membership in $`O`.

The $`y`-half of the dichotomy is not reproved by a valuation computation. Once $`x` is known to be
integral, {name}`WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x` gives that $`y` is
integral over $`O` from the curve equation alone, over any algebra and with no valuation in sight;
$`O` is a valuation subring, hence integrally closed in $`F`, so integrality over it is membership.
That is how the main theorem discharges its $`y`-half. Only the $`x`-half — the parity argument that
rules out $`v(x) = \exp 1` — is genuinely about the valuation, and it is the only half that needs
the estimates below.

The estimates distinguish integral points from points reducing to infinity. Over a complete
discretely valued field, they connect the formal group at infinity to the kernel of reduction.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.2 — the
  characterisation of $`E_1(K)` that this dichotomy underlies.

## Provenance

Adapted from the Stoll EllipticCurves development
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, at
[66889eada51a][EllipticCurves-66889ea]),
[EllipticCurves/WeierstrassFormalGroup/Foundations.lean][Foundations]: the source's bound for
$`a_1`–the one for $`a_4` (:125–:128), $`a_6` bound (:129), the valuation identity for the two sides
of the Weierstrass equation (:72), the valuation of the right-hand side (:132), the valuation of the
left-hand side (:164), the left-hand-side bound (:185), the lemma excluding $`v(x) = \exp 1` (:202)
and the integrality lemma (:264), which is
{forward (full := WeierstrassCurve.Affine.valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two)}`valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two`
here.

The main departures are as follows. The source's private coercion lemmas for $`a_1`–$`a_6`
(:110–:122) are not ported: they restate the structure map for a model carried in the signature,
whereas the model here is Mathlib's {forward_lean (ns := WeierstrassCurve.Affine)}`integralModel`,
so the five coefficient bounds are
{forward (full := WeierstrassCurve.Affine.coe_integralModel_aᵢ)}`coe_integralModel_aᵢ` plus
membership in $`O`. The setting is more general: the source works over the adic completion
$`K_v` and its integers $`\mathcal{O}_{K_v}`, whereas no step uses completeness, the Dedekind
hypothesis, or a topology, so the results are stated for a bare
$`v : \operatorname{Valuation}(F, \Gamma_0)` and its valuation subring — a weaker hypothesis set
that still covers the source's case, $`\mathcal{O}_{K_v}` being by definition the valuation
subring of $`\operatorname{Valued.v}` on $`K_v`.
{forward (full := WeierstrassCurve.Affine.valuation_a₆_le_one)}`valuation_a₆_le_one` is public here
although the source's $`a_6` bound (:129) is private: the five coefficient bounds are one API, and a
consumer holding an integral model needs all five. The hypothesis is stated positively as
$`v(x) < \exp 2` rather than the source's $`\neg \exp 2 \le v x`. And the $`y`-half is proved by
reuse rather than by the source's valuation computation: the source derives it from a
right-hand-side valuation bound (:151), whereas here
{name (full := WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x)}`isIntegral_y_of_equation_of_isIntegral_x`
plus integral closedness of $`O` gives it directly, so that bound has no consumer and is not ported.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Foundations]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Foundations.lean
-/

public section

open WithZero

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-! ### The coefficient bounds, over an arbitrary value group

Nothing in this section looks at the value group: an integral model bounds the coefficients, and the
two sides of the Weierstrass equation are estimated, for any $`\Gamma_0`. Only the dichotomy below
needs $`\Gamma_0 = \mathbb{Z}^{m0}`.

{forward_lean}`Field F` remains necessary for the coefficient bounds because
{name}`Valuation.valuationSubring` is defined only for a field. -/

section TrivialBase

variable {F : Type*} [CommRing F]
variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Algebra F K]
  (v : Valuation K Γ₀) [v.IsTrivialOn F]

/-- *A curve over a trivially valued base has an integral model.* Every coefficient of {lean}`W⁄K`
is the image of one of {lean}`W`'s, and a valuation trivial on {lean}`F` puts all of those in its
valuation subring. -/
instance isIntegral_baseChange (W : _root_.WeierstrassCurve F) :
    _root_.WeierstrassCurve.IsIntegral v.valuationSubring (W⁄K) where
  integral :=
    ⟨{ a₁ := ⟨algebraMap F K W.a₁,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₁⟩
       a₂ := ⟨algebraMap F K W.a₂,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₂⟩
       a₃ := ⟨algebraMap F K W.a₃,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₃⟩
       a₄ := ⟨algebraMap F K W.a₄,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₄⟩
       a₆ := ⟨algebraMap F K W.a₆,
         Valuation.IsTrivialOn.valuation_algebraMap_le_one (A := F) v W.a₆⟩ }, rfl⟩

end TrivialBase

section Equation

variable {F Γ₀ : Type*} [CommRing F] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation F Γ₀) {W : Affine F}

/-- The two sides of the Weierstrass equation have the same valuation, for any point on the
curve. -/
private lemma valuation_lhs_eq_rhs {x y : F} (hxy : W.Equation x y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg v (by simpa only [add_assoc] using (W.equation_iff x y).mp hxy)

end Equation

section Coefficients

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {W : Affine F}

section Integral

variable [WeierstrassCurve.IsIntegral v.valuationSubring W]

/-- The coefficient {name}`a₁` of the integral model, coerced to {lean}`F`, is that of {lean}`W`. -/
@[simp]
theorem coe_integralModel_a₁ : ((integralModel v.valuationSubring W).a₁ : F) = W.a₁ := by
  simpa using integralModel_a₁_eq v.valuationSubring W

/-- The coefficient {name}`a₂` of the integral model, coerced to {lean}`F`, is that of {lean}`W`. -/
@[simp]
theorem coe_integralModel_a₂ : ((integralModel v.valuationSubring W).a₂ : F) = W.a₂ := by
  simpa using integralModel_a₂_eq v.valuationSubring W

/-- The coefficient {name}`a₃` of the integral model, coerced to {lean}`F`, is that of {lean}`W`. -/
@[simp]
theorem coe_integralModel_a₃ : ((integralModel v.valuationSubring W).a₃ : F) = W.a₃ := by
  simpa using integralModel_a₃_eq v.valuationSubring W

/-- The coefficient {name}`a₄` of the integral model, coerced to {lean}`F`, is that of {lean}`W`. -/
@[simp]
theorem coe_integralModel_a₄ : ((integralModel v.valuationSubring W).a₄ : F) = W.a₄ := by
  simpa using integralModel_a₄_eq v.valuationSubring W

/-- The coefficient {name}`a₆` of the integral model, coerced to {lean}`F`, is that of {lean}`W`. -/
@[simp]
theorem coe_integralModel_a₆ : ((integralModel v.valuationSubring W).a₆ : F) = W.a₆ := by
  simpa using integralModel_a₆_eq v.valuationSubring W

/-- The {name}`a₁`-coefficient of a curve with an integral model is integral. -/
theorem valuation_a₁_le_one : v W.a₁ ≤ 1 := by
  rw [← coe_integralModel_a₁ v]; exact (integralModel v.valuationSubring W).a₁.property

/-- The {name}`a₂`-coefficient of a curve with an integral model is integral. -/
theorem valuation_a₂_le_one : v W.a₂ ≤ 1 := by
  rw [← coe_integralModel_a₂ v]; exact (integralModel v.valuationSubring W).a₂.property

/-- The {name}`a₃`-coefficient of a curve with an integral model is integral. -/
theorem valuation_a₃_le_one : v W.a₃ ≤ 1 := by
  rw [← coe_integralModel_a₃ v]; exact (integralModel v.valuationSubring W).a₃.property

/-- The {name}`a₄`-coefficient of a curve with an integral model is integral. -/
theorem valuation_a₄_le_one : v W.a₄ ≤ 1 := by
  rw [← coe_integralModel_a₄ v]; exact (integralModel v.valuationSubring W).a₄.property

/-- The {name}`a₆`-coefficient of a curve with an integral model is integral. -/
theorem valuation_a₆_le_one : v W.a₆ ≤ 1 := by
  rw [← coe_integralModel_a₆ v]; exact (integralModel v.valuationSubring W).a₆.property

/-- For $`v(x) > 1`, the right-hand side of the Weierstrass equation has valuation $`v(x)^3`: the
$`x^3` term strictly dominates the rest. This is {name}`Valuation.map_cubic_eq_of_one_lt` at the
coefficients {name}`a₂`, {name}`a₄`, {name}`a₆`, whose integrality the model supplies. -/
private lemma valuation_rhs_eq {x : F} (hA1 : 1 < v x) :
    v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = v x ^ 3 := by
  convert v.map_cubic_eq_of_one_lt (valuation_a₂_le_one (W := W) v)
    (valuation_a₄_le_one (W := W) v) (valuation_a₆_le_one (W := W) v) hA1 using 2
  ring

/-- When $`v(y)` dominates $`v(x)` and exceeds $`1`, the left-hand side of the Weierstrass equation
has valuation $`v(y)^2`: the $`y^2` term strictly dominates the rest. -/
private lemma valuation_lhs_eq {x y : F} (hAB : v x < v y) (hB1 : 1 < v y) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v y ^ 2 := by
  set B := v y
  have h2 : v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc v W.a₁ * v x * B ≤ 1 * v x * B :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) le_rfl) le_rfl
      _ = v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc v W.a₃ * B ≤ 1 * B := mul_le_mul' (valuation_a₃_le_one v) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact v.map_add_lt h2 h3), map_pow]

/-- A common bound $`C \ge 1` on $`v(x)` and $`v(y)` bounds the left-hand side of the Weierstrass
equation by $`C^2`. -/
private lemma valuation_lhs_le {x y : F} {C : Γ₀} (hxC : v x ≤ C) (hyC : v y ≤ C) (h1C : 1 ≤ C) :
    v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine v.map_add_le ?_ (v.map_add_le ?_ ?_)
  · rw [map_pow]
    exact pow_le_pow_left hyC 2
  · rw [map_mul, map_mul]
    calc v W.a₁ * v x * v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valuation_a₁_le_one v) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc v W.a₃ * v y ≤ 1 * C := mul_le_mul' (valuation_a₃_le_one v) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)

/-- *At a pole of {lean}`x`, the {lean}`y`-coordinate strictly dominates.* -/
theorem valuation_x_lt_valuation_y {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v x < v y := by
  by_contra hle
  rw [not_lt] at hle
  -- `v x` then bounds both coordinates, so the left-hand side is at most `v x ^ 2` while the
  -- right-hand side is exactly `v x ^ 3`.
  have hbound := valuation_lhs_le (W := W) v le_rfl hle hx.le
  rw [valuation_lhs_eq_rhs v hxy, valuation_rhs_eq (W := W) v hx] at hbound
  exact absurd hbound (not_le.2 (pow_lt_pow_right₀ hx (by lia)))

/-- *A pole of {lean}`x` forces one of {lean}`y`, of three halves the order.* On a point of the
curve whose {lean}`x`-coordinate is not integral, $`v(y)^2 = v(x)^3`: writing the valuations
additively, {lean}`x` has a pole of order $`2e` and {lean}`y` one of order $`3e`. Neither coordinate
can dominate the other by any other ratio, because the two sides of the Weierstrass equation must
agree. -/
theorem valuation_y_sq_eq_valuation_x_cube {x y : F} (hxy : W.Equation x y) (hx : 1 < v x) :
    v y ^ 2 = v x ^ 3 := by
  have hlt := valuation_x_lt_valuation_y v hxy hx
  rw [← valuation_lhs_eq (W := W) v hlt (hx.trans hlt), valuation_lhs_eq_rhs v hxy,
    valuation_rhs_eq (W := W) v hx]

/-- *An integral solution of {lean}`W` is a solution of its integral model*, and conversely. -/
@[simp]
theorem equation_integralModel_iff {x y : v.valuationSubring} :
    (integralModel v.valuationSubring W).toAffine.Equation x y ↔ W.Equation x y := by
  have h : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y ↔
      W.Equation x y := by
    rw [baseChange_integralModel_eq]
  exact (map_equation _ Subtype.val_injective x y).symm.trans h

/-- *An integral nonsingular point of {lean}`W` is a nonsingular point of its integral model*, and
conversely. -/
@[simp]
theorem nonsingular_integralModel_iff {x y : v.valuationSubring} :
    (integralModel v.valuationSubring W).toAffine.Nonsingular x y ↔ W.Nonsingular x y := by
  have h : ((integralModel v.valuationSubring W).baseChange F).toAffine.Nonsingular x y ↔
      W.Nonsingular x y := by
    rw [baseChange_integralModel_eq]
  exact (map_nonsingular _ Subtype.val_injective x y).symm.trans h

/-- The negated {lean}`y`-coordinate computed in the integral model is that computed in {lean}`W`.
-/
theorem coe_negY_integralModel (x y : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.negY x y : v.valuationSubring) : F) =
      W.negY x y := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_negY (algebraMap v.valuationSubring F) x y).symm

/-- The $`x`-coordinate of a sum computed in the integral model is that computed in {lean}`W`. -/
theorem coe_addX_integralModel (x₁ x₂ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addX x₁ x₂ ℓ : v.valuationSubring) : F) =
      W.addX x₁ x₂ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addX (algebraMap v.valuationSubring F) x₁ x₂ ℓ).symm

/-- The $`y`-coordinate of a sum computed in the integral model is that computed in {lean}`W`. -/
@[simp]
theorem coe_addY_integralModel (x₁ x₂ y₁ ℓ : v.valuationSubring) :
    (((integralModel v.valuationSubring W).toAffine.addY x₁ x₂ y₁ ℓ : v.valuationSubring) : F) =
      W.addY x₁ x₂ y₁ ℓ := by
  conv_rhs => rw [← baseChange_integralModel_eq v.valuationSubring W]
  exact (map_addY (algebraMap v.valuationSubring F) x₁ y₁ x₂ ℓ).symm

/-- *The slope of a chord with integral $`x`-coordinates is integral.* If {lean}`x₁`, {lean}`x₂` and
the $`x`-coordinate $`x_3 = \mathcal{l}^2 + a_1 \mathcal{l} - a_2 - x_1 - x_2` of the third
intersection point are integral, then so is {lean}`ℓ`: otherwise
$`v(\mathcal{l} + a_1) = v(\mathcal{l})`, and
$`\mathcal{l} (\mathcal{l} + a_1) = x_3 + a_2 + x_1 + x_2` would have valuation
$`v(\mathcal{l})^2 > 1`. -/
theorem valuation_le_one_of_valuation_addX_le_one {x₁ x₂ ℓ : F} (h₁ : v x₁ ≤ 1)
    (h₂ : v x₂ ≤ 1) (h₃ : v (W.addX x₁ x₂ ℓ) ≤ 1) : v ℓ ≤ 1 := by
  by_contra! hℓ
  have hsum : ℓ * (ℓ + W.a₁) = W.addX x₁ x₂ ℓ + W.a₂ + x₁ + x₂ := by
    rw [addX]
    ring
  have hle : v (ℓ * (ℓ + W.a₁)) ≤ 1 := by
    rw [hsum]
    exact v.map_add_le (v.map_add_le (v.map_add_le h₃ (valuation_a₂_le_one v)) h₁) h₂
  rw [map_mul, v.map_add_eq_of_lt_left ((valuation_a₁_le_one v).trans_lt hℓ)] at hle
  exact hle.not_gt (one_lt_mul_self_iff.mpr hℓ)

/-- *An integral {lean}`x`-coordinate forces an integral {lean}`y`-coordinate*, over any value
group. -/
theorem valuation_y_le_one_of_valuation_x_le_one {x y : F} (hxy : W.Equation x y)
    (hx : v x ≤ 1) : v y ≤ 1 := by
  have hxy' : ((integralModel v.valuationSubring W).baseChange F).toAffine.Equation x y := by
    rw [baseChange_integralModel_eq]; exact hxy
  have hy : _root_.IsIntegral v.valuationSubring y :=
    _root_.WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x _ hxy'
      (isIntegral_algebraMap
        (x := (⟨x, (Valuation.mem_valuationSubring_iff v x).mpr hx⟩ : v.valuationSubring)))
  exact (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp hy

end Integral

end Coefficients

/-! ### The dichotomy, over a discretely valued field

This is where $`\Gamma_0 = \mathbb{Z}^{m0}` is used: the parity argument that rules out
$`v(x) = \exp 1` needs the value group to be $`\mathbb{Z}`. The bounds above are applied at
$`\Gamma_0 = \mathbb{Z}^{m0}`. -/

section Discrete

variable (v : Valuation F ℤᵐ⁰) {W : Affine F}

section Integral

variable [WeierstrassCurve.IsIntegral v.valuationSubring W]

/-- *No affine point has $`v(x) = \exp 1`*: the {lean}`x`-coordinate has no pole of order one.

The pole relation $`v(y)^2 = v(x)^3` would give $`2 \log(v(y)) = 3`, which is impossible over
$`\mathbb{Z}`. -/
private lemma valuation_ne_exp_one {x y : F} (hxy : W.Equation x y) : v x ≠ exp (1 : ℤ) := by
  intro hx
  have h := congrArg log (valuation_y_sq_eq_valuation_x_cube v hxy (by simp [hx]))
  simp only [hx, log_pow, log_exp, nsmul_eq_mul] at h
  omega

/-- The {lean}`x`-half of the dichotomy: an {lean}`x`-coordinate whose pole has order less than two
is integral. Its valuation is a power of {name}`exp`, the exponent is at most $`1` by hypothesis,
and {name}`valuation_ne_exp_one` rules the exponent $`1` out. -/
private lemma valuation_x_le_one_of_lt_exp_two {x y : F} (hxy : W.Equation x y)
    (hx : v x < exp (2 : ℤ)) : v x ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · exact h0 ▸ zero_le
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, v x = exp a := ⟨_, (exp_log h0).symm⟩
    have ha1 : a ≤ 1 := by
      by_contra hlt
      exact absurd (ha ▸ exp_le_exp.mpr (by lia : (2 : ℤ) ≤ a)) (not_le.mpr hx)
    rcases eq_or_lt_of_le ha1 with h1 | h1
    · exact absurd (by rw [ha, h1]) (valuation_ne_exp_one v hxy)
    · rw [ha]
      exact exp_le_one_iff.mpr (by lia)

/-- *An affine point whose {lean}`x`-coordinate has pole order less than two is integral.*

The {lean}`x`-coordinate of an affine point of {lean}`W` is either integral or has a pole of order
at least two, and in the former case the {lean}`y`-coordinate is integral too. -/
theorem valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two {x y : F}
    (hxy : W.Equation x y) (hx : v x < exp (2 : ℤ)) : v x ≤ 1 ∧ v y ≤ 1 := by
  have hA1 := valuation_x_le_one_of_lt_exp_two v hxy hx
  exact ⟨hA1, valuation_y_le_one_of_valuation_x_le_one v hxy hA1⟩

end Integral

end Discrete

end WeierstrassCurve.Affine
