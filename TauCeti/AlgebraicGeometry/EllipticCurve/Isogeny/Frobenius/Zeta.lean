/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.PowerSeries.Log.Basic
-- Proof-only: the Hasse bound `a_q² ≤ 4q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
-- Proof-only: the absolute value of a root of `X² - t X + q` when `t² ≤ 4q`.
import TauCeti.NumberTheory.WeilNumber.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The zeta function of an elliptic curve over a finite field

Let $`W` be an elliptic curve over a finite field $`F` with $`q` elements, $`\pi` its $`q`-power
Frobenius endomorphism and $`a_q = q + 1 - \#W(F)` its Frobenius trace. The zeta function of $`W` is
the formal power series

$`Z(W/F, T) = \exp\left(\sum_{n \ge 1} N_n T^n / n\right) \in \mathbb{Q}[[T]]`,

where $`N_n = \#W(\mathbb{F}_{q^n})` counts the points over an extension of degree $`n`, the point
at infinity included. Here $`N_n` is taken to be $`\deg (1 - \pi^n)`, which is the number of points
of $`W` fixed by $`\pi^n` over a separable closure, and the number of points over any extension of
$`F` of degree $`n`
({forward (full := WeierstrassCurve.coeff_finrank_logOf_zetaFunction)}`coeff_finrank_logOf_zetaFunction`).
The definition therefore depends on no chosen field with $`q^n` elements.

The zeta function is rational (Silverman V.2.4):

$`Z(W/F, T) = (1 - a_q T + q T^2) / ((1 - T) (1 - q T))`.

The traces $`t_n = q^n + 1 - N_n` of the powers of Frobenius satisfy $`t_0 = 2`, $`t_1 = a_q` and
$`t_{n+2} = a_q t_{n+1} - q t_n` ({name}`WeierstrassCurve.frobeniusPowTrace_add_two`), and an
exponential of power sums $`\sum (1 + q^n - t_n) T^n / n` with such a sequence $`t` is this rational
function ({name}`PowerSeries.subst_exp_mul_one_sub_X_mul_one_sub_C_mul_X`). No roots of
$`T^2 - a_q T + q` are introduced.

The closed form is an element {forward (full := WeierstrassCurve.zetaRatFunc)}`zetaRatFunc` of the
rational function field $`\mathbb{Q}(T)`, whose Laurent expansion is $`Z(W/F, T)`. The functional
equation $`Z(W/F, 1 / (q T)) = Z(W/F, T)` is an identity in $`\mathbb{Q}(T)`, for the substitution
$`T \mapsto 1 / (q T)` is the linear fractional transformation of $`\mathbb{Q}(T)` with coefficient
matrix {forward_lean}`!![0, 1; q, 0]` but is not an operation on power series.

The Hasse bound $`a_q^2 \le 4q` then gives the Riemann hypothesis for $`W`: every complex zero of
the numerator $`1 - a_q T + q T^2` has absolute value $`q^{-1/2}`.

## Main definitions

* {forward}`WeierstrassCurve.zetaFunction`: the zeta function $`Z(W/F, T) \in \mathbb{Q}[[T]]`.
* {forward}`WeierstrassCurve.zetaRatFunc`: the rational function
  $`(1 - a_q T + q T^2) / ((1 - T) (1 - q T))` in $`\mathbb{Q}(T)`.

## Main results

* {forward}`WeierstrassCurve.logOf_zetaFunction`: the logarithm of $`Z(W/F, T)` is
  $`\sum \deg (1 - \pi^n) T^n / n`.
* {forward}`WeierstrassCurve.coeff_finrank_logOf_zetaFunction`: for a finite extension $`E/F` of
  degree $`n`, the $`n`th coefficient of the logarithm is $`\#W(E) / n`.
* {forward}`WeierstrassCurve.zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X` and
  {forward}`WeierstrassCurve.zetaFunction_eq_mul_inv`: rationality,
  $`Z(W/F, T) = (1 - a_q T + q T^2) / ((1 - T) (1 - q T))`.
* {forward}`WeierstrassCurve.coe_zetaRatFunc`: the Laurent expansion of
  {forward (full := WeierstrassCurve.zetaRatFunc)}`zetaRatFunc` is $`Z(W/F, T)`.
* {forward}`WeierstrassCurve.mobiusAutOf_zetaRatFunc`:
  {forward (full := WeierstrassCurve.zetaRatFunc)}`zetaRatFunc` is invariant under
  $`T \mapsto 1 / (q T)`; for an elliptic curve this is the functional equation
  $`Z(W/F, 1 / (q T)) = Z(W/F, T)` in $`\mathbb{Q}(T)`.
* {forward}`WeierstrassCurve.norm_eq_inv_sqrt_card_of_one_sub_frobeniusTrace_mul_add_card_mul_sq_eq_zero`:
  the Riemann hypothesis, the zeros of $`1 - a_q T + q T^2` have absolute value $`q^{-1/2}`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], V.2.
-/

public section

open TauCeti TauCeti.Isogeny PowerSeries
open scoped LaurentSeries

namespace WeierstrassCurve

section RatFunc

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)

/-- *The zeta function as a rational function*: the element
$`(1 - a_q T + q T^2) / ((1 - T) (1 - q T))` of $`\mathbb{Q}(T)`, where $`q` is the number of
elements of {lean}`F` and $`a_q` the Frobenius trace of {lean}`W`.

For an elliptic curve its Laurent expansion is the zeta function $`Z(W/F, T)`
({forward}`coe_zetaRatFunc`). Like the Frobenius trace, the formula is defined at every Weierstrass
model, but only at an elliptic one is it a zeta function. -/
noncomputable def zetaRatFunc : RatFunc ℚ :=
  (1 - RatFunc.C (W.frobeniusTrace : ℚ) * RatFunc.X + RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) /
    ((1 - RatFunc.X) * (1 - RatFunc.C (Nat.card F : ℚ) * RatFunc.X))

/-- The defining equation of {name}`zetaRatFunc`. -/
theorem zetaRatFunc_def : W.zetaRatFunc =
    (1 - RatFunc.C (W.frobeniusTrace : ℚ) * RatFunc.X +
        RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) /
      ((1 - RatFunc.X) * (1 - RatFunc.C (Nat.card F : ℚ) * RatFunc.X)) :=
  (rfl)

/-- The rational function {name}`zetaRatFunc` is invariant under the substitution
$`T \mapsto 1 / (q T)`, where $`q` is the number of elements of {lean}`F`. This substitution is the
linear fractional transformation with coefficient matrix {forward_lean}`!![0, 1; q, 0]`.

The identity is algebraic and holds at every Weierstrass model. For an elliptic curve, where
{name}`zetaRatFunc` is the zeta function ({forward}`coe_zetaRatFunc`), it is *the functional
equation of the zeta function* (Silverman V.2.4): $`Z(W/F, 1 / (q T)) = Z(W/F, T)` in
$`\mathbb{Q}(T)`. -/
@[simp]
theorem mobiusAutOf_zetaRatFunc :
    RatFunc.mobiusAutOf (a := 0) (b := 1) (c := (Nat.card F : ℚ)) (d := 0)
      (by simpa using (Nat.card_pos (α := F)).ne') W.zetaRatFunc = W.zetaRatFunc := by
  set σ := RatFunc.mobiusAutOf (a := 0) (b := 1) (c := (Nat.card F : ℚ)) (d := 0)
    (by simpa using (Nat.card_pos (α := F)).ne')
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hq : RatFunc.C (Nat.card F : ℚ) ≠ 0 := by simpa using (Nat.card_pos (α := F)).ne'
  have hσX : σ RatFunc.X = 1 / (RatFunc.C (Nat.card F : ℚ) * RatFunc.X) := by
    simp [σ, RatFunc.mobiusOf_def]
  -- `σ` fixes the constants; `AlgEquiv.commutes` does not apply, since the `ℚ`-algebra structure
  -- of `ℚ(T)` it would synthesize is not the one `σ` is linear over
  have hσC (c : ℚ) : σ (RatFunc.C c) = RatFunc.C c := by
    rw [eq_ratCast RatFunc.C, map_ratCast]
  -- the numerator and the denominator are both divided by `q T²`
  have hN : σ (1 - RatFunc.C (W.frobeniusTrace : ℚ) * RatFunc.X +
      RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) =
      (1 - RatFunc.C (W.frobeniusTrace : ℚ) * RatFunc.X +
        RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) /
          (RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hσX, hσC]
    field_simp
    ring
  have hD : σ ((1 - RatFunc.X) * (1 - RatFunc.C (Nat.card F : ℚ) * RatFunc.X)) =
      (1 - RatFunc.X) * (1 - RatFunc.C (Nat.card F : ℚ) * RatFunc.X) /
          (RatFunc.C (Nat.card F : ℚ) * RatFunc.X ^ 2) := by
    simp only [map_sub, map_mul, map_one, hσX, hσC]
    field_simp
    ring
  rw [zetaRatFunc_def, map_div₀, hN, hD, div_div_div_cancel_right₀ (by positivity)]

end RatFunc

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- *The zeta function* of an elliptic curve {lean}`W` over a finite field {lean}`F` with $`q`
elements: $`Z(W/F, T) = \exp\left(\sum_{n \ge 1} N_n T^n / n\right)`, where
$`N_n = \deg (1 - \pi^n)` for the $`q`-power Frobenius endomorphism $`\pi`.

$`N_n` is the number of points of {lean}`W`, the point at infinity included, over an extension of
{lean}`F` of degree $`n` ({forward}`coeff_finrank_logOf_zetaFunction`). The zeta function is the
rational function $`(1 - a_q T + q T^2) / ((1 - T) (1 - q T))` ({forward}`zetaFunction_eq_mul_inv`).
-/
noncomputable def zetaFunction : ℚ⟦X⟧ :=
  (exp ℚ).subst (PowerSeries.mk fun n ↦
    ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree : ℚ) / n : ℚ⟦X⟧)

/-- The defining equation of {name}`zetaFunction`. -/
theorem zetaFunction_def :
    W.zetaFunction = (exp ℚ).subst (PowerSeries.mk fun n ↦
      ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree : ℚ) / n : ℚ⟦X⟧) :=
  (rfl)

/-- The power sum in the definition of the zeta function has no constant term. -/
private theorem constantCoeff_mk_degree_div :
    constantCoeff (PowerSeries.mk fun n ↦
      ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree : ℚ) / n : ℚ⟦X⟧) = 0 := by
  simp

/-- The zeta function has constant coefficient $`1`. -/
@[simp]
theorem constantCoeff_zetaFunction : constantCoeff W.zetaFunction = 1 := by
  rw [zetaFunction_def, constantCoeff_subst_exp (constantCoeff_mk_degree_div W)]

/-- *The logarithm of the zeta function* is $`\sum_{n \ge 1} \deg (1 - \pi^n) T^n / n`. -/
@[simp]
theorem logOf_zetaFunction :
    logOf W.zetaFunction =
      PowerSeries.mk fun n ↦ ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree : ℚ) / n := by
  rw [zetaFunction_def, logOf_subst_exp (constantCoeff_mk_degree_div W)]

/-- *The zeta function counts points over finite extensions*: for a finite extension $`E/F` of
degree $`n`, the $`n`th coefficient of the logarithm of $`Z(W/F, T)` is $`\#W(E) / n`, where the
count includes the point at infinity. -/
theorem coeff_finrank_logOf_zetaFunction (E : Type*) [Field E] [Finite E] [Algebra F E] :
    coeff (Module.finrank F E) (logOf W.zetaFunction) =
      ((W⁄E).pointCount : ℚ) / Module.finrank F E := by
  -- `t n = q ^ n + 1 - deg (1 - π ^ n)` is also `#E + 1 - #W(E)`, and `#E = q ^ n`
  have h := W.frobeniusPowTrace_finrank E
  rw [frobeniusPowTrace_def, frobeniusTrace_def, Module.natCard_eq_pow_finrank (K := F) (V := E),
    Nat.cast_pow] at h
  rw [logOf_zetaFunction, coeff_mk]
  congr 1
  have hdeg : ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ Module.finrank F E).degree : ℤ) =
      (W⁄E).pointCount := by
    linarith
  exact_mod_cast hdeg

/-- *Rationality of the zeta function* (Silverman V.2.4), without inverses:
$`Z(W/F, T) (1 - T) (1 - q T) = 1 - a_q T + q T^2`, where $`q` is the number of elements of
{lean}`F` and $`a_q` the Frobenius trace of {lean}`W`. -/
theorem zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X :
    W.zetaFunction * ((1 - X) * (1 - C (Nat.card F : ℚ) * X)) =
      1 - C (W.frobeniusTrace : ℚ) * X + C (Nat.card F : ℚ) * X ^ 2 := by
  have h := subst_exp_mul_one_sub_X_mul_one_sub_C_mul_X (W.frobeniusTrace : ℚ) (Nat.card F : ℚ)
    (t := fun n ↦ (W.frobeniusPowTrace n : ℚ)) (by simp) (by simp)
    (fun n ↦ by exact_mod_cast W.frobeniusPowTrace_add_two n)
  -- the power sums `(1 + q ^ n - t n) / n` are the coefficients `deg (1 - π ^ n) / n`
  have hL : (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • (1 + (Nat.card F : ℚ) ^ n - W.frobeniusPowTrace n) : ℚ⟦X⟧) =
      PowerSeries.mk fun n ↦ ((1 - Hom.ofIsogeny (frobeniusIsogeny W) ^ n).degree : ℚ) / n := by
    ext n
    simp only [coeff_mk, frobeniusPowTrace_def, smul_eq_mul]
    push_cast
    ring
  rwa [hL, ← zetaFunction_def] at h

/-- *Rationality of the zeta function* (Silverman V.2.4):
$`Z(W/F, T) = (1 - a_q T + q T^2) / ((1 - T) (1 - q T))`, where $`q` is the number of elements of
{lean}`F` and $`a_q` the Frobenius trace of {lean}`W`. -/
theorem zetaFunction_eq_mul_inv :
    W.zetaFunction = (1 - C (W.frobeniusTrace : ℚ) * X + C (Nat.card F : ℚ) * X ^ 2) *
      ((1 - X) * (1 - C (Nat.card F : ℚ) * X))⁻¹ := by
  have hP : constantCoeff ((1 - X) * (1 - C (Nat.card F : ℚ) * X) : ℚ⟦X⟧) ≠ 0 := by simp
  rw [← W.zetaFunction_mul_one_sub_X_mul_one_sub_C_mul_X, mul_assoc,
    PowerSeries.mul_inv_cancel _ hP, mul_one]

/-- *The zeta function is the Laurent expansion of {name}`zetaRatFunc`*: the rational function
$`(1 - a_q T + q T^2) / ((1 - T) (1 - q T))` in $`\mathbb{Q}(T)` expands to $`Z(W/F, T)` in
$`\mathbb{Q}((T))`. Since the expansion map $`\mathbb{Q}(T) \to \mathbb{Q}((T))` is injective,
{name}`zetaRatFunc` is the only rational function with this expansion. -/
@[simp]
theorem coe_zetaRatFunc : (W.zetaRatFunc : ℚ⸨X⸩) = (W.zetaFunction : ℚ⸨X⸩) := by
  have hP : constantCoeff ((1 - X) * (1 - C (Nat.card F : ℚ) * X) : ℚ⟦X⟧) ≠ 0 := by simp
  -- the expansion of the power-series inverse of the denominator is its inverse in `ℚ⸨X⸩`
  have hinv : ((((1 - X) * (1 - C (Nat.card F : ℚ) * X))⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (((1 - X) * (1 - C (Nat.card F : ℚ) * X) : ℚ⟦X⟧) : ℚ⸨X⸩)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ hP, map_one])
  rw [zetaRatFunc_def, W.zetaFunction_eq_mul_inv, map_mul, hinv, ← div_eq_mul_inv, map_div₀]
  simp

omit [W.IsElliptic] in
/-- *The Riemann hypothesis for an elliptic curve over a finite field* (Silverman V.2.4): every
complex zero {lean}`z` of the numerator $`1 - a_q T + q T^2` of the zeta function has
$`|z| = q^{-1/2}`, where $`q` is the number of elements of {lean}`F` and $`a_q` the Frobenius trace
of {lean}`W`. -/
theorem norm_eq_inv_sqrt_card_of_one_sub_frobeniusTrace_mul_add_card_mul_sq_eq_zero {z : ℂ}
    (hz : 1 - W.frobeniusTrace * z + Nat.card F * z ^ 2 = 0) :
    ‖z‖ = (√(Nat.card F : ℝ))⁻¹ := by
  have hHasse : (W.frobeniusTrace : ℝ) ^ 2 ≤ 4 * (Nat.card F : ℝ) := by
    exact_mod_cast W.frobeniusTrace_sq_le_four_mul_card
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  -- `z⁻¹` is a root of the reciprocal polynomial `X² - a_q X + q`
  have hw : z⁻¹ ^ 2 - ((W.frobeniusTrace : ℝ) : ℂ) * z⁻¹ + ((Nat.card F : ℝ) : ℂ) = 0 := by
    push_cast
    field_simp
    linear_combination hz
  have hnorm := norm_eq_sqrt_of_sq_sub_mul_add_eq_zero hHasse hw
  rw [norm_inv] at hnorm
  rw [← hnorm, inv_inv]

end WeierstrassCurve

end
