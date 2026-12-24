/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Units.PowEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the theta function of the Tate curve: the calibration at $`N = 3`

Let $`\theta` be the theta function with parameter $`q = q_3^3` ({name}`TauCeti.tateTheta`), for a
unit $`q_3` of a normed field $`K`, and let $`\zeta` be a unit of $`K`, a cube root of unity where
so stated. The calibration of the Weil pairing at $`N = 3` compares two functions on $`K^x`: the
function $`g_T(t) = \theta(t^3 / \zeta) / \theta(t^3)` of the point $`T = \zeta`, and the function
$`g_S(t) = t^{-1} \theta(t^3 / q_3) / \theta(t^3)` of the point $`S = q_3`. Both are quotients in
$`K`, equal to $`0` where $`\theta(t^3) = 0`, and these checks are identities between their values
on $`K^x`.

For a cube root of unity $`\zeta`, both functions are invariant under $`t \mapsto q t`, so they
descend to the multiplicative quotient $`K^x / q^{\mathbb{Z}}`. When $`K` is complete with respect
to a non-archimedean absolute value and $`\|q\| < 1`, this quotient is the Tate curve with parameter
$`q`, whose theta function is $`\theta` ({name}`TauCeti.hasSum_tateTheta`), and for $`\zeta \ne 1`
the images of $`S` and $`T` are points of order $`3`.

## Main results

* {forward (full := TauCeti.Examples.TateTheta.thetaRatio_q₃_mul)}`thetaRatio_q₃_mul`,
  {forward (full := TauCeti.Examples.TateTheta.thetaRatio_q₃_pow_three_mul)}`thetaRatio_q₃_pow_three_mul`,
  {forward (full := TauCeti.Examples.TateTheta.thetaRatio_ζ_mul)}`thetaRatio_ζ_mul`:
  $`g_T(q_3 t) = \zeta g_T(t)` for every unit $`\zeta`, and for a cube root of unity $`\zeta`,
  $`g_T(q t) = g_T(t)` and $`g_T(\zeta t) = g_T(t)`.
* {forward (full := TauCeti.Examples.TateTheta.thetaRatioForS_q₃_mul)}`thetaRatioForS_q₃_mul`,
  {forward (full := TauCeti.Examples.TateTheta.thetaRatioForS_q₃_pow_three_mul)}`thetaRatioForS_q₃_pow_three_mul`,
  {forward (full := TauCeti.Examples.TateTheta.thetaRatioForS_ζ_mul)}`thetaRatioForS_ζ_mul`,
  {forward (full := TauCeti.Examples.TateTheta.thetaRatioForS_ζ_mul_ne)}`thetaRatioForS_ζ_mul_ne`:
  $`g_S(q_3 t) = g_S(t)`, so $`g_S(q t) = g_S(t)`, and for a cube root of unity $`\zeta`,
  $`g_S(\zeta t) = \zeta^{-1} g_S(t)`, which for $`\zeta \ne 1` is not $`\zeta g_S(t)` wherever
  $`g_S(t) \ne 0`.

So where the functions do not vanish, $`g_T(q_3 t) / g_T(t) = \zeta`, the exchanged ratio
$`g_S(\zeta t) / g_S(t) = \zeta^{-1}` is a different value for $`\zeta \ne 1`, and for $`S = T` the
ratio is $`1`. When $`\zeta` is a cube root of unity and $`K^x / q^{\mathbb{Z}}` is the Tate curve,
these are the ratios $`\tau_S^* g_T / g_T`, $`\tau_T^* g_S / g_S` and $`\tau_T^* g_T / g_T` of the
calibration.

## References

* J. Tate, _A review of non-Archimedean elliptic functions_, in *Elliptic curves, modular forms,
  & Fermat's last theorem* (Hong Kong, 1993), International Press (1995), 162–184.
-/

public section

namespace TauCeti.Examples.TateTheta

variable {K : Type*} [NormedField K]

/-- The function $`g_T(t) = \theta(t^3 / \zeta) / \theta(t^3)` on $`K^x` of the point $`T = \zeta`,
where $`\theta` is the theta function with parameter $`q = q_3^3` ({name}`TauCeti.tateTheta`). As a
quotient in {lean}`K`, it is $`0` where $`\theta(t^3) = 0`. -/
noncomputable def thetaRatio (q₃ ζ t : Kˣ) : K :=
  tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)

/-- The defining quotient of $`g_T`. -/
theorem thetaRatio_def (q₃ ζ t : Kˣ) :
    thetaRatio q₃ ζ t = tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3) :=
  (rfl)

/-- The function $`g_S(t) = t^{-1} \theta(t^3 / q_3) / \theta(t^3)` on $`K^x` of the point
$`S = q_3`, where $`\theta` is the theta function with parameter $`q = q_3^3`. As a quotient in
{lean}`K`, it is $`0` where $`\theta(t^3) = 0`. -/
noncomputable def thetaRatioForS (q₃ t : Kˣ) : K :=
  (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3))

/-- The defining formula of $`g_S`. -/
theorem thetaRatioForS_def (q₃ t : Kˣ) :
    thetaRatioForS q₃ t =
      (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)) :=
  (rfl)

/-- *$`g_T(q_3 t) = \zeta g_T(t)`* for every unit {lean}`ζ`: with $`q = q_3^3`,
$`(q_3 t)^3 = q t^3`, and translation by $`q` multiplies $`\theta(t^3 a) / \theta(t^3)` by $`a^{-1}`
({name}`TauCeti.tateTheta_self_mul_div_tateTheta_self_mul`). So $`g_T(q_3 t) / g_T(t) = \zeta`
wherever $`g_T(t) \ne 0`. -/
theorem thetaRatio_q₃_mul (q₃ ζ t : Kˣ) : thetaRatio q₃ ζ (q₃ * t) = ζ * thetaRatio q₃ ζ t := by
  simp only [thetaRatio_def, mul_pow, mul_assoc, tateTheta_self_mul_div_tateTheta_self_mul,
    Units.val_inv_eq_inv_val, inv_inv]

/-- *$`g_T(q t) = g_T(t)` for a cube root of unity {lean}`ζ`*: with $`q = q_3^3`, translation by
{lean}`q₃` three times multiplies $`g_T` by $`\zeta^3 = 1`. So $`g_T` descends to
$`K^x / q^{\mathbb{Z}}`. -/
theorem thetaRatio_q₃_pow_three_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (q₃ ^ 3 * t) = thetaRatio q₃ ζ t := by
  simp only [pow_three, mul_assoc, thetaRatio_q₃_mul]
  linear_combination thetaRatio q₃ ζ t * Units.val_pow_eq_one.mpr hζ

/-- *$`g_T(\zeta t) = g_T(t)` for a cube root of unity {lean}`ζ`*, since $`(\zeta t)^3 = t^3`. -/
theorem thetaRatio_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (ζ * t) = thetaRatio q₃ ζ t := by
  simp only [thetaRatio_def, mul_pow, hζ, one_mul]

/-- *$`g_S(q_3 t) = g_S(t)`*: translation by $`q` multiplies $`\theta(t^3 / q_3) / \theta(t^3)` by
{lean}`q₃`, which the factor $`t^{-1}` cancels. -/
theorem thetaRatioForS_q₃_mul (q₃ t : Kˣ) :
    thetaRatioForS q₃ (q₃ * t) = thetaRatioForS q₃ t := by
  simp only [thetaRatioForS_def, mul_pow, mul_assoc, tateTheta_self_mul_div_tateTheta_self_mul,
    Units.val_inv_eq_inv_val, inv_inv, Units.val_mul, mul_inv_rev,
    inv_mul_cancel_left₀ q₃.ne_zero]

/-- *$`g_S(q t) = g_S(t)`* with $`q = q_3^3`: translation by {lean}`q₃` three times
({name}`thetaRatioForS_q₃_mul`). So $`g_S` descends to $`K^x / q^{\mathbb{Z}}`. -/
theorem thetaRatioForS_q₃_pow_three_mul (q₃ t : Kˣ) :
    thetaRatioForS q₃ (q₃ ^ 3 * t) = thetaRatioForS q₃ t := by
  simp only [pow_three, mul_assoc, thetaRatioForS_q₃_mul]

/-- *$`g_S(\zeta t) = \zeta^{-1} g_S(t)` for a cube root of unity {lean}`ζ`*, since
$`(\zeta t)^3 = t^3`. So the exchanged ratio is $`g_S(\zeta t) / g_S(t) = \zeta^{-1}` wherever
$`g_S(t) \ne 0`. -/
theorem thetaRatioForS_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatioForS q₃ (ζ * t) = (ζ : K)⁻¹ * thetaRatioForS q₃ t := by
  simp only [thetaRatioForS_def, mul_pow, hζ, one_mul, Units.val_mul, mul_inv, mul_assoc]

/-- *The exchanged ratio is a different value*: for a cube root of unity $`\zeta \ne 1`,
$`g_S(\zeta t) \ne \zeta g_S(t)` wherever $`g_S(t) \ne 0`. Indeed $`\zeta^{-1} = \zeta` would give
$`\zeta^2 = 1`, and then $`\zeta = \zeta^3 = 1`. -/
theorem thetaRatioForS_ζ_mul_ne (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1)
    (ht : thetaRatioForS q₃ t ≠ 0) :
    thetaRatioForS q₃ (ζ * t) ≠ ζ * thetaRatioForS q₃ t := by
  rw [thetaRatioForS_ζ_mul q₃ ζ t hζ]
  intro h
  have hinv : (ζ : K)⁻¹ = ζ := mul_right_cancel₀ ht h
  have h2 : (ζ : K) * ζ = 1 := by simpa only [hinv] using mul_inv_cancel₀ ζ.ne_zero
  exact hζ1 (Units.val_eq_one.mp
    (by linear_combination Units.val_pow_eq_one.mpr hζ - (ζ : K) * h2))

end TauCeti.Examples.TateTheta
