/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import scripts.DocRoles

set_option doc.verso true

/-!
# Spherical Hankel functions and the modified spherical Bessel function $`k_n`

For $`n \in \mathbb{N}` the spherical Bessel functions of the third kind and the modified spherical
Bessel function of the third kind are

$`h^{(1)}_n = j_n + i y_n`, $`h^{(2)}_n = j_n - i y_n`,
$`k_n = (-1)^{n+1} (\pi/2) (i^{(1)}_n - i^{(2)}_n)`,

built from the four series-defined functions $`j_n`, $`y_n`, $`i^{(1)}_n`, $`i^{(2)}_n`. They are
holomorphic off $`0` and take junk values at $`0`. On the slit plane they are Bessel functions of
half-odd order (DLMF 10.47.5, 10.47.6 and 10.47.9):

$`h^{(1)}_n(z) = (\pi/(2z))^{1/2} H^{(1)}_{n+1/2}(z)`,
$`h^{(2)}_n(z) = (\pi/(2z))^{1/2} H^{(2)}_{n+1/2}(z)`, $`k_n(z) = (\pi/(2z))^{1/2} K_{n+1/2}(z)`;

the last one because $`\sin((n + 1/2)\pi) = (-1)^n`, so that $`K_{n+1/2}` is
$`(-1)^n (\pi/2) (I_{-n-1/2} - I_{n+1/2})`.

The relations of $`h^{(1)}_n`, $`h^{(2)}_n` and $`k_n` at $`-z` and $`iz` (DLMF §10.47(iv) and
§10.47(v)) follow algebraically from the reflection formulas and the relations at $`iz` for $`j_n`,
$`y_n`, $`i^{(1)}_n`, $`i^{(2)}_n` ({name}`Complex.sphericalBesselJ_neg`,
{name}`Complex.sphericalBesselJ_I_mul`, ...). Their analyticity off $`0` is that of the four
constituents. The spherical Bessel equation for $`h^{(1)}_n`, $`h^{(2)}_n` (DLMF 10.47.1) and the
modified equation for $`k_n` (DLMF 10.47.2) follow from the equations for $`j_n`, $`y_n`,
$`i^{(1)}_n`, $`i^{(2)}_n` by linearity, at every point of $`\mathbb{C}`: at $`z = 0` they reduce to
$`n(n + 1) w(0) = 0`.

## Main definitions

* {forward}`Complex.sphericalHankelH1`, {forward}`Complex.sphericalHankelH2`: $`h^{(1)}_n` and
  $`h^{(2)}_n`;
* {forward}`Complex.modifiedSphericalBesselK`: $`k_n`.

## Main results

* {forward}`Complex.sphericalHankelH1_eq_hankelH1`,
  {forward}`Complex.sphericalHankelH2_eq_hankelH2`: DLMF 10.47.5 and 10.47.6;
* {forward}`Complex.modifiedSphericalBesselK_eq_besselK`: DLMF 10.47.9;
* {forward}`Complex.sphericalHankelH1_zero_eq_neg_I_mul_exp_div`,
  {forward}`Complex.sphericalHankelH2_zero_eq_I_mul_exp_neg_div`,
  {forward}`Complex.modifiedSphericalBesselK_zero_eq_exp_neg_div`: $`h^{(1)}_0(z) = -i e^{iz}/z`,
  $`h^{(2)}_0(z) = i e^{-iz}/z`
  and $`k_0(z) = (\pi/2) e^{-z}/z` (DLMF 10.49.6, 10.49.7 and 10.49.13 at order zero);
* {forward}`Complex.modifiedSphericalBesselK_eq_sphericalHankelH1`,
  {forward}`Complex.modifiedSphericalBesselK_eq_sphericalHankelH2`: the interrelations at $`iz`;
* {forward}`Complex.sphericalHankelH1_neg`, {forward}`Complex.sphericalHankelH2_neg`,
  {forward}`Complex.modifiedSphericalBesselK_neg`: the reflection formulas;
* {forward}`Complex.analyticAt_sphericalHankelH1`, {forward}`Complex.analyticAt_sphericalHankelH2`,
  {forward}`Complex.analyticAt_modifiedSphericalBesselK`: analyticity off zero;
* {forward}`Complex.sphericalHankelH1_ode`, {forward}`Complex.sphericalHankelH2_ode`: DLMF 10.47.1;
* {forward}`Complex.modifiedSphericalBesselK_ode`: DLMF 10.47.2.

## References

* _NIST Digital Library of Mathematical Functions_, 10.47, {url}`https://dlmf.nist.gov/10.47`,
  and 10.49, {url}`https://dlmf.nist.gov/10.49`.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (6.64) and §10.3.2.
-/

public section

open scoped Real

namespace Complex

/-- The spherical Bessel function of the third kind $`h^{(1)}_n = j_n + i y_n` (DLMF 10.47.10). -/
noncomputable def sphericalHankelH1 (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z + I * sphericalBesselY n z

/-- The spherical Bessel function of the third kind $`h^{(2)}_n = j_n - i y_n` (DLMF 10.47.10). -/
noncomputable def sphericalHankelH2 (n : ℕ) (z : ℂ) : ℂ :=
  sphericalBesselJ n z - I * sphericalBesselY n z

/-- The modified spherical Bessel function of the third kind
$`k_n = (-1)^{n+1} (\pi/2) (i^{(1)}_n - i^{(2)}_n)` (DLMF 10.47.11), equal on the slit plane to
$`(\pi/(2z))^{1/2} K_{n+1/2}(z)` (DLMF 10.47.9). -/
noncomputable def modifiedSphericalBesselK (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * ((π : ℂ) / 2) *
    (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z)

/-- The defining expression for {lean}`sphericalHankelH1 n z`. -/
theorem sphericalHankelH1_def (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z = sphericalBesselJ n z + I * sphericalBesselY n z := by rfl

/-- The defining expression for {lean}`sphericalHankelH2 n z`. -/
theorem sphericalHankelH2_def (n : ℕ) (z : ℂ) :
    sphericalHankelH2 n z = sphericalBesselJ n z - I * sphericalBesselY n z := by rfl

/-- The defining expression for {lean}`modifiedSphericalBesselK n z`. -/
theorem modifiedSphericalBesselK_def (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = (-1 : ℂ) ^ (n + 1) * ((π : ℂ) / 2) *
      (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z) := by rfl

/-- $`h^{(1)}_n + h^{(2)}_n = 2 j_n`. -/
theorem sphericalHankelH1_add_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z + sphericalHankelH2 n z = 2 * sphericalBesselJ n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def]
  ring

/-- $`h^{(1)}_n - h^{(2)}_n = 2i y_n`. -/
theorem sphericalHankelH1_sub_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n z - sphericalHankelH2 n z = 2 * I * sphericalBesselY n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def]
  ring

/-! ### Relations to the Bessel functions of half-odd order -/

/-- On the slit plane, $`h^{(1)}_n(z) = (\pi/(2z))^{1/2} H^{(1)}_{n+1/2}(z)` (DLMF 10.47.5). -/
theorem sphericalHankelH1_eq_hankelH1 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalHankelH1 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH1 ((n : ℂ) + 1 / 2) z := by
  rw [sphericalHankelH1_def, sphericalBesselJ_eq_besselJ n hz, sphericalBesselY_eq_besselY n hz,
    hankelH1_def]
  ring

/-- On the slit plane, $`h^{(2)}_n(z) = (\pi/(2z))^{1/2} H^{(2)}_{n+1/2}(z)` (DLMF 10.47.6). -/
theorem sphericalHankelH2_eq_hankelH2 (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalHankelH2 n z = (π / (2 * z)) ^ (1 / 2 : ℂ) * hankelH2 ((n : ℂ) + 1 / 2) z := by
  rw [sphericalHankelH2_def, sphericalBesselJ_eq_besselJ n hz, sphericalBesselY_eq_besselY n hz,
    hankelH2_def]
  ring

/-- On the slit plane, $`k_n(z) = (\pi/(2z))^{1/2} K_{n+1/2}(z)` (DLMF 10.47.9). -/
theorem modifiedSphericalBesselK_eq_besselK (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    modifiedSphericalBesselK n z =
      (π / (2 * z)) ^ (1 / 2 : ℂ) * besselK ((n : ℂ) + 1 / 2) z := by
  have hsin : sin (((n : ℂ) + 1 / 2) * π) = (-1) ^ n := by
    simpa using sin_intCast_add_one_half_mul_pi n
  have hν : ∀ k : ℤ, (n : ℂ) + 1 / 2 ≠ k := fun k => by
    exact_mod_cast TauCeti.intCast_add_one_half_ne_intCast (n : ℤ) k
  rw [besselK_eq_div_sin hν, hsin, div_eq_mul_inv _ ((-1 : ℂ) ^ n), ← inv_pow, inv_neg_one,
    modifiedSphericalBesselK_def, modifiedSphericalBesselI1_eq_besselI n hz,
    modifiedSphericalBesselI2_eq_besselI n hz]
  ring

/-! ### Order zero -/

/-- For $`z \ne 0`, $`h^{(1)}_0(z) = -i e^{iz}/z` (DLMF 10.49.6 at order zero). -/
@[simp] theorem sphericalHankelH1_zero_eq_neg_I_mul_exp_div {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 0 z = -I * cexp (I * z) / z := by
  rw [sphericalHankelH1_def, sphericalBesselJ_zero_eq_sin_div hz,
    sphericalBesselY_zero_eq_neg_cos_div, mul_comm I z, exp_mul_I]
  field_simp
  linear_combination sin z * I_sq

/-- For $`z \ne 0`, $`h^{(2)}_0(z) = i e^{-iz}/z` (DLMF 10.49.7 at order zero). -/
@[simp] theorem sphericalHankelH2_zero_eq_I_mul_exp_neg_div {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 0 z = I * cexp (-(I * z)) / z := by
  rw [sphericalHankelH2_def, sphericalBesselJ_zero_eq_sin_div hz,
    sphericalBesselY_zero_eq_neg_cos_div, mul_comm I z, ← neg_mul, exp_mul_I, cos_neg, sin_neg]
  field_simp
  linear_combination sin z * I_sq

/-- For $`z \ne 0`, $`k_0(z) = (\pi/2) e^{-z}/z` (DLMF 10.49.13). -/
@[simp] theorem modifiedSphericalBesselK_zero_eq_exp_neg_div {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK 0 z = π / 2 * cexp (-z) / z := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_zero_eq_sinh_div hz,
    modifiedSphericalBesselI2_zero_eq_cosh_div, ← cosh_sub_sinh]
  ring

/-! ### Interrelations at $`iz` -/

/-- $`k_n(z) = -(\pi/2) i^n h^{(1)}_n(iz)` (DLMF §10.47(iv)). -/
theorem modifiedSphericalBesselK_eq_sphericalHankelH1 (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = -(π / 2) * I ^ n * sphericalHankelH1 n (I * z) := by
  rw [sphericalHankelH1_def, sphericalBesselJ_I_mul, sphericalBesselY_I_mul,
    modifiedSphericalBesselK_def]
  have h : I ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  linear_combination (π / 2 * (modifiedSphericalBesselI1 n z - modifiedSphericalBesselI2 n z))
    * h + (π / 2 * modifiedSphericalBesselI2 n z * I ^ n * I ^ n) * I_sq

/-! ### Reflection formulas -/

/-- $`h^{(1)}_n(-z) = (-1)^n h^{(2)}_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem sphericalHankelH1_neg (n : ℕ) (z : ℂ) :
    sphericalHankelH1 n (-z) = (-1) ^ n * sphericalHankelH2 n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def, sphericalBesselJ_neg, sphericalBesselY_neg]
  ring

/-- $`h^{(2)}_n(-z) = (-1)^n h^{(1)}_n(z)` (DLMF §10.47(v)). -/
@[simp] theorem sphericalHankelH2_neg (n : ℕ) (z : ℂ) :
    sphericalHankelH2 n (-z) = (-1) ^ n * sphericalHankelH1 n z := by
  rw [sphericalHankelH1_def, sphericalHankelH2_def, sphericalBesselJ_neg, sphericalBesselY_neg]
  ring

/-- $`k_n(-z) = -(\pi/2) (i^{(1)}_n(z) + i^{(2)}_n(z))` (DLMF §10.47(v)). -/
@[simp] theorem modifiedSphericalBesselK_neg (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n (-z) =
      -(π / 2) * (modifiedSphericalBesselI1 n z + modifiedSphericalBesselI2 n z) := by
  rw [modifiedSphericalBesselK_def, modifiedSphericalBesselI1_neg, modifiedSphericalBesselI2_neg]
  have h := TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n
  linear_combination (-(π / 2) * (modifiedSphericalBesselI1 n z +
    modifiedSphericalBesselI2 n z)) * h

/-- $`k_n(z) = -(\pi/2) (-i)^n h^{(2)}_n(-iz)` (DLMF §10.47(iv)). -/
theorem modifiedSphericalBesselK_eq_sphericalHankelH2 (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselK n z = -(π / 2) * (-I) ^ n * sphericalHankelH2 n (-(I * z)) := by
  rw [sphericalHankelH2_neg, modifiedSphericalBesselK_eq_sphericalHankelH1, neg_pow I]
  have h := TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n
  linear_combination (π / 2 * I ^ n * sphericalHankelH1 n (I * z)) * h

/-! ### Analyticity -/

/-- $`h^{(1)}_n` is holomorphic off $`0`. -/
theorem analyticAt_sphericalHankelH1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (sphericalHankelH1 n) z := by
  rw [funext (sphericalHankelH1_def n)]
  exact (analyticAt_sphericalBesselJ n z).add
    (analyticAt_const.mul (analyticAt_sphericalBesselY n hz))

/-- $`h^{(2)}_n` is holomorphic off $`0`. -/
theorem analyticAt_sphericalHankelH2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (sphericalHankelH2 n) z := by
  rw [funext (sphericalHankelH2_def n)]
  exact (analyticAt_sphericalBesselJ n z).sub
    (analyticAt_const.mul (analyticAt_sphericalBesselY n hz))

/-- $`k_n` is holomorphic off $`0`. -/
theorem analyticAt_modifiedSphericalBesselK (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (modifiedSphericalBesselK n) z := by
  rw [funext (modifiedSphericalBesselK_def n)]
  exact analyticAt_const.mul ((analyticAt_modifiedSphericalBesselI1 n z).sub
    (analyticAt_modifiedSphericalBesselI2 n hz))

/-! ### The spherical Bessel equations -/

/-- The spherical Bessel equation (DLMF 10.47.1) for $`h^{(1)}_n`, at every complex {lean}`z`,
including the totalized value at $`0`. -/
theorem sphericalHankelH1_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalHankelH1 n) z + 2 * z * deriv (sphericalHankelH1 n) z +
      (z ^ 2 - n * (n + 1)) * sphericalHankelH1 n z = 0 := by
  simpa only [funext (sphericalHankelH1_def n), one_mul] using
    sphericalBesselJ_add_sphericalBesselY_ode n 1 I z

/-- The spherical Bessel equation (DLMF 10.47.1) for $`h^{(2)}_n`, at every complex {lean}`z`,
including the totalized value at $`0`. -/
theorem sphericalHankelH2_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (sphericalHankelH2 n) z + 2 * z * deriv (sphericalHankelH2 n) z +
      (z ^ 2 - n * (n + 1)) * sphericalHankelH2 n z = 0 := by
  simpa only [funext (sphericalHankelH2_def n), one_mul, neg_mul, sub_eq_add_neg] using
    sphericalBesselJ_add_sphericalBesselY_ode n 1 (-I) z

/-- The modified spherical Bessel equation (DLMF 10.47.2) for $`k_n`, at every complex {lean}`z`,
including the totalized value at $`0`. -/
theorem modifiedSphericalBesselK_ode (n : ℕ) (z : ℂ) :
    z ^ 2 * deriv^[2] (modifiedSphericalBesselK n) z +
      2 * z * deriv (modifiedSphericalBesselK n) z -
        (z ^ 2 + n * (n + 1)) * modifiedSphericalBesselK n z = 0 := by
  simpa only [funext (modifiedSphericalBesselK_def n), mul_sub, neg_mul, sub_eq_add_neg,
    mul_add, mul_neg] using
    modifiedSphericalBesselI1_add_modifiedSphericalBesselI2_ode n
      ((-1 : ℂ) ^ (n + 1) * (π / 2)) (-((-1 : ℂ) ^ (n + 1) * (π / 2))) z

end Complex
