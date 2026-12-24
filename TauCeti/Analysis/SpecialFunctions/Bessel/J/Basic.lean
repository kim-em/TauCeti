/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series, circle integrals and plane integrals for {name}`Complex.besselJ`

Mathlib defines the Bessel function of the first kind {forward_lean}`Complex.besselJ ν z` through
the regularized hypergeometric function $`{}_0F_1`, establishes its parity and
$`J_{-n}(z) = (-1)^n J_n(z)` for integer orders, and proves analyticity on {name}`Complex.slitPlane`
(and on all of $`\mathbb{C}` for integer orders).

This file develops the power series, full-period circle integrals and polar plane integrals of
{name}`Complex.besselJ`, paralleling the real modified-Bessel development in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Bessel.I`:

* Power series: {forward}`Complex.hasSum_besselJ` expresses $`J_{\nu}(z)` as its alternating power
  series $`\sum_j (-1)^j (z / 2)^{2 j + \nu} / (j! \, \Gamma(j + \nu + 1))` at every $`(\nu, z)`
  without restriction, specializing to natural orders ({forward}`Complex.hasSum_besselJ_natCast`)
  and to order zero ({forward}`Complex.hasSum_besselJ_zero_left`). Splitting off the power $`z^v`
  leaves the entire function $`E_{\nu}(y) = 2^{-\nu} \, {}_0\mathbf{F}_1(; \nu + 1; -y/4)`
  ({forward}`Complex.besselJEntire`, with its power series {forward}`Complex.hasSum_besselJEntire`
  and {forward}`Complex.differentiable_besselJEntire`), with derivative $`E_{\nu}' = -E_{\nu+1}/2`
  ({forward}`Complex.hasDerivAt_besselJEntire`) and the recurrence
  $`E_{\nu}(y) = 2 (\nu + 1) E_{\nu+1}(y) - y E_{\nu+2}(y)`
  ({forward}`Complex.besselJEntire_eq_mul_sub_mul`), and $`J_{\nu}(z) = z^v E_{\nu}(z^2)`
  ({forward}`Complex.besselJ_eq_cpow_mul_besselJEntire`).
* Circle integrals: the full-period Hansen–Bessel representation
  $`\int_{-\pi}^{\pi} e^{i z \cos \theta} e^{i n \theta} \, d\theta = 2 \pi i^n J_n(z)` for every
  $`z \in \mathbb{C}` and $`n \in \mathbb{Z}` ({forward}`Complex.integral_exp_I_mul_cos_mul_exp`)
  and its $`[0, 2\pi]` form ({forward}`Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp`), proved
  via the shared Fourier-series evaluation
  {name}`Complex.hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp`, and the phase form
  $`\int_0^{2\pi} e^{i(n\theta - z \sin \theta)} \, d\theta = 2\pi J_n(z)`
  ({forward}`Complex.integral_exp_mul_sub_mul_sin_mul_I`). At order zero these give Bessel's
  integral for $`J_0`: $`\int_{-\pi}^{\pi} e^{i a \cos \theta} \, d\theta = 2 \pi J_0(a)`
  ({forward}`Complex.integral_exp_mul_cos_mul_I`) and
  $`J_0(a) = (2\pi)^{-1} \int_0^{2\pi} e^{i a \cos \theta} \, d\theta`
  ({forward}`Complex.besselJ_zero_left_eq_integral`), DLMF 10.9.1 at $`n = 0`. The right side is the
  average of the plane wave $`e^{i a \cos \varphi}` over all directions.
* Plane integrals: in polar coordinates, the plane integral of
  $`e^{i k(|z|) \operatorname{Re} z} h(|z|)` reduces to the one-dimensional integral
  $`2\pi \int_0^\infty J_0(r k(r)) h(r) r \, dr`
  ({forward}`Complex.integral_exp_re_mul_mul_I_mul_eq_integral_besselJ`). With a constant $`k` this
  is the two-dimensional Fourier transform of a radial function as a Hankel transform of order zero;
  with $`k(r) = r^2/12 + x` it is how the representation DLMF 9.11.3 of the square of the Airy
  function is derived.

## Main results

* {forward}`Complex.hasSum_besselJ`, {forward}`Complex.hasSum_besselJ_natCast`,
  {forward}`Complex.hasSum_besselJ_zero_left`
* {forward}`Complex.besselJEntire`, {forward}`Complex.hasSum_besselJEntire`,
  {forward}`Complex.differentiable_besselJEntire`, {forward}`Complex.hasDerivAt_besselJEntire`,
  {forward}`Complex.besselJEntire_eq_mul_sub_mul`,
  {forward}`Complex.besselJ_eq_cpow_mul_besselJEntire`
* {forward}`Complex.integral_exp_I_mul_cos_mul_exp`,
  {forward}`Complex.integral_zero_two_pi_exp_I_mul_cos_mul_exp`,
  {forward}`Complex.integral_exp_mul_sub_mul_sin_mul_I`
* {forward}`Complex.integral_exp_mul_cos_mul_I`, {forward}`Complex.besselJ_zero_left_eq_integral`
* {forward}`Complex.integral_exp_re_mul_mul_I_mul_eq_integral_besselJ`

## References

* NIST _Digital Library of Mathematical Functions_, §§10.2, 10.9,
  {url}`https://dlmf.nist.gov/10.2`, {url}`https://dlmf.nist.gov/10.9`.
* G. N. Watson, _A Treatise on the Theory of Bessel Functions_, 2nd ed., Cambridge University
  Press, 1944, §2.2.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-! ### Power series -/

/-- $`J_{\nu}(z)` is the sum of its alternating power series
$`\sum_j (-1)^j (z / 2)^{2 j + \nu} / (j! \, \Gamma(j + \nu + 1))` at every complex order {lean}`ν`
and argument {lean}`z`, including $`z = 0` and the nonpositive integer poles of
$`\Gamma(j + \nu + 1)` (DLMF 10.2.2). -/
theorem hasSum_besselJ (ν z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)))
      (besselJ ν z) := by
  simpa [besselJ_def, neg_one_mul] using
    hasSum_cpow_mul_regularizedHGFun_zero_singleton (-1) ν (z / 2)

/-- For a natural order {lean}`n`, $`J_n(z)` is the sum of its power series
$`\sum_j (-1)^j (z / 2)^{2 j + n} / (j! \, (j + n)!)` at every $`z \in \mathbb{C}`. -/
theorem hasSum_besselJ_natCast (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j + n) / (j ! * (j + n)!))
      (besselJ n z) := by
  simpa only [← Nat.cast_ofNat (R := ℂ) (n := 2), ← Nat.cast_mul, ← Nat.cast_add, cpow_natCast,
    Gamma_nat_eq_factorial] using hasSum_besselJ (n : ℂ) z

/-- $`J_0(z)` is the sum of its power series $`\sum_j (-1)^j (z / 2)^{2 j} / (j!)^2` at every
$`z \in \mathbb{C}`. -/
theorem hasSum_besselJ_zero_left (z : ℂ) :
    HasSum (fun j : ℕ => (-1) ^ j * (z / 2) ^ (2 * j) / (j ! : ℂ) ^ 2)
      (besselJ 0 z) := by
  simpa only [Nat.cast_zero, add_zero, sq] using hasSum_besselJ_natCast 0 z

/-- The entire function $`E_m(y) = \sum_k (-y/4)^k / (2^m k! \, \Gamma(m + k + 1))`, that is
$`2^{-m} \, {}_0\mathbf{F}_1(; m + 1; -y/4)`, with $`J_m(u) = u^m E_m(u^2)`
({forward}`Complex.besselJ_eq_cpow_mul_besselJEntire`). Unlike $`J_m`, it is entire in its argument
for every complex order {lean}`m`. -/
def besselJEntire (m y : ℂ) : ℂ :=
  regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m

/-- $`E_m(y)` is $`2^{-m} \, {}_0\mathbf{F}_1(; m + 1; -y/4)`. -/
theorem besselJEntire_def (m y : ℂ) :
    besselJEntire m y = regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m :=
  (rfl)

/-- The power series $`E_m(y) = \sum_k (-y/4)^k / (2^m k! \, \Gamma(m + k + 1))`, which converges at
every {lean}`y`, including at the poles of $`\Gamma(m + k + 1)`, where the term vanishes. -/
theorem hasSum_besselJEntire (m y : ℂ) :
    HasSum (fun k : ℕ => (-y / 4) ^ k / (2 ^ m * k ! * Gamma (m + k + 1)))
      (besselJEntire m y) := by
  refine ((hasSum_regularizedHGFun (a := 0) (b := {m + 1}) (by simp) (-y / 4)).div_const
    (2 ^ m)).congr_fun fun k => ?_
  rw [regularizedHGFunCoeff_zero_singleton, add_right_comm]
  ring

/-- $`E_m` is an entire function of its argument. -/
theorem differentiable_besselJEntire (m : ℂ) : Differentiable ℂ (besselJEntire m) :=
  ((differentiable_regularizedHGFun_of_card_le (by simp)).comp
    (differentiable_id.neg.div_const 4)).div_const _

/-- The derivative of $`E_m` is $`-E_{m+1}/2`. -/
theorem hasDerivAt_besselJEntire (m y : ℂ) :
    HasDerivAt (besselJEntire m) (-besselJEntire (m + 1) y / 2) y := by
  have hfun : besselJEntire m = fun y => regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m :=
    funext (besselJEntire_def m)
  have h2 : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [hfun]
  refine (((hasDerivAt_regularizedHGFun_zero_singleton (m + 1) (-y / 4)).comp y
    ((hasDerivAt_id y).neg.div_const 4)).div_const (2 ^ m)).congr_deriv ?_
  rw [besselJEntire_def, cpow_add _ _ two_ne_zero, cpow_one]
  field_simp
  ring

/-- The three-term recurrence of the entire Bessel function:
$`E_{\nu}(y) = 2 (\nu + 1) E_{\nu+1}(y) - y E_{\nu+2}(y)`. -/
theorem besselJEntire_eq_mul_sub_mul (ν y : ℂ) :
    besselJEntire ν y = 2 * (ν + 1) * besselJEntire (ν + 1) y - y * besselJEntire (ν + 2) y := by
  have h2 : (2 : ℂ) ^ ν ≠ 0 := by simp [cpow_eq_zero_iff]
  rw [besselJEntire_def, besselJEntire_def, besselJEntire_def, cpow_add _ _ two_ne_zero,
    cpow_add _ _ two_ne_zero, cpow_one, cpow_ofNat, show ν + 2 + 1 = ν + 1 + 2 by ring,
    regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) (-y / 4)]
  field_simp
  ring

/-- $`J_m(u) = u^m E_m(u^2)` for every complex order {lean}`m` and every complex {lean}`u`. -/
theorem besselJ_eq_cpow_mul_besselJEntire (m u : ℂ) :
    besselJ m u = u ^ m * besselJEntire m (u ^ 2) := by
  have h2 : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
  have hu : u ^ m = 2 ^ m * (u / 2) ^ m := by
    rw [← ofNat_mul_cpow, mul_div_cancel₀ _ two_ne_zero]
  rw [besselJ_def, besselJEntire_def, hu, show -u ^ 2 / 4 = -(u / 2) ^ 2 by ring]
  field_simp

/-! ### Circle-integral representations -/

/-- *Full-period Hansen–Bessel integral.* For every complex argument {lean}`z` and integer order
{lean}`n`, $`\int_{-\pi}^{\pi} e^{i z \cos \theta} e^{i n \theta} \, d\theta = 2 \pi i^n J_n(z)`. -/
theorem integral_exp_I_mul_cos_mul_exp (z : ℂ) (n : ℤ) :
    ∫ θ in -π..π, exp (I * z * Real.cos θ) * exp (n * θ * I) =
      2 * π * I ^ n * besselJ n z := by
  have hsym : I ^ n * besselJ n z = I ^ n.natAbs * besselJ n.natAbs z := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simp
    · rw [Int.cast_neg, besselJ_neg_int, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      have hI : I ^ (-(m : ℤ)) * (-1 : ℂ) ^ (m : ℤ) = I ^ m := by
        simp [← inv_pow, ← mul_pow]
      linear_combination besselJ m z * hI
  rw [mul_assoc, hsym, ← mul_assoc]
  refine (hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp (I * z) n).unique ?_
  convert (hasSum_besselJ_natCast n.natAbs z).mul_left (2 * (π : ℂ) * I ^ n.natAbs) using 2 with l
  have hdiv : I * z / 2 = I * (z / 2) := mul_div_assoc I z 2
  have hI : I ^ (2 * l + n.natAbs) = (-1) ^ l * I ^ n.natAbs := by
    rw [pow_add, pow_mul, I_sq]
  rw [hdiv, mul_pow, hI]
  ring

/-- Over $`[0, 2\pi]`,
$`\int_0^{2\pi} e^{i z \cos \theta} e^{i n \theta} \, d\theta = 2 \pi i^n J_n(z)`. -/
theorem integral_zero_two_pi_exp_I_mul_cos_mul_exp (z : ℂ) (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, exp (I * z * Real.cos θ) * exp (n * θ * I) =
      2 * π * I ^ n * besselJ n z := by
  have hper : Function.Periodic (fun θ : ℝ => exp (I * z * Real.cos θ) * exp (n * θ * I))
      (2 * π) := by
    intro θ
    have hexp : exp (n * ((θ + 2 * π : ℝ) : ℂ) * I) = exp (n * θ * I) := by
      have hsplit : (n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = n * θ * I + n * (2 * π * I) := by
        push_cast
        ring
      rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Real.cos_periodic θ, hexp]
  have hpi : -π + 2 * π = π := by ring
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, hpi, integral_exp_I_mul_cos_mul_exp] at hshift
  exact hshift

/-- *Bessel's integral in phase form.* For every integer order {lean}`n` and complex argument
{lean}`z`, $`\int_0^{2\pi} e^{i(n\theta - z \sin \theta)} \, d\theta = 2\pi J_n(z)`. It follows from
$`\int_{-\pi}^{\pi} e^{iz \cos \theta} e^{in\theta} \, d\theta = 2\pi i^n J_n(z)` by the shift
$`\theta \mapsto \theta + \pi/2`.
-/
theorem integral_exp_mul_sub_mul_sin_mul_I (n : ℤ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, exp ((n * θ - z * Real.sin θ) * I) = 2 * π * besselJ n z := by
  have hper : Function.Periodic (fun θ : ℝ => exp ((n * θ - z * Real.sin θ) * I)) (2 * π) :=
    fun θ => by
      have h : ((n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) - z * Real.sin (θ + 2 * π)) * I =
          (n * θ - z * Real.sin θ) * I + n * (2 * π * I) := by
        rw [Real.sin_add_two_pi]
        push_cast
        ring
      simp only [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  -- At `θ + π/2` the Hansen–Bessel integrand is `iⁿ` times the phase integrand at `θ`.
  have hshift (θ : ℝ) : exp (I * z * Real.cos (θ + π / 2)) * exp (n * ((θ + π / 2 : ℝ)) * I) =
      I ^ n * exp ((n * θ - z * Real.sin θ) * I) := by
    have hI : exp (n * ((π / 2 : ℝ) : ℂ) * I) = I ^ n := by
      rw [mul_assoc, exp_intCast_mul, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    rw [Real.cos_add_pi_div_two, ← hI, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  -- The shift by `π/2` maps `[−3π/2, π/2]` onto `[−π, π]`.
  have hlo : -(3 * π / 2) + π / 2 = -π := by ring
  have hhi : π / 2 + π / 2 = π := by ring
  have h := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ => exp (I * z * Real.cos θ) * exp (n * θ * I)) (π / 2) (a := -(3 * π / 2))
    (b := π / 2)
  rw [hlo, hhi, integral_exp_I_mul_cos_mul_exp] at h
  simp only [hshift, intervalIntegral.integral_const_mul] at h
  -- By periodicity, the integral over `[0, 2π]` equals the one over `[−3π/2, π/2]`.
  have hend : -(3 * π / 2) + 2 * π = π / 2 := by ring
  have hp := hper.intervalIntegral_add_eq 0 (-(3 * π / 2))
  rw [zero_add, hend] at hp
  rw [hp]
  exact mul_left_cancel₀ (zpow_ne_zero n I_ne_zero) (by rw [h]; ring)

/-- *Bessel's integral for $`J_0`, symmetric form.* For every complex {lean}`a`,
$`\int_{-\pi}^{\pi} e^{i a \cos \theta} \, d\theta = 2\pi J_0(a)`. -/
theorem integral_exp_mul_cos_mul_I (a : ℂ) :
    ∫ θ in -π..π, exp (a * Real.cos θ * I) = 2 * π * besselJ 0 a := by
  simpa only [Int.cast_zero, zero_mul, exp_zero, mul_one, zpow_zero, mul_comm I a,
    mul_right_comm a I] using integral_exp_I_mul_cos_mul_exp a 0

/-- *Bessel's integral for $`J_0`.* For every complex {lean}`a`,
$`J_0(a) = (2\pi)^{-1} \int_0^{2\pi} e^{i a \cos \theta} \, d\theta` (DLMF 10.9.1). -/
theorem besselJ_zero_left_eq_integral (a : ℂ) :
    besselJ 0 a = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, exp (a * Real.cos θ * I) := by
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := integral_zero_two_pi_exp_I_mul_cos_mul_exp a 0
  simp only [Int.cast_zero, zero_mul, exp_zero, mul_one, zpow_zero, mul_comm I a,
    mul_right_comm a I] at h
  rw [h, inv_mul_cancel_left₀ h2pi]

/-! ### Plane integrals of radial plane waves -/

open MeasureTheory Set in
/-- *Plane integrals of radial plane waves.* If the plane wave $`e^{i k(|z|) \operatorname{Re} z}`,
with a frequency $`k(|z|)` depending on the distance to the origin, times a radial weight $`h(|z|)`
is integrable on $`\mathbb{C}`, then its integral is $`2\pi \int_0^\infty J_0(r k(r)) h(r) r \, dr`.
For constant {lean}`k` this is the two-dimensional Fourier transform of a radial function, a Hankel
transform of order zero. -/
theorem integral_exp_re_mul_mul_I_mul_eq_integral_besselJ {k h : ℝ → ℂ}
    (hint : Integrable fun z : ℂ => exp (z.re * k ‖z‖ * I) * h ‖z‖) :
    ∫ z : ℂ, exp (z.re * k ‖z‖ * I) * h ‖z‖ =
      2 * π * ∫ r in Ioi (0 : ℝ), r • (besselJ 0 (r * k r) * h r) := by
  rw [hint.integral_eq_integral_circleMap 0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  -- On the circle of radius `r`, the integrand is Bessel's integrand `e^{i (r k(r)) cos θ}`.
  have hcirc (θ : ℝ) : exp ((circleMap 0 r θ).re * k ‖circleMap 0 r θ‖ * I) *
      h ‖circleMap 0 r θ‖ = exp (r * k r * Real.cos θ * I) * h r := by
    rw [norm_circleMap_zero, abs_of_pos hr, circleMap_zero]
    congr 2
    simp
    ring
  simp only [hcirc, intervalIntegral.integral_mul_const, integral_exp_mul_cos_mul_I, real_smul]
  ring

end Complex
