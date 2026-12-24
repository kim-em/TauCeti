/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.HeatEquation
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat equation for the theta functions

Mathlib's two-variable theta function $`\theta(z, \tau)` = {name}`jacobiTheta₂` $`z` $`\tau` =
$`\sum_{n\in\mathbb{Z}} e^{2\pi i n z + \pi i n^2 \tau}` satisfies the heat equation
$`\partial\theta/\partial\tau = (4\pi i)^{-1} \partial^2\theta/\partial z^2` for
$`0 < \operatorname{Im} \tau` ({name}`TauCeti.hasDerivAt_jacobiTheta₂_snd`). In the variable
$`z/\pi` of Jacobi's four theta functions this becomes (DLMF 20.13.1)

  $`\partial\theta_j/\partial\tau (z|\tau) = -(i\pi/4) \partial^2\theta_j/\partial z^2 (z|\tau)`,
  $`j = 1, 2, 3, 4`.

The functions $`\theta_1` and $`\theta_2` carry the multiplier $`e^{iz + i\pi\tau/4}` and the shift
$`\tau/2` in the argument; both are instances of
$`e^{2ibz + i\pi b^2\tau} \theta(z/\pi + c + b\tau, \tau)`, which satisfies the same equation for
all complex $`b` and $`c` ({name}`TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`).

The equations are stated for $`\operatorname{Im} \tau \ne 0`: for $`\operatorname{Im} \tau < 0` all
these functions are Mathlib's junk value $`0` near $`\tau`, so both sides vanish, while on the real
axis $`\sigma \mapsto \theta(0, \sigma)` is not even continuous (it is $`0` at $`\sigma = 0` and at
least $`1` at $`\sigma = it`, $`t > 0`).

## Main results

* {forward}`TauCeti.hasDerivAt_jacobiThetaOne_snd`, …,
  {forward}`TauCeti.hasDerivAt_jacobiThetaFour_snd`: the heat equation for
  $`\theta_1, \ldots, \theta_4` (DLMF 20.13.1).

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.4.
* K. Chandrasekharan, _Elliptic Functions_, Ch. V, (4.1).
* NIST _Digital Library of Mathematical Functions_, 20.13.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- *The heat equation for $`\theta_3`* (DLMF 20.13.1): for {lean}`τ.im ≠ 0`,
$`\partial\theta_3/\partial\tau (z|\tau) = -(i\pi/4) \partial^2\theta_3/\partial z^2 (z|\tau)`. -/
theorem hasDerivAt_jacobiThetaThree_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaThree z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaThree w τ) z) τ := by
  simpa [jacobiThetaThree_def] using hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 0 z hτ

/-- *The heat equation for $`\theta_4`* (DLMF 20.13.1): for {lean}`τ.im ≠ 0`,
$`\partial\theta_4/\partial\tau (z|\tau) = -(i\pi/4) \partial^2\theta_4/\partial z^2 (z|\tau)`. -/
theorem hasDerivAt_jacobiThetaFour_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaFour z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaFour w τ) z) τ := by
  simpa [jacobiThetaFour_def] using
    hasDerivAt_cexp_mul_jacobiTheta₂_snd 0 (1 / 2) z hτ

/-- $`\theta_2` as the shifted theta function
$`e^{2ibz + i\pi b^2\tau} \theta(z/\pi + c + b\tau, \tau)` with $`b = 1/2`, $`c = 0`. -/
private theorem jacobiThetaTwo_eq_cexp_mul (z τ : ℂ) :
    jacobiThetaTwo z τ = cexp (2 * I * (1 / 2) * z + π * I * (1 / 2) ^ 2 * τ) *
      jacobiTheta₂ (z / π + 0 + 1 / 2 * τ) τ := by
  rw [jacobiThetaTwo_def, thetaMultiplier_def]
  congr 2 <;> ring

/-- *The heat equation for $`\theta_2`* (DLMF 20.13.1): for {lean}`τ.im ≠ 0`,
$`\partial\theta_2/\partial\tau (z|\tau) = -(i\pi/4) \partial^2\theta_2/\partial z^2 (z|\tau)`. -/
theorem hasDerivAt_jacobiThetaTwo_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaTwo z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaTwo w τ) z) τ := by
  simp only [jacobiThetaTwo_eq_cexp_mul]
  exact hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) 0 z hτ

/-- *The heat equation for $`\theta_1`* (DLMF 20.13.1): for {lean}`τ.im ≠ 0`,
$`\partial\theta_1/\partial\tau (z|\tau) = -(i\pi/4) \partial^2\theta_1/\partial z^2 (z|\tau)`. -/
theorem hasDerivAt_jacobiThetaOne_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ ↦ jacobiThetaOne z σ)
      (-(I * π / 4) * deriv^[2] (fun w ↦ jacobiThetaOne w τ) z) τ := by
  -- `θ₁` is `-i` times the shifted theta function with `b = c = 1/2`
  have h (w σ : ℂ) : jacobiThetaOne w σ = -I * (cexp (2 * I * (1 / 2) * w +
      π * I * (1 / 2) ^ 2 * σ) * jacobiTheta₂ (w / π + 1 / 2 + 1 / 2 * σ) σ) := by
    rw [jacobiThetaOne_def, thetaMultiplier_def, mul_assoc]
    congr 3 <;> ring
  simp only [h, Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_const_mul_field']
  exact (hasDerivAt_cexp_mul_jacobiTheta₂_snd (1 / 2) (1 / 2) z hτ).const_mul (-I)
    |>.congr_deriv
    (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; ring)

end TauCeti
