/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Limits
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# The modulus and the complementary modulus of the theta functions

The modulus and the complementary modulus attached to $`\tau` are the quotients of theta constants

  $`k = \theta_2^2(0|\tau)/\theta_3^2(0|\tau)`,  $`k' = \theta_4^2(0|\tau)/\theta_3^2(0|\tau)`

(DLMF 20.9.1, 22.2.2). For {forward_lean (ns := TauCeti)}`0 < (τ : ℂ).im` they satisfy
$`k^2 + k'^2 = 1`, by Jacobi's quartic identity
$`\theta_3^4(0|\tau) = \theta_2^4(0|\tau) + \theta_4^4(0|\tau)`. For
{forward_lean (ns := TauCeti)}`(τ : ℂ).im ≤ 0` both are $`0`.

## Main definitions

* {forward_lean}`TauCeti.thetaModulus τ`: the modulus $`k`.
* {forward_lean}`TauCeti.thetaComplModulus τ`: the complementary modulus $`k'`.

## Main results

* {forward}`TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`: $`k^2 + k'^2 = 1`.
* {forward}`TauCeti.one_add_thetaComplModulus_ne_zero`: $`1 + k' \ne 0` for every $`\tau`.
* {forward}`TauCeti.thetaModulus_ne_zero`, {forward}`TauCeti.thetaComplModulus_ne_zero`: $`k \ne 0`
  and $`k' \ne 0` for {forward_lean (ns := TauCeti)}`0 < (τ : ℂ).im`.
* {forward}`TauCeti.thetaModulus_neg_inv`, {forward}`TauCeti.thetaComplModulus_neg_inv`: inversion
  interchanges the modulus and complementary modulus.
* {forward}`TauCeti.tendsto_thetaModulus_comap_im_atTop`,
  {forward}`TauCeti.tendsto_thetaComplModulus_comap_im_atTop`: $`k \to 0` and $`k' \to 1` as
  $`im \tau \to \infty`.
* {forward}`TauCeti.differentiableAt_thetaModulus`,
  {forward}`TauCeti.differentiableAt_thetaComplModulus`: $`k` and $`k'` are holomorphic on the upper
  half-plane.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.61.
* D. F. Lawden, _Elliptic Functions and Applications_, (2.1.7).
* NIST _Digital Library of Mathematical Functions_, 20.9.1, 22.2.2.
-/

public section

open Complex

namespace TauCeti

/-- The modulus $`k = \theta_2^2(0|\tau)/\theta_3^2(0|\tau)` attached to {lean}`τ`. It is $`0` for
{lean}`τ.im ≤ 0`. -/
noncomputable def thetaModulus (τ : ℂ) : ℂ := jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The complementary modulus $`k' = \theta_4^2(0|\tau)/\theta_3^2(0|\tau)` attached to {lean}`τ`.
It is $`0` for {lean}`τ.im ≤ 0`. -/
noncomputable def thetaComplModulus (τ : ℂ) : ℂ :=
  jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2

/-- The defining formula of the modulus $`k`. -/
theorem thetaModulus_def (τ : ℂ) :
    thetaModulus τ = jacobiThetaTwo 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The defining formula of the complementary modulus $`k'`. -/
theorem thetaComplModulus_def (τ : ℂ) :
    thetaComplModulus τ = jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 := (rfl)

/-- The modulus $`k` is $`0` for {lean}`τ.im ≤ 0`. -/
theorem thetaModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaModulus τ = 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_undef _ hτ]

/-- The complementary modulus $`k'` is $`0` for {lean}`τ.im ≤ 0`. -/
theorem thetaComplModulus_undef {τ : ℂ} (hτ : τ.im ≤ 0) : thetaComplModulus τ = 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_undef _ hτ]

/-- The modulus $`k` does not vanish for {lean}`0 < τ.im`. -/
theorem thetaModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaModulus τ ≠ 0 := by
  simp [thetaModulus_def, jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- The complementary modulus $`k'` does not vanish for {lean}`0 < τ.im`. -/
theorem thetaComplModulus_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaComplModulus τ ≠ 0 := by
  simp [thetaComplModulus_def, jacobiThetaFour_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ]

/-- $`k^2 + k'^2 = 1` (DLMF 20.9.1), from Jacobi's quartic identity
$`\theta_3^4(0|\tau) = \theta_2^4(0|\tau) + \theta_4^4(0|\tau)`. -/
@[simp]
theorem thetaModulus_sq_add_thetaComplModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaModulus τ ^ 2 + thetaComplModulus τ ^ 2 = 1 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [thetaModulus_def, thetaComplModulus_def]
  field_simp
  linear_combination -(jacobiThetaThree_zero_pow_four τ)

/-- $`1 + k' \ne 0` for every {lean}`τ`: for {lean}`0 < τ.im`, $`k' = -1` would give
$`k^2 = 1 - k'^2 = 0`, and for {lean}`τ.im ≤ 0` one has $`k' = 0`. -/
theorem one_add_thetaComplModulus_ne_zero (τ : ℂ) : 1 + thetaComplModulus τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [thetaComplModulus_undef hτ]
  refine fun h ↦ thetaModulus_ne_zero hτ ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linear_combination thetaModulus_sq_add_thetaComplModulus_sq hτ + (1 - thetaComplModulus τ) * h

/-- *The modulus at $`-1/\tau`*: $`k(-1/\tau) = k'(\tau)`, for every {lean}`τ`. -/
@[simp]
theorem thetaModulus_neg_inv (τ : ℂ) : thetaModulus (-1 / τ) = thetaComplModulus τ := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [thetaModulus_undef, thetaComplModulus_undef]
  rw [thetaModulus_def, thetaComplModulus_def, jacobiThetaTwo_zero_neg_inv,
    jacobiThetaThree_zero_neg_inv, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (neg_I_mul_cpow_half_ne_zero hτ))]

/-- *The complementary modulus at $`-1/\tau`*: $`k'(-1/\tau) = k(\tau)`, for every {lean}`τ`. It is
the modulus law at $`-1/\tau`, since $`\tau \mapsto -1/\tau` is an involution. -/
@[simp]
theorem thetaComplModulus_neg_inv (τ : ℂ) : thetaComplModulus (-1 / τ) = thetaModulus τ := by
  simpa [neg_div] using (thetaModulus_neg_inv (-1 / τ)).symm

open Filter Topology
open scoped Real

/-- $`k'(\tau) \to 1` as $`im \tau \to \infty`. -/
theorem tendsto_thetaComplModulus_comap_im_atTop :
    Tendsto thetaComplModulus (comap im atTop) (𝓝 1) := by
  have h₃ := tendsto_jacobiThetaThree_zero_comap_im_atTop
  have h := (tendsto_jacobiThetaFour_zero_comap_im_atTop.pow 2).div (h₃.pow 2) (by simp)
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (thetaComplModulus_def τ).symm

/-- $`k(\tau) \to 0` as $`im \tau \to \infty`, since $`k^2 = 1 - k'^2` and $`k' \to 1`. -/
theorem tendsto_thetaModulus_comap_im_atTop :
    Tendsto thetaModulus (comap im atTop) (𝓝 0) := by
  have h : Tendsto (fun τ ↦ 1 - thetaComplModulus τ ^ 2) (comap im atTop) (𝓝 0) := by
    simpa using (tendsto_thetaComplModulus_comap_im_atTop.pow 2).const_sub 1
  have hsq : Tendsto (fun τ ↦ thetaModulus τ ^ 2) (comap im atTop) (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with τ hτ
    rw [← thetaModulus_sq_add_thetaComplModulus_sq hτ, add_sub_cancel_right]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hsq.norm

/-- The complementary modulus $`k'` is holomorphic on the upper half-plane. -/
theorem differentiableAt_thetaComplModulus {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaComplModulus τ := by
  have h₃ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaThree 0 σ) τ :=
    by simpa only [jacobiThetaThree_def] using differentiableAt_jacobiTheta₂_snd (0 / π) hτ
  have h₄ : DifferentiableAt ℂ (fun σ ↦ jacobiThetaFour 0 σ) τ :=
    by simpa only [jacobiThetaFour_def] using differentiableAt_jacobiTheta₂_snd (0 / π + 1 / 2) hτ
  rw [funext thetaComplModulus_def]
  exact (h₄.pow 2).div (h₃.pow 2) (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))

/-- The modulus $`k` is holomorphic on the upper half-plane, since $`k(\tau) = k'(-1/\tau)`. -/
theorem differentiableAt_thetaModulus {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ thetaModulus τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  rw [← funext thetaComplModulus_neg_inv]
  exact (differentiableAt_thetaComplModulus (im_neg_one_div_pos hτ)).comp τ
    (by fun_prop (disch := exact hτ₀))

end TauCeti
