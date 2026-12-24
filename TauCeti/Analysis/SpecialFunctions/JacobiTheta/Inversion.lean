/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The inversion $`\tau \mapsto -1/\tau` of Jacobi's theta functions

With $`\tau' = -1/\tau` and the principal square root $`(-i\tau)^{1/2}`, Jacobi's imaginary
transformation of the four theta functions reads (DLMF 20.7.30–20.7.33)

  $`(-i\tau)^{1/2} \theta_1(z|\tau) = -i e^{i\tau' z^2/\pi} \theta_1(z\tau'|\tau')`,
  $`(-i\tau)^{1/2} \theta_2(z|\tau) = e^{i\tau' z^2/\pi} \theta_4(z\tau'|\tau')`,
  $`(-i\tau)^{1/2} \theta_3(z|\tau) = e^{i\tau' z^2/\pi} \theta_3(z\tau'|\tau')`,
  $`(-i\tau)^{1/2} \theta_4(z|\tau) = e^{i\tau' z^2/\pi} \theta_2(z\tau'|\tau')`.

The law for $`\theta_3` is Mathlib's {name}`jacobiTheta₂_functional_equation` rescaled by
$`z \mapsto z/\pi`; the other three follow from it by the half-period translations. All four hold
for every $`\tau : \mathbb{C}`: for $`\operatorname{Im}(\tau) \le 0` both sides are the junk value
$`0` (for $`\tau = 0` because $`-1/0 = 0`).

## Main results

* {forward}`TauCeti.jacobiThetaOne_neg_inv`, {forward}`TauCeti.jacobiThetaTwo_neg_inv`,
  {forward}`TauCeti.jacobiThetaThree_neg_inv`, {forward}`TauCeti.jacobiThetaFour_neg_inv`: the four
  laws above.
* {forward}`TauCeti.jacobiThetaTwo_zero_neg_inv`, {forward}`TauCeti.jacobiThetaThree_zero_neg_inv`,
  {forward}`TauCeti.jacobiThetaFour_zero_neg_inv`,
  {forward}`TauCeti.deriv_jacobiThetaOne_zero_neg_inv`: the theta constants at $`-1/\tau`.
* {forward}`TauCeti.neg_I_mul_cpow_half_ne_zero`: the factor $`(-i\tau)^{1/2}` of these laws is
  nonzero for $`\tau \ne 0`.

## Attribution

Adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF), the file Transformations.lean in its
Theta identities folder (its $`\theta_3` inversion lemma, its $`\theta_4` inversion lemma, its
$`\theta_2` inversion lemma, its $`\theta_1` inversion lemma), where they are stated for
$`0 < \operatorname{Im}(\tau)`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.51.
* E. M. Stein, R. Shakarchi, _Complex Analysis_, Ch. 10, Thm. 1.6.
* NIST _Digital Library of Mathematical Functions_, 20.7.30–20.7.33.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- *Jacobi's imaginary transformation of $`\theta_3`* (DLMF 20.7.32): with $`\tau' = -1/\tau`,
$`(-i\tau)^{1/2} \theta_3(z|\tau) = e^{i\tau' z^2/\pi} \theta_3(z\tau'|\tau')`, with the principal
square root. -/
theorem jacobiThetaThree_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaThree z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaThree (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaThree_undef]
  rw [jacobiThetaThree_def, jacobiTheta₂_functional_equation, jacobiThetaThree_def,
    show z * (-1 / τ) / π = -(z / π / τ) by field_simp, jacobiTheta₂_neg_left]
  field_simp

/-- *Jacobi's imaginary transformation of $`\theta_4`* (DLMF 20.7.33): with $`\tau' = -1/\tau`,
$`(-i\tau)^{1/2} \theta_4(z|\tau) = e^{i\tau' z^2/\pi} \theta_2(z\tau'|\tau')`. -/
theorem jacobiThetaFour_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaFour z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaTwo (z * (-1 / τ)) (-1 / τ) := by
  rw [← jacobiThetaThree_add_pi_div_two, jacobiThetaThree_neg_inv,
    show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring,
    jacobiThetaThree_add_pi_mul_div_two, thetaMultiplier_def, ← mul_assoc, ← exp_neg,
    ← exp_add]
  congr 2
  generalize -1 / τ = u
  field_simp
  ring

/-- *Jacobi's imaginary transformation of $`\theta_2`* (DLMF 20.7.31): with $`\tau' = -1/\tau`,
$`(-i\tau)^{1/2} \theta_2(z|\tau) = e^{i\tau' z^2/\pi} \theta_4(z\tau'|\tau')`. -/
theorem jacobiThetaTwo_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaTwo z τ =
      cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaFour (z * (-1 / τ)) (-1 / τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [jacobiThetaTwo_undef, jacobiThetaFour_undef]
  -- `θ₂(z|τ) = M(z|τ) θ₃(z + πτ/2|τ)` and `(z + πτ/2)τ′ = zτ′ - π/2`
  rw [← mul_inv_cancel_left₀ (thetaMultiplier_ne_zero z τ) (jacobiThetaTwo z τ),
    ← jacobiThetaThree_add_pi_mul_div_two, mul_left_comm, jacobiThetaThree_neg_inv,
    show (z + π * τ / 2) * (-1 / τ) = z * (-1 / τ) - π / 2 by field_simp; ring,
    ← jacobiThetaFour_add_pi_div_two (z * (-1 / τ) - π / 2), sub_add_cancel, thetaMultiplier_def,
    ← mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

/-- *Jacobi's imaginary transformation of $`\theta_1`* (DLMF 20.7.30): with $`\tau' = -1/\tau`,
$`(-i\tau)^{1/2} \theta_1(z|\tau) = -i e^{i\tau' z^2/\pi} \theta_1(z\tau'|\tau')`. -/
theorem jacobiThetaOne_neg_inv (z τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaOne z τ =
      -I * cexp (I * (-1 / τ) * z ^ 2 / π) * jacobiThetaOne (z * (-1 / τ)) (-1 / τ) := by
  -- `θ₁(z|τ) = -θ₂(z + π/2|τ)` and `(z + π/2)τ′ = zτ′ + πτ′/2`
  rw [← neg_neg (jacobiThetaOne z τ), ← jacobiThetaTwo_add_pi_div_two, mul_neg,
    jacobiThetaTwo_neg_inv, show (z + π / 2) * (-1 / τ) = z * (-1 / τ) + π * (-1 / τ) / 2 by ring,
    jacobiThetaFour_add_pi_mul_div_two, thetaMultiplier_def]
  have h : cexp (I * (-1 / τ) * (z + π / 2) ^ 2 / π) =
      cexp (I * (-1 / τ) * z ^ 2 / π) * cexp (I * (z * (-1 / τ)) + π * I * (-1 / τ) / 4) := by
    rw [← exp_add]
    congr 1
    generalize -1 / τ = u
    field_simp
    ring
  rw [h]
  field_simp

/-! ### The theta constants -/

/-- The factor $`(-i\tau)^{1/2}` of the theta inversion laws is nonzero for $`\tau \ne 0`. -/
theorem neg_I_mul_cpow_half_ne_zero {τ : ℂ} (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
  cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ))

/-- The theta constant $`\theta_3(0|-1/\tau) = (-i\tau)^{1/2} \theta_3(0|\tau)`, for every
{lean}`τ`. -/
theorem jacobiThetaThree_zero_neg_inv (τ : ℂ) :
    jacobiThetaThree 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaThree 0 τ := by
  simpa using (jacobiThetaThree_neg_inv 0 τ).symm

/-- The theta constant $`\theta_2(0|-1/\tau) = (-i\tau)^{1/2} \theta_4(0|\tau)`, for every
{lean}`τ`. -/
theorem jacobiThetaTwo_zero_neg_inv (τ : ℂ) :
    jacobiThetaTwo 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaFour 0 τ := by
  simpa using (jacobiThetaFour_neg_inv 0 τ).symm

/-- The theta constant $`\theta_4(0|-1/\tau) = (-i\tau)^{1/2} \theta_2(0|\tau)`, for every
{lean}`τ`. -/
theorem jacobiThetaFour_zero_neg_inv (τ : ℂ) :
    jacobiThetaFour 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * jacobiThetaTwo 0 τ := by
  simpa using (jacobiThetaTwo_neg_inv 0 τ).symm

/-- The theta constant $`\theta_1'(0|-1/\tau) = ((-i\tau)^{1/2})^3 \theta_1'(0|\tau)`, for every
{lean}`τ`. -/
theorem deriv_jacobiThetaOne_zero_neg_inv (τ : ℂ) :
    deriv (jacobiThetaOne · (-1 / τ)) 0 =
      ((-I * τ) ^ (1 / 2 : ℂ)) ^ 3 * deriv (jacobiThetaOne · τ) 0 := by
  rw [deriv_jacobiThetaOne_zero, deriv_jacobiThetaOne_zero, jacobiThetaTwo_zero_neg_inv,
    jacobiThetaThree_zero_neg_inv, jacobiThetaFour_zero_neg_inv]
  ring

end TauCeti
