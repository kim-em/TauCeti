/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Watson
import scripts.DocRoles

set_option doc.verso true

/-!
# Addition and duplication formulas for Jacobi's theta functions

This file proves the addition formulas for the products $`\theta_j(z + w|\tau) \theta_j(z - w|\tau)`
of Jacobi's four theta functions, with the theta constant $`\theta_4^2(0|\tau)` as coefficient (DLMF
20.7.6–20.7.9):

  $`\theta_1(z + w) \theta_1(z - w) \theta_4^2(0) = \theta_3^2(z) \theta_2^2(w) - \theta_2^2(z) \theta_3^2(w)`,
  $`\theta_2(z + w) \theta_2(z - w) \theta_4^2(0) = \theta_4^2(z) \theta_2^2(w) - \theta_1^2(z) \theta_3^2(w)`,
  $`\theta_3(z + w) \theta_3(z - w) \theta_4^2(0) = \theta_4^2(z) \theta_3^2(w) - \theta_1^2(z) \theta_2^2(w)`,
  $`\theta_4(z + w) \theta_4(z - w) \theta_4^2(0) = \theta_3^2(z) \theta_3^2(w) - \theta_2^2(z) \theta_2^2(w)`,

all at the same $`\tau`, together with their second forms, whose right sides are

  $`\theta_1^2(z) \theta_4^2(w) - \theta_4^2(z) \theta_1^2(w)`,
  $`\theta_2^2(z) \theta_4^2(w) - \theta_3^2(z) \theta_1^2(w)`,
  $`\theta_3^2(z) \theta_4^2(w) - \theta_2^2(z) \theta_1^2(w)`,
  $`\theta_4^2(z) \theta_4^2(w) - \theta_1^2(z) \theta_1^2(w)`,

and the five mixed addition formulas

  $`\theta_1(z + w) \theta_2(z - w) \theta_3(0) \theta_4(0) = \theta_1(z) \theta_2(z) \theta_3(w) \theta_4(w) + \theta_3(z) \theta_4(z) \theta_1(w) \theta_2(w)`,
  $`\theta_2(z + w) \theta_4(z - w) \theta_2(0) \theta_4(0) = \theta_2(z) \theta_4(z) \theta_2(w) \theta_4(w) - \theta_1(z) \theta_3(z) \theta_1(w) \theta_3(w)`,
  $`\theta_1(z + w) \theta_3(z - w) \theta_2(0) \theta_4(0) = \theta_1(z) \theta_3(z) \theta_2(w) \theta_4(w) + \theta_2(z) \theta_4(z) \theta_1(w) \theta_3(w)`,
  $`\theta_1(z + w) \theta_4(z - w) \theta_2(0) \theta_3(0) = \theta_1(z) \theta_4(z) \theta_2(w) \theta_3(w) + \theta_2(z) \theta_3(z) \theta_1(w) \theta_4(w)`,
  $`\theta_3(z + w) \theta_4(z - w) \theta_3(0) \theta_4(0) = \theta_3(z) \theta_4(z) \theta_3(w) \theta_4(w) - \theta_1(z) \theta_2(z) \theta_1(w) \theta_2(w)`.

Divided by $`\theta_4^2(z) \theta_4^2(w)`, the right side of the second form for $`\theta_4` is the
common denominator $`1 - k^2 sn^2(u) sn^2(v)` of the addition theorems of the Jacobian elliptic
functions.

The first mixed formula at $`w = z` is the duplication formula
$`\theta_1(2z) \theta_2(0) \theta_3(0) \theta_4(0) = 2 \theta_1(z) \theta_2(z) \theta_3(z) \theta_4(z)`
(DLMF 20.7.10). The derivative in $`w` at $`w = 0` of the second, with Jacobi's identity
$`\theta_1'(0) = \theta_2(0) \theta_3(0) \theta_4(0)`, is
$`\theta_2'(z) \theta_4(z) - \theta_2(z) \theta_4'(z) = -\theta_3^2(0) \theta_1(z) \theta_3(z)`,
that is, the derivative $`-\theta_3^2(0) \theta_1(z) \theta_3(z) / \theta_4^2(z)` of the quotient
$`\theta_2/\theta_4` at every $`z` with $`\theta_4(z) \ne 0` (DLMF 20.7.25).

The formulas for $`\theta_j(z + w) \theta_j(z - w)` and all the mixed formulas except the one for
$`\theta_1\theta_4` are instances of Riemann's theta formula
({name}`TauCeti.two_mul_jacobiThetaThree_mul_eq_sum`), translated by half periods. The formula for
$`\theta_3(z + w) \theta_3(z - w)` is the instance $`(z + w, z - w, 0, 0)`, reduced from four terms
to two by the quadratic relations and Jacobi's quartic identity; the other three follow from it by
the translations $`z \mapsto z + \pi/2` and $`z \mapsto z + \pi\tau/2`. The first two mixed formulas
are the instances $`(z + w + \pi/2 + \pi\tau/2, z - w + \pi\tau/2, 0, \pi/2)` and
$`(z + w + \pi\tau/2 + \pi, z - w + \pi/2, \pi\tau/2, \pi/2)`, the third is the second translated by
$`z \mapsto z + \pi/2`, and the fifth is the first translated by $`z \mapsto z + \pi\tau/2` together
with $`w \mapsto -w`. The mixed formula for $`\theta_1\theta_4` is not a half-period translate of
the others. The last two mixed formulas are proved here from Watson's identities between $`\tau` and
$`2\tau` ({name}`TauCeti.jacobiThetaOne_mul_jacobiThetaOne` at $`\tau/2`, and
{name}`TauCeti.jacobiThetaThree_mul_jacobiThetaThree`) with the Landen products of
{module}`TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen`. The quadratic relations and the
quartic identity turn the first forms for $`\theta_1` and $`\theta_4` into the second forms, and the
translation $`z \mapsto z + \pi/2` carries these to $`\theta_2` and $`\theta_3`.

## Main results

* {forward}`TauCeti.jacobiThetaOne_add_mul_jacobiThetaOne_sub`, …,
  {forward}`TauCeti.jacobiThetaFour_add_mul_jacobiThetaFour_sub`: the four addition formulas; the
  primed versions give the second forms.
* {forward}`TauCeti.jacobiThetaOne_add_mul_jacobiThetaTwo_sub`,
  {forward}`TauCeti.jacobiThetaTwo_add_mul_jacobiThetaFour_sub`,
  {forward}`TauCeti.jacobiThetaOne_add_mul_jacobiThetaThree_sub`,
  {forward}`TauCeti.jacobiThetaOne_add_mul_jacobiThetaFour_sub`,
  {forward}`TauCeti.jacobiThetaThree_add_mul_jacobiThetaFour_sub`: the five mixed addition formulas.
* {forward}`TauCeti.jacobiThetaOne_two_mul_mul_jacobiThetaTwo_zero`,
  {forward}`TauCeti.jacobiThetaOne_two_mul`: the duplication formula, as a product and as a
  quotient.
* {forward}`TauCeti.deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub`:
  $`\theta_2'(z) \theta_4(z) - \theta_2(z) \theta_4'(z) = -\theta_3^2(0) \theta_1(z) \theta_3(z)`.
* {forward}`TauCeti.hasDerivAt_jacobiThetaTwo_div_jacobiThetaFour`: the derivative of
  $`\theta_2/\theta_4`.
* {forward}`TauCeti.jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq`: the second logarithmic derivative
  of $`\theta_4`,
  $`\theta_4^2(0)(\theta_4\theta_4'' - \theta_4'^2)(z) = \theta_4^2(z)\theta_4(0)\theta_4''(0) - \theta_1^2(z)\theta_1'^2(0)`.

All the identities hold for every $`\tau`: for $`\operatorname{Im}\tau \le 0` the four theta
functions are the junk value $`0`. In the derivative of $`\theta_2/\theta_4` the hypothesis
$`\theta_4(z|\tau) \ne 0` forces $`0 < \operatorname{Im}\tau`.

The statements follow the source's addition formula for $`\theta_1`, …, the source's addition
formula for $`\theta_4` and the source's duplication formula for $`\theta_1` in
[DLMF/Theta/Identities/AdditionAndLanden.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Theta/Identities/AdditionAndLanden.lean),
and the source's mixed addition formula for $`\theta_2\theta_4` and the source's derivative of
$`\theta_2/\theta_4` in
[DLMF/Theta/Identities/Transformations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Theta/Identities/Transformations.lean),
of B. Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0). The proof of the derivative is adapted
from there; the addition formulas are proved here from Riemann's theta formula instead of Watson's
identities between $`\tau` and $`2\tau`, except the mixed formulas for $`\theta_1\theta_4` and
$`\theta_3\theta_4`, whose proofs from Watson's identities and the Landen products are adapted from
the source's mixed addition formula for $`\theta_1\theta_4` in
[DLMF/Theta/Identities/Transformations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Theta/Identities/Transformations.lean)
and the source's mixed addition formula for $`\theta_3\theta_4` in
[DLMF/JacobiElliptic/Addition/ThetaAndQuotients.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/JacobiElliptic/Addition/ThetaAndQuotients.lean).

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §21.21, p. 467, §21.6, p. 478, and Ch. XXI, Miscellaneous Examples 1–5,
  pp. 487–488.
* D. Mumford, _Tata Lectures on Theta I_, Birkhauser, 1983, Ch. I, §5, Table III, p. 22.
* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (1.4.22)–(1.4.53),
  pp. 9–11.
* NIST _Digital Library of Mathematical Functions_, 20.7.6–20.7.10 and 20.7.25,
  {url}`https://dlmf.nist.gov/20.7`.
* The second derivative of the $`\theta_4` addition formula is adapted from B. Braams,
  [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  [DLMF/JacobiElliptic/Related/EpsilonTheta.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/JacobiElliptic/Related/EpsilonTheta.lean)
  (the source's second relation for $`\theta_4`), {url}`https://github.com/bjbraams/lean-DLMF`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The addition formulas -/

/-- *Addition formula for $`\theta_3`* (DLMF 20.7.8): for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_3(z + w|\tau) \theta_3(z - w|\tau) \theta_4^2(0|\tau) = \theta_4^2(z|\tau) \theta_3^2(w|\tau) - \theta_1^2(z|\tau) \theta_2^2(w|\tau)`.
-/
theorem jacobiThetaThree_add_mul_jacobiThetaThree_sub (z w τ : ℂ) :
    jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaTwo w τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]
    ring
  -- Riemann's formula at `(z + w, z - w, 0, 0)`, where the transformed variables are `z, z, w, w`
  have hR := two_mul_jacobiThetaThree_mul_eq_sum (z + w) (z - w) 0 0 τ
  rw [show (z + w + (z - w) + 0 + 0) / 2 = z by ring,
    show (z + w + (z - w) - 0 - 0) / 2 = z by ring,
    show (z + w - (z - w) + 0 - 0) / 2 = w by ring,
    show (z + w - (z - w) - 0 + 0) / 2 = w by ring] at hR
  -- the quadratic relations remove `θ₂²` and `θ₃²` at `z` and at `w`, and the quartic identity
  -- then leaves the goal multiplied by `2 θ₃²(0) θ₄²(0)`
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero
    (pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero hτ))
    (pow_ne_zero 2 (jacobiThetaFour_zero_ne_zero hτ)))) ?_
  linear_combination jacobiThetaFour 0 τ ^ 4 * hR +
    jacobiThetaTwo w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq z τ +
    (jacobiThetaFour z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 +
      jacobiThetaOne z τ ^ 2 * jacobiThetaThree 0 τ ^ 2) *
      jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq w τ +
    jacobiThetaThree w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq z τ -
    (jacobiThetaFour z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 +
      jacobiThetaOne z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2) *
      jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq w τ -
    (jacobiThetaOne z τ ^ 2 * jacobiThetaOne w τ ^ 2 +
      jacobiThetaFour z τ ^ 2 * jacobiThetaFour w τ ^ 2) * jacobiThetaThree_zero_pow_four τ

/-- *Addition formula for $`\theta_4`* (DLMF 20.7.9): for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_4(z + w|\tau) \theta_4(z - w|\tau) \theta_4^2(0|\tau) = \theta_3^2(z|\tau) \theta_3^2(w|\tau) - \theta_2^2(z|\tau) \theta_2^2(w|\tau)`.
-/
theorem jacobiThetaFour_add_mul_jacobiThetaFour_sub (z w τ : ℂ) :
    jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo w τ ^ 2 := by
  -- the formula for `θ₃` at `z + π/2`
  have h := jacobiThetaThree_add_mul_jacobiThetaThree_sub (z + π / 2) w τ
  rwa [add_right_comm, add_sub_right_comm, jacobiThetaThree_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaFour_add_pi_div_two,
    jacobiThetaOne_add_pi_div_two] at h

/-- *Addition formula for $`\theta_2`* (DLMF 20.7.7): for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_2(z + w|\tau) \theta_2(z - w|\tau) \theta_4^2(0|\tau) = \theta_4^2(z|\tau) \theta_2^2(w|\tau) - \theta_1^2(z|\tau) \theta_3^2(w|\tau)`.
-/
theorem jacobiThetaTwo_add_mul_jacobiThetaTwo_sub (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaTwo w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaThree w τ ^ 2 := by
  -- the formula for `θ₃` at `z + πτ/2`, where the two sides carry the factors
  -- `M(z + w|τ)⁻¹ M(z - w|τ)⁻¹` and `M(z|τ)⁻²`
  have h := jacobiThetaThree_add_mul_jacobiThetaThree_sub (z + π * τ / 2) w τ
  rw [add_right_comm, add_sub_right_comm, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaFour_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_mul_div_two] at h
  have hM : (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ =
      (thetaMultiplier z τ)⁻¹ * (thetaMultiplier z τ)⁻¹ := by
    rw [← mul_inv, ← mul_inv, thetaMultiplier_mul_thetaMultiplier_eq_of_add_eq
      (add_add_sub_cancel z z w) τ]
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (thetaMultiplier_ne_zero z τ))
    (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination h -
    jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaFour 0 τ ^ 2 * hM +
    (thetaMultiplier z τ)⁻¹ ^ 2 * (jacobiThetaOne z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
      jacobiThetaFour z τ ^ 2 * jacobiThetaTwo w τ ^ 2) * I_sq

/-- *Addition formula for $`\theta_1`* (DLMF 20.7.6): for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_1(z + w|\tau) \theta_1(z - w|\tau) \theta_4^2(0|\tau) = \theta_3^2(z|\tau) \theta_2^2(w|\tau) - \theta_2^2(z|\tau) \theta_3^2(w|\tau)`.
-/
theorem jacobiThetaOne_add_mul_jacobiThetaOne_sub (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaTwo w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaThree w τ ^ 2 := by
  -- the formula for `θ₂` at `z + π/2`
  have h := jacobiThetaTwo_add_mul_jacobiThetaTwo_sub (z + π / 2) w τ
  rw [add_right_comm, add_sub_right_comm, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two, jacobiThetaFour_add_pi_div_two,
    jacobiThetaOne_add_pi_div_two] at h
  linear_combination h

/-! ### The addition formulas in the second form -/

/-- *Addition formula for $`\theta_1`, second form* (DLMF 20.7.6): for all {lean}`z`, {lean}`w` and
{lean}`τ`,
$`\theta_1(z + w|\tau) \theta_1(z - w|\tau) \theta_4^2(0|\tau) = \theta_1^2(z|\tau) \theta_4^2(w|\tau) - \theta_4^2(z|\tau) \theta_1^2(w|\tau)`.
-/
theorem jacobiThetaOne_add_mul_jacobiThetaOne_sub' (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaOne z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaFour z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaFour_undef _ hτ]
    ring
  -- the quadratic relations and Jacobi's quartic identity turn the first form into the second,
  -- multiplied by `θ₄⁴(0)`
  refine mul_left_cancel₀ (pow_ne_zero 4 (jacobiThetaFour_zero_ne_zero hτ)) ?_
  linear_combination jacobiThetaFour 0 τ ^ 4 * jacobiThetaOne_add_mul_jacobiThetaOne_sub z w τ -
    (jacobiThetaThree z τ ^ 2 * jacobiThetaTwo w τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaThree w τ ^ 2) * jacobiThetaThree_zero_pow_four τ -
    jacobiThetaFour w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq z τ -
    (jacobiThetaThree z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaThree 0 τ ^ 2) *
      jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq w τ +
    jacobiThetaOne w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq z τ +
    (jacobiThetaThree z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2) *
      jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq w τ

/-- *Addition formula for $`\theta_4`, second form* (DLMF 20.7.9): for all {lean}`z`, {lean}`w` and
{lean}`τ`,
$`\theta_4(z + w|\tau) \theta_4(z - w|\tau) \theta_4^2(0|\tau) = \theta_4^2(z|\tau) \theta_4^2(w|\tau) - \theta_1^2(z|\tau) \theta_1^2(w|\tau)`.
-/
theorem jacobiThetaFour_add_mul_jacobiThetaFour_sub' (z w τ : ℂ) :
    jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaFour_undef _ hτ]
    ring
  -- as for `θ₁`, the first form multiplied by `θ₄⁴(0)`
  refine mul_left_cancel₀ (pow_ne_zero 4 (jacobiThetaFour_zero_ne_zero hτ)) ?_
  linear_combination jacobiThetaFour 0 τ ^ 4 * jacobiThetaFour_add_mul_jacobiThetaFour_sub z w τ -
    (jacobiThetaThree z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo w τ ^ 2) * jacobiThetaThree_zero_pow_four τ -
    jacobiThetaFour w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq z τ -
    (jacobiThetaThree z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2) *
      jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq w τ +
    jacobiThetaOne w τ ^ 2 * jacobiThetaFour 0 τ ^ 2 *
      jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq z τ +
    (jacobiThetaThree z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
      jacobiThetaTwo z τ ^ 2 * jacobiThetaThree 0 τ ^ 2) *
      jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq w τ

/-- *Addition formula for $`\theta_2`, second form* (DLMF 20.7.7): for all {lean}`z`, {lean}`w` and
{lean}`τ`,
$`\theta_2(z + w|\tau) \theta_2(z - w|\tau) \theta_4^2(0|\tau) = \theta_2^2(z|\tau) \theta_4^2(w|\tau) - \theta_3^2(z|\tau) \theta_1^2(w|\tau)`.
-/
theorem jacobiThetaTwo_add_mul_jacobiThetaTwo_sub' (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaTwo z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaThree z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  -- the second form for `θ₁` at `z + π/2`
  have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub' (z + π / 2) w τ
  rwa [add_right_comm, add_sub_right_comm, jacobiThetaOne_add_pi_div_two,
    jacobiThetaOne_add_pi_div_two, jacobiThetaOne_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two] at h

/-- *Addition formula for $`\theta_3`, second form* (DLMF 20.7.8): for all {lean}`z`, {lean}`w` and
{lean}`τ`,
$`\theta_3(z + w|\tau) \theta_3(z - w|\tau) \theta_4^2(0|\tau) = \theta_3^2(z|\tau) \theta_4^2(w|\tau) - \theta_2^2(z|\tau) \theta_1^2(w|\tau)`.
-/
theorem jacobiThetaThree_add_mul_jacobiThetaThree_sub' (z w τ : ℂ) :
    jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  -- the second form for `θ₄` at `z + π/2`
  have h := jacobiThetaFour_add_mul_jacobiThetaFour_sub' (z + π / 2) w τ
  rw [add_right_comm, add_sub_right_comm, jacobiThetaFour_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two, jacobiThetaFour_add_pi_div_two,
    jacobiThetaOne_add_pi_div_two] at h
  linear_combination h

/-! ### The mixed addition formulas and the duplication formula -/

/-- *Mixed addition formula for $`\theta_1\theta_2`*: for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_1(z + w|\tau) \theta_2(z - w|\tau) \theta_3(0|\tau) \theta_4(0|\tau) = \theta_1(z|\tau) \theta_2(z|\tau) \theta_3(w|\tau) \theta_4(w|\tau) + \theta_3(z|\tau) \theta_4(z|\tau) \theta_1(w|\tau) \theta_2(w|\tau)`.
-/
theorem jacobiThetaOne_add_mul_jacobiThetaTwo_sub (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaThree 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaOne z τ * jacobiThetaTwo z τ * jacobiThetaThree w τ * jacobiThetaFour w τ +
        jacobiThetaThree z τ * jacobiThetaFour z τ * jacobiThetaOne w τ * jacobiThetaTwo w τ := by
  -- Riemann's formula at `(z + w + π/2 + πτ/2, z - w + πτ/2, 0, π/2)`, where the transformed
  -- variables are `z + π/2 + πτ/2`, `z + πτ/2`, `w` and `w + π/2`
  have hR := two_mul_jacobiThetaThree_mul_eq_sum (z + w + π / 2 + π * τ / 2) (z - w + π * τ / 2) 0
    (0 + π / 2) τ
  rw [show (z + w + π / 2 + π * τ / 2 + (z - w + π * τ / 2) + 0 + (0 + π / 2)) / 2 =
      z + π / 2 + π * τ / 2 by ring,
    show (z + w + π / 2 + π * τ / 2 + (z - w + π * τ / 2) - 0 - (0 + π / 2)) / 2 =
      z + π * τ / 2 by ring,
    show (z + w + π / 2 + π * τ / 2 - (z - w + π * τ / 2) + 0 - (0 + π / 2)) / 2 = w by ring,
    show (z + w + π / 2 + π * τ / 2 - (z - w + π * τ / 2) - 0 + (0 + π / 2)) / 2 =
      w + π / 2 by ring] at hR
  simp only [jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two] at hR
  simp only [jacobiThetaOne_add_pi_mul_div_two, jacobiThetaTwo_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaFour_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_div_two, jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two] at hR
  have hM : (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ =
      (thetaMultiplier z τ)⁻¹ * (thetaMultiplier z τ)⁻¹ := by
    rw [← mul_inv, ← mul_inv, thetaMultiplier_mul_thetaMultiplier_eq_of_add_eq
      (add_add_sub_cancel z z w) τ]
  -- `hR` is the goal multiplied by `2 i M(z|τ)⁻²`
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (mul_ne_zero (inv_ne_zero (thetaMultiplier_ne_zero z τ))
      (inv_ne_zero (thetaMultiplier_ne_zero z τ)))) ?_
  linear_combination hR - 2 * I * jacobiThetaOne (z + w) τ * jacobiThetaTwo (z - w) τ *
    jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * hM

/-- *Mixed addition formula for $`\theta_2\theta_4`*: for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_2(z + w|\tau) \theta_4(z - w|\tau) \theta_2(0|\tau) \theta_4(0|\tau) = \theta_2(z|\tau) \theta_4(z|\tau) \theta_2(w|\tau) \theta_4(w|\tau) - \theta_1(z|\tau) \theta_3(z|\tau) \theta_1(w|\tau) \theta_3(w|\tau)`.
-/
theorem jacobiThetaTwo_add_mul_jacobiThetaFour_sub (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaTwo 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaTwo z τ * jacobiThetaFour z τ * jacobiThetaTwo w τ * jacobiThetaFour w τ -
        jacobiThetaOne z τ * jacobiThetaThree z τ * jacobiThetaOne w τ * jacobiThetaThree w τ := by
  -- Riemann's formula at `(z + w + πτ/2 + π, z - w + π/2, πτ/2, π/2)`, where the transformed
  -- variables are `z + πτ/2 + π`, `z + π/2`, `w + πτ/2` and `w + π/2`
  have hR := two_mul_jacobiThetaThree_mul_eq_sum (z + w + π * τ / 2 + π) (z - w + π / 2)
    (0 + π * τ / 2) (0 + π / 2) τ
  rw [show (z + w + π * τ / 2 + π + (z - w + π / 2) + (0 + π * τ / 2) + (0 + π / 2)) / 2 =
      z + π * τ / 2 + π by ring,
    show (z + w + π * τ / 2 + π + (z - w + π / 2) - (0 + π * τ / 2) - (0 + π / 2)) / 2 =
      z + π / 2 by ring,
    show (z + w + π * τ / 2 + π - (z - w + π / 2) + (0 + π * τ / 2) - (0 + π / 2)) / 2 =
      w + π * τ / 2 by ring,
    show (z + w + π * τ / 2 + π - (z - w + π / 2) - (0 + π * τ / 2) + (0 + π / 2)) / 2 =
      w + π / 2 by ring] at hR
  simp only [jacobiThetaOne_add_pi, jacobiThetaTwo_add_pi, jacobiThetaThree_add_pi,
    jacobiThetaFour_add_pi, jacobiThetaOne_add_pi_mul_div_two, jacobiThetaTwo_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaFour_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_div_two, jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two] at hR
  have hM : (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier 0 τ)⁻¹ =
      (thetaMultiplier z τ)⁻¹ * (thetaMultiplier w τ)⁻¹ := by
    rw [← mul_inv, ← mul_inv, thetaMultiplier_mul_thetaMultiplier_eq_of_add_eq
      (add_zero (z + w)) τ]
  -- `hR` is the goal multiplied by `2 M(z|τ)⁻¹ M(w|τ)⁻¹`, up to `i² = -1`
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero
    (mul_ne_zero (inv_ne_zero (thetaMultiplier_ne_zero z τ))
      (inv_ne_zero (thetaMultiplier_ne_zero w τ)))) ?_
  linear_combination hR - 2 * jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ *
    jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ * hM -
    (thetaMultiplier z τ)⁻¹ * (thetaMultiplier w τ)⁻¹ *
      (jacobiThetaTwo z τ * jacobiThetaFour z τ * jacobiThetaTwo w τ * jacobiThetaFour w τ -
        jacobiThetaOne z τ * jacobiThetaThree z τ * jacobiThetaOne w τ * jacobiThetaThree w τ) *
      I_sq

/-- *Mixed addition formula for $`\theta_1\theta_3`*: for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_1(z + w|\tau) \theta_3(z - w|\tau) \theta_2(0|\tau) \theta_4(0|\tau) = \theta_1(z|\tau) \theta_3(z|\tau) \theta_2(w|\tau) \theta_4(w|\tau) + \theta_2(z|\tau) \theta_4(z|\tau) \theta_1(w|\tau) \theta_3(w|\tau)`.
-/
theorem jacobiThetaOne_add_mul_jacobiThetaThree_sub (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaTwo 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaOne z τ * jacobiThetaThree z τ * jacobiThetaTwo w τ * jacobiThetaFour w τ +
        jacobiThetaTwo z τ * jacobiThetaFour z τ * jacobiThetaOne w τ * jacobiThetaThree w τ := by
  -- the mixed formula for `θ₂θ₄` at `z + π/2`
  have h := jacobiThetaTwo_add_mul_jacobiThetaFour_sub (z + π / 2) w τ
  rw [add_right_comm, add_sub_right_comm] at h
  simp only [jacobiThetaOne_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaFour_add_pi_div_two] at h
  linear_combination -h

/-- *Mixed addition formula for $`\theta_1\theta_4`*: for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_1(z + w|\tau) \theta_4(z - w|\tau) \theta_2(0|\tau) \theta_3(0|\tau) = \theta_1(z|\tau) \theta_4(z|\tau) \theta_2(w|\tau) \theta_3(w|\tau) + \theta_2(z|\tau) \theta_3(z|\tau) \theta_1(w|\tau) \theta_4(w|\tau)`.
-/
theorem jacobiThetaOne_add_mul_jacobiThetaFour_sub (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaTwo 0 τ *
        jacobiThetaThree 0 τ =
      jacobiThetaOne z τ * jacobiThetaFour z τ * jacobiThetaTwo w τ * jacobiThetaThree w τ +
        jacobiThetaTwo z τ * jacobiThetaThree z τ * jacobiThetaOne w τ * jacobiThetaFour w τ := by
  -- Watson's identity for `θ₁θ₁` at `τ/2`, at `(z + π/2, w)` and at `(w + π/2, z)`
  have h2 : 2 * (τ / 2) = τ := by ring
  have k₁ := jacobiThetaOne_mul_jacobiThetaOne (z + π / 2) w (τ / 2)
  have k₂ := jacobiThetaOne_mul_jacobiThetaOne (w + π / 2) z (τ / 2)
  rw [h2, add_right_comm, add_sub_right_comm, jacobiThetaOne_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two] at k₁
  rw [h2, add_right_comm, add_sub_right_comm, add_comm w z, ← neg_sub z w,
    jacobiThetaOne_add_pi_div_two, jacobiThetaThree_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two, jacobiThetaOne_neg,
    jacobiThetaFour_neg] at k₂
  -- the Landen products at `τ/2`
  have l₀ := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 (τ / 2)
  have l₁ := two_mul_jacobiThetaOne_mul_jacobiThetaFour z (τ / 2)
  have l₂ := two_mul_jacobiThetaOne_mul_jacobiThetaFour w (τ / 2)
  have l₃ := two_mul_jacobiThetaTwo_mul_jacobiThetaThree z (τ / 2)
  have l₄ := two_mul_jacobiThetaTwo_mul_jacobiThetaThree w (τ / 2)
  rw [h2] at l₀ l₁ l₂ l₃ l₄
  set g := jacobiThetaTwo 0 (τ / 2)
  linear_combination (jacobiThetaOne (z + w) τ * jacobiThetaFour (z - w) τ / 2) * l₀
    - g ^ 2 / 4 * (k₁ + k₂)
    - (jacobiThetaOne z τ * jacobiThetaFour z τ / 2) * l₄
    - (g * jacobiThetaTwo w (τ / 2) / 4) * l₁
    - (jacobiThetaOne w τ * jacobiThetaFour w τ / 2) * l₃
    - (g * jacobiThetaTwo z (τ / 2) / 4) * l₂

/-- *Mixed addition formula for $`\theta_3\theta_4`*: for all {lean}`z`, {lean}`w` and {lean}`τ`,
$`\theta_3(z + w|\tau) \theta_4(z - w|\tau) \theta_3(0|\tau) \theta_4(0|\tau) = \theta_3(z|\tau) \theta_4(z|\tau) \theta_3(w|\tau) \theta_4(w|\tau) - \theta_1(z|\tau) \theta_2(z|\tau) \theta_1(w|\tau) \theta_2(w|\tau)`.
-/
theorem jacobiThetaThree_add_mul_jacobiThetaFour_sub (z w τ : ℂ) :
    jacobiThetaThree (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaThree 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaThree z τ * jacobiThetaFour z τ * jacobiThetaThree w τ * jacobiThetaFour w τ -
        jacobiThetaOne z τ * jacobiThetaTwo z τ * jacobiThetaOne w τ * jacobiThetaTwo w τ := by
  -- Watson's identity for `θ₃θ₃` at `(z + w, z - w + π/2)`
  have h := jacobiThetaThree_mul_jacobiThetaThree (z + w) (z - w + π / 2) τ
  rw [jacobiThetaThree_add_pi_div_two, ← add_assoc, show z + w + (z - w) = 2 * z by ring,
    show z + w - (z - w + π / 2) = 2 * w - π + π / 2 by ring, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two] at h
  -- `θ₄` and `θ₁` at `2w - π`
  have e₄ := jacobiThetaFour_add_pi (2 * w - π) (2 * τ)
  have e₁ := jacobiThetaOne_add_pi (2 * w - π) (2 * τ)
  rw [sub_add_cancel] at e₄ e₁
  -- the Landen products
  have l₀ := jacobiThetaThree_zero_mul_jacobiThetaFour_zero τ
  have l₁ := jacobiThetaThree_mul_jacobiThetaFour z τ
  have l₂ := jacobiThetaThree_mul_jacobiThetaFour w τ
  have l₃ := jacobiThetaOne_mul_jacobiThetaTwo z τ
  have l₄ := jacobiThetaOne_mul_jacobiThetaTwo w τ
  set e := jacobiThetaFour 0 (2 * τ)
  linear_combination jacobiThetaThree (z + w) τ * jacobiThetaFour (z - w) τ * l₀ + e ^ 2 * h
    - e ^ 2 * jacobiThetaFour (2 * z) (2 * τ) * e₄ + e ^ 2 * jacobiThetaOne (2 * z) (2 * τ) * e₁
    - jacobiThetaThree w τ * jacobiThetaFour w τ * l₁ - e * jacobiThetaFour (2 * z) (2 * τ) * l₂
    + jacobiThetaOne w τ * jacobiThetaTwo w τ * l₃ + e * jacobiThetaOne (2 * z) (2 * τ) * l₄

/-- *Duplication formula* (DLMF 20.7.10), as a product: for all {lean}`z` and {lean}`τ`,
$`\theta_1(2z|\tau) \theta_2(0|\tau) \theta_3(0|\tau) \theta_4(0|\tau) = 2 \theta_1(z|\tau) \theta_2(z|\tau) \theta_3(z|\tau) \theta_4(z|\tau)`.
-/
theorem jacobiThetaOne_two_mul_mul_jacobiThetaTwo_zero (z τ : ℂ) :
    jacobiThetaOne (2 * z) τ * jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ * jacobiThetaFour 0 τ =
      2 * jacobiThetaOne z τ * jacobiThetaTwo z τ * jacobiThetaThree z τ * jacobiThetaFour z τ := by
  have h := jacobiThetaOne_add_mul_jacobiThetaTwo_sub z z τ
  rw [← two_mul, sub_self] at h
  linear_combination h

/-- *Duplication formula* (DLMF 20.7.10), as a quotient: for all {lean}`z` and {lean}`τ`,
$`\theta_1(2z|\tau) = 2 \theta_1(z|\tau) \theta_2(z|\tau) \theta_3(z|\tau) \theta_4(z|\tau) / (\theta_2(0|\tau) \theta_3(0|\tau) \theta_4(0|\tau))`.
For {lean}`τ.im ≤ 0` both sides are $`0`, the right side as a quotient by $`0`. -/
theorem jacobiThetaOne_two_mul (z τ : ℂ) :
    jacobiThetaOne (2 * z) τ =
      2 * jacobiThetaOne z τ * jacobiThetaTwo z τ * jacobiThetaThree z τ * jacobiThetaFour z τ /
        (jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ * jacobiThetaFour 0 τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [jacobiThetaOne_undef _ hτ, jacobiThetaTwo_undef 0 hτ, zero_mul, zero_mul, div_zero]
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero (jacobiThetaTwo_zero_ne_zero hτ)
      (jacobiThetaThree_zero_ne_zero hτ)) (jacobiThetaFour_zero_ne_zero hτ)),
      ← jacobiThetaOne_two_mul_mul_jacobiThetaTwo_zero]
    ring

/-! ### The derivative of $`\theta_2/\theta_4` -/

/-- For all {lean}`z` and {lean}`τ`,
$`\theta_2'(z|\tau) \theta_4(z|\tau) - \theta_2(z|\tau) \theta_4'(z|\tau) = -\theta_3^2(0|\tau) \theta_1(z|\tau) \theta_3(z|\tau)`,
the primes being derivatives in {lean}`z`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub (z τ : ℂ) :
    deriv (jacobiThetaTwo · τ) z * jacobiThetaFour z τ -
        jacobiThetaTwo z τ * deriv (jacobiThetaFour · τ) z =
      -(jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne z τ * jacobiThetaThree z τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaTwo_undef _ hτ, jacobiThetaFour_undef _ hτ]
    ring
  have h1 := (differentiable_jacobiThetaOne hτ 0).hasDerivAt
  have h2 := fun x ↦ (differentiable_jacobiThetaTwo hτ x).hasDerivAt
  have h3 := (differentiable_jacobiThetaThree hτ 0).hasDerivAt
  have h4 := fun x ↦ (differentiable_jacobiThetaFour hτ x).hasDerivAt
  -- the derivatives at `0` of the even functions `θ₂`, `θ₄` vanish, and
  -- `θ₁′(0) = θ₂(0) θ₃(0) θ₄(0)`
  have h20 := h2 0
  have h40 := h4 0
  rw [Function.Even.deriv_zero fun x ↦ jacobiThetaTwo_neg x τ] at h20
  rw [Function.Even.deriv_zero fun x ↦ jacobiThetaFour_neg x τ] at h40
  rw [deriv_jacobiThetaOne_zero] at h1
  -- the two sides of the mixed addition formula for `θ₂θ₄`, differentiated in `w` at `w = 0`
  have hL := ((((h2 (z + 0)).comp_const_add z 0).mul ((h4 (z - 0)).comp_const_sub z 0)).mul_const
    (jacobiThetaTwo 0 τ)).mul_const (jacobiThetaFour 0 τ)
  have hR := (((h20.mul h40).const_mul (jacobiThetaTwo z τ * jacobiThetaFour z τ)).sub
    ((h1.mul h3).const_mul (jacobiThetaOne z τ * jacobiThetaThree z τ)))
  have h := hL.unique (hR.congr_of_eventuallyEq (.of_forall fun w ↦ by
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination jacobiThetaTwo_add_mul_jacobiThetaFour_sub z w τ))
  simp only [add_zero, sub_zero, jacobiThetaOne_zero] at h
  refine mul_left_cancel₀ (mul_ne_zero (jacobiThetaTwo_zero_ne_zero hτ)
    (jacobiThetaFour_zero_ne_zero hτ)) ?_
  linear_combination h

/-- *The derivative of $`\theta_2/\theta_4`* (DLMF 20.7.25): at every {lean}`z` with
$`\theta_4(z|\tau) \ne 0`, the quotient $`\theta_2(\cdot|\tau)/\theta_4(\cdot|\tau)` has derivative
$`-\theta_3^2(0|\tau) \theta_1(z|\tau) \theta_3(z|\tau) / \theta_4^2(z|\tau)`. The hypothesis forces
{lean}`0 < τ.im`. -/
theorem hasDerivAt_jacobiThetaTwo_div_jacobiThetaFour {z τ : ℂ} (hz : jacobiThetaFour z τ ≠ 0) :
    HasDerivAt (fun x ↦ jacobiThetaTwo x τ / jacobiThetaFour x τ)
      (-(jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne z τ * jacobiThetaThree z τ) /
        jacobiThetaFour z τ ^ 2) z := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hz (jacobiThetaFour_undef z h)
  rw [← deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub]
  exact (differentiable_jacobiThetaTwo hτ z).hasDerivAt.div
    (differentiable_jacobiThetaFour hτ z).hasDerivAt hz

/-! ### The second logarithmic derivative of $`\theta_4` -/

/-- *The second logarithmic derivative of $`\theta_4`*: for all {lean}`z` and {lean}`τ`, with primes
for derivatives in {lean}`z`,
$`\theta_4^2(0)(\theta_4(z)\theta_4''(z) - \theta_4'(z)^2) = \theta_4^2(z)\theta_4(0)\theta_4''(0) - \theta_1^2(z)\theta_1'(0)^2`.
It is the addition formula
$`\theta_4(z + w)\theta_4(z - w)\theta_4^2(0) = \theta_4^2(z)\theta_4^2(w) - \theta_1^2(z)\theta_1^2(w)`
differentiated twice in $`w` at $`w = 0`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq (z τ : ℂ) :
    jacobiThetaFour 0 τ ^ 2 * (jacobiThetaFour z τ * deriv (deriv (jacobiThetaFour · τ)) z -
        deriv (jacobiThetaFour · τ) z ^ 2) =
      jacobiThetaFour z τ ^ 2 * jacobiThetaFour 0 τ * deriv (deriv (jacobiThetaFour · τ)) 0 -
        jacobiThetaOne z τ ^ 2 * deriv (jacobiThetaOne · τ) 0 ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaFour_undef _ hτ, jacobiThetaOne_undef _ hτ]
  set f := (jacobiThetaFour · τ)
  set g := (jacobiThetaOne · τ)
  have hf : Differentiable ℂ f := differentiable_jacobiThetaFour hτ
  have hg : Differentiable ℂ g := differentiable_jacobiThetaOne hτ
  have f1 (x : ℂ) := (hf x).hasDerivAt
  have f2 (x : ℂ) := (hf.deriv x).hasDerivAt
  have g1 (x : ℂ) := (hg x).hasDerivAt
  have g2 (x : ℂ) := (hg.deriv x).hasDerivAt
  have hf0 : deriv f 0 = 0 := Function.Even.deriv_zero fun x ↦ jacobiThetaFour_neg x τ
  have hg0 : g 0 = 0 := jacobiThetaOne_zero τ
  -- first derivatives in `w` of both sides of the addition formula
  have hL (w : ℂ) : HasDerivAt (fun w ↦ f (z + w) * f (z - w) * f 0 ^ 2)
      ((deriv f (z + w) * f (z - w) - f (z + w) * deriv f (z - w)) * f 0 ^ 2) w := by
    convert (((f1 (z + w)).comp_const_add z w).mul ((f1 (z - w)).comp_const_sub z w)).mul_const
      (f 0 ^ 2) using 1
    ring
  have hR (w : ℂ) : HasDerivAt (fun w ↦ f z ^ 2 * f w ^ 2 - g z ^ 2 * g w ^ 2)
      (f z ^ 2 * (2 * f w * deriv f w) - g z ^ 2 * (2 * g w * deriv g w)) w := by
    convert (((f1 w).pow 2).const_mul (f z ^ 2)).sub (((g1 w).pow 2).const_mul (g z ^ 2)) using 1
    simp only [Nat.cast_ofNat]
    ring
  have hLR : (fun w ↦ (deriv f (z + w) * f (z - w) - f (z + w) * deriv f (z - w)) * f 0 ^ 2) =
      fun w ↦ f z ^ 2 * (2 * f w * deriv f w) - g z ^ 2 * (2 * g w * deriv g w) :=
    funext fun w ↦ (hL w).unique ((hR w).congr_of_eventuallyEq (.of_forall fun w ↦ by
      simpa [f, g] using jacobiThetaFour_add_mul_jacobiThetaFour_sub' z w τ))
  -- second derivatives at `w = 0`
  have hL2 := ((((f2 (z + 0)).comp_const_add z 0).mul ((f1 (z - 0)).comp_const_sub z 0)).sub
    (((f1 (z + 0)).comp_const_add z 0).mul ((f2 (z - 0)).comp_const_sub z 0))).mul_const
    (f 0 ^ 2)
  have hR2 := ((((f1 0).const_mul 2).mul (f2 0)).const_mul (f z ^ 2)).sub
    ((((g1 0).const_mul 2).mul (g2 0)).const_mul (g z ^ 2))
  have h := hL2.unique (hR2.congr_of_eventuallyEq (.of_forall fun w ↦ congrFun hLR w))
  simp only [add_zero, sub_zero, hf0, hg0] at h
  linear_combination h / 2

end TauCeti
