/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Data.Int.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Watson's identities between $`\tau` and $`2\tau`

For all complex $`z`, $`w` and $`\tau` (DLMF 20.7.13–20.7.14):

  $`\theta_1(z|\tau) \theta_1(w|\tau) = \theta_3(z + w|2\tau) \theta_2(z - w|2\tau) - \theta_2(z + w|2\tau) \theta_3(z - w|2\tau)`,
  $`\theta_3(z|\tau) \theta_3(w|\tau) = \theta_3(z + w|2\tau) \theta_3(z - w|2\tau) + \theta_2(z + w|2\tau) \theta_2(z - w|2\tau)`.

For $`\operatorname{Im}(\tau) \le 0` both sides are the junk value $`0`. The second identity is
Watson's product formula for Mathlib's {name}`jacobiTheta₂`,

  $`\vartheta(u|\tau)\,\vartheta(v|\tau) = \vartheta(u + v|2\tau)\,\vartheta(u - v|2\tau) + e^{i\pi\tau + 2\pi i u}\,\vartheta(u + v + \tau|2\tau)\,\vartheta(u - v + \tau|2\tau)`,

whose left side is the double series $`\sum_{j,k} e^{\pi i(j^2 + k^2)\tau + 2\pi i(ju + kv)}`,
reindexed by $`(j + k, j - k)` and split by the parity of $`j + k`. The first follows from the
second by the half-period translations of $`z` and $`w`, through the companion identity for
$`\theta_2\theta_2`.

## Main results

* {forward}`TauCeti.jacobiTheta₂_mul_jacobiTheta₂`: Watson's product formula for
  {name}`jacobiTheta₂`.
* {forward}`TauCeti.jacobiThetaThree_mul_jacobiThetaThree`: DLMF 20.7.14.
* {forward}`TauCeti.jacobiThetaTwo_mul_jacobiThetaTwo`: the companion identity for
  $`\theta_2\theta_2`.
* {forward}`TauCeti.jacobiThetaOne_mul_jacobiThetaOne`: DLMF 20.7.13.

The proofs are adapted from
{forward (full := TauCeti.jacobiTheta₂_mul_jacobiTheta₂)}`jacobiTheta₂_mul_jacobiTheta₂`, the
source's product lemma for $`\theta_3(\tau)`, its product lemma for $`\theta_2(\tau)` and its
product lemma for $`\theta_1(\tau)` in the file DLMF/Theta/Identities/AdditionAndLanden.lean of B.
Braams' lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0).

## References

* NIST _Digital Library of Mathematical Functions_, 20.7.13–20.7.14,
  {url}`https://dlmf.nist.gov/20.7`.
* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (1.8.5)–(1.8.6), p. 18.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- *Watson's product formula* for Mathlib's two-variable theta function
{forward_lean}`ϑ = jacobiTheta₂`:
$`\vartheta(u|\tau)\,\vartheta(v|\tau) = \vartheta(u + v|2\tau)\,\vartheta(u - v|2\tau) + e^{i\pi\tau + 2\pi i u}\,\vartheta(u + v + \tau|2\tau)\,\vartheta(u - v + \tau|2\tau)`.
For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem jacobiTheta₂_mul_jacobiTheta₂ (u v τ : ℂ) :
    jacobiTheta₂ u τ * jacobiTheta₂ v τ =
      jacobiTheta₂ (u + v) (2 * τ) * jacobiTheta₂ (u - v) (2 * τ) +
        cexp (π * I * τ + 2 * π * I * u) *
          (jacobiTheta₂ (u + v + τ) (2 * τ) * jacobiTheta₂ (u - v + τ) (2 * τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h2τ : (2 * τ).im ≤ 0 := by
      simpa using mul_nonpos_of_nonneg_of_nonpos (zero_le_two (α := ℝ)) hτ
    simp [jacobiTheta₂_undef _ hτ, jacobiTheta₂_undef _ h2τ]
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos (two_pos (α := ℝ)) hτ
  have hP := parityEquivProd.hasSum_iff.2 (hasSum_jacobiTheta₂_term_mul (u := u) (v := v) hτ)
  -- the terms with `j + k` even and odd
  have hA := hasSum_jacobiTheta₂_term_mul (u := u + v) (v := u - v) h2τ
  have hB := (hasSum_jacobiTheta₂_term_mul (u := u + v + τ) (v := u - v + τ) h2τ).mul_left
    (cexp (π * I * τ + 2 * π * I * u))
  refine hP.unique (HasSum.sum (hA.congr_fun fun p => ?_) (hB.congr_fun fun p => ?_)) <;>
  · simp only [Function.comp_apply, parityEquivProd_inl, parityEquivProd_inr,
      jacobiTheta₂_term, ← exp_add]
    congr 1
    push_cast
    ring

/-- *Watson's identity for $`\theta_3\theta_3`* (DLMF 20.7.14): for all {lean}`z`, {lean}`w`,
{lean}`τ`,
$`\theta_3(z|\tau) \theta_3(w|\tau) = \theta_3(z + w|2\tau) \theta_3(z - w|2\tau) + \theta_2(z + w|2\tau) \theta_2(z - w|2\tau)`.
-/
theorem jacobiThetaThree_mul_jacobiThetaThree (z w τ : ℂ) :
    jacobiThetaThree z τ * jacobiThetaThree w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) +
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) := by
  have h := jacobiTheta₂_mul_jacobiTheta₂ (z / π) (w / π) τ
  have hM : cexp (π * I * τ + 2 * π * I * (z / π)) =
      thetaMultiplier (z + w) (2 * τ) * thetaMultiplier (z - w) (2 * τ) := by
    rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
    congr 1
    field_simp
    ring
  have a1 : z / π + w / π + τ = (z + w) / π + 2 * τ / 2 := by ring
  have a2 : z / π - w / π + τ = (z - w) / π + 2 * τ / 2 := by ring
  rw [a1, a2, hM, ← add_div, ← sub_div] at h
  rw [jacobiThetaThree_def, jacobiThetaThree_def, h, jacobiThetaThree_def, jacobiThetaThree_def,
    jacobiThetaTwo_def, jacobiThetaTwo_def]
  ring

/-- Watson's identity for $`\theta_2\theta_2`:
$`\theta_2(z|\tau) \theta_2(w|\tau) = \theta_3(z + w|2\tau) \theta_2(z - w|2\tau) + \theta_2(z + w|2\tau) \theta_3(z - w|2\tau)`.
-/
theorem jacobiThetaTwo_mul_jacobiThetaTwo (z w τ : ℂ) :
    jacobiThetaTwo z τ * jacobiThetaTwo w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) +
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) := by
  have h := jacobiThetaThree_mul_jacobiThetaThree (z + π * τ / 2) (-w + π * τ / 2) τ
  rw [show z + π * τ / 2 + (-w + π * τ / 2) = z - w + π * (2 * τ) / 2 by ring,
    show z + π * τ / 2 - (-w + π * τ / 2) = z + w by ring, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_mul_div_two, jacobiThetaTwo_neg] at h
  -- `M(z|τ) M(−w|τ) = M(z − w|2τ)`
  have hM : thetaMultiplier z τ * thetaMultiplier (-w) τ = thetaMultiplier (z - w) (2 * τ) := by
    simp only [thetaMultiplier_def, ← exp_add]
    congr 1
    ring
  have hz := thetaMultiplier_ne_zero z τ
  have hw := thetaMultiplier_ne_zero (-w) τ
  rw [← hM] at h
  field_simp at h
  linear_combination h

/-- *Watson's identity for $`\theta_1\theta_1`* (DLMF 20.7.13): for all {lean}`z`, {lean}`w`,
{lean}`τ`,
$`\theta_1(z|\tau) \theta_1(w|\tau) = \theta_3(z + w|2\tau) \theta_2(z - w|2\tau) - \theta_2(z + w|2\tau) \theta_3(z - w|2\tau)`.
-/
theorem jacobiThetaOne_mul_jacobiThetaOne (z w τ : ℂ) :
    jacobiThetaOne z τ * jacobiThetaOne w τ =
      jacobiThetaThree (z + w) (2 * τ) * jacobiThetaTwo (z - w) (2 * τ) -
        jacobiThetaTwo (z + w) (2 * τ) * jacobiThetaThree (z - w) (2 * τ) := by
  have h := jacobiThetaTwo_mul_jacobiThetaTwo (z + π / 2) (w - π / 2) τ
  have hw : jacobiThetaTwo (w - π / 2) τ = jacobiThetaOne w τ := by
    rw [← jacobiThetaOne_add_pi_div_two, sub_add_cancel]
  rw [show z + π / 2 + (w - π / 2) = z + w by ring,
    show z + π / 2 - (w - π / 2) = z - w + π by ring,
    jacobiThetaTwo_add_pi, jacobiThetaThree_add_pi, hw,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination -h

end TauCeti
