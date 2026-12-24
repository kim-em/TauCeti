/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Quarter-period translations of the Jacobian elliptic functions

The half-period translations of the Jacobi theta functions give the Neville shifts
{forward (full := TauCeti.nevilleTheta_s_add_jacobiK)}`nevilleTheta_s_add_jacobiK`,
{forward (full := TauCeti.nevilleTheta_c_add_jacobiK)}`nevilleTheta_c_add_jacobiK`,
{forward (full := TauCeti.nevilleTheta_d_add_jacobiK)}`nevilleTheta_d_add_jacobiK`, and
{forward (full := TauCeti.nevilleTheta_n_add_jacobiK)}`nevilleTheta_n_add_jacobiK` (DLMF §20.2).
These yield {forward (full := TauCeti.jacobiSnTau_add_jacobiK)}`jacobiSnTau_add_jacobiK`,
{forward (full := TauCeti.jacobiCnTau_add_jacobiK)}`jacobiCnTau_add_jacobiK`, and
{forward (full := TauCeti.jacobiDnTau_add_jacobiK)}`jacobiDnTau_add_jacobiK` in terms of the
Glaisher quotients $`\operatorname{cd}`, $`\operatorname{sd}`, and $`\operatorname{nd}` (DLMF Table
22.4.3). The quotients $`\operatorname{cd}` and $`\operatorname{sd}` agree with
$`\operatorname{cn} / \operatorname{dn}` and $`\operatorname{sn} / \operatorname{dn}` away from
zeros of the Neville theta $`\theta_n`, where cancelling the common denominator is valid.

The translation by the other quarter period $`iK' = \tau K` shifts the theta argument by
$`\pi\tau/2`, which permutes the four thetas up to the theta multiplier
({forward (full := TauCeti.nevilleTheta_s_add_tau_mul_jacobiK)}`nevilleTheta_s_add_tau_mul_jacobiK`,
{forward (full := TauCeti.nevilleTheta_c_add_tau_mul_jacobiK)}`nevilleTheta_c_add_tau_mul_jacobiK`,
{forward (full := TauCeti.nevilleTheta_d_add_tau_mul_jacobiK)}`nevilleTheta_d_add_tau_mul_jacobiK`,
{forward (full := TauCeti.nevilleTheta_n_add_tau_mul_jacobiK)}`nevilleTheta_n_add_tau_mul_jacobiK`);
the multiplier cancels in the quotients
{forward (full := TauCeti.jacobiSnTau_add_tau_mul_jacobiK)}`jacobiSnTau_add_tau_mul_jacobiK`,
{forward (full := TauCeti.jacobiCnTau_add_tau_mul_jacobiK)}`jacobiCnTau_add_tau_mul_jacobiK` and
{forward (full := TauCeti.jacobiDnTau_add_tau_mul_jacobiK)}`jacobiDnTau_add_tau_mul_jacobiK`:
$`\operatorname{sn}(u + iK') = k^{-1} \operatorname{ns}(u)`,
$`\operatorname{cn}(u + iK') = -ik^{-1} \operatorname{ds}(u)` and
$`\operatorname{dn}(u + iK') = -i \operatorname{cs}(u)` for every $`u` (DLMF Table 22.4.3).

The translations $`u \mapsto u + K`, $`u \mapsto u + iK'` and $`u \mapsto u + K + iK'` act on the
four Neville theta functions by the letter permutations $`s \leftrightarrow c, d \leftrightarrow n`,
$`s \leftrightarrow n, c \leftrightarrow d` and $`s \leftrightarrow d, c \leftrightarrow n`, up to
constant factors and, for the shifts involving $`iK'`, the theta multiplier common to all four
letters. In each Glaisher quotient $`pq = \theta_p/\theta_q` the multiplier cancels, so every row of
DLMF Table 22.4.3 holds for all $`u`: at the poles both sides are the junk value $`0`. For
$`\operatorname{Im} \tau \le 0` all the functions are $`0`. This gives the row at $`u + K + iK'` for
$`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}`,

  $`\operatorname{sn}(u + K + iK') = k^{-1} \operatorname{dc} u`,
  $`\operatorname{cn}(u + K + iK') = -i k'k^{-1} \operatorname{nc} u`,
  $`\operatorname{dn}(u + K + iK') = i k' \operatorname{sc} u`,

and the rows at $`u + K`, $`u + iK'` and $`u + K + iK'` for each of the other nine functions
$`\operatorname{cd}, \operatorname{sd}, \operatorname{nd}, \operatorname{dc}, \operatorname{nc}, \operatorname{sc}, \operatorname{ns}, \operatorname{ds}, \operatorname{cs}`,
one theorem per entry.

## Main results

* {forward}`TauCeti.jacobiSnTau_add_jacobiK`, {forward}`TauCeti.jacobiCnTau_add_jacobiK`,
  {forward}`TauCeti.jacobiDnTau_add_jacobiK`, {forward}`TauCeti.jacobiSnTau_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiCnTau_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiDnTau_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiSnTau_add_jacobiK_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiCnTau_add_jacobiK_add_tau_mul_jacobiK`,
  {forward}`TauCeti.jacobiDnTau_add_jacobiK_add_tau_mul_jacobiK`: the rows $`K`, $`iK'` and
  $`K + iK'` for $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}`.
* {forward}`TauCeti.jacobiGlaisherTau_c_d_add_jacobiK`, …,
  {forward}`TauCeti.jacobiGlaisherTau_c_s_add_jacobiK`,
  {forward}`TauCeti.jacobiGlaisherTau_c_d_add_tau_mul_jacobiK`, …,
  {forward}`TauCeti.jacobiGlaisherTau_c_s_add_jacobiK_add_tau_mul_jacobiK`: the rows $`K`, $`iK'`
  and $`K + iK'` for the other nine functions, named {lit}`jacobiGlaisherTau_p_q_add_…` for $`pq`.

The letter-permutation form of the shifts is adapted from the source's lemma for the shift by $`K`,
the source's lemma for the shift by $`iK'` and the source's lemma for the shift by $`K + iK'` in
the file DLMF/JacobiElliptic/QuarterPeriodShifts.lean of B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0).

## References

* NIST _Digital Library of Mathematical Functions_, Table 22.4.3, {url}`https://dlmf.nist.gov/22.4`.
* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (2.2.17)–(2.2.19), p. 28.
-/

public section

open scoped Real

namespace TauCeti

/-- With nonzero scale, $`u \mapsto u + K` shifts the normalized theta argument by $`\pi/2`. -/
theorem add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + jacobiK τ) / jacobiThetaThree 0 τ ^ 2 = u / jacobiThetaThree 0 τ ^ 2 + π / 2 := by
  rw [jacobiK_def, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]

/-- The quarter-period translation of Neville's $`\theta_s` to a multiple of $`\theta_c`
(DLMF 20.2.12). -/
theorem nevilleTheta_s_add_jacobiK (τ u : ℂ) :
    nevilleTheta .s τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_c, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's $`\theta_c` to a multiple of $`\theta_s`
(DLMF 20.2.11). -/
theorem nevilleTheta_c_add_jacobiK (τ u : ℂ) :
    nevilleTheta .c τ (u + jacobiK τ) =
      -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_s, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's $`\theta_d` to a multiple of $`\theta_n`
(DLMF 20.2.14). -/
theorem nevilleTheta_d_add_jacobiK (τ u : ℂ) :
    nevilleTheta .d τ (u + jacobiK τ) =
      (jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_n, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaThree_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's $`\theta_n` to a multiple of $`\theta_d`
(DLMF 20.2.13). -/
theorem nevilleTheta_n_add_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + jacobiK τ) =
      (jacobiThetaThree 0 τ / jacobiThetaFour 0 τ) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_d, add_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_div_two]
  field_simp [h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation $`\operatorname{sn}(u + K) = \operatorname{cd}(u)` (DLMF Table
22.4.3). -/
theorem jacobiSnTau_add_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ) = jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_add_jacobiK, nevilleTheta_n_add_jacobiK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation $`cn(u + K) = -k' sd(u)` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ) = -thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation $`dn(u + K) = k' nd(u)` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ) = thetaComplModulus τ * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_add_jacobiK, nevilleTheta_n_add_jacobiK,
    thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-! ### Translation by $`iK' = \tau K` -/

section TauShift

open Complex

/-- With nonzero scale, $`u \mapsto u + \tau K` shifts the normalized theta argument by
$`\pi\tau/2`. -/
theorem add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero {τ : ℂ}
    (h : jacobiThetaThree 0 τ ≠ 0) (u : ℂ) :
    (u + τ * jacobiK τ) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + π * τ / 2 := by
  rw [jacobiK_def, add_div]
  field_simp

/-- The quarter-period translation of Neville's $`\theta_s` by $`iK' = \tau K` to a multiple of
$`\theta_n` (DLMF 20.2.14), with $`M` the theta multiplier at $`\zeta = u/\theta_3^2(0|\tau)`. -/
theorem nevilleTheta_s_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .s τ (u + τ * jacobiK τ) =
      I * (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ) * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_s, nevilleTheta_n, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaOne_add_pi_mul_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation of Neville's $`\theta_c` by $`iK' = \tau K` to a multiple of
$`\theta_d` (DLMF 20.2.13), with $`M` the theta multiplier at $`\zeta = u/\theta_3^2(0|\tau)`. -/
theorem nevilleTheta_c_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .c τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ) * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_c, nevilleTheta_d, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaTwo_add_pi_mul_div_two]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3]

/-- The quarter-period translation of Neville's $`\theta_d` by $`iK' = \tau K` to a multiple of
$`\theta_c` (DLMF 20.2.12), with $`M` the theta multiplier at $`\zeta = u/\theta_3^2(0|\tau)`. -/
theorem nevilleTheta_d_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .d τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_d, nevilleTheta_c, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaThree_add_pi_mul_div_two]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3]

/-- The quarter-period translation of Neville's $`\theta_n` by $`iK' = \tau K` to a multiple of
$`\theta_s` (DLMF 20.2.11), with $`M` the theta multiplier at $`\zeta = u/\theta_3^2(0|\tau)`. -/
theorem nevilleTheta_n_add_tau_mul_jacobiK (τ u : ℂ) :
    nevilleTheta .n τ (u + τ * jacobiK τ) =
      I * (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) * nevilleTheta .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h3 : jacobiThetaThree 0 τ ≠ 0 := jacobiThetaThree_zero_ne_zero hτ
  rw [nevilleTheta_n, nevilleTheta_s, add_tau_mul_jacobiK_div_jacobiThetaThree_sq_of_ne_zero h3,
    jacobiThetaFour_add_pi_mul_div_two, deriv_jacobiThetaOne_zero]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, h3, jacobiThetaFour_zero_ne_zero hτ]

/-- The quarter-period translation $`\operatorname{sn}(u + iK') = k^{-1} \operatorname{ns}(u)`, with
$`iK' = \tau K` (DLMF Table 22.4.3). -/
theorem jacobiSnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + τ * jacobiK τ) = (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

/-- The quarter-period translation $`\operatorname{cn}(u + iK') = -i k^{-1} \operatorname{ds}(u)`,
with $`iK' = \tau K` (DLMF Table 22.4.3). -/
theorem jacobiCnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + τ * jacobiK τ) =
      -I * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_n(u + τK)` carries a factor `i`; `i⁻¹ = -i` takes it out of the denominator.
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, thetaModulus_def, div_eq_mul_inv, mul_inv, inv_I]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

/-- The quarter-period translation $`\operatorname{dn}(u + iK') = -i \operatorname{cs}(u)`, with
$`iK' = \tau K` (DLMF Table 22.4.3). -/
theorem jacobiDnTau_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + τ * jacobiK τ) = -I * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  -- `θ_n(u + τK)` carries a factor `i`; `i⁻¹ = -i` takes it out of the denominator.
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_add_tau_mul_jacobiK,
    nevilleTheta_n_add_tau_mul_jacobiK, div_eq_mul_inv, mul_inv, inv_I]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    thetaMultiplier_ne_zero]

end TauShift

section Table

open Complex

/-! ### The table of quarter-period translations: letter permutations -/

/-- The letter permutation $`s \leftrightarrow c`, $`d \leftrightarrow n` of the shift by $`K`. -/
private def swapK : JacobiLetter → JacobiLetter
  | .s => .c
  | .c => .s
  | .d => .n
  | .n => .d

/-- The constant factor of $`\theta_p` under the shift by $`K`. -/
private noncomputable def factorK : JacobiLetter → ℂ → ℂ
  | .s, τ => jacobiThetaThree 0 τ / jacobiThetaFour 0 τ
  | .c, τ => -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ)
  | .d, τ => jacobiThetaFour 0 τ / jacobiThetaThree 0 τ
  | .n, τ => jacobiThetaThree 0 τ / jacobiThetaFour 0 τ

/-- The letter permutation $`s \leftrightarrow n`, $`c \leftrightarrow d` of the shift by
$`iK' = \tau K`. -/
private def swapT : JacobiLetter → JacobiLetter
  | .s => .n
  | .c => .d
  | .d => .c
  | .n => .s

/-- The constant factor of $`\theta_p` under the shift by $`iK' = \tau K`, apart from the
multiplier. -/
private noncomputable def factorT : JacobiLetter → ℂ → ℂ
  | .s, τ => I * (jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ)
  | .c, τ => jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ
  | .d, τ => jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ
  | .n, τ => I * (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ)

private theorem nevilleTheta_add_jacobiK_letter (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p τ (u + jacobiK τ) = factorK p τ * nevilleTheta (swapK p) τ u := by
  cases p
  · exact nevilleTheta_s_add_jacobiK τ u
  · exact nevilleTheta_c_add_jacobiK τ u
  · exact nevilleTheta_d_add_jacobiK τ u
  · exact nevilleTheta_n_add_jacobiK τ u

private theorem nevilleTheta_add_tau_mul_jacobiK_letter (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p τ (u + τ * jacobiK τ) =
      (thetaMultiplier (u / jacobiThetaThree 0 τ ^ 2) τ)⁻¹ *
        (factorT p τ * nevilleTheta (swapT p) τ u) := by
  cases p
  · rw [nevilleTheta_s_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_c_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_d_add_tau_mul_jacobiK, factorT, swapT]
    ring
  · rw [nevilleTheta_n_add_tau_mul_jacobiK, factorT, swapT]
    ring

/-- The shift by $`K` of a Glaisher quotient, in letter-permutation form. -/
private theorem jacobiGlaisherTau_add_jacobiK_letter (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + jacobiK τ) =
      factorK p τ / factorK q τ * jacobiGlaisherTau (swapK p) (swapK q) τ u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_add_jacobiK_letter,
    nevilleTheta_add_jacobiK_letter, mul_div_mul_comm]

/-- The shift by $`iK' = \tau K` of a Glaisher quotient, in letter-permutation form: the theta
multiplier cancels. -/
private theorem jacobiGlaisherTau_add_tau_mul_jacobiK_letter (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + τ * jacobiK τ) =
      factorT p τ / factorT q τ * jacobiGlaisherTau (swapT p) (swapT q) τ u := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_add_tau_mul_jacobiK_letter,
    nevilleTheta_add_tau_mul_jacobiK_letter,
    mul_div_mul_left _ _ (inv_ne_zero (thetaMultiplier_ne_zero _ _)), mul_div_mul_comm]

/-- The shift by $`K + iK'` of a Glaisher quotient, in letter-permutation form. -/
private theorem jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter (p q : JacobiLetter)
    (τ u : ℂ) :
    jacobiGlaisherTau p q τ (u + jacobiK τ + τ * jacobiK τ) =
      factorK p τ / factorK q τ * (factorT (swapK p) τ / factorT (swapK q) τ) *
        jacobiGlaisherTau (swapT (swapK p)) (swapT (swapK q)) τ u := by
  rw [add_right_comm, jacobiGlaisherTau_add_jacobiK_letter,
    jacobiGlaisherTau_add_tau_mul_jacobiK_letter, mul_assoc]

/-! ### The row $`K + iK'` for $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}` -/

/-- $`\operatorname{sn}(u + K + iK') = k^{-1} \operatorname{dc} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiSnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiSnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-- $`\operatorname{cn}(u + K + iK') = -i k'k^{-1} \operatorname{nc} u`, with $`iK' = \tau K` (DLMF
Table 22.4.3). -/
theorem jacobiCnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiCnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiCnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-- $`\operatorname{dn}(u + K + iK') = i k' \operatorname{sc} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiDnTau_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiDnTau τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaComplModulus τ * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiDnTau]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ]

/-! ### The rows $`K`, $`iK'` and $`K + iK'` for the other nine functions -/

/-- $`cd(u + K) = -sn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + jacobiK τ) = -jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`sd(u + K) = k'^{-1} cn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + jacobiK τ) = (thetaComplModulus τ)⁻¹ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`nd(u + K) = k'^{-1} dn u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_d_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + jacobiK τ) = (thetaComplModulus τ)⁻¹ * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`dc(u + K) = -ns u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + jacobiK τ) = -jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`nc(u + K) = -k'^{-1} ds u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + jacobiK τ) =
      -(thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`sc(u + K) = -k'^{-1} cs u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_c_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + jacobiK τ) =
      -(thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`\operatorname{ns}(u + K) = \operatorname{dc}(u)` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_n_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + jacobiK τ) = jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`ds(u + K) = k' nc u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + jacobiK τ) =
      thetaComplModulus τ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`cs(u + K) = -k' sc u` (DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + jacobiK τ) =
      -thetaComplModulus τ * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_letter]
  simp only [factorK, swapK, thetaComplModulus_def]
  field_simp [jacobiThetaThree_zero_ne_zero hτ, jacobiThetaFour_zero_ne_zero hτ]

/-- $`\operatorname{cd}(u + iK') = k^{-1} \operatorname{dc} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + τ * jacobiK τ) =
      (thetaModulus τ)⁻¹ * jacobiGlaisherTau .d .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{sd}(u + iK') = i k^{-1} \operatorname{nc} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + τ * jacobiK τ) =
      I * (thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{nd}(u + iK') = i \operatorname{sc} u`, with $`iK' = \tau K` (DLMF Table 22.4.3).
-/
theorem jacobiGlaisherTau_n_d_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + τ * jacobiK τ) = I * jacobiGlaisherTau .s .c τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{dc}(u + iK') = k \operatorname{cd} u`, with $`iK' = \tau K` (DLMF Table 22.4.3).
-/
theorem jacobiGlaisherTau_d_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + τ * jacobiK τ) =
      thetaModulus τ * jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{nc}(u + iK') = i k \operatorname{sd} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + τ * jacobiK τ) =
      I * thetaModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{sc}(u + iK') = i \operatorname{nd} u`, with $`iK' = \tau K` (DLMF Table 22.4.3).
-/
theorem jacobiGlaisherTau_s_c_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + τ * jacobiK τ) = I * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{ns}(u + iK') = k \operatorname{sn} u`, with $`iK' = \tau K` (DLMF Table 22.4.3).
-/
theorem jacobiGlaisherTau_n_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + τ * jacobiK τ) = thetaModulus τ * jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{ds}(u + iK') = -i k \operatorname{cn} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + τ * jacobiK τ) = -I * thetaModulus τ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]
  linear_combination jacobiCnTau τ u * I_sq

/-- $`\operatorname{cs}(u + iK') = -i \operatorname{dn} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + τ * jacobiK τ) = -I * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_tau_mul_jacobiK_letter]
  simp only [factorT, swapT]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ, I_sq]
  linear_combination jacobiDnTau τ u * I_sq

/-- $`\operatorname{cd}(u + K + iK') = -k^{-1} \operatorname{ns} u`, with $`iK' = \tau K` (DLMF
Table 22.4.3). -/
theorem jacobiGlaisherTau_c_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -(thetaModulus τ)⁻¹ * jacobiGlaisherTau .n .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{sd}(u + K + iK') = -i (kk')^{-1} \operatorname{ds} u`, with $`iK' = \tau K`
(DLMF Table 22.4.3). -/
theorem jacobiGlaisherTau_s_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * (thetaModulus τ * thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .d .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination jacobiGlaisherTau .d .s τ u * I_sq

/-- $`\operatorname{nd}(u + K + iK') = -i k'^{-1} \operatorname{cs} u`, with $`iK' = \tau K` (DLMF
Table 22.4.3). -/
theorem jacobiGlaisherTau_n_d_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .d τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * (thetaComplModulus τ)⁻¹ * jacobiGlaisherTau .c .s τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination jacobiGlaisherTau .c .s τ u * I_sq

/-- $`\operatorname{dc}(u + K + iK') = -k \operatorname{sn} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_d_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .c τ (u + jacobiK τ + τ * jacobiK τ) =
      -thetaModulus τ * jacobiSnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{nc}(u + K + iK') = i k k'^{-1} \operatorname{cn} u`, with $`iK' = \tau K` (DLMF
Table 22.4.3). -/
theorem jacobiGlaisherTau_n_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .c τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaModulus τ * (thetaComplModulus τ)⁻¹ * jacobiCnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination -jacobiCnTau τ u * I_sq

/-- $`\operatorname{sc}(u + K + iK') = i k'^{-1} \operatorname{dn} u`, with $`iK' = \tau K` (DLMF
Table 22.4.3). -/
theorem jacobiGlaisherTau_s_c_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .s .c τ (u + jacobiK τ + τ * jacobiK τ) =
      I * (thetaComplModulus τ)⁻¹ * jacobiDnTau τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]
  linear_combination -jacobiDnTau τ u * I_sq

/-- $`\operatorname{ns}(u + K + iK') = k \operatorname{cd} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_n_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .n .s τ (u + jacobiK τ + τ * jacobiK τ) =
      thetaModulus τ * jacobiGlaisherTau .c .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{ds}(u + K + iK') = i k k' \operatorname{sd} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_d_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .d .s τ (u + jacobiK τ + τ * jacobiK τ) =
      I * thetaModulus τ * thetaComplModulus τ * jacobiGlaisherTau .s .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaModulus_def, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

/-- $`\operatorname{cs}(u + K + iK') = -i k' \operatorname{nd} u`, with $`iK' = \tau K` (DLMF Table
22.4.3). -/
theorem jacobiGlaisherTau_c_s_add_jacobiK_add_tau_mul_jacobiK (τ u : ℂ) :
    jacobiGlaisherTau .c .s τ (u + jacobiK τ + τ * jacobiK τ) =
      -I * thetaComplModulus τ * jacobiGlaisherTau .n .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  rw [jacobiGlaisherTau_add_jacobiK_add_tau_mul_jacobiK_letter]
  simp only [factorK, factorT, swapK, swapT, thetaComplModulus_def]
  field_simp [jacobiThetaTwo_zero_ne_zero hτ, jacobiThetaThree_zero_ne_zero hτ,
    jacobiThetaFour_zero_ne_zero hτ, I_sq]

end Table

end TauCeti
