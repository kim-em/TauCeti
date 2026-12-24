/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Tau
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import scripts.DocRoles

set_option doc.verso true

/-!
# Double and half arguments of the Jacobian elliptic functions

For the Jacobian elliptic functions $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}`
of {name}`TauCeti.jacobiSnTau`, with {forward_lean (ns := TauCeti)}`k = thetaModulus τ`, we prove
the duplication formulas (DLMF 22.6.5–22.6.7)

  $`sn 2u = 2 sn u cn u dn u/(1 - k^2 sn^4u)`,
  $`cn 2u = (cn^2u - sn^2u dn^2u)/(1 - k^2 sn^4u)`,
  $`dn 2u = (dn^2u - k^2 sn^2u cn^2u)/(1 - k^2 sn^4u)`

and the bisection formulas (DLMF 22.6.19–22.6.21)

  $`sn^2(u/2) = (1 - cn u)/(1 + dn u)`,
  $`cn^2(u/2) = (dn u + cn u)/(1 + dn u)`,
  $`dn^2(u/2) = (dn u + cn u)/(1 + cn u)`,

and from the latter the values at $`K/2`, with $`k' = \operatorname{thetaComplModulus}(\tau)`,

  $`sn^2(K/2) = 1/(1 + k')`, $`cn^2(K/2) = k'/(1 + k')`, $`dn^2(K/2) = k'`.

The first group consists of quotients of the duplication formulas of Neville's theta functions,
valid for all $`u` and $`\tau`, such as
$`\theta_s(2u) = 2 \theta_s(u) \theta_c(u) \theta_d(u) \theta_n(u)` and
$`\theta_n(2u) = \theta_n(u)^4 - k^2 \theta_s(u)^4`. By the last one the zeros of the denominator
$`1 - k^2 sn^4u` are poles of the left-hand sides, where both sides have the junk value $`0`; so the
denominator needs no hypothesis, and for $`\operatorname{sn}(2u)` no hypothesis is needed at all.
For the second group the theta formulas give
$`\theta_n(2v) - \theta_c(2v) = 2 \theta_s(v)^2 \theta_d(v)^2`,
$`\theta_n(2v) + \theta_d(2v) = 2 \theta_n(v)^2 \theta_d(v)^2`,
$`\theta_d(2v) + \theta_c(2v) = 2 \theta_c(v)^2 \theta_d(v)^2` and
$`\theta_n(2v) + \theta_c(2v) = 2 \theta_n(v)^2 \theta_c(v)^2`, of which the bisection formulas are
quotients at $`v = u/2`.

## Main results

* {forward}`TauCeti.nevilleTheta_s_two_mul`, {forward}`TauCeti.nevilleTheta_c_two_mul`,
  {forward}`TauCeti.nevilleTheta_d_two_mul`, {forward}`TauCeti.nevilleTheta_n_two_mul`: the
  duplication formulas of Neville's theta functions.
* {forward}`TauCeti.jacobiSnTau_two_mul`, {forward}`TauCeti.jacobiCnTau_two_mul`,
  {forward}`TauCeti.jacobiDnTau_two_mul`: the duplication formulas of $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}`.
* {forward}`TauCeti.jacobiSnTau_half_sq`, {forward}`TauCeti.jacobiCnTau_half_sq`,
  {forward}`TauCeti.jacobiDnTau_half_sq`: the bisection formulas.
* {forward}`TauCeti.jacobiSnTau_jacobiK_div_two_sq`,
  {forward}`TauCeti.jacobiCnTau_jacobiK_div_two_sq`,
  {forward}`TauCeti.jacobiDnTau_jacobiK_div_two_sq`: the values at $`K/2`.

## References

* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (2.4.4)–(2.4.9), p. 34.
* NIST _Digital Library of Mathematical Functions_, 22.6.5–22.6.7, 22.6.19–22.6.21 and
  Table 22.5.2.

The statements are those of the source's duplication lemma for $`\operatorname{sn}`, the source's
bisection lemma for $`\operatorname{sn}` and their companions for $`\operatorname{cn}` and
$`\operatorname{dn}` in the file DLMF/JacobiElliptic/ElementaryIdentities.lean of B. Braams,
lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), which are stated for a modulus $`k` and
derived from the addition theorems of the quotients.
-/

public section

namespace TauCeti

/-! ### Duplication -/

/-- *The duplication formula of Neville's $`\theta_s`*:
$`\theta_s(2u) = 2 \theta_s(u) \theta_c(u) \theta_d(u) \theta_n(u)`. For {lean}`τ.im ≤ 0` both sides
are $`0`. -/
theorem nevilleTheta_s_two_mul (τ u : ℂ) :
    nevilleTheta .s τ (2 * u) =
      2 * nevilleTheta .s τ u * nevilleTheta .c τ u * nevilleTheta .d τ u *
        nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_s_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- *The duplication formula of Neville's $`\theta_c`*:
$`\theta_c(2u) = \theta_c(u)^2 \theta_n(u)^2 - \theta_s(u)^2 \theta_d(u)^2`. For {lean}`τ.im ≤ 0`
both sides are $`0`. -/
theorem nevilleTheta_c_two_mul (τ u : ℂ) :
    nevilleTheta .c τ (2 * u) =
      nevilleTheta .c τ u ^ 2 * nevilleTheta .n τ u ^ 2 -
        nevilleTheta .s τ u ^ 2 * nevilleTheta .d τ u ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_c_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- *The duplication formula of Neville's $`\theta_d`*: with {forward_lean}`k = thetaModulus τ`,
$`\theta_d(2u) = \theta_d(u)^2 \theta_n(u)^2 - k^2 \theta_s(u)^2 \theta_c(u)^2`. For
{lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem nevilleTheta_d_two_mul (τ u : ℂ) :
    nevilleTheta .d τ (2 * u) =
      nevilleTheta .d τ u ^ 2 * nevilleTheta .n τ u ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 * nevilleTheta .c τ u ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_d_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- *The duplication formula of Neville's $`\theta_n`*: with {forward_lean}`k = thetaModulus τ`,
$`\theta_n(2u) = \theta_n(u)^4 - k^2 \theta_s(u)^4`. For {lean}`τ.im ≤ 0` both sides are $`0`. -/
theorem nevilleTheta_n_two_mul (τ u : ℂ) :
    nevilleTheta .n τ (2 * u) =
      nevilleTheta .n τ u ^ 4 - thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 4 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h := nevilleTheta_n_add_mul_nevilleTheta_n_sub τ u u
  rw [sub_self, nevilleTheta_n_zero hτ, ← two_mul] at h
  linear_combination h

/-- *The duplication formula for $`\operatorname{sn}`* (DLMF 22.6.5): with
{forward_lean}`k = thetaModulus τ`, $`sn 2u = 2 sn u cn u dn u/(1 - k^2 sn^4u)`, for all {lean}`τ`
and {lean}`u`. At the poles of $`\operatorname{sn}(u)` and where the denominator vanishes both sides
are $`0`. -/
theorem jacobiSnTau_two_mul (τ u : ℂ) :
    jacobiSnTau τ (2 * u) = 2 * jacobiSnTau τ u * jacobiCnTau τ u * jacobiDnTau τ u /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_s_two_mul, nevilleTheta_n_two_mul]
  rcases eq_or_ne (nevilleTheta .n τ u) 0 with hu | hu
  · simp [hu]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-- *The duplication formula for $`\operatorname{cn}`* (DLMF 22.6.6): with
{forward_lean}`k = thetaModulus τ`, $`cn 2u = (cn^2u - sn^2u dn^2u)/(1 - k^2 sn^4u)` wherever
$`\theta_n(u|\tau)` does not vanish. Where the denominator vanishes both sides are $`0`. -/
theorem jacobiCnTau_two_mul {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiCnTau τ (2 * u) = (jacobiCnTau τ u ^ 2 - jacobiSnTau τ u ^ 2 * jacobiDnTau τ u ^ 2) /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_c_two_mul, nevilleTheta_n_two_mul]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-- *The duplication formula for $`\operatorname{dn}`* (DLMF 22.6.7): with
{forward_lean}`k = thetaModulus τ`, $`dn 2u = (dn^2u - k^2 sn^2u cn^2u)/(1 - k^2 sn^4u)` wherever
$`\theta_n(u|\tau)` does not vanish. Where the denominator vanishes both sides are $`0`. -/
theorem jacobiDnTau_two_mul {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ (2 * u) =
      (jacobiDnTau τ u ^ 2 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiCnTau τ u ^ 2) /
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 4) := by
  simp only [jacobiGlaisherTau_def, nevilleTheta_d_two_mul, nevilleTheta_n_two_mul]
  conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 4 hu)]
  congr 1 <;> field_simp

/-! ### Bisection -/

/-- The sums and the difference of Neville's theta functions at {lean}`u` that occur in the
bisection formulas are twice the product of two squares at $`u/2`. -/
private theorem nevilleTheta_add_nevilleTheta_eq (τ u : ℂ) :
    nevilleTheta .n τ u - nevilleTheta .c τ u =
        2 * nevilleTheta .s τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .n τ u + nevilleTheta .d τ u =
        2 * nevilleTheta .n τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .d τ u + nevilleTheta .c τ u =
        2 * nevilleTheta .c τ (u / 2) ^ 2 * nevilleTheta .d τ (u / 2) ^ 2 ∧
      nevilleTheta .n τ u + nevilleTheta .c τ u =
        2 * nevilleTheta .n τ (u / 2) ^ 2 * nevilleTheta .c τ (u / 2) ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v := ⟨u / 2, (mul_div_cancel₀ u two_ne_zero).symm⟩
  obtain ⟨h1, h2, -⟩ := nevilleTheta_sq_add_sq τ v
  rw [mul_div_cancel_left₀ v two_ne_zero, nevilleTheta_n_two_mul, nevilleTheta_c_two_mul,
    nevilleTheta_d_two_mul]
  set S := nevilleTheta .s τ v
  set C := nevilleTheta .c τ v
  set D := nevilleTheta .d τ v
  set N := nevilleTheta .n τ v
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-N ^ 2) * h1 - S ^ 2 * h2
  · linear_combination (-thetaModulus τ ^ 2 * S ^ 2) * h1 - N ^ 2 * h2
  · linear_combination (-D ^ 2) * h1 - C ^ 2 * h2
  · linear_combination (-N ^ 2) * h1 - S ^ 2 * h2

/-- *The bisection formula for $`\operatorname{sn}`* (DLMF 22.6.19):
$`sn^2(u/2) = (1 - cn u)/(1 + dn u)` wherever $`\theta_n(u|\tau)` and the denominator do not vanish.
-/
theorem jacobiSnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hd : 1 + jacobiDnTau τ u ≠ 0) :
    jacobiSnTau τ (u / 2) ^ 2 = (1 - jacobiCnTau τ u) / (1 + jacobiDnTau τ u) := by
  obtain ⟨h1, h2, -, -⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hd ⊢
  rw [one_add_div hu, h2] at hd ⊢
  rw [one_sub_div hu, h1, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .d τ (u / 2) ≠ 0 := fun h ↦ hd (by simp [h])
  field_simp

/-- *The bisection formula for $`\operatorname{cn}`* (DLMF 22.6.20):
$`cn^2(u/2) = (dn u + cn u)/(1 + dn u)` wherever $`\theta_n(u|\tau)` and the denominator do not
vanish. -/
theorem jacobiCnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hd : 1 + jacobiDnTau τ u ≠ 0) :
    jacobiCnTau τ (u / 2) ^ 2 =
      (jacobiDnTau τ u + jacobiCnTau τ u) / (1 + jacobiDnTau τ u) := by
  obtain ⟨-, h2, h3, -⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hd ⊢
  rw [one_add_div hu, h2] at hd ⊢
  rw [← add_div, h3, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .d τ (u / 2) ≠ 0 := fun h ↦ hd (by simp [h])
  field_simp

/-- *The bisection formula for $`\operatorname{dn}`* (DLMF 22.6.21):
$`dn^2(u/2) = (dn u + cn u)/(1 + cn u)` wherever $`\theta_n(u|\tau)` and the denominator do not
vanish. -/
theorem jacobiDnTau_half_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hc : 1 + jacobiCnTau τ u ≠ 0) :
    jacobiDnTau τ (u / 2) ^ 2 =
      (jacobiDnTau τ u + jacobiCnTau τ u) / (1 + jacobiCnTau τ u) := by
  obtain ⟨-, -, h3, h4⟩ := nevilleTheta_add_nevilleTheta_eq τ u
  simp only [jacobiGlaisherTau_def] at hc ⊢
  rw [one_add_div hu, h4] at hc ⊢
  rw [← add_div, h3, div_div_div_cancel_right₀ hu]
  have hne : nevilleTheta .c τ (u / 2) ≠ 0 := fun h ↦ hc (by simp [h])
  field_simp

/-! ### The values at $`K/2` -/

/-- $`sn^2(K/2) = 1/(1 + k')` for {lean}`0 < τ.im`, where
$`k' = \operatorname{thetaComplModulus}(\tau)` (DLMF Table 22.5.2). -/
@[simp]
theorem jacobiSnTau_jacobiK_div_two_sq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiSnTau τ (jacobiK τ / 2) ^ 2 = (1 + thetaComplModulus τ)⁻¹ := by
  have hd := one_add_thetaComplModulus_ne_zero τ
  rw [← jacobiDnTau_jacobiK] at hd
  rw [jacobiSnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) hd, jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, sub_zero, one_div]

/-- $`cn^2(K/2) = k'/(1 + k')` for every {lean}`τ`, where
$`k' = \operatorname{thetaComplModulus}(\tau)` (DLMF Table 22.5.2). -/
@[simp]
theorem jacobiCnTau_jacobiK_div_two_sq (τ : ℂ) :
    jacobiCnTau τ (jacobiK τ / 2) ^ 2 = thetaComplModulus τ / (1 + thetaComplModulus τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  have hd := one_add_thetaComplModulus_ne_zero τ
  rw [← jacobiDnTau_jacobiK] at hd
  rw [jacobiCnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) hd, jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, add_zero]

/-- $`dn^2(K/2) = k'` for every {lean}`τ`, where $`k' = \operatorname{thetaComplModulus}(\tau)`
(DLMF Table 22.5.2). -/
@[simp]
theorem jacobiDnTau_jacobiK_div_two_sq (τ : ℂ) :
    jacobiDnTau τ (jacobiK τ / 2) ^ 2 = thetaComplModulus τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, thetaComplModulus_undef hτ]
  rw [jacobiDnTau_half_sq (nevilleTheta_n_jacobiK_ne_zero hτ) (by simp), jacobiCnTau_jacobiK,
    jacobiDnTau_jacobiK, add_zero, add_zero, div_one]

end TauCeti
