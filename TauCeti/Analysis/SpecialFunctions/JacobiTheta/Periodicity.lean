/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-periodicity of Jacobi's theta functions

This file proves the behaviour of Jacobi's four theta functions
$`\theta_1(z|\tau), \ldots, \theta_4(z|\tau)` under the translations of $`z` by the lattice
$`\pi\mathbb{Z} + \pi\tau\mathbb{Z}` and by the half periods $`\pi/2`, $`\pi\tau/2` and
$`\pi/2 + \pi\tau/2`, and under $`\tau \mapsto \tau + 1`. With the nome $`q = e^{i\pi\tau}` and the
multiplier $`M(z|\tau) = e^{iz + i\pi\tau/4}` ({name}`TauCeti.thetaMultiplier`):

* lattice translations (DLMF 20.2.6–20.2.9), for all integers $`m`, $`n`:
  $`\theta_1(z + (m + n\tau)\pi|\tau) = (-1)^{m+n} q^{-n^2} e^{-2inz} \theta_1(z|\tau)`, and
  likewise for $`\theta_2`, $`\theta_3`, $`\theta_4` with the signs $`(-1)^m`, $`1`, $`(-1)^n`;
* half periods (DLMF 20.2.11–20.2.14): each $`\theta_j` at $`z + \pi/2`, $`z + \pi\tau/2` and
  $`z + \pi/2 + \pi\tau/2` is a multiple of another theta function at $`z`, the multiple being
  $`\pm1` for $`\pi/2` and $`\pm1` or $`\pm i` times $`M(z|\tau)^{-1}` for the other two;
* $`\tau \mapsto \tau + 1` (DLMF 20.7.26–20.7.29):
  $`\theta_1(z|\tau + 1) = e^{i\pi/4} \theta_1(z|\tau)`,
  $`\theta_2(z|\tau + 1) = e^{i\pi/4} \theta_2(z|\tau)`, $`\theta_3(z|\tau + 1) = \theta_4(z|\tau)`
  and $`\theta_4(z|\tau + 1) = \theta_3(z|\tau)`.

All identities hold for every $`\tau`. For $`\operatorname{Im}(\tau) \le 0` both sides of the
identities for $`\theta_1` through $`\theta_4` are the junk value $`0` (and
$`\operatorname{Im}(\tau + 1) = \operatorname{Im}(\tau)`); the multiplier $`M(z|\tau)` is never zero
({name}`TauCeti.thetaMultiplier_ne_zero`), and its translation identities hold as stated. Here
$`q^{-n^2}` is $`e^{-i\pi\tau n^2}`, never a principal power of $`q`.

## Main results

* {forward}`TauCeti.jacobiThetaOne_add_lattice`, …, {forward}`TauCeti.jacobiThetaFour_add_lattice`:
  the lattice translations.
* {forward}`TauCeti.jacobiThetaOne_add_pi`, …: translation by $`\pi`.
* {forward}`TauCeti.jacobiThetaOne_add_pi_div_two`, …: translation by $`\pi/2`, with the values
  $`\theta_1(\pi/2|\tau) = \theta_2(0|\tau)`, $`\theta_2(\pi/2|\tau) = 0`,
  $`\theta_3(\pi/2|\tau) = \theta_4(0|\tau)` and $`\theta_4(\pi/2|\tau) = \theta_3(0|\tau)`
  ({forward}`TauCeti.jacobiThetaOne_pi_div_two`, …) and the reflections
  $`\theta_2(\pi/2 - w|\tau) = \theta_1(w|\tau)` ({forward}`TauCeti.jacobiThetaTwo_pi_div_two_sub`)
  and $`\theta_3(\pi/2 - w|\tau) = \theta_4(w|\tau)`
  ({forward}`TauCeti.jacobiThetaThree_pi_div_two_sub`);
  {forward}`TauCeti.jacobiThetaOne_add_pi_mul_div_two`, …: translation by $`\pi\tau/2`;
  {forward}`TauCeti.jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two`, …: translation by
  $`\pi/2 + \pi\tau/2`.
* {forward}`TauCeti.jacobiThetaOne_add_one`, …, {forward}`TauCeti.jacobiThetaFour_add_one`: the
  effect of $`\tau \mapsto \tau + 1`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.11, Ex. 2–3,
  pp. 464–465.
* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (1.3.2)–(1.3.9), p. 6.
* D. Mumford, _Tata Lectures on Theta I_, Birkhauser, 1983, Ch. I, §1 and Table 0, p. 19, and
  §9, Table V, p. 36.
* NIST _Digital Library of Mathematical Functions_, §20.2(ii)–(iii) and 20.7.26–20.7.29.

The statements follow lean-DLMF ([DLMF/Theta/Basic/Periodicity.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Theta/Basic/Periodicity.lean), the theorems
the lattice translation theorem for $`\theta_1`, …, the half-period theorem for $`\theta_1`, …, and
[DLMF/Theta/Identities/Transformations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Theta/Identities/Transformations.lean)); the proofs are adapted to the definitions of the
four functions through Mathlib's {name}`jacobiTheta₂`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The multiplier -/

/-- $`M(z + \pi/2|\tau) = i M(z|\tau)`. -/
theorem thetaMultiplier_add_pi_div_two (z τ : ℂ) :
    thetaMultiplier (z + π / 2) τ = I * thetaMultiplier z τ := by
  -- split off the exponent `π/2 * i` so that `exp_pi_div_two_mul_I` applies
  rw [thetaMultiplier_def, thetaMultiplier_def,
    show I * (z + π / 2) + π * I * τ / 4 = I * z + π * I * τ / 4 + π / 2 * I by ring, exp_add,
    exp_pi_div_two_mul_I, mul_comm]

/-- $`M(z|\tau + 1) = e^{i\pi/4} M(z|\tau)`. -/
theorem thetaMultiplier_add_one (z τ : ℂ) :
    thetaMultiplier z (τ + 1) = cexp (π * I / 4) * thetaMultiplier z τ := by
  rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
  ring_nf

/-! ### Shared normalizations -/

/-- Division by $`\pi` of a translate by $`\pi/2`. -/
private theorem add_pi_div_two_div_pi (z : ℂ) : (z + π / 2) / π = z / π + 1 / 2 := by
  field_simp

/-- Division by $`\pi` of a translate by $`\pi\tau/2`. -/
private theorem add_pi_mul_div_two_div_pi (z τ : ℂ) : (z + π * τ / 2) / π = z / π + τ / 2 := by
  field_simp

/-- The lattice translation of {name}`jacobiTheta₂` in the normalization of the four theta
functions: the argument $`(z + (m + n\tau)\pi) / \pi + c` is $`(z / \pi + c) + n\tau + m`, and the
translations by {lean}`m` and $`n\tau` act by $`1` and $`e^{-i\pi n(n\tau + 2(z/\pi + c))}`. -/
private theorem jacobiTheta₂_div_pi_add_lattice (z τ c : ℂ) (m n : ℤ) :
    jacobiTheta₂ ((z + (m + n * τ) * π) / π + c) τ =
      cexp (-π * I * n * (n * τ + 2 * (z / π + c))) * jacobiTheta₂ (z / π + c) τ := by
  rw [show (z + (m + n * τ) * π) / π + c = z / π + c + n * τ + m by field_simp; ring,
    jacobiTheta₂_add_intCast, jacobiTheta₂_add_intCast_mul]

/-! ### Lattice translations -/

/-- Quasi-periodicity of $`\theta_3` on the lattice $`\pi\mathbb{Z} + \pi\tau\mathbb{Z}`:
$`\theta_3(z + (m + n\tau)\pi|\tau) = q^{-n^2} e^{-2inz} \theta_3(z|\tau)` with
$`q^{-n^2} = e^{-i\pi\tau n^2}` (DLMF 20.2.8). -/
theorem jacobiThetaThree_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaThree (z + (m + n * τ) * π) τ =
      cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) * jacobiThetaThree z τ := by
  have h := jacobiTheta₂_div_pi_add_lattice z τ 0 m n
  simp only [add_zero] at h
  rw [jacobiThetaThree_def, jacobiThetaThree_def, h, ← exp_add]
  congr 2
  field_simp
  ring

/-- Quasi-periodicity of $`\theta_4` on the lattice $`\pi\mathbb{Z} + \pi\tau\mathbb{Z}`:
$`\theta_4(z + (m + n\tau)\pi|\tau) = (-1)^n q^{-n^2} e^{-2inz} \theta_4(z|\tau)` with
$`q^{-n^2} = e^{-i\pi\tau n^2}` (DLMF 20.2.9). -/
theorem jacobiThetaFour_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaFour (z + (m + n * τ) * π) τ =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaFour z τ := by
  have he : cexp (-π * I * n * (n * τ + 2 * (z / π + 1 / 2))) =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) := by
    simp only [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-n, by field_simp; push_cast; ring⟩
  rw [jacobiThetaFour_def, jacobiThetaFour_def, jacobiTheta₂_div_pi_add_lattice, he]

/-- Quasi-periodicity of $`\theta_2` on the lattice $`\pi\mathbb{Z} + \pi\tau\mathbb{Z}`:
$`\theta_2(z + (m + n\tau)\pi|\tau) = (-1)^m q^{-n^2} e^{-2inz} \theta_2(z|\tau)` with
$`q^{-n^2} = e^{-i\pi\tau n^2}` (DLMF 20.2.7). -/
theorem jacobiThetaTwo_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaTwo (z + (m + n * τ) * π) τ =
      (-1) ^ m * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaTwo z τ := by
  have he : thetaMultiplier (z + (m + n * τ) * π) τ *
      cexp (-π * I * n * (n * τ + 2 * (z / π + τ / 2))) =
        (-1) ^ m * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
          thetaMultiplier z τ := by
    simp only [thetaMultiplier_def, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨0, by field_simp; push_cast; ring⟩
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, jacobiTheta₂_div_pi_add_lattice]
  linear_combination jacobiTheta₂ (z / π + τ / 2) τ * he

/-- Quasi-periodicity of $`\theta_1` on the lattice $`\pi\mathbb{Z} + \pi\tau\mathbb{Z}`:
$`\theta_1(z + (m + n\tau)\pi|\tau) = (-1)^{m+n} q^{-n^2} e^{-2inz} \theta_1(z|\tau)` with
$`q^{-n^2} = e^{-i\pi\tau n^2}` (DLMF 20.2.6). -/
theorem jacobiThetaOne_add_lattice (z τ : ℂ) (m n : ℤ) :
    jacobiThetaOne (z + (m + n * τ) * π) τ =
      (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
        jacobiThetaOne z τ := by
  have he : thetaMultiplier (z + (m + n * τ) * π) τ *
      cexp (-π * I * n * (n * τ + 2 * (z / π + (1 / 2 + τ / 2)))) =
        (-1) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) * cexp (-(2 * I * n * z)) *
          thetaMultiplier z τ := by
    simp only [thetaMultiplier_def, neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-n, by field_simp; push_cast; ring⟩
  rw [jacobiThetaOne_def, jacobiThetaOne_def, add_assoc _ (1 / 2 : ℂ), add_assoc _ (1 / 2 : ℂ),
    jacobiTheta₂_div_pi_add_lattice]
  linear_combination (-I * jacobiTheta₂ (z / π + (1 / 2 + τ / 2)) τ) * he

/-! ### Real periods -/

/-- $`\theta_1(z + \pi|\tau) = -\theta_1(z|\tau)` (DLMF 20.2.6). -/
theorem jacobiThetaOne_add_pi (z τ : ℂ) :
    jacobiThetaOne (z + π) τ = -jacobiThetaOne z τ := by
  simpa using jacobiThetaOne_add_lattice z τ 1 0

/-- $`\theta_2(z + \pi|\tau) = -\theta_2(z|\tau)` (DLMF 20.2.7). -/
theorem jacobiThetaTwo_add_pi (z τ : ℂ) :
    jacobiThetaTwo (z + π) τ = -jacobiThetaTwo z τ := by
  simpa using jacobiThetaTwo_add_lattice z τ 1 0

/-- $`\theta_3(z + \pi|\tau) = \theta_3(z|\tau)` (DLMF 20.2.8). -/
theorem jacobiThetaThree_add_pi (z τ : ℂ) :
    jacobiThetaThree (z + π) τ = jacobiThetaThree z τ := by
  simpa using jacobiThetaThree_add_lattice z τ 1 0

/-- $`\theta_4(z + \pi|\tau) = \theta_4(z|\tau)` (DLMF 20.2.9). -/
theorem jacobiThetaFour_add_pi (z τ : ℂ) :
    jacobiThetaFour (z + π) τ = jacobiThetaFour z τ := by
  simpa using jacobiThetaFour_add_lattice z τ 1 0

/-! ### Half periods -/

/-- $`\theta_1(z + \pi/2|\tau) = \theta_2(z|\tau)` (DLMF 20.2.12). -/
theorem jacobiThetaOne_add_pi_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π / 2) τ = jacobiThetaTwo z τ := by
  -- the two halves add up to the period `1` of `jacobiTheta₂_add_left`
  rw [jacobiThetaOne_def, jacobiThetaTwo_def, thetaMultiplier_add_pi_div_two,
    add_pi_div_two_div_pi, show z / π + 1 / 2 + 1 / 2 + τ / 2 = z / π + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left]
  linear_combination (-(thetaMultiplier z τ * jacobiTheta₂ (z / π + τ / 2) τ)) * I_sq

/-- $`\theta_2(z + \pi/2|\tau) = -\theta_1(z|\tau)` (DLMF 20.2.11). -/
theorem jacobiThetaTwo_add_pi_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π / 2) τ = -jacobiThetaOne z τ := by
  rw [jacobiThetaTwo_def, jacobiThetaOne_def, thetaMultiplier_add_pi_div_two,
    add_pi_div_two_div_pi]
  ring

/-- $`\theta_3(z + \pi/2|\tau) = \theta_4(z|\tau)` (DLMF 20.2.14). -/
theorem jacobiThetaThree_add_pi_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π / 2) τ = jacobiThetaFour z τ := by
  rw [jacobiThetaThree_def, jacobiThetaFour_def, add_pi_div_two_div_pi]

/-- $`\theta_4(z + \pi/2|\tau) = \theta_3(z|\tau)` (DLMF 20.2.13). -/
theorem jacobiThetaFour_add_pi_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π / 2) τ = jacobiThetaThree z τ := by
  rw [jacobiThetaFour_def, jacobiThetaThree_def, add_pi_div_two_div_pi, add_assoc, add_halves,
    jacobiTheta₂_add_left]

/-- $`\theta_1(\pi/2|\tau) = \theta_2(0|\tau)`. -/
@[simp]
theorem jacobiThetaOne_pi_div_two (τ : ℂ) : jacobiThetaOne (π / 2) τ = jacobiThetaTwo 0 τ := by
  simpa using jacobiThetaOne_add_pi_div_two 0 τ

/-- $`\theta_2` vanishes at $`z = \pi/2`. -/
@[simp]
theorem jacobiThetaTwo_pi_div_two (τ : ℂ) : jacobiThetaTwo (π / 2) τ = 0 := by
  simpa using jacobiThetaTwo_add_pi_div_two 0 τ

/-- $`\theta_3(\pi/2|\tau) = \theta_4(0|\tau)`. -/
@[simp]
theorem jacobiThetaThree_pi_div_two (τ : ℂ) : jacobiThetaThree (π / 2) τ = jacobiThetaFour 0 τ := by
  simpa using jacobiThetaThree_add_pi_div_two 0 τ

/-- $`\theta_4(\pi/2|\tau) = \theta_3(0|\tau)`. -/
@[simp]
theorem jacobiThetaFour_pi_div_two (τ : ℂ) : jacobiThetaFour (π / 2) τ = jacobiThetaThree 0 τ := by
  simpa using jacobiThetaFour_add_pi_div_two 0 τ

/-- $`\theta_2(\pi/2 - w|\tau) = \theta_1(w|\tau)`. -/
theorem jacobiThetaTwo_pi_div_two_sub (w τ : ℂ) :
    jacobiThetaTwo (π / 2 - w) τ = jacobiThetaOne w τ := by
  rw [← jacobiThetaTwo_neg, ← jacobiThetaOne_add_pi_div_two]
  congr 1
  ring

/-- $`\theta_3(\pi/2 - w|\tau) = \theta_4(w|\tau)`. -/
theorem jacobiThetaThree_pi_div_two_sub (w τ : ℂ) :
    jacobiThetaThree (π / 2 - w) τ = jacobiThetaFour w τ := by
  rw [← jacobiThetaFour_neg, ← jacobiThetaThree_add_pi_div_two]
  congr 1
  ring

/-- $`\theta_1(z + \pi\tau/2|\tau) = i M(z|\tau)^{-1} \theta_4(z|\tau)` (DLMF 20.2.14). -/
theorem jacobiThetaOne_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π * τ / 2) τ = I * (thetaMultiplier z τ)⁻¹ * jacobiThetaFour z τ := by
  have he : thetaMultiplier (z + π * τ / 2) τ * cexp (-π * I * (τ + 2 * (z / π + 1 / 2))) =
      cexp (π * I) * cexp (-(I * z + π * I * τ / 4)) := by
    rw [thetaMultiplier_def, ← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
    exact ⟨-1, by field_simp; push_cast; ring⟩
  rw [exp_pi_mul_I, exp_neg, ← thetaMultiplier_def, neg_one_mul] at he
  -- the two halves `τ / 2` add up to the quasi-period `τ` of `jacobiTheta₂_add_left'`
  rw [jacobiThetaOne_def, jacobiThetaFour_def, add_pi_mul_div_two_div_pi,
    show z / π + τ / 2 + 1 / 2 + τ / 2 = z / π + 1 / 2 + τ by ring, jacobiTheta₂_add_left']
  linear_combination (-I * jacobiTheta₂ (z / π + 1 / 2) τ) * he

/-- $`\theta_2(z + \pi\tau/2|\tau) = M(z|\tau)^{-1} \theta_3(z|\tau)` (DLMF 20.2.13). -/
theorem jacobiThetaTwo_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ := by
  rw [jacobiThetaTwo_def, jacobiThetaThree_def, add_pi_mul_div_two_div_pi, add_assoc, add_halves,
    jacobiTheta₂_add_left', ← mul_assoc, thetaMultiplier_def, thetaMultiplier_def, ← exp_neg,
    ← exp_add]
  congr 2
  field_simp
  ring

/-- $`\theta_3(z + \pi\tau/2|\tau) = M(z|\tau)^{-1} \theta_2(z|\tau)` (DLMF 20.2.12). -/
theorem jacobiThetaThree_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ := by
  rw [jacobiThetaThree_def, jacobiThetaTwo_def, add_pi_mul_div_two_div_pi, ← mul_assoc,
    inv_mul_cancel₀ (thetaMultiplier_ne_zero z τ), one_mul]

/-- $`\theta_4(z + \pi\tau/2|\tau) = i M(z|\tau)^{-1} \theta_1(z|\tau)` (DLMF 20.2.11). -/
theorem jacobiThetaFour_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π * τ / 2) τ = I * (thetaMultiplier z τ)⁻¹ * jacobiThetaOne z τ := by
  rw [jacobiThetaFour_def, jacobiThetaOne_def, add_pi_mul_div_two_div_pi, add_right_comm]
  linear_combination (I ^ 2 * jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ) *
      inv_mul_cancel₀ (thetaMultiplier_ne_zero z τ) +
    jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ * I_sq

/-- $`\theta_1(z + \pi/2 + \pi\tau/2|\tau) = M(z|\tau)^{-1} \theta_3(z|\tau)` (DLMF 20.2.13). -/
theorem jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaOne (z + π / 2 + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ := by
  rw [jacobiThetaOne_add_pi_mul_div_two, jacobiThetaFour_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  linear_combination (-((thetaMultiplier z τ)⁻¹ * jacobiThetaThree z τ)) * I_sq

/-- $`\theta_2(z + \pi/2 + \pi\tau/2|\tau) = -i M(z|\tau)^{-1} \theta_4(z|\tau)` (DLMF 20.2.14). -/
theorem jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaTwo (z + π / 2 + π * τ / 2) τ =
      -I * (thetaMultiplier z τ)⁻¹ * jacobiThetaFour z τ := by
  rw [jacobiThetaTwo_add_pi_mul_div_two, jacobiThetaThree_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]

/-- $`\theta_3(z + \pi/2 + \pi\tau/2|\tau) = i M(z|\tau)^{-1} \theta_1(z|\tau)` (DLMF 20.2.11). -/
theorem jacobiThetaThree_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaThree (z + π / 2 + π * τ / 2) τ =
      I * (thetaMultiplier z τ)⁻¹ * jacobiThetaOne z τ := by
  rw [jacobiThetaThree_add_pi_mul_div_two, jacobiThetaTwo_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  ring

/-- $`\theta_4(z + \pi/2 + \pi\tau/2|\tau) = M(z|\tau)^{-1} \theta_2(z|\tau)` (DLMF 20.2.12). -/
theorem jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two (z τ : ℂ) :
    jacobiThetaFour (z + π / 2 + π * τ / 2) τ = (thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ := by
  rw [jacobiThetaFour_add_pi_mul_div_two, jacobiThetaOne_add_pi_div_two,
    thetaMultiplier_add_pi_div_two, mul_inv, inv_I]
  linear_combination (-((thetaMultiplier z τ)⁻¹ * jacobiThetaTwo z τ)) * I_sq

/-! ### The transformation $`\tau \mapsto \tau + 1` -/

/-- $`\theta_3(z|\tau + 1) = \theta_4(z|\tau)` (DLMF 20.7.28). -/
theorem jacobiThetaThree_add_one (z τ : ℂ) : jacobiThetaThree z (τ + 1) = jacobiThetaFour z τ := by
  rw [jacobiThetaThree_def, jacobiThetaFour_def, jacobiTheta₂_add_one_right]

/-- $`\theta_4(z|\tau + 1) = \theta_3(z|\tau)` (DLMF 20.7.29): the case $`z + \pi/2` of
$`\theta_3(z|\tau + 1) = \theta_4(z|\tau)`. -/
theorem jacobiThetaFour_add_one (z τ : ℂ) : jacobiThetaFour z (τ + 1) = jacobiThetaThree z τ := by
  simpa only [jacobiThetaThree_add_pi_div_two, jacobiThetaFour_add_pi_div_two] using
    jacobiThetaThree_add_one (z + π / 2) τ

/-- $`\theta_2(z|\tau + 1) = e^{i\pi/4} \theta_2(z|\tau)` (DLMF 20.7.27). -/
theorem jacobiThetaTwo_add_one (z τ : ℂ) :
    jacobiThetaTwo z (τ + 1) = cexp (π * I / 4) * jacobiThetaTwo z τ := by
  -- after `jacobiTheta₂_add_one_right` the two halves add up to the period `1`
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, thetaMultiplier_add_one,
    jacobiTheta₂_add_one_right, show z / π + (τ + 1) / 2 + 1 / 2 = z / π + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left, mul_assoc]

/-- $`\theta_1(z|\tau + 1) = e^{i\pi/4} \theta_1(z|\tau)` (DLMF 20.7.26): the case $`z + \pi/2` of
$`\theta_2(z|\tau + 1) = e^{i\pi/4} \theta_2(z|\tau)`. -/
theorem jacobiThetaOne_add_one (z τ : ℂ) :
    jacobiThetaOne z (τ + 1) = cexp (π * I / 4) * jacobiThetaOne z τ := by
  simpa only [jacobiThetaTwo_add_pi_div_two, mul_neg, neg_inj] using
    jacobiThetaTwo_add_one (z + π / 2) τ

end TauCeti
