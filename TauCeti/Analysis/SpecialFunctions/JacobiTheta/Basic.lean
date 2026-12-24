/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's four theta functions

This file defines Jacobi's theta functions $`\theta_1(z|\tau), \ldots, \theta_4(z|\tau)` of a
complex variable $`z`, in the normalization of Whittaker–Watson and of the DLMF: with the nome
$`q = e^{i\pi\tau}` and $`q^{\alpha} = e^{i\alpha\pi\tau}`,

  $`\theta_1(z|\tau) = 2 \sum_{n\ge0} (-1)^n q^{(n+\frac12)^2} \sin((2n + 1)z)`,
  $`\theta_2(z|\tau) = 2 \sum_{n\ge0} q^{(n+\frac12)^2} \cos((2n + 1)z)`,
  $`\theta_3(z|\tau) = 1 + 2 \sum_{n\ge1} q^{n^2} \cos(2nz)`,
  $`\theta_4(z|\tau) = 1 + 2 \sum_{n\ge1} (-1)^n q^{n^2} \cos(2nz)`.

They are defined as half-period translates of Mathlib's two-variable theta function
$`\operatorname{jacobiTheta}_2(z, \tau) = \sum_{n\in\mathbb{Z}} e^{2\pi i n z + \pi i n^2 \tau}`,
rescaled by $`z \mapsto z/\pi`: with the multiplier $`M(z|\tau) = e^{iz + i\pi\tau/4}`
({forward}`TauCeti.thetaMultiplier`),

  $`\theta_3(z|\tau) = \operatorname{jacobiTheta}_2(z/\pi, \tau)`,
  $`\theta_4(z|\tau) = \operatorname{jacobiTheta}_2(z/\pi + 1/2, \tau)`,
  $`\theta_2(z|\tau) = M(z|\tau) \operatorname{jacobiTheta}_2(z/\pi + \tau/2, \tau)`,
  $`\theta_1(z|\tau) = -i M(z|\tau) \operatorname{jacobiTheta}_2(z/\pi + 1/2 + \tau/2, \tau)`.

For $`\operatorname{Im}(\tau) \le 0` all four take the junk value $`0` of {name}`jacobiTheta₂`. The
powers $`q^{\alpha}` are always $`e^{i\alpha\pi\tau}`, never principal powers of $`q`.

The series, holomorphy, parity and conjugation laws proved here are the basic API through which
the classical identities between the four functions (quasi-periodicity, Riemann's theta formula,
the product formula and the modular function $`\lambda`) are reached.

## Main results

* {forward}`TauCeti.hasSum_int_jacobiThetaOne`, …, {forward}`TauCeti.hasSum_int_jacobiThetaFour`:
  the bilateral Fourier series over $`\mathbb{Z}`, such as
  $`\theta_3(z|\tau) = \sum_{n\in\mathbb{Z}} q^{n^2} e^{2inz}`.
* {forward}`TauCeti.hasSum_jacobiThetaOne`, …, {forward}`TauCeti.hasSum_jacobiThetaFour`: the series
  over $`\mathbb{N}` displayed above (DLMF 20.2.1–20.2.4).
* {forward}`TauCeti.differentiableOn_uncurry_jacobiThetaOne`, …: each $`\theta_j` is holomorphic in
  $`(z, \tau)` on $`\mathbb{C} \times \{\tau \mid 0 < \operatorname{Im}(\tau)\}`, and
  {forward}`TauCeti.differentiable_jacobiThetaOne`, …: it is entire in $`z`.
* {forward}`TauCeti.jacobiThetaOne_neg`, …: $`\theta_1` is odd and $`\theta_2`, $`\theta_3`,
  $`\theta_4` are even in $`z`.
* {forward}`TauCeti.jacobiThetaOne_conj`, …:
  $`\theta_j(\operatorname{conj} z \mid -\operatorname{conj} \tau) = \operatorname{conj} \theta_j(z|\tau)`.
* {forward}`TauCeti.jacobiThetaThree_zero`: the theta constant $`\theta_3(0|\tau)` is Mathlib's
  {forward_lean}`jacobiTheta τ`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §§21.1–21.11.
* NIST _Digital Library of Mathematical Functions_, §§20.2 (20.2.1–20.2.4, 20.2.11–20.2.14).
* E. M. Stein, R. Shakarchi, _Complex Analysis_, Ch. 10, Prop. 1.1.
-/

public section

open Complex
open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Definitions -/

/-- The multiplier $`M(z|\tau) = e^{iz + i\pi\tau/4}` relating $`\theta_1`, $`\theta_2` to
half-period translates of $`\theta_3` (DLMF 20.2.10). -/
noncomputable def thetaMultiplier (z τ : ℂ) : ℂ := cexp (I * z + π * I * τ / 4)

/-- Jacobi's theta function $`\theta_3(z|\tau) = \sum_{n\in\mathbb{Z}} q^{n^2} e^{2inz}`,
$`q = e^{i\pi\tau}`, defined as {lean}`jacobiTheta₂ (z/π) τ`. It is $`0` for {lean}`τ.im ≤ 0`. -/
noncomputable def jacobiThetaThree (z τ : ℂ) : ℂ := jacobiTheta₂ (z / π) τ

/-- Jacobi's theta function $`\theta_4(z|\tau) = \sum_{n\in\mathbb{Z}} (-1)^n q^{n^2} e^{2inz}`,
$`q = e^{i\pi\tau}`, the translate $`\theta_3(z + \pi/2|\tau)`. It is $`0` for {lean}`τ.im ≤ 0`. -/
noncomputable def jacobiThetaFour (z τ : ℂ) : ℂ := jacobiTheta₂ (z / π + 1 / 2) τ

/-- Jacobi's theta function
$`\theta_2(z|\tau) = \sum_{n\in\mathbb{Z}} q^{(n+\frac12)^2} e^{(2n+1)iz}`, with
$`q^{(n+\frac12)^2} = e^{i\pi\tau(n+\frac12)^2}`; it is
$`e^{iz + i\pi\tau/4} \theta_3(z + \pi\tau/2|\tau)`. It is $`0` for {lean}`τ.im ≤ 0`. -/
noncomputable def jacobiThetaTwo (z τ : ℂ) : ℂ :=
  thetaMultiplier z τ * jacobiTheta₂ (z / π + τ / 2) τ

/-- Jacobi's theta function
$`\theta_1(z|\tau) = -i \sum_{n\in\mathbb{Z}} (-1)^n q^{(n+\frac12)^2} e^{(2n+1)iz}`, with
$`q^{(n+\frac12)^2} = e^{i\pi\tau(n+\frac12)^2}`; it is
$`-i e^{iz + i\pi\tau/4} \theta_3(z + \pi/2 + \pi\tau/2|\tau)`. It is $`0` for {lean}`τ.im ≤ 0`. -/
noncomputable def jacobiThetaOne (z τ : ℂ) : ℂ :=
  -I * thetaMultiplier z τ * jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ

/-- The defining formula of the multiplier $`M(z|\tau)`. -/
theorem thetaMultiplier_def (z τ : ℂ) : thetaMultiplier z τ = cexp (I * z + π * I * τ / 4) := (rfl)

/-- The multiplier $`M(z|\tau)` never vanishes. -/
@[simp]
theorem thetaMultiplier_ne_zero (z τ : ℂ) : thetaMultiplier z τ ≠ 0 := by
  rw [thetaMultiplier_def]
  exact exp_ne_zero _

/-- The product of two multipliers: $`M(z|\tau) M(w|\tau) = e^{i(z + w) + i\pi\tau/2}`. -/
theorem thetaMultiplier_mul_thetaMultiplier (z w τ : ℂ) :
    thetaMultiplier z τ * thetaMultiplier w τ = cexp (I * (z + w) + π * I * τ / 2) := by
  rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_add]
  congr 1
  ring

/-- The product of two multipliers depends only on the sum of their arguments: if
$`z + w = z' + w'`, then $`M(z|\tau) M(w|\tau) = M(z'|\tau) M(w'|\tau)`. -/
theorem thetaMultiplier_mul_thetaMultiplier_eq_of_add_eq {z w z' w' : ℂ} (h : z + w = z' + w')
    (τ : ℂ) :
    thetaMultiplier z τ * thetaMultiplier w τ = thetaMultiplier z' τ * thetaMultiplier w' τ := by
  simp only [thetaMultiplier_def, ← exp_add]
  congr 1
  linear_combination I * h

/-- The defining formula of $`\theta_3` through {name}`jacobiTheta₂`. -/
theorem jacobiThetaThree_def (z τ : ℂ) :
    jacobiThetaThree z τ = jacobiTheta₂ (z / π) τ := (rfl)

/-- The defining formula of $`\theta_4` through {name}`jacobiTheta₂`. -/
theorem jacobiThetaFour_def (z τ : ℂ) :
    jacobiThetaFour z τ = jacobiTheta₂ (z / π + 1 / 2) τ := (rfl)

/-- The defining formula of $`\theta_2` through {name}`jacobiTheta₂`. -/
theorem jacobiThetaTwo_def (z τ : ℂ) :
    jacobiThetaTwo z τ = thetaMultiplier z τ * jacobiTheta₂ (z / π + τ / 2) τ := (rfl)

/-- The defining formula of $`\theta_1` through {name}`jacobiTheta₂`. -/
theorem jacobiThetaOne_def (z τ : ℂ) :
    jacobiThetaOne z τ =
      -I * thetaMultiplier z τ * jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ := (rfl)

/-- The theta constant $`\theta_3(0|\tau)` is Mathlib's one-variable {lean}`jacobiTheta τ`. -/
theorem jacobiThetaThree_zero (τ : ℂ) : jacobiThetaThree 0 τ = jacobiTheta τ := by
  rw [jacobiThetaThree_def, zero_div, jacobiTheta_eq_jacobiTheta₂]

/-- The junk value of $`\theta_1` off the upper half-plane. -/
theorem jacobiThetaOne_undef (z : ℂ) {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiThetaOne z τ = 0 := by
  rw [jacobiThetaOne_def, jacobiTheta₂_undef _ hτ, mul_zero]

/-- The junk value of $`\theta_2` off the upper half-plane. -/
theorem jacobiThetaTwo_undef (z : ℂ) {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiThetaTwo z τ = 0 := by
  rw [jacobiThetaTwo_def, jacobiTheta₂_undef _ hτ, mul_zero]

/-- The junk value of $`\theta_3` off the upper half-plane. -/
theorem jacobiThetaThree_undef (z : ℂ) {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiThetaThree z τ = 0 :=
  jacobiTheta₂_undef _ hτ

/-- The junk value of $`\theta_4` off the upper half-plane. -/
theorem jacobiThetaFour_undef (z : ℂ) {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiThetaFour z τ = 0 :=
  jacobiTheta₂_undef _ hτ

/-- A nonzero value of $`\theta_4(z|\tau)` forces {lean}`τ` into the upper half-plane. -/
theorem im_pos_of_jacobiThetaFour_ne_zero {z τ : ℂ} (h : jacobiThetaFour z τ ≠ 0) :
    0 < τ.im :=
  lt_of_not_ge fun hτ ↦ h (jacobiThetaFour_undef z hτ)

/-! ### The bilateral Fourier series -/

/-- The product of two theta series is the double series of the products of their terms. -/
theorem hasSum_jacobiTheta₂_term_mul {u v τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun p : ℤ × ℤ => jacobiTheta₂_term p.1 u τ * jacobiTheta₂_term p.2 v τ)
      (jacobiTheta₂ u τ * jacobiTheta₂ v τ) :=
  (hasSum_jacobiTheta₂_term u hτ).mul (hasSum_jacobiTheta₂_term v hτ)
    (summable_mul_of_summable_norm (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff u τ).2 hτ))
      (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff v τ).2 hτ)))

/-- The bilateral Fourier series
$`\theta_1(z|\tau) = -i \sum_{n\in\mathbb{Z}} (-1)^n q^{(n+\frac12)^2} e^{(2n+1)iz}`, stated for
$`i \theta_1(z|\tau)` (Whittaker–Watson §21.11; DLMF 20.2.1). -/
theorem hasSum_int_jacobiThetaOne (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * cexp (π * I * τ * (n + 1 / 2) ^ 2) *
      cexp ((2 * n + 1) * I * z)) (I * jacobiThetaOne z τ) := by
  have h : I * jacobiThetaOne z τ =
      thetaMultiplier z τ * jacobiTheta₂ (z / π + 1 / 2 + τ / 2) τ := by
    rw [jacobiThetaOne_def, ← mul_assoc, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [h, thetaMultiplier_def]
  refine ((hasSum_jacobiTheta₂_term _ hτ).mul_left _).congr_fun fun n ↦ ?_
  simp only [jacobiTheta₂_term, ← exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The bilateral Fourier series
$`\theta_2(z|\tau) = \sum_{n\in\mathbb{Z}} q^{(n+\frac12)^2} e^{(2n+1)iz}` (Whittaker–Watson §21.11;
DLMF 20.2.2). -/
theorem hasSum_int_jacobiThetaTwo (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ cexp (π * I * τ * (n + 1 / 2) ^ 2) * cexp ((2 * n + 1) * I * z))
      (jacobiThetaTwo z τ) := by
  rw [jacobiThetaTwo_def, thetaMultiplier_def]
  refine ((hasSum_jacobiTheta₂_term _ hτ).mul_left _).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The bilateral Fourier series $`\theta_3(z|\tau) = \sum_{n\in\mathbb{Z}} q^{n^2} e^{2inz}`
(Whittaker–Watson §21.11; DLMF 20.2.3). -/
theorem hasSum_int_jacobiThetaThree (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ cexp (π * I * τ * n ^ 2) * cexp (2 * n * I * z))
      (jacobiThetaThree z τ) := by
  rw [jacobiThetaThree_def]
  refine (hasSum_jacobiTheta₂_term _ hτ).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The bilateral Fourier series $`\theta_4(z|\tau) = \sum_{n\in\mathbb{Z}} (-1)^n q^{n^2} e^{2inz}`
(Whittaker–Watson §21.11; DLMF 20.2.4). -/
theorem hasSum_int_jacobiThetaFour (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * cexp (π * I * τ * n ^ 2) * cexp (2 * n * I * z))
      (jacobiThetaFour z τ) := by
  rw [jacobiThetaFour_def]
  refine (hasSum_jacobiTheta₂_term _ hτ).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← exp_pi_mul_I, ← exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-! ### The Fourier series over $`\mathbb{N}` -/

/-- The bilateral terms of $`\theta_1`, $`\theta_2` of index {lean}`n` and $`-(n+1)` pair to
$`q^{(n+\frac12)^2} e^{\pm(2n+1)iz}`. -/
private lemma cexp_odd_index (n : ℕ) (z τ : ℂ) :
    cexp ((2 * ((n : ℤ) : ℂ) + 1) * I * z) = cexp ((2 * n + 1) * z * I) ∧
    cexp ((2 * ((-((n : ℤ) + 1) : ℤ) : ℂ) + 1) * I * z) = cexp (-((2 * n + 1) * z) * I) ∧
    cexp (π * I * τ * (((-((n : ℤ) + 1) : ℤ) : ℂ) + 1 / 2) ^ 2) =
      cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- The bilateral terms of $`\theta_3`, $`\theta_4` of index $`n+1` and $`-(n+1)` pair to
$`q^{(n+1)^2} e^{\pm2(n+1)iz}`. -/
private lemma cexp_even_index (n : ℕ) (z τ : ℂ) :
    cexp (2 * (((n + 1 : ℕ) : ℤ) : ℂ) * I * z) = cexp (2 * ((n : ℂ) + 1) * z * I) ∧
    cexp (2 * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) * I * z) = cexp (-(2 * ((n : ℂ) + 1) * z) * I) ∧
    cexp (π * I * τ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) ^ 2) =
      cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- The Fourier series $`\theta_1(z|\tau) = 2 \sum_{n\ge0} (-1)^n q^{(n+\frac12)^2} \sin((2n + 1)z)`
(Whittaker–Watson §21.11; DLMF 20.2.1). -/
theorem hasSum_jacobiThetaOne (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * n + 1) * z)) (jacobiThetaOne z τ) := by
  have h := ((hasSum_int_jacobiThetaOne z hτ).nat_add_neg_add_one).mul_left (-I)
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at h
  refine h.congr_fun fun n ↦ ?_
  obtain ⟨e₁, e₂, e₃⟩ := cexp_odd_index n z τ
  rw [e₁, e₂, e₃, ← inv_zpow', inv_neg_one, zpow_add_one₀ (neg_ne_zero.2 one_ne_zero),
    zpow_natCast, Int.cast_natCast]
  linear_combination (-1) ^ n * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * two_sin ((2 * n + 1) * z)

/-- The Fourier series $`\theta_2(z|\tau) = 2 \sum_{n\ge0} q^{(n+\frac12)^2} \cos((2n + 1)z)`
(Whittaker–Watson §21.11; DLMF 20.2.2). -/
theorem hasSum_jacobiThetaTwo (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * n + 1) * z)) (jacobiThetaTwo z τ) := by
  refine (hasSum_int_jacobiThetaTwo z hτ).nat_add_neg_add_one.congr_fun fun n ↦ ?_
  obtain ⟨e₁, e₂, e₃⟩ := cexp_odd_index n z τ
  rw [e₁, e₂, e₃, Int.cast_natCast]
  linear_combination cexp (π * I * τ * ((n : ℂ) + 1 / 2) ^ 2) * two_cos ((2 * n + 1) * z)

/-- The Fourier series $`\theta_3(z|\tau) = 1 + 2 \sum_{n\ge1} q^{n^2} \cos(2nz)` (Whittaker–Watson
§21.11; DLMF 20.2.3). -/
theorem hasSum_jacobiThetaThree (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) *
      Complex.cos (2 * ((n : ℂ) + 1) * z)) (jacobiThetaThree z τ - 1) := by
  have h := (hasSum_int_jacobiThetaThree z hτ).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext n
    obtain ⟨e₁, e₂, e₃⟩ := cexp_even_index n z τ
    rw [e₁, e₂, e₃, Int.cast_natCast, Nat.cast_succ]
    linear_combination cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) * two_cos (2 * ((n : ℂ) + 1) * z)
  · simp

/-- The Fourier series $`\theta_4(z|\tau) = 1 + 2 \sum_{n\ge1} (-1)^n q^{n^2} \cos(2nz)`
(Whittaker–Watson §21.11; DLMF 20.2.4). -/
theorem hasSum_jacobiThetaFour (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (n + 1) * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) *
      Complex.cos (2 * ((n : ℂ) + 1) * z)) (jacobiThetaFour z τ - 1) := by
  have h := (hasSum_int_jacobiThetaFour z hτ).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext n
    obtain ⟨e₁, e₂, e₃⟩ := cexp_even_index n z τ
    rw [e₁, e₂, e₃, ← inv_zpow', inv_neg_one, zpow_natCast, Int.cast_natCast, Nat.cast_succ]
    linear_combination (-1) ^ (n + 1) * cexp (π * I * τ * ((n : ℂ) + 1) ^ 2) *
      two_cos (2 * ((n : ℂ) + 1) * z)
  · simp

/-! ### Holomorphy -/

/-- $`\theta_1(z|\tau)` is holomorphic in $`(z, \tau)` on
$`\mathbb{C} \times \{\tau \mid 0 < \operatorname{Im}(\tau)\}`. -/
theorem differentiableOn_uncurry_jacobiThetaOne :
    DifferentiableOn ℂ (Function.uncurry jacobiThetaOne) {p : ℂ × ℂ | 0 < p.2.im} := by
  refine fun p hp ↦ DifferentiableAt.differentiableWithinAt ?_
  simp only [Function.uncurry_def, jacobiThetaOne_def, thetaMultiplier_def]
  exact (by fun_prop : DifferentiableAt ℂ _ p).mul
    ((hasFDerivAt_jacobiTheta₂ _ hp).differentiableAt.comp
      (f := fun q : ℂ × ℂ ↦ (q.1 / π + 1 / 2 + q.2 / 2, q.2)) p (by fun_prop))

/-- $`\theta_2(z|\tau)` is holomorphic in $`(z, \tau)` on
$`\mathbb{C} \times \{\tau \mid 0 < \operatorname{Im}(\tau)\}`. -/
theorem differentiableOn_uncurry_jacobiThetaTwo :
    DifferentiableOn ℂ (Function.uncurry jacobiThetaTwo) {p : ℂ × ℂ | 0 < p.2.im} := by
  refine fun p hp ↦ DifferentiableAt.differentiableWithinAt ?_
  simp only [Function.uncurry_def, jacobiThetaTwo_def, thetaMultiplier_def]
  exact (by fun_prop : DifferentiableAt ℂ _ p).mul
    ((hasFDerivAt_jacobiTheta₂ _ hp).differentiableAt.comp
      (f := fun q : ℂ × ℂ ↦ (q.1 / π + q.2 / 2, q.2)) p (by fun_prop))

/-- $`\theta_3(z|\tau)` is holomorphic in $`(z, \tau)` on
$`\mathbb{C} \times \{\tau \mid 0 < \operatorname{Im}(\tau)\}`. -/
theorem differentiableOn_uncurry_jacobiThetaThree :
    DifferentiableOn ℂ (Function.uncurry jacobiThetaThree) {p : ℂ × ℂ | 0 < p.2.im} := by
  refine fun p hp ↦ DifferentiableAt.differentiableWithinAt ?_
  simp only [Function.uncurry_def, jacobiThetaThree_def]
  exact (hasFDerivAt_jacobiTheta₂ _ hp).differentiableAt.comp
    (f := fun q : ℂ × ℂ ↦ (q.1 / π, q.2)) p (by fun_prop)

/-- $`\theta_4(z|\tau)` is holomorphic in $`(z, \tau)` on
$`\mathbb{C} \times \{\tau \mid 0 < \operatorname{Im}(\tau)\}`. -/
theorem differentiableOn_uncurry_jacobiThetaFour :
    DifferentiableOn ℂ (Function.uncurry jacobiThetaFour) {p : ℂ × ℂ | 0 < p.2.im} := by
  refine fun p hp ↦ DifferentiableAt.differentiableWithinAt ?_
  simp only [Function.uncurry_def, jacobiThetaFour_def]
  exact (hasFDerivAt_jacobiTheta₂ _ hp).differentiableAt.comp
    (f := fun q : ℂ × ℂ ↦ (q.1 / π + 1 / 2, q.2)) p (by fun_prop)

/-- $`\theta_1(\cdot|\tau)` is entire for {lean}`0 < τ.im`. -/
theorem differentiable_jacobiThetaOne {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiThetaOne · τ) := by
  simp only [jacobiThetaOne_def, thetaMultiplier_def]
  exact fun z ↦ (by fun_prop : DifferentiableAt ℂ _ z).mul
    ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop))

/-- $`\theta_2(\cdot|\tau)` is entire for {lean}`0 < τ.im`. -/
theorem differentiable_jacobiThetaTwo {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiThetaTwo · τ) := by
  simp only [jacobiThetaTwo_def, thetaMultiplier_def]
  exact fun z ↦ (by fun_prop : DifferentiableAt ℂ _ z).mul
    ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop))

/-- $`\theta_3(\cdot|\tau)` is entire for {lean}`0 < τ.im`. -/
theorem differentiable_jacobiThetaThree {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiThetaThree · τ) := by
  simp only [jacobiThetaThree_def]
  exact fun z ↦ (differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop)

/-- $`\theta_4(\cdot|\tau)` is entire for {lean}`0 < τ.im`. -/
theorem differentiable_jacobiThetaFour {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (jacobiThetaFour · τ) := by
  simp only [jacobiThetaFour_def]
  exact fun z ↦ (differentiableAt_jacobiTheta₂_fst _ hτ).comp z (by fun_prop)

/-! ### Parity -/

/-- $`\theta_1` is odd in {lean}`z`. -/
@[simp]
theorem jacobiThetaOne_neg (z τ : ℂ) : jacobiThetaOne (-z) τ = -jacobiThetaOne z τ := by
  have hw : z / π + 1 / 2 + τ / 2 = -(-z / π + 1 / 2 + τ / 2) + 1 + τ := by ring
  have hM : cexp (I * z + π * I * τ / 4) * cexp (-π * I * (τ + 2 * (-(-z / π + 1 / 2 + τ / 2) + 1)))
      = -cexp (I * -z + π * I * τ / 4) := by
    have h : cexp (-(π * I)) = -1 := by rw [exp_neg, exp_pi_mul_I, inv_neg_one]
    conv_rhs => rw [← mul_neg_one, ← h, ← Complex.exp_add]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [jacobiThetaOne_def, jacobiThetaOne_def, thetaMultiplier_def, thetaMultiplier_def, hw,
    jacobiTheta₂_add_left', jacobiTheta₂_add_left, jacobiTheta₂_neg_left]
  linear_combination (-I * jacobiTheta₂ (-z / π + 1 / 2 + τ / 2) τ) * hM

/-- $`\theta_1` vanishes at $`z = 0`. -/
@[simp]
theorem jacobiThetaOne_zero (τ : ℂ) : jacobiThetaOne 0 τ = 0 := by
  simpa [CharZero.eq_neg_self_iff] using jacobiThetaOne_neg 0 τ

/-- $`\theta_2` is even in {lean}`z`. -/
@[simp]
theorem jacobiThetaTwo_neg (z τ : ℂ) : jacobiThetaTwo (-z) τ = jacobiThetaTwo z τ := by
  have hw : z / π + τ / 2 = -(-z / π + τ / 2) + τ := by ring
  rw [jacobiThetaTwo_def, jacobiThetaTwo_def, thetaMultiplier_def, thetaMultiplier_def, hw,
    jacobiTheta₂_add_left', jacobiTheta₂_neg_left, ← mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- $`\theta_3` is even in {lean}`z`. -/
@[simp]
theorem jacobiThetaThree_neg (z τ : ℂ) : jacobiThetaThree (-z) τ = jacobiThetaThree z τ := by
  rw [jacobiThetaThree_def, jacobiThetaThree_def, neg_div, jacobiTheta₂_neg_left]

/-- $`\theta_4` is even in {lean}`z`. -/
@[simp]
theorem jacobiThetaFour_neg (z τ : ℂ) : jacobiThetaFour (-z) τ = jacobiThetaFour z τ := by
  have hw : z / π + 1 / 2 = -(-z / π + 1 / 2) + 1 := by ring
  rw [jacobiThetaFour_def, jacobiThetaFour_def, hw, jacobiTheta₂_add_left, jacobiTheta₂_neg_left]

/-! ### Conjugation -/

/-- $`\operatorname{conj} M(z|\tau) = M(-\operatorname{conj} z \mid -\operatorname{conj} \tau)`. -/
theorem thetaMultiplier_conj (z τ : ℂ) :
    conj (thetaMultiplier z τ) = thetaMultiplier (-conj z) (-conj τ) := by
  rw [thetaMultiplier_def, thetaMultiplier_def, ← exp_conj]
  congr 1
  simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]
  ring

/--
$`\theta_1(\operatorname{conj} z \mid -\operatorname{conj} \tau) = \operatorname{conj} \theta_1(z|\tau)`.
-/
theorem jacobiThetaOne_conj (z τ : ℂ) :
    jacobiThetaOne (conj z) (-conj τ) = conj (jacobiThetaOne z τ) := by
  have hw : conj (z / π + 1 / 2 + τ / 2) = -(-conj z / π + 1 / 2 + -conj τ / 2) + 1 := by
    simp only [map_add, map_div₀, conj_ofReal, map_one, map_ofNat]
    ring
  rw [← neg_neg (jacobiThetaOne (conj z) _), ← jacobiThetaOne_neg, jacobiThetaOne_def,
    jacobiThetaOne_def, map_mul, map_mul, jacobiTheta₂_conj, hw, jacobiTheta₂_add_left,
    jacobiTheta₂_neg_left, thetaMultiplier_conj, map_neg, conj_I]
  ring

/--
$`\theta_2(\operatorname{conj} z \mid -\operatorname{conj} \tau) = \operatorname{conj} \theta_2(z|\tau)`.
-/
theorem jacobiThetaTwo_conj (z τ : ℂ) :
    jacobiThetaTwo (conj z) (-conj τ) = conj (jacobiThetaTwo z τ) := by
  have hw : conj (z / π + τ / 2) = -(-conj z / π + -conj τ / 2) := by
    simp only [map_add, map_div₀, conj_ofReal, map_ofNat]
    ring
  rw [← jacobiThetaTwo_neg, jacobiThetaTwo_def, jacobiThetaTwo_def, map_mul, jacobiTheta₂_conj, hw,
    jacobiTheta₂_neg_left, thetaMultiplier_conj]

/--
$`\theta_3(\operatorname{conj} z \mid -\operatorname{conj} \tau) = \operatorname{conj} \theta_3(z|\tau)`.
-/
theorem jacobiThetaThree_conj (z τ : ℂ) :
    jacobiThetaThree (conj z) (-conj τ) = conj (jacobiThetaThree z τ) := by
  rw [jacobiThetaThree_def, jacobiThetaThree_def, jacobiTheta₂_conj, map_div₀, conj_ofReal]

/--
$`\theta_4(\operatorname{conj} z \mid -\operatorname{conj} \tau) = \operatorname{conj} \theta_4(z|\tau)`.
-/
theorem jacobiThetaFour_conj (z τ : ℂ) :
    jacobiThetaFour (conj z) (-conj τ) = conj (jacobiThetaFour z τ) := by
  rw [jacobiThetaFour_def, jacobiThetaFour_def, jacobiTheta₂_conj]
  simp only [map_add, map_div₀, conj_ofReal, map_one, map_ofNat]

end TauCeti
