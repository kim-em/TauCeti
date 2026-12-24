/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's derivative formula and the sine products of the theta functions

With the nome $`q = e^{i\pi\tau}`, $`Q = q^2` and $`0 < \operatorname{Im}(\tau)`, the theta
constants are the products (DLMF 20.4.2–20.4.5)

  $`\theta_1'(0|\tau) = 2 q^{1/4} \prod_{n \ge 1} (1 - q^{2n})^3`,
  $`\theta_2(0|\tau) = 2 q^{1/4} \prod_{n \ge 1} (1 - q^{2n}) (1 + q^{2n})^2`,
  $`\theta_3(0|\tau) = \prod_{n \ge 1} (1 - q^{2n}) (1 + q^{2n-1})^2`,
  $`\theta_4(0|\tau) = \prod_{n \ge 1} (1 - q^{2n}) (1 - q^{2n-1})^2`,

where $`q^{1/4} = e^{i\pi\tau/4}` ({name}`TauCeti.hasDerivAt_jacobiThetaOne_zero`,
{name}`TauCeti.jacobiThetaTwo_zero_eq_mul_tprod`, {name}`TauCeti.jacobiTheta_eq_tprod`,
{name}`TauCeti.jacobiThetaFour_zero_eq_tprod`). Euler's identity
$`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 1} (1 - q^{2n-1}) = 1`
({name}`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`) shows that the product of the last
three is the first, which is *Jacobi's derivative formula*

  $`\theta_1'(0|\tau) = \theta_2(0|\tau) \theta_3(0|\tau) \theta_4(0|\tau)`

({name}`TauCeti.deriv_jacobiThetaOne_zero`, proved for every $`\tau` in
{module}`TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product`).

Since Dedekind's $`\eta(\tau) = q^{1/12} \prod_{n \ge 1} (1 - q^{2n})`, the first product is also
$`\theta_1'(0|\tau) = 2 \eta(\tau)^3`.

Dividing the product formulas of the four functions by the theta constants gives their
*sine products* (DLMF 20.5.5–20.5.8): for every complex $`z`,

  $`\theta_1(z|\tau) = \theta_1'(0|\tau) \sin z \prod_{n \ge 1} \sin(n\pi\tau + z) \sin(n\pi\tau - z) / \sin^2(n\pi\tau)`,
  $`\theta_2(z|\tau) = \theta_2(0|\tau) \cos z \prod_{n \ge 1} \cos(n\pi\tau + z) \cos(n\pi\tau - z) / \cos^2(n\pi\tau)`,
  $`\theta_3(z|\tau) = \theta_3(0|\tau) \prod_{n \ge 1} \cos((n - \tfrac{1}{2})\pi\tau + z) \cos((n - \tfrac{1}{2})\pi\tau - z) / \cos^2((n - \tfrac{1}{2})\pi\tau)`,
  $`\theta_4(z|\tau) = \theta_4(0|\tau) \prod_{n \ge 1} \sin((n - \tfrac{1}{2})\pi\tau + z) \sin((n - \tfrac{1}{2})\pi\tau - z) / \sin^2((n - \tfrac{1}{2})\pi\tau)`,

as unconditionally convergent products. Unlike the product formulas in the nome, these display the
zeros of the theta functions in $`z` directly: for instance the $`n`-th factor for $`\theta_1`
vanishes exactly at the points $`\pm n\pi\tau + m\pi`, $`m \in \mathbb{Z}`.

## Main results

* {forward}`TauCeti.deriv_jacobiThetaOne_zero_eq_eta`: $`\theta_1'(0|\tau) = 2 \eta(\tau)^3`.
* {forward}`TauCeti.jacobiThetaOne_eq_deriv_mul_sin_mul_tprod`,
  {forward}`TauCeti.jacobiThetaTwo_eq_mul_cos_mul_tprod`,
  {forward}`TauCeti.hasProd_jacobiThetaThree_div_jacobiThetaThree_zero`,
  {forward}`TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero`: the sine products, with
  {forward}`TauCeti.multipliable_sin_add_mul_sin_sub_div_sin_sq` and
  {forward}`TauCeti.multipliable_cos_add_mul_cos_sub_div_cos_sq` for the convergence of the first
  two.
* {forward}`TauCeti.jacobiThetaThree_eq_mul_tprod`, {forward}`TauCeti.jacobiThetaFour_eq_mul_tprod`:
  the products of $`\theta_3` and $`\theta_4` with the theta constants as prefactors, as for
  $`\theta_1` and $`\theta_2`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §21.41, pp. 470–472,
  and §21.42, Ex. 1, p. 473.
* D. Mumford, _Tata Lectures on Theta I_, Ch. I §13, Prop. 13.1, p. 64.
* K. Chandrasekharan, _Elliptic Functions_, Grundlehren 281, Springer, 1985, Ch. V, Thm. 5, p. 67,
  and Ch. VIII (1.3)–(1.5), p. 122.
* NIST _Digital Library of Mathematical Functions_, §§20.4, 20.5(i) and 23.15.9.
-/

public section

open Complex
open scoped Real ModularForm

namespace TauCeti

/-! ### $`\theta_1'(0|\tau)` and the Dedekind eta function -/

/-- $`\theta_1'(0|\tau) = 2 \eta(\tau)^3` for {lean}`0 < τ.im`, with Mathlib's Dedekind eta function
{name}`ModularForm.eta` (DLMF 23.15.9; Chandrasekharan, Ch. VIII (1.5)). -/
theorem deriv_jacobiThetaOne_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiThetaOne · τ) 0 = 2 * η τ ^ 3 := by
  rw [(hasDerivAt_jacobiThetaOne_zero hτ).deriv, ModularForm.eta_eq_exp_mul_tprod, mul_pow,
    ← exp_natCast_mul, ← mul_assoc]
  congr 3
  push_cast
  ring

/-! ### The sine products -/

/-- $`e^{2i(n + 1)\pi\tau} = Q^{n+1}` with $`Q = e^{2i\pi\tau}`. -/
private theorem exp_two_mul_I_mul_succ_mul (τ : ℂ) (n : ℕ) :
    cexp (2 * I * ((n + 1) * π * τ)) = cexp (2 * π * I * τ) ^ (n + 1) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- $`e^{2i(n + \frac{1}{2})\pi\tau} = q^{2n+1}` with $`q = e^{i\pi\tau}`. -/
private theorem exp_two_mul_I_mul_add_half_mul (τ : ℂ) (n : ℕ) :
    cexp (2 * I * ((n + 1 / 2) * π * τ)) = cexp (π * I * τ) ^ (2 * n + 1) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- For {lean}`0 < τ.im`, with $`Q = e^{2i\pi\tau}`, the sine factors
$`\sin(n\pi\tau + z) \sin(n\pi\tau - z) / \sin^2(n\pi\tau)` are the factors
$`(1 - Q^n w) (1 - Q^n w^{-1})` of the theta product at $`w = e^{2iz}` divided by $`(1 - Q^n)^2`. -/
private theorem hasProd_sin_add_mul_sin_sub_div_sin_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦
        sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2)
      ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * I * z))⁻¹)) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hE : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * τ) ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hQ 1
  rw [sq, ← hE.tprod_mul hE]
  refine ((multipliable_qTheta hQ _).hasProd.div₀ (hE.mul hE).hasProd ?_).congr_fun fun n ↦ ?_
  · rw [hE.tprod_mul hE]
    exact mul_ne_zero (tprod_one_sub_pow_ne_zero hQ) (tprod_one_sub_pow_ne_zero hQ)
  · rw [sin_add_mul_sin_sub_div_sin_sq, exp_two_mul_I_mul_succ_mul, exp_neg, sq]

/-- For {lean}`0 < τ.im`, with $`Q = e^{2i\pi\tau}`, the cosine factors
$`\cos(n\pi\tau + z) \cos(n\pi\tau - z) / \cos^2(n\pi\tau)` are the factors
$`(1 - Q^n w) (1 - Q^n w^{-1})` of the theta product at $`w = -e^{2iz}` divided by $`(1 + Q^n)^2`.
-/
private theorem hasProd_cos_add_mul_cos_sub_div_cos_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦
        cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2)
      ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * -cexp (2 * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * (-cexp (2 * I * z))⁻¹)) /
        (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by
  have hQ := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hP := multipliable_one_add_pow hQ
  rw [sq, ← hP.tprod_mul hP]
  refine ((multipliable_qTheta hQ _).hasProd.div₀ (hP.mul hP).hasProd ?_).congr_fun fun n ↦ ?_
  · rw [hP.tprod_mul hP]
    exact mul_ne_zero (tprod_one_add_pow_ne_zero hQ) (tprod_one_add_pow_ne_zero hQ)
  · rw [cos_add_mul_cos_sub_div_cos_sq, exp_two_mul_I_mul_succ_mul, exp_neg, inv_neg, mul_neg,
      mul_neg, sub_neg_eq_add, sub_neg_eq_add, sq]

/-- The sine product of $`\theta_1` converges: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\prod_{n \ge 1} \sin(n\pi\tau + z) \sin(n\pi\tau - z) / \sin^2(n\pi\tau)` is multipliable. -/
theorem multipliable_sin_add_mul_sin_sub_div_sin_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable fun n : ℕ ↦
      sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2 :=
  (hasProd_sin_add_mul_sin_sub_div_sin_sq z hτ).multipliable

/-- The cosine product of $`\theta_2` converges: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\prod_{n \ge 1} \cos(n\pi\tau + z) \cos(n\pi\tau - z) / \cos^2(n\pi\tau)` is multipliable. -/
theorem multipliable_cos_add_mul_cos_sub_div_cos_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable fun n : ℕ ↦
      cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2 :=
  (hasProd_cos_add_mul_cos_sub_div_cos_sq z hτ).multipliable

/-- *The sine product of $`\theta_1`*: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\theta_1(z|\tau) = \theta_1'(0|\tau) \sin z \prod_{n \ge 1} \sin(n\pi\tau + z) \sin(n\pi\tau - z) / \sin^2(n\pi\tau)`
(DLMF 20.5.5). The product converges by {name}`TauCeti.multipliable_sin_add_mul_sin_sub_div_sin_sq`.
-/
theorem jacobiThetaOne_eq_deriv_mul_sin_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaOne z τ = deriv (jacobiThetaOne · τ) 0 * sin z * ∏' n : ℕ,
      sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2 := by
  have hE := tprod_one_sub_pow_ne_zero (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)
  rw [(hasProd_sin_add_mul_sin_sub_div_sin_sq z hτ).tprod_eq,
    (hasDerivAt_jacobiThetaOne_zero hτ).deriv, jacobiThetaOne_eq_qTheta_mul_tprod z hτ, qTheta_def,
    sub_eq_add_neg (π * I * τ / 4), exp_add (π * I * τ / 4), exp_neg]
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * I * z))⁻¹) = T
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) = E at hE ⊢
  rw [one_sub_exp_two_mul_I_mul]
  field_simp
  linear_combination (-sin z * T) * I_sq

/-- *The cosine product of $`\theta_2`*: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\theta_2(z|\tau) = \theta_2(0|\tau) \cos z \prod_{n \ge 1} \cos(n\pi\tau + z) \cos(n\pi\tau - z) / \cos^2(n\pi\tau)`
(DLMF 20.5.6). The product converges by {name}`TauCeti.multipliable_cos_add_mul_cos_sub_div_cos_sq`.
-/
theorem jacobiThetaTwo_eq_mul_cos_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo z τ = jacobiThetaTwo 0 τ * cos z * ∏' n : ℕ,
      cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2 := by
  have hP := tprod_one_add_pow_ne_zero (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)
  rw [(hasProd_cos_add_mul_cos_sub_div_cos_sq z hτ).tprod_eq, jacobiThetaTwo_zero_eq_mul_tprod hτ,
    jacobiThetaTwo_eq_qTheta_mul_tprod z hτ, qTheta_def, sub_neg_eq_add, one_add_exp_two_mul_I_mul,
    sub_eq_add_neg, exp_add (π * I * τ / 4), exp_neg]
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * -cexp (2 * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * (-cexp (2 * I * z))⁻¹) = T
  generalize ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) = P at hP ⊢
  field_simp

/-- *The cosine product of $`\theta_3`*: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\theta_3(z|\tau) / \theta_3(0|\tau) = \prod_{n \ge 1} \cos((n - \tfrac{1}{2})\pi\tau + z) \cos((n - \tfrac{1}{2})\pi\tau - z) / \cos^2((n - \tfrac{1}{2})\pi\tau)`
(DLMF 20.5.7). -/
theorem hasProd_jacobiThetaThree_div_jacobiThetaThree_zero (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ cos ((n + 1 / 2) * π * τ + z) * cos ((n + 1 / 2) * π * τ - z) /
        cos ((n + 1 / 2) * π * τ) ^ 2)
      (jacobiThetaThree z τ / jacobiThetaThree 0 τ) := by
  have hq := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ
  refine ((hasProd_jacobiThetaThree z hτ).div₀ (hasProd_jacobiThetaThree 0 hτ)
    (jacobiThetaThree_zero_ne_zero hτ)).congr_fun fun n ↦ ?_
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  rw [mul_div_mul_left _ _ (one_sub_pow_ne_zero hq (by omega)), cos_add_mul_cos_sub_div_cos_sq,
    exp_two_mul_I_mul_add_half_mul, sq]

/-- *The sine product of $`\theta_4`*: for {lean}`0 < τ.im` and every complex {lean}`z`,
$`\theta_4(z|\tau) / \theta_4(0|\tau) = \prod_{n \ge 1} \sin((n - \tfrac{1}{2})\pi\tau + z) \sin((n - \tfrac{1}{2})\pi\tau - z) / \sin^2((n - \tfrac{1}{2})\pi\tau)`
(DLMF 20.5.8). -/
theorem hasProd_jacobiThetaFour_div_jacobiThetaFour_zero (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ sin ((n + 1 / 2) * π * τ + z) * sin ((n + 1 / 2) * π * τ - z) /
        sin ((n + 1 / 2) * π * τ) ^ 2)
      (jacobiThetaFour z τ / jacobiThetaFour 0 τ) := by
  have hq := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ
  refine ((hasProd_jacobiThetaFour z hτ).div₀ (hasProd_jacobiThetaFour 0 hτ)
    (jacobiThetaFour_zero_ne_zero hτ)).congr_fun fun n ↦ ?_
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  rw [mul_div_mul_left _ _ (one_sub_pow_ne_zero hq (by omega)), sin_add_mul_sin_sub_div_sin_sq,
    exp_two_mul_I_mul_add_half_mul, sq]

/-- *The cosine product of $`\theta_3`* with the theta constant as prefactor: for {lean}`0 < τ.im`
and every complex {lean}`z`,
$`\theta_3(z|\tau) = \theta_3(0|\tau) \prod_{n \ge 1} \cos((n - \tfrac{1}{2})\pi\tau + z) \cos((n - \tfrac{1}{2})\pi\tau - z) / \cos^2((n - \tfrac{1}{2})\pi\tau)`
(DLMF 20.5.7). The product converges by
{name}`TauCeti.hasProd_jacobiThetaThree_div_jacobiThetaThree_zero`. -/
theorem jacobiThetaThree_eq_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree z τ = jacobiThetaThree 0 τ * ∏' n : ℕ,
      cos ((n + 1 / 2) * π * τ + z) * cos ((n + 1 / 2) * π * τ - z) /
        cos ((n + 1 / 2) * π * τ) ^ 2 := by
  rw [(hasProd_jacobiThetaThree_div_jacobiThetaThree_zero z hτ).tprod_eq,
    mul_div_cancel₀ _ (jacobiThetaThree_zero_ne_zero hτ)]

/-- *The sine product of $`\theta_4`* with the theta constant as prefactor: for {lean}`0 < τ.im` and
every complex {lean}`z`,
$`\theta_4(z|\tau) = \theta_4(0|\tau) \prod_{n \ge 1} \sin((n - \tfrac{1}{2})\pi\tau + z) \sin((n - \tfrac{1}{2})\pi\tau - z) / \sin^2((n - \tfrac{1}{2})\pi\tau)`
(DLMF 20.5.8). The product converges by
{name}`TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero`. -/
theorem jacobiThetaFour_eq_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFour z τ = jacobiThetaFour 0 τ * ∏' n : ℕ,
      sin ((n + 1 / 2) * π * τ + z) * sin ((n + 1 / 2) * π * τ - z) /
        sin ((n + 1 / 2) * π * τ) ^ 2 := by
  rw [(hasProd_jacobiThetaFour_div_jacobiThetaFour_zero z hτ).tprod_eq,
    mul_div_cancel₀ _ (jacobiThetaFour_zero_ne_zero hτ)]

end TauCeti
