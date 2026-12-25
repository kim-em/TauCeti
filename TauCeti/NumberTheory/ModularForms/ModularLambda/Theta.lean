/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The modular $`\lambda` function as a quotient of theta constants

The modular $`\lambda` function {name}`TauCeti.ModularForm.modularLambda` is defined as the eta
quotient $`16 (\eta(\tau/2) \eta(2\tau)^2 / \eta(\tau)^3)^8`. Classically it is introduced instead
through the Jacobi theta constants, as the square $`\lambda = k^2` of the modulus
$`k = \theta_2^2(0|\tau)/\theta_3^2(0|\tau)` ({name}`TauCeti.thetaModulus`). This file proves that
the two agree on the upper half-plane:

  $`\lambda(\tau) = k(\tau)^2 = (\theta_2(0|\tau)/\theta_3(0|\tau))^4` and
  $`1 - \lambda(\tau) = k'(\tau)^2 = (\theta_4(0|\tau)/\theta_3(0|\tau))^4`,

with $`k' = \theta_4^2(0|\tau)/\theta_3^2(0|\tau)` the complementary modulus
({name}`TauCeti.thetaComplModulus`). Both descriptions share the nome $`q = e^{\pi i \tau}`. The
comparison goes through Jacobi's products for the theta constants
({name}`TauCeti.jacobiThetaTwo_zero_eq_mul_tprod` and {name}`TauCeti.jacobiTheta_eq_tprod`): with
$`Q = q^2`,

  $`\theta_2(0|\tau) = 2 q^{1/4} \prod_{n \ge 1} (1 + Q^n)^2 (1 - Q^n)`,
  $`\theta_3(0|\tau) = \prod_{n \ge 1} (1 + q^{2n-1})^2 (1 - Q^n)`,

so
$`(\theta_2/\theta_3)^4 = 16 q (\prod_{n \ge 1} (1 + q^{2n}) / \prod_{n \ge 1} (1 + q^{2n-1}))^8`,
which is the product formula {name}`TauCeti.ModularForm.modularLambda_eq_mul_tprod_div_tprod` for
the eta quotient. The complementary identity then follows from $`k^2 + k'^2 = 1`, which is Jacobi's
quartic identity $`\theta_3^4 = \theta_2^4 + \theta_4^4`.

## Main results

* {forward}`TauCeti.ModularForm.modularLambda_eq_thetaModulus_sq`: $`\lambda = k^2`.
* {forward}`TauCeti.ModularForm.modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four`:
  $`\lambda = (\theta_2/\theta_3)^4`.
* {forward}`TauCeti.ModularForm.one_sub_modularLambda_eq_thetaComplModulus_sq`:
  $`1 - \lambda = k'^2`.
* {forward}`TauCeti.ModularForm.one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four`:
  $`1 - \lambda = (\theta_4/\theta_3)^4`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §§21.61 and 21.7.
* K. Chandrasekharan, _Elliptic Functions_, Chapter VII, §7.
* F. Calegari, V. Dimitrov and Y. Tang, _The unbounded denominators conjecture_,
  J. Amer. Math. Soc. 38 (2025), (1.0.2).
-/

public section

open Complex
open scoped Real

namespace TauCeti.ModularForm

/-- *$`\lambda` is the square of the modulus*: on the upper half-plane the eta quotient
$`\lambda(\tau) = 16 (\eta(\tau/2) \eta(2\tau)^2 / \eta(\tau)^3)^8` equals $`k(\tau)^2`, where
$`k = \theta_2^2(0|\tau)/\theta_3^2(0|\tau)` is the modulus of the theta functions. -/
theorem modularLambda_eq_thetaModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ = thetaModulus τ ^ 2 := by
  have hE : ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) =
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 2)) := tprod_congr fun n ↦ by
    rw [exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq, ← pow_mul, mul_add, mul_one]
  have hq : cexp (π * I * τ / 4) ^ 4 = cexp (π * I * τ) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₃ := jacobiThetaThree_zero_ne_zero hτ
  rw [modularLambda_eq_mul_tprod_div_tprod hτ, thetaModulus_def,
    jacobiThetaTwo_zero_eq_mul_tprod hτ, hE]
  rw [jacobiThetaThree_zero, jacobiTheta_eq_tprod hτ] at h₃ ⊢
  -- What remains is an identity between the products `P = ∏ (1 + q^{2n})`,
  -- `O = ∏ (1 + q^{2n-1})` and `F = ∏ (1 - Qⁿ)`, with `q` written as `r⁴`.
  generalize ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 2)) = P
  generalize ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) = O at h₃ ⊢
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) = F at h₃ ⊢
  rw [← hq]
  generalize cexp (π * I * τ / 4) = r
  have hO : O ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul h₃)
  have hF : F ≠ 0 := right_ne_zero_of_mul h₃
  field_simp
  ring

/-- *$`\lambda` as a theta quotient*: on the upper half-plane
$`\lambda(\tau) = (\theta_2(0|\tau)/\theta_3(0|\tau))^4`. -/
theorem modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ = (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) ^ 4 := by
  rw [modularLambda_eq_thetaModulus_sq hτ, thetaModulus_def]
  ring

/-- *$`1 - \lambda` is the square of the complementary modulus*: on the upper half-plane
$`1 - \lambda(\tau) = k'(\tau)^2`, where $`k' = \theta_4^2(0|\tau)/\theta_3^2(0|\tau)`. This is
$`k^2 + k'^2 = 1`, Jacobi's quartic identity $`\theta_3^4 = \theta_2^4 + \theta_4^4`. -/
theorem one_sub_modularLambda_eq_thetaComplModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambda τ = thetaComplModulus τ ^ 2 := by
  rw [modularLambda_eq_thetaModulus_sq hτ, ← thetaModulus_sq_add_thetaComplModulus_sq hτ,
    add_sub_cancel_left]

/-- *$`1 - \lambda` as a theta quotient*: on the upper half-plane
$`1 - \lambda(\tau) = (\theta_4(0|\tau)/\theta_3(0|\tau))^4`. -/
theorem one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four {τ : ℂ}
    (hτ : 0 < τ.im) :
    1 - modularLambda τ = (jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) ^ 4 := by
  rw [one_sub_modularLambda_eq_thetaComplModulus_sq hτ, thetaComplModulus_def]
  ring

end TauCeti.ModularForm
