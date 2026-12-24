/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import scripts.DocRoles

set_option doc.verso true

/-!
# Airy functions: rotated solutions and their Wronskians

For a cube root of unity $`\nu`, the functions $`z \mapsto \operatorname{Ai}(\nu z)` and
$`z \mapsto \operatorname{Bi}(\nu z)` solve Airy's equation (DLMF 9.2.2,
{name}`TauCeti.airyAi_ode_comp_mul_left` in
{module}`TauCeti.Analysis.SpecialFunctions.Airy.Equation`). Their Wronskians with one another are
constants, which DLMF 9.2.8–9.2.9 evaluate for $`\nu = \omega^{\pm1}`, where
$`\omega = e^{2\pi i/3}`.

## Main results

* {forward}`TauCeti.airyAi_zero_mul_deriv_airyAi_zero`:
  $`\operatorname{Ai}(0) \operatorname{Ai}'(0) = -1/(2\pi\sqrt{3})`;
* {forward}`TauCeti.wronskian_airyAi_comp_mul_left`: for cube roots of unity $`\mu` and $`\nu`,
  $`\mathcal{W}\{\operatorname{Ai}(\mu z), \operatorname{Ai}(\nu z)\} = (\mu - \nu)/(2\pi\sqrt{3})`;
* {forward}`TauCeti.wronskian_airyAi_mul_exp_neg_two_pi_mul_I_div_three`,
  {forward}`TauCeti.wronskian_airyAi_mul_exp_two_pi_mul_I_div_three`:
  $`\mathcal{W}\{\operatorname{Ai}(z), \operatorname{Ai}(z \omega^{\mp 1})\} = e^{\pm \pi i/6}/(2\pi)`
  (DLMF 9.2.8);
* {forward}`TauCeti.wronskian_airyAi_rotations`:
  $`\mathcal{W}\{\operatorname{Ai}(z \omega^{-1}), \operatorname{Ai}(z \omega)\} = 1/(2\pi i)` (DLMF
  9.2.9).

## Implementation notes

The Wronskian of two entire solutions of Airy's equation is constant
({name}`TauCeti.wronskian_eq_of_airy_ode`), so each Wronskian is its value at $`0`. There it is a
multiple of $`\operatorname{Ai}(0) \operatorname{Ai}'(0)`, which
$`\mathcal{W}\{\operatorname{Ai}, \operatorname{Bi}\} = 1/\pi` (DLMF 9.2.7) evaluates, since
$`\operatorname{Bi}(0) = \sqrt{3} \operatorname{Ai}(0)` and
$`\operatorname{Bi}'(0) = -\sqrt{3} \operatorname{Ai}'(0)`.

## References

* NIST Digital Library of Mathematical Functions, §9.2(iii), {url}`https://dlmf.nist.gov/9.2.iii`.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
file
[DLMF/Airy/Basic/Connections.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/Connections.lean).
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- $`\operatorname{Ai}(0) \operatorname{Ai}'(0) = -1/(2\pi\sqrt{3})`. -/
theorem airyAi_zero_mul_deriv_airyAi_zero :
    airyAi 0 * deriv airyAi 0 = -(2 * π * √3 : ℂ)⁻¹ := by
  have hW := wronskian_airyAi_airyBi 0
  rw [airyBi_zero_eq_cpow_mul_airyAi_zero, deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero,
    ofNat_cpow_one_half] at hW
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp at hW ⊢
  linear_combination -hW

/-- For cube roots of unity {lean}`μ` and {lean}`ν`,
$`\mathcal{W}\{\operatorname{Ai}(\mu z), \operatorname{Ai}(\nu z)\} = (\mu - \nu)/(2\pi\sqrt{3})`.
-/
theorem wronskian_airyAi_comp_mul_left {μ ν : ℂ} (hμ : μ ^ 3 = 1) (hν : ν ^ 3 = 1) (z : ℂ) :
    airyAi (μ * z) * deriv (fun u => airyAi (ν * u)) z -
        deriv (fun u => airyAi (μ * u)) z * airyAi (ν * z) =
      (μ - ν) / (2 * π * √3) := by
  have hd {c : ℂ} : Differentiable ℂ fun u => airyAi (c * u) :=
    differentiable_airyAi.comp (differentiable_id.const_mul c)
  have h := wronskian_eq_of_airy_ode hd hd (airyAi_ode_comp_mul_left hμ)
    (airyAi_ode_comp_mul_left hν) z 0
  simp only [deriv_comp_mul_left, smul_eq_mul, mul_zero] at h ⊢
  linear_combination h + (ν - μ) * airyAi_zero_mul_deriv_airyAi_zero

/-- $`\mathcal{W}\{\operatorname{Ai}(z), \operatorname{Ai}(z\nu)\} = (1 - \nu)/(2\pi\sqrt{3})` for a
cube root of unity {lean}`ν`. -/
private theorem wronskian_airyAi_mul {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    airyAi z * deriv (fun u => airyAi (u * ν)) z - deriv airyAi z * airyAi (z * ν) =
      (1 - ν) / (2 * π * √3) := by
  simp_rw [mul_comm _ ν]
  simpa only [one_mul] using wronskian_airyAi_comp_mul_left (one_pow 3) hν z

/-- $`\mathcal{W}\{\operatorname{Ai}(z), \operatorname{Ai}(z e^{-2\pi i/3})\} = e^{\pi i/6}/(2\pi)`
(DLMF 9.2.8, upper signs). -/
theorem wronskian_airyAi_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    airyAi z * deriv (fun u => airyAi (u * cexp (-(2 * π * I / 3)))) z -
        deriv airyAi z * airyAi (z * cexp (-(2 * π * I / 3))) =
      cexp (π * I / 6) / (2 * π) := by
  rw [wronskian_airyAi_mul exp_neg_two_pi_mul_I_div_three_pow_three,
    exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_six]
  have hs : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination -(sq_ofReal_sqrt (x := 3) (by norm_num)).trans (ofReal_ofNat 3)

/-- $`\mathcal{W}\{\operatorname{Ai}(z), \operatorname{Ai}(z e^{2\pi i/3})\} = e^{-\pi i/6}/(2\pi)`
(DLMF 9.2.8, lower signs). -/
theorem wronskian_airyAi_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    airyAi z * deriv (fun u => airyAi (u * cexp (2 * π * I / 3))) z -
        deriv airyAi z * airyAi (z * cexp (2 * π * I / 3)) =
      cexp (-(π * I / 6)) / (2 * π) := by
  rw [wronskian_airyAi_mul exp_two_pi_mul_I_div_three_pow_three, exp_two_pi_mul_I_div_three,
    exp_neg_pi_mul_I_div_six]
  have hs : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination -(sq_ofReal_sqrt (x := 3) (by norm_num)).trans (ofReal_ofNat 3)

/-- $`\mathcal{W}\{\operatorname{Ai}(z e^{-2\pi i/3}),
\operatorname{Ai}(z e^{2\pi i/3})\} = 1/(2\pi i)` (DLMF 9.2.9). -/
theorem wronskian_airyAi_rotations (z : ℂ) :
    airyAi (z * cexp (-(2 * π * I / 3))) * deriv (fun u => airyAi (u * cexp (2 * π * I / 3))) z -
        deriv (fun u => airyAi (u * cexp (-(2 * π * I / 3)))) z *
          airyAi (z * cexp (2 * π * I / 3)) =
      1 / (2 * π * I) := by
  simp_rw [mul_comm _ (cexp _)]
  rw [wronskian_airyAi_comp_mul_left exp_neg_two_pi_mul_I_div_three_pow_three
      exp_two_pi_mul_I_div_three_pow_three z,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three]
  have hs : (√3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination (-2 * √3) * I_sq

end TauCeti
