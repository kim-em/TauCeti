/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import scripts.DocRoles

set_option doc.verso true

/-!
# Airy functions: connection formulas

The connection formulas of DLMF 9.2.10–9.2.15 express $`\operatorname{Bi}`, and $`\operatorname{Ai}`
and $`\operatorname{Bi}` at $`-z`, through $`\operatorname{Ai}` at the rotated arguments
$`z \omega^{\pm1}` and $`z e^{\pm\pi i/3}`, where $`\omega = e^{2\pi i/3}`.

## Main results

* {forward}`TauCeti.airyAi_mul_of_pow_three_eq_one`,
  {forward}`TauCeti.airyBi_mul_of_pow_three_eq_one`: for a cube root of unity $`\nu`,
  $`\operatorname{Ai}(\nu z)` and $`\operatorname{Bi}(\nu z)` as combinations of
  $`\operatorname{Ai}(z)` and $`\operatorname{Bi}(z)`;
* {forward}`TauCeti.airyBi_eq_airyAi_rotations`:
  $`\operatorname{Bi}(z) = e^{-\pi i/6} \operatorname{Ai}(z \omega^{-1}) + e^{\pi i/6} \operatorname{Ai}(z \omega)`
  (DLMF 9.2.10);
* {forward}`TauCeti.airyAi_mul_exp_neg_two_pi_mul_I_div_three`,
  {forward}`TauCeti.airyAi_mul_exp_two_pi_mul_I_div_three`:
  $`\operatorname{Ai}(z \omega^{\mp1}) = \tfrac{1}{2} e^{\mp\pi i/3} (\operatorname{Ai}(z) \pm i \operatorname{Bi}(z))`
  (DLMF 9.2.11);
* {forward}`TauCeti.airyAi_add_rotations_eq_zero`, {forward}`TauCeti.airyBi_add_rotations_eq_zero`:
  $`\operatorname{Ai}(z) + \omega^{-1} \operatorname{Ai}(z \omega^{-1}) + \omega \operatorname{Ai}(z \omega) = 0`
  and the same for $`\operatorname{Bi}` (DLMF 9.2.12–9.2.13);
* {forward}`TauCeti.airyAi_neg_eq_airyAi_rotations`,
  {forward}`TauCeti.airyBi_neg_eq_airyAi_rotations`: $`\operatorname{Ai}(-z)` and
  $`\operatorname{Bi}(-z)` through $`\operatorname{Ai}(z e^{\pm\pi i/3})` (DLMF 9.2.14–9.2.15).

## Implementation notes

The proofs use the series definitions directly rather than the uniqueness theorem for Airy's
equation. Both $`\operatorname{Ai}` and $`\operatorname{Bi}` are combinations of an even part
$`P(z) = 3^{-2/3} \mathbf{F}(2/3, z^3/9)`, which is invariant under $`z \mapsto \nu z` for
$`\nu^3 = 1`, and an odd part $`Q(z) = 3^{-4/3} z \mathbf{F}(4/3, z^3/9)`, which picks up the factor
$`\nu`; since $`\operatorname{Ai} = P - Q` and $`\operatorname{Bi} = \sqrt{3} (P + Q)`, this gives
{forward}`TauCeti.airyAi_mul_of_pow_three_eq_one` and
{forward}`TauCeti.airyBi_mul_of_pow_three_eq_one`. The formulas 9.2.10–9.2.13 follow from these and
the explicit values of the exponentials, and 9.2.14–9.2.15 are 9.2.12 and 9.2.10 at $`-z`, since
$`-\omega^{\mp1} = e^{\pm\pi i/3}`.

## References

* NIST Digital Library of Mathematical Functions, §9.2(iv), {url}`https://dlmf.nist.gov/9.2.iv`.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
files
[DLMF/Airy/Basic/Properties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/Properties.lean)
and
[DLMF/Airy/Basic/Connections.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/Connections.lean).
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- $`3^{-1/6} = \sqrt{3} \cdot 3^{-2/3}`, the ratio of the even parts of $`\operatorname{Bi}` and
$`\operatorname{Ai}`. -/
private theorem three_cpow_neg_one_div_six :
    (3 : ℂ) ^ (-1 / 6 : ℂ) = (√3 : ℂ) * (3 : ℂ) ^ (-2 / 3 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  push_cast
  rw [← cpow_add _ _ (by norm_num)]
  norm_num

/-- $`3^{-5/6} = \sqrt{3} \cdot 3^{-4/3}`, the ratio of the odd parts of $`\operatorname{Bi}` and
$`\operatorname{Ai}`. -/
private theorem three_cpow_neg_five_div_six :
    (3 : ℂ) ^ (-5 / 6 : ℂ) = (√3 : ℂ) * (3 : ℂ) ^ (-4 / 3 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  push_cast
  rw [← cpow_add _ _ (by norm_num)]
  norm_num

/-- For a cube root of unity {lean}`ν`,
$`\operatorname{Ai}(\nu z) = ((1 + \nu) \operatorname{Ai}(z) + (1 - \nu) \operatorname{Bi}(z)/\sqrt{3})/2`.
-/
theorem airyAi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    airyAi (ν * z) = ((1 + ν) * airyAi z + (1 - ν) * airyBi z / √3) / 2 := by
  rw [airyAi_def, airyAi_def, airyBi_def, mul_pow, hν, one_mul, three_cpow_neg_one_div_six,
    three_cpow_neg_five_div_six]
  field_simp
  ring

/-- For a cube root of unity {lean}`ν`,
$`\operatorname{Bi}(\nu z) = ((1 + \nu) \operatorname{Bi}(z) + \sqrt{3} (1 - \nu) \operatorname{Ai}(z))/2`.
-/
theorem airyBi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    airyBi (ν * z) = ((1 + ν) * airyBi z + √3 * (1 - ν) * airyAi z) / 2 := by
  rw [airyBi_def, airyAi_def, airyBi_def, mul_pow, hν, one_mul, three_cpow_neg_one_div_six,
    three_cpow_neg_five_div_six]
  ring

/-- $`\mathrm{Ai}(z e^{-2\pi i/3}) = \tfrac{1}{2} e^{-\pi i/3} (\mathrm{Ai}(z) + i \mathrm{Bi}(z))`
(DLMF 9.2.11, upper signs). -/
theorem airyAi_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    airyAi (z * cexp (-(2 * π * I / 3))) =
      1 / 2 * cexp (-(π * I / 3)) * (airyAi z + I * airyBi z) := by
  rw [mul_comm, airyAi_mul_of_pow_three_eq_one exp_neg_two_pi_mul_I_div_three_pow_three,
    exp_neg_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three]
  field_simp
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z) * h3 + 3 * airyBi z * I_sq

/-- $`\mathrm{Ai}(z e^{2\pi i/3}) = \tfrac{1}{2} e^{\pi i/3} (\mathrm{Ai}(z) - i \mathrm{Bi}(z))`
(DLMF 9.2.11, lower signs). -/
theorem airyAi_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    airyAi (z * cexp (2 * π * I / 3)) =
      1 / 2 * cexp (π * I / 3) * (airyAi z - I * airyBi z) := by
  rw [mul_comm, airyAi_mul_of_pow_three_eq_one exp_two_pi_mul_I_div_three_pow_three,
    exp_two_pi_mul_I_div_three, exp_pi_mul_I_div_three]
  field_simp
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z) * h3 + 3 * airyBi z * I_sq

/-- *Connection formula*
$`\operatorname{Bi}(z) = e^{-\pi i/6} \operatorname{Ai}(z e^{-2\pi i/3}) + e^{\pi i/6} \operatorname{Ai}(z e^{2\pi i/3})`
(DLMF 9.2.10). -/
theorem airyBi_eq_airyAi_rotations (z : ℂ) :
    airyBi z = cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  rw [airyAi_mul_exp_neg_two_pi_mul_I_div_three, airyAi_mul_exp_two_pi_mul_I_div_three,
    exp_neg_pi_mul_I_div_six, exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z / 4) * h3 +
    (airyBi z - √3 * airyAi z / 4) * I_sq

/-- $`\operatorname{Ai}(z) + e^{-2\pi i/3} \operatorname{Ai}(z e^{-2\pi i/3})`
$`{} + e^{2\pi i/3} \operatorname{Ai}(z e^{2\pi i/3}) = 0`
(DLMF 9.2.12). -/
theorem airyAi_add_rotations_eq_zero (z : ℂ) :
    airyAi z + cexp (-(2 * π * I / 3)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyAi (z * cexp (2 * π * I / 3)) = 0 := by
  rw [airyAi_mul_exp_neg_two_pi_mul_I_div_three, airyAi_mul_exp_two_pi_mul_I_div_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyAi z / 4) * h3 + 3 * airyAi z / 4 * I_sq

/-- $`\operatorname{Bi}(z) + e^{-2\pi i/3} \operatorname{Bi}(z e^{-2\pi i/3})`
$`{} + e^{2\pi i/3} \operatorname{Bi}(z e^{2\pi i/3}) = 0`
(DLMF 9.2.13). -/
theorem airyBi_add_rotations_eq_zero (z : ℂ) :
    airyBi z + cexp (-(2 * π * I / 3)) * airyBi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyBi (z * cexp (2 * π * I / 3)) = 0 := by
  rw [mul_comm z, mul_comm z,
    airyBi_mul_of_pow_three_eq_one exp_neg_two_pi_mul_I_div_three_pow_three,
    airyBi_mul_of_pow_three_eq_one exp_two_pi_mul_I_div_three_pow_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * (airyBi z - √3 * airyAi z) / 4) * h3 +
    3 * (airyBi z - √3 * airyAi z) / 4 * I_sq

/-- $`-z e^{-2\pi i/3} = z e^{\pi i/3}`: the rotations of $`-z` by $`\omega^{\mp1}` are the
rotations of {lean}`z` by $`e^{\pm\pi i/3}`. -/
private theorem neg_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    -z * cexp (-(2 * π * I / 3)) = z * cexp (π * I / 3) := by
  rw [neg_mul_comm, neg_exp_neg_two_pi_mul_I_div_three]

/-- $`-z e^{2\pi i/3} = z e^{-\pi i/3}`. -/
private theorem neg_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    -z * cexp (2 * π * I / 3) = z * cexp (-(π * I / 3)) := by
  rw [neg_mul_comm, neg_exp_two_pi_mul_I_div_three]

/-- *Connection formula*
$`\operatorname{Ai}(-z) = e^{\pi i/3} \operatorname{Ai}(z e^{\pi i/3}) + e^{-\pi i/3} \operatorname{Ai}(z e^{-\pi i/3})`
(DLMF 9.2.14). -/
theorem airyAi_neg_eq_airyAi_rotations (z : ℂ) :
    airyAi (-z) = cexp (π * I / 3) * airyAi (z * cexp (π * I / 3)) +
      cexp (-(π * I / 3)) * airyAi (z * cexp (-(π * I / 3))) := by
  have h := airyAi_add_rotations_eq_zero (-z)
  rw [neg_mul_exp_neg_two_pi_mul_I_div_three, neg_mul_exp_two_pi_mul_I_div_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three] at h
  linear_combination h - airyAi (z * cexp (π * I / 3)) * exp_pi_mul_I_div_three -
    airyAi (z * cexp (-(π * I / 3))) * exp_neg_pi_mul_I_div_three

/-- *Connection formula*
$`\operatorname{Bi}(-z) = e^{-\pi i/6} \operatorname{Ai}(z e^{\pi i/3}) + e^{\pi i/6} \operatorname{Ai}(z e^{-\pi i/3})`
(DLMF 9.2.15). -/
theorem airyBi_neg_eq_airyAi_rotations (z : ℂ) :
    airyBi (-z) = cexp (-(π * I / 6)) * airyAi (z * cexp (π * I / 3)) +
      cexp (π * I / 6) * airyAi (z * cexp (-(π * I / 3))) := by
  rw [airyBi_eq_airyAi_rotations, neg_mul_exp_neg_two_pi_mul_I_div_three,
    neg_mul_exp_two_pi_mul_I_div_three]

end TauCeti
