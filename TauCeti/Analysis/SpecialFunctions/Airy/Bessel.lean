/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Airy functions through Bessel functions of order $`\pm1/3` and $`\pm2/3`

With $`\zeta = (2/3) z^{3/2}` (principal power), the half-argument powers of $`\zeta` are
$`(\zeta/2)^{\pm1/3} = 3^{\mp1/3} z^{\pm1/2}` and $`(\zeta/2)^{\pm2/3} = 3^{\mp2/3} z^{\pm1}` as
long as $`-2\pi/3 < ph z \le 2\pi/3`, and $`(\zeta/2)^2 = z^3/9` always. The series of
$`J_{\nu}(\zeta)` and $`I_{\nu}(\zeta)` for $`\nu = \pm1/3, \pm2/3` then become the two regularized
$`{}_0F_1` series that define $`\operatorname{Ai}`, $`\operatorname{Bi}` and their derivatives, at
$`-z` and at $`z` respectively. Solving the resulting $`2 \times 2` linear systems gives the inverse
relations, in which $`z = (3\zeta/2)^{2/3}`.

## Main results

* {forward}`TauCeti.airyAi_neg_eq_besselJ`, {forward}`TauCeti.deriv_airyAi_neg_eq_besselJ`,
  {forward}`TauCeti.airyBi_neg_eq_besselJ`, {forward}`TauCeti.deriv_airyBi_neg_eq_besselJ`:
  $`\operatorname{Ai}(-z)`, $`\operatorname{Ai}'(-z)`, $`\operatorname{Bi}(-z)`,
  $`\operatorname{Bi}'(-z)` through $`J_{\pm1/3}(\zeta)` and $`J_{\pm2/3}(\zeta)`, for $`z \ne 0`
  with $`-2\pi/3 < ph z \le 2\pi/3` (DLMF 9.6.6–9.6.9).
* {forward}`TauCeti.airyAi_eq_besselI`, {forward}`TauCeti.deriv_airyAi_eq_besselI`,
  {forward}`TauCeti.airyBi_eq_besselI`, {forward}`TauCeti.deriv_airyBi_eq_besselI`:
  $`\operatorname{Ai}(z)`, $`\operatorname{Ai}'(z)`, $`\operatorname{Bi}(z)`,
  $`\operatorname{Bi}'(z)` through $`I_{\pm1/3}(\zeta)` and $`I_{\pm2/3}(\zeta)` in the same sector
  (the $`I` forms of DLMF 9.6.2–9.6.5), and their real cases {forward}`Real.airyAi_eq_besselI`,
  {forward}`Real.deriv_airyAi_eq_besselI`, {forward}`Real.airyBi_eq_besselI`,
  {forward}`Real.deriv_airyBi_eq_besselI` for $`x > 0`, with {forward_lean}`ζ = Real.airyZeta x`.
* {forward}`TauCeti.besselJ_one_third_eq_airy`, {forward}`TauCeti.besselJ_neg_one_third_eq_airy`,
  {forward}`TauCeti.besselJ_two_thirds_eq_airy`, {forward}`TauCeti.besselJ_neg_two_thirds_eq_airy`:
  $`J_{\pm1/3}(\zeta)` and $`J_{\pm2/3}(\zeta)` through $`\operatorname{Ai}(-z)`,
  $`\operatorname{Bi}(-z)`, $`\operatorname{Ai}'(-z)`, $`\operatorname{Bi}'(-z)` with
  $`z = (3\zeta/2)^{2/3}`, for every complex $`\zeta` (DLMF 9.6.10–9.6.12).
* {forward}`Real.besselI_one_third_eq_airy`, {forward}`Real.besselI_neg_one_third_eq_airy`,
  {forward}`Real.besselI_two_thirds_eq_airy`, {forward}`Real.besselI_neg_two_thirds_eq_airy`:
  $`I_{\pm1/3}(\zeta)` and $`I_{\pm2/3}(\zeta)` through $`\operatorname{Ai}(x)`,
  $`\operatorname{Bi}(x)`, $`\operatorname{Ai}'(x)`, $`\operatorname{Bi}'(x)` with
  $`x = (3\zeta/2)^{2/3}`, for real $`\zeta \ge 0` (DLMF 9.6.13–9.6.14).

The sector is sharp on the left: at $`ph z = -2\pi/3` the power $`z^{3/2}` lands on the negative
real axis with phase $`\pi` instead of $`-\pi`, and the $`J` form of $`\operatorname{Ai}(-z)` fails.
At $`z = 0`, and at $`\zeta = 0` in the inverse relations, Lean uses $`0^w = 0` ($`w \ne 0`) and
$`x / 0 = 0`. The forward Bessel expressions vanish at zero, whereas the Airy values and derivatives
are nonzero; hence the forward relations require $`z \ne 0`. Both sides of the inverse identities
vanish at $`\zeta = 0`.

## References

* NIST Digital Library of Mathematical Functions, §9.6, {url}`https://dlmf.nist.gov/9.6`.

The same identities are proved in B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), files DLMF/Airy/Bessel.lean (on the positive real
axis) and DLMF/Airy/Relations/BesselIJRepresentations.lean (on a logarithmic plane); the
proofs here are written directly for principal powers. The inverse $`J` relations of order
$`\pm1/3` also appear in DLMF/Airy/Relations/BesselRepresentations.lean; those of order $`\pm2/3`
and the inverse $`I` relations appear in DLMF/Airy/Relations/InverseBesselRelations.lean.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- $`3^c = (3^{1/6})^k / 3^m` when $`c = k/6 - m`. -/
private theorem three_cpow_eq {c : ℂ} (k m : ℕ) (h : c = k * (1 / 6) - m) :
    (3 : ℂ) ^ c = ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ k / 3 ^ m := by
  rw [h, cpow_sub _ _ (by norm_num), cpow_nat_mul, cpow_natCast]

/-- $`(z/3)^{1/2} = z^{1/2} / (3^{1/6})^3` for every {lean}`z`. -/
private theorem div_three_cpow_one_half (z : ℂ) :
    (z / 3) ^ (1 / 2 : ℂ) = z ^ (1 / 2 : ℂ) / ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ 3 := by
  rw [← ofReal_ofNat (n := 3), div_ofReal_cpow (by norm_num),
    ofReal_ofNat, three_cpow_eq 3 0 (by norm_num), pow_zero, div_one]

/-- $`J_{\nu}(\zeta) = (\zeta/2)^{\nu}` times the regularized $`{}_0F_1(; \nu + 1; (-z)^3/9)` for
$`\zeta = (2/3) z^{3/2}`. -/
private theorem besselJ_airyZeta (ν z : ℂ) :
    besselJ ν ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) =
      ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((-z) ^ 3 / 9) := by
  simp only [besselJ_def]
  rw [div_pow, (by norm_num : (2 : ℂ) ^ 2 = 4), two_thirds_mul_cpow_three_halves_sq_div_four]
  ring_nf

/-- $`I_{\nu}(\zeta) = (\zeta/2)^{\nu}` times the regularized $`{}_0F_1(; \nu + 1; z^3/9)` for
$`\zeta = (2/3) z^{3/2}`. -/
private theorem besselI_airyZeta (ν z : ℂ) :
    besselI ν ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) =
      ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ ν * regularizedHGFun 0 {ν + 1} (z ^ 3 / 9) := by
  rw [besselI_def, div_pow, (by norm_num : (2 : ℂ) ^ 2 = 4),
    two_thirds_mul_cpow_three_halves_sq_div_four]

/-- Normalize the two value coefficients once, for arbitrary series values and signs. -/
private theorem airy_value_coefficients {z : ℂ} (hz0 : z ≠ 0)
    (hz₁ : -(2 * π / 3) < arg z) (hz₂ : arg z ≤ 2 * π / 3) (F G ε : ℂ) :
    ((3 : ℂ) ^ (-2 / 3 : ℂ) * F + ε * (3 : ℂ) ^ (-4 / 3 : ℂ) * z * G =
      z ^ (1 / 2 : ℂ) / 3 *
        (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (-(1 / 3) : ℂ) * F +
          ε * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (1 / 3 : ℂ) * G)) ∧
    ((3 : ℂ) ^ (-1 / 6 : ℂ) * F + ε * (3 : ℂ) ^ (-5 / 6 : ℂ) * z * G =
      (z / 3) ^ (1 / 2 : ℂ) *
        (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (-(1 / 3) : ℂ) * F +
          ε * ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (1 / 3 : ℂ) * G)) := by
  rw [two_thirds_mul_cpow_three_halves_div_two_cpow hz₁ hz₂,
    two_thirds_mul_cpow_three_halves_div_two_cpow hz₁ hz₂, div_three_cpow_one_half]
  norm_num only
  rw [cpow_neg z (1 / 2), three_cpow_eq (c := 1 / 3) 2 0 (by norm_num),
    three_cpow_eq (c := -(1 / 3)) 4 1 (by norm_num),
    three_cpow_eq (c := -(2 / 3)) 2 1 (by norm_num),
    three_cpow_eq (c := -(4 / 3)) 4 2 (by norm_num),
    three_cpow_eq (c := -(1 / 6)) 5 1 (by norm_num),
    three_cpow_eq (c := -(5 / 6)) 1 1 (by norm_num)]
  have ht := cpow_ofNat_inv_pow (3 : ℂ) 6
  have hs : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by simp [one_div]
  have hs0 := (cpow_ne_zero_iff (y := (1 / 2 : ℂ))).mpr (Or.inl hz0)
  -- Replace `z` by the square of its principal square root in both coefficient calculations.
  generalize z ^ (1 / 2 : ℂ) = t at hs0 hs ⊢
  subst hs
  norm_num [one_div] at ht
  constructor
  · field_simp
  · field_simp; linear_combination F * ht

/-- Normalize the two derivative coefficients once, for arbitrary series values. -/
private theorem airy_deriv_coefficients {z : ℂ} (hz0 : z ≠ 0)
    (hz₁ : -(2 * π / 3) < arg z) (hz₂ : arg z ≤ 2 * π / 3) (F G : ℂ) :
    (-(3 : ℂ) ^ (-1 / 3 : ℂ) * F + (3 : ℂ) ^ (-2 / 3 : ℂ) * (z ^ 2 / 3) * G =
      z / 3 *
        (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (2 / 3 : ℂ) * G -
          ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (-(2 / 3) : ℂ) * F)) ∧
    ((3 : ℂ) ^ (1 / 6 : ℂ) * F + (3 : ℂ) ^ (-1 / 6 : ℂ) * (z ^ 2 / 3) * G =
      z / (3 : ℂ) ^ (1 / 2 : ℂ) *
        (((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (-(2 / 3) : ℂ) * F +
          ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ (2 / 3 : ℂ) * G)) := by
  rw [two_thirds_mul_cpow_three_halves_div_two_cpow hz₁ hz₂,
    two_thirds_mul_cpow_three_halves_div_two_cpow hz₁ hz₂]
  norm_num only [cpow_one]
  rw [cpow_neg_one, three_cpow_eq (c := -(2 / 3)) 2 1 (by norm_num),
    three_cpow_eq (c := 2 / 3) 4 0 (by norm_num),
    three_cpow_eq (c := -(1 / 3)) 4 1 (by norm_num),
    three_cpow_eq (c := 1 / 6) 1 0 (by norm_num),
    three_cpow_eq (c := -(1 / 6)) 5 1 (by norm_num),
    three_cpow_eq (c := 1 / 2) 3 0 (by norm_num)]
  have ht := cpow_ofNat_inv_pow (3 : ℂ) 6
  norm_num [one_div] at ht
  constructor
  · field_simp; ring
  · field_simp; linear_combination z ^ 2 * G * ht

/-- *DLMF 9.6.6*: $`\operatorname{Ai}(-z) = (\sqrt{z}/3)(J_{1/3}(\zeta) + J_{-1/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem airyAi_neg_eq_besselJ {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    airyAi (-z) = z ^ (1 / 2 : ℂ) / 3 *
      (besselJ (1 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) +
        besselJ (-(1 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselJ_airyZeta, besselJ_airyZeta, airyAi_def]
  have h := (airy_value_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(2 / 3 : ℂ)} ((-z) ^ 3 / 9))
    (regularizedHGFun 0 {(4 / 3 : ℂ)} ((-z) ^ 3 / 9)) 1).1
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.7*: $`\operatorname{Ai}'(-z) = (z/3)(J_{2/3}(\zeta) - J_{-2/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`; here
$`\operatorname{Ai}'(-z)` is {lean}`deriv airyAi (-z)`. -/
theorem deriv_airyAi_neg_eq_besselJ {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    deriv airyAi (-z) = z / 3 *
      (besselJ (2 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) -
        besselJ (-(2 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselJ_airyZeta, besselJ_airyZeta, deriv_airyAi]
  have h := (airy_deriv_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(1 / 3 : ℂ)} ((-z) ^ 3 / 9))
    (regularizedHGFun 0 {(5 / 3 : ℂ)} ((-z) ^ 3 / 9))).1
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.8*: $`\operatorname{Bi}(-z) = (z/3)^{1/2} (J_{-1/3}(\zeta) - J_{1/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem airyBi_neg_eq_besselJ {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    airyBi (-z) = (z / 3) ^ (1 / 2 : ℂ) *
      (besselJ (-(1 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) -
        besselJ (1 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselJ_airyZeta, besselJ_airyZeta, airyBi_def]
  have h := (airy_value_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(2 / 3 : ℂ)} ((-z) ^ 3 / 9))
    (regularizedHGFun 0 {(4 / 3 : ℂ)} ((-z) ^ 3 / 9)) (-1)).2
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.9*: $`\operatorname{Bi}'(-z) = (z/\sqrt{3})(J_{-2/3}(\zeta) + J_{2/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`; here
$`\operatorname{Bi}'(-z)` is {lean}`deriv airyBi (-z)`. -/
theorem deriv_airyBi_neg_eq_besselJ {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    deriv airyBi (-z) = z / (3 : ℂ) ^ (1 / 2 : ℂ) *
      (besselJ (-(2 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) +
        besselJ (2 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselJ_airyZeta, besselJ_airyZeta, deriv_airyBi]
  have h := (airy_deriv_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(1 / 3 : ℂ)} ((-z) ^ 3 / 9))
    (regularizedHGFun 0 {(5 / 3 : ℂ)} ((-z) ^ 3 / 9))).2
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.2*, the {name}`I` form:
$`\operatorname{Ai}(z) = (\sqrt{z}/3)(I_{-1/3}(\zeta) - I_{1/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem airyAi_eq_besselI {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    airyAi z = z ^ (1 / 2 : ℂ) / 3 *
      (besselI (-(1 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) -
        besselI (1 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselI_airyZeta, besselI_airyZeta, airyAi_def]
  have h := (airy_value_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9))
    (regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9)) (-1)).1
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.3*, the {name}`I` form:
$`\operatorname{Ai}'(z) = (z/3)(I_{2/3}(\zeta) - I_{-2/3}(\zeta))` with $`\zeta = (2/3) z^{3/2}`,
for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem deriv_airyAi_eq_besselI {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    deriv airyAi z = z / 3 *
      (besselI (2 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) -
        besselI (-(2 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselI_airyZeta, besselI_airyZeta, deriv_airyAi]
  have h := (airy_deriv_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9))
    (regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9))).1
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.4*, the {name}`I` form:
$`\operatorname{Bi}(z) = (z/3)^{1/2} (I_{1/3}(\zeta) + I_{-1/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem airyBi_eq_besselI {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    airyBi z = (z / 3) ^ (1 / 2 : ℂ) *
      (besselI (1 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) +
        besselI (-(1 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselI_airyZeta, besselI_airyZeta, airyBi_def]
  have h := (airy_value_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(2 / 3 : ℂ)} (z ^ 3 / 9))
    (regularizedHGFun 0 {(4 / 3 : ℂ)} (z ^ 3 / 9)) 1).2
  norm_num at h ⊢
  linear_combination h

/-- *DLMF 9.6.5*, the {name}`I` form:
$`\operatorname{Bi}'(z) = (z/\sqrt{3})(I_{2/3}(\zeta) + I_{-2/3}(\zeta))` with
$`\zeta = (2/3) z^{3/2}`, for $`z \ne 0` with $`-2\pi/3 < ph z \le 2\pi/3`. -/
theorem deriv_airyBi_eq_besselI {z : ℂ} (hz0 : z ≠ 0) (hz₁ : -(2 * π / 3) < arg z)
    (hz₂ : arg z ≤ 2 * π / 3) :
    deriv airyBi z = z / (3 : ℂ) ^ (1 / 2 : ℂ) *
      (besselI (2 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) +
        besselI (-(2 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) := by
  rw [besselI_airyZeta, besselI_airyZeta, deriv_airyBi]
  have h := (airy_deriv_coefficients hz0 hz₁ hz₂ (regularizedHGFun 0 {(1 / 3 : ℂ)} (z ^ 3 / 9))
    (regularizedHGFun 0 {(5 / 3 : ℂ)} (z ^ 3 / 9))).2
  norm_num at h ⊢
  linear_combination h

/-- For $`x \ge 0`, $`I_{\nu}(\zeta)` at {forward_lean}`ζ = Real.airyZeta x` is the complex
$`I_{\nu}` at $`(2/3) x^{3/2}`. -/
private theorem ofReal_besselI_airyZeta (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.besselI ν (Real.airyZeta x) : ℂ) = besselI ν ((2 / 3 : ℂ) * (x : ℂ) ^ (3 / 2 : ℂ)) := by
  rw [← besselI_ofReal _ (Real.airyZeta_nonneg x), Real.ofReal_airyZeta hx]

/-- For $`x \ge 0`, the bounds $`-2\pi/3 < ph x \le 2\pi/3` hold. -/
private theorem arg_ofReal_mem {x : ℝ} (hx : 0 ≤ x) :
    -(2 * π / 3) < arg (x : ℂ) ∧ arg (x : ℂ) ≤ 2 * π / 3 := by
  rw [arg_ofReal_of_nonneg hx]
  constructor <;> linarith [Real.pi_pos]

/-- *DLMF 9.6.2* on the positive real axis:
$`\operatorname{Ai}(x) = (\sqrt{x}/3)(I_{-1/3}(\zeta) - I_{1/3}(\zeta))` with
$`\zeta = (2/3) x^{3/2}`, for $`x > 0`. -/
theorem _root_.Real.airyAi_eq_besselI {x : ℝ} (hx : 0 < x) :
    Real.airyAi x = √x / 3 *
      (Real.besselI (-(1 / 3)) (Real.airyZeta x) - Real.besselI (1 / 3) (Real.airyZeta x)) := by
  apply ofReal_injective
  push_cast [ofReal_besselI_airyZeta _ hx.le, ofReal_sqrt_eq_cpow hx.le]
  exact TauCeti.airyAi_eq_besselI (ofReal_ne_zero.2 hx.ne') (arg_ofReal_mem hx.le).1
    (arg_ofReal_mem hx.le).2

/-- *DLMF 9.6.3* on the positive real axis:
$`\operatorname{Ai}'(x) = (x/3)(I_{2/3}(\zeta) - I_{-2/3}(\zeta))` with $`\zeta = (2/3) x^{3/2}`,
for $`x > 0`. -/
theorem _root_.Real.deriv_airyAi_eq_besselI {x : ℝ} (hx : 0 < x) :
    deriv Real.airyAi x = x / 3 *
      (Real.besselI (2 / 3) (Real.airyZeta x) - Real.besselI (-(2 / 3)) (Real.airyZeta x)) := by
  apply ofReal_injective
  push_cast [ofReal_besselI_airyZeta _ hx.le]
  exact TauCeti.deriv_airyAi_eq_besselI (ofReal_ne_zero.2 hx.ne') (arg_ofReal_mem hx.le).1
    (arg_ofReal_mem hx.le).2

/-- *DLMF 9.6.4* on the positive real axis:
$`\operatorname{Bi}(x) = \sqrt{x/3}\, (I_{1/3}(\zeta) + I_{-1/3}(\zeta))` with
$`\zeta = (2/3) x^{3/2}`, for $`x > 0`. -/
theorem _root_.Real.airyBi_eq_besselI {x : ℝ} (hx : 0 < x) :
    Real.airyBi x = √(x / 3) *
      (Real.besselI (1 / 3) (Real.airyZeta x) + Real.besselI (-(1 / 3)) (Real.airyZeta x)) := by
  apply ofReal_injective
  push_cast [ofReal_besselI_airyZeta _ hx.le, ofReal_sqrt_eq_cpow (by positivity : 0 ≤ x / 3)]
  exact TauCeti.airyBi_eq_besselI (ofReal_ne_zero.2 hx.ne') (arg_ofReal_mem hx.le).1
    (arg_ofReal_mem hx.le).2

/-- *DLMF 9.6.5* on the positive real axis:
$`\operatorname{Bi}'(x) = (x/\sqrt{3})(I_{2/3}(\zeta) + I_{-2/3}(\zeta))` with
$`\zeta = (2/3) x^{3/2}`, for $`x > 0`. -/
theorem _root_.Real.deriv_airyBi_eq_besselI {x : ℝ} (hx : 0 < x) :
    deriv Real.airyBi x = x / √3 *
      (Real.besselI (2 / 3) (Real.airyZeta x) + Real.besselI (-(2 / 3)) (Real.airyZeta x)) := by
  apply ofReal_injective
  push_cast [ofReal_besselI_airyZeta _ hx.le, ofReal_sqrt_eq_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  exact TauCeti.deriv_airyBi_eq_besselI (ofReal_ne_zero.2 hx.ne') (arg_ofReal_mem hx.le).1
    (arg_ofReal_mem hx.le).2

/-! ### The inverse relations -/

/-- $`(3/z)^{1/2} = (3^{1/6})^3 / z^{1/2}` off the negative real axis. -/
private theorem three_div_cpow_one_half {z : ℂ} (hz : arg z ≠ π) :
    (3 / z) ^ (1 / 2 : ℂ) = ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ 3 / z ^ (1 / 2 : ℂ) := by
  have h := (one_div_cpow_mul_ofReal_rpow hz (p := 3) (by norm_num) (1 / 2)).symm
  rw [ofReal_cpow (by norm_num), ofReal_ofNat, three_cpow_eq 3 0 (by norm_num)] at h
  push_cast only [ofReal_div, ofReal_one, ofReal_ofNat] at h
  simp only [pow_zero, div_eq_mul_inv, inv_one, mul_one, one_mul] at h ⊢
  exact h.trans (mul_comm _ _)

/-- The substitution $`z = (3\zeta/2)^{2/3}` inverts $`\zeta = (2/3) z^{3/2}`: either
$`z = \zeta = 0`, or $`z \ne 0`, $`-2\pi/3 < ph z \le 2\pi/3` and $`\zeta = (2/3) z^{3/2}`. -/
private theorem airyZeta_inverse {ζ z : ℂ} (hz : z = (3 * ζ / 2) ^ (2 / 3 : ℂ)) :
    (z = 0 ∧ ζ = 0) ∨ (z ≠ 0 ∧ -(2 * π / 3) < arg z ∧ arg z ≤ 2 * π / 3 ∧
      ζ = (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · left
    simp [hz]
  have h := arg_three_mul_div_two_cpow_two_thirds (ζ := ζ)
  exact Or.inr ⟨by simp [hz, hζ], hz ▸ h.1, hz ▸ h.2,
    hz ▸ two_thirds_mul_three_mul_div_two_cpow_two_thirds_cpow_three_halves.symm⟩

/-- Solve both orders of the inverse J system together. -/
private theorem besselJ_one_third_pair {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    (besselJ (1 / 3) ζ = 1 / 2 * (3 / z) ^ (1 / 2 : ℂ) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * airyAi (-z) - airyBi (-z))) ∧
      (besselJ (-(1 / 3)) ζ = 1 / 2 * (3 / z) ^ (1 / 2 : ℂ) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * airyAi (-z) + airyBi (-z))) := by
  dsimp only
  generalize hz : (3 * ζ / 2) ^ (2 / 3 : ℂ) = z
  rcases airyZeta_inverse hz.symm with ⟨rfl, rfl⟩ | ⟨hz0, h1, h2, rfl⟩
  · simp [besselJ_zero]
  rw [airyAi_neg_eq_besselJ hz0 h1 h2, airyBi_neg_eq_besselJ hz0 h1 h2,
    three_div_cpow_one_half (by linarith [Real.pi_pos] : arg z ≠ π), div_three_cpow_one_half,
    three_cpow_eq (c := 1 / 2) 3 0 (by norm_num)]
  have hs0 := (cpow_ne_zero_iff (y := (1 / 2 : ℂ))).mpr (Or.inl hz0)
  have ht : ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ 6 = 3 := by
    simp [one_div]
  set J₁ := besselJ (1 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))
  set J₂ := besselJ (-(1 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))
  constructor
  · field_simp
    linear_combination (-(J₁ + J₂)) * ht
  · field_simp
    linear_combination (-(J₁ + J₂)) * ht

/-- *DLMF 9.6.11*:
$`J_{1/3}(\zeta) = \tfrac{1}{2} \sqrt{3/z}\, (\sqrt{3} \operatorname{Ai}(-z) - \operatorname{Bi}(-z))`
with $`z = (3\zeta/2)^{2/3}`, for every {lean}`ζ`. -/
theorem besselJ_one_third_eq_airy {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    besselJ (1 / 3) ζ = 1 / 2 * (3 / z) ^ (1 / 2 : ℂ) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * airyAi (-z) - airyBi (-z)) :=
  besselJ_one_third_pair.1

/-- *DLMF 9.6.11*:
$`J_{-1/3}(\zeta) = \tfrac{1}{2} \sqrt{3/z}\, (\sqrt{3} \operatorname{Ai}(-z) + \operatorname{Bi}(-z))`
with $`z = (3\zeta/2)^{2/3}`, for every {lean}`ζ`. -/
theorem besselJ_neg_one_third_eq_airy {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    besselJ (-(1 / 3)) ζ = 1 / 2 * (3 / z) ^ (1 / 2 : ℂ) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * airyAi (-z) + airyBi (-z)) :=
  besselJ_one_third_pair.2

/-- Solve both orders of the inverse J system together. -/
private theorem besselJ_two_thirds_pair {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    (besselJ (2 / 3) ζ = 1 / 2 * ((3 : ℂ) ^ (1 / 2 : ℂ) / z) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * deriv airyAi (-z) + deriv airyBi (-z))) ∧
      (besselJ (-(2 / 3)) ζ = 1 / 2 * ((3 : ℂ) ^ (1 / 2 : ℂ) / z) *
      (-(3 : ℂ) ^ (1 / 2 : ℂ) * deriv airyAi (-z) + deriv airyBi (-z))) := by
  dsimp only
  generalize hz : (3 * ζ / 2) ^ (2 / 3 : ℂ) = z
  rcases airyZeta_inverse hz.symm with ⟨rfl, rfl⟩ | ⟨hz0, h1, h2, rfl⟩
  · simp [besselJ_zero]
  rw [deriv_airyAi_neg_eq_besselJ hz0 h1 h2, deriv_airyBi_neg_eq_besselJ hz0 h1 h2,
    three_cpow_eq (c := 1 / 2) 3 0 (by norm_num)]
  have ht : ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ 6 = 3 := by
    simp [one_div]
  set J₁ := besselJ (2 / 3) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))
  set J₂ := besselJ (-(2 / 3)) ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))
  constructor
  · field_simp
    linear_combination (J₂ - J₁) * ht
  · field_simp
    linear_combination (J₁ - J₂) * ht

/-- *DLMF 9.6.12*:
$`J_{2/3}(\zeta) = \tfrac{1}{2} (\sqrt{3}/z) (\sqrt{3} \operatorname{Ai}'(-z) + \operatorname{Bi}'(-z))`
with $`z = (3\zeta/2)^{2/3}`, for every {lean}`ζ`. -/
theorem besselJ_two_thirds_eq_airy {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    besselJ (2 / 3) ζ = 1 / 2 * ((3 : ℂ) ^ (1 / 2 : ℂ) / z) *
      ((3 : ℂ) ^ (1 / 2 : ℂ) * deriv airyAi (-z) + deriv airyBi (-z)) :=
  besselJ_two_thirds_pair.1

/-- *DLMF 9.6.12*:
$`J_{-2/3}(\zeta) = \tfrac{1}{2} (\sqrt{3}/z) (-\sqrt{3} \operatorname{Ai}'(-z) + \operatorname{Bi}'(-z))`
with $`z = (3\zeta/2)^{2/3}`, for every {lean}`ζ`. -/
theorem besselJ_neg_two_thirds_eq_airy {ζ : ℂ} :
    let z := (3 * ζ / 2) ^ (2 / 3 : ℂ)
    besselJ (-(2 / 3)) ζ = 1 / 2 * ((3 : ℂ) ^ (1 / 2 : ℂ) / z) *
      (-(3 : ℂ) ^ (1 / 2 : ℂ) * deriv airyAi (-z) + deriv airyBi (-z)) :=
  besselJ_two_thirds_pair.2

/-- The real substitution $`x = (3\zeta/2)^{2/3}` inverts $`\zeta = (2/3) x^{3/2}` for
$`\zeta \ge 0`: either $`x = \zeta = 0`, or $`x > 0` and {lean}`ζ = Real.airyZeta x`. -/
private theorem real_airyZeta_inverse {ζ x : ℝ} (hζ : 0 ≤ ζ)
    (hx : x = (3 * ζ / 2) ^ (2 / 3 : ℝ)) :
    (x = 0 ∧ ζ = 0) ∨ (0 < x ∧ ζ = Real.airyZeta x) := by
  rcases hζ.eq_or_lt with rfl | hζ
  · left
    simp [hx]
  refine Or.inr ⟨hx ▸ Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  exact hx ▸ (Real.airyZeta_rpow_two_thirds hζ.le).symm

/-- Solve both orders of the inverse I system together. -/
private theorem besselI_one_third_pair {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    (Real.besselI (1 / 3) ζ = 1 / 2 * √(3 / x) * (-√3 * Real.airyAi x + Real.airyBi x)) ∧
      (Real.besselI (-(1 / 3)) ζ = 1 / 2 * √(3 / x) * (√3 * Real.airyAi x + Real.airyBi x)) := by
  dsimp only
  generalize hx : (3 * ζ / 2) ^ (2 / 3 : ℝ) = x
  rcases real_airyZeta_inverse hζ hx.symm with ⟨rfl, rfl⟩ | ⟨hx0, rfl⟩
  · simp [Real.besselI_zero]
  rw [Real.airyAi_eq_besselI hx0, Real.airyBi_eq_besselI hx0, Real.sqrt_div (by norm_num),
    Real.sqrt_div hx0.le]
  have hb := Real.sq_sqrt zero_le_three
  constructor
  · field_simp
    linear_combination (Real.besselI (-(1 / 3)) (Real.airyZeta x) -
        Real.besselI (1 / 3) (Real.airyZeta x)) * hb
  · field_simp
    linear_combination (Real.besselI (1 / 3) (Real.airyZeta x) -
        Real.besselI (-(1 / 3)) (Real.airyZeta x)) * hb

/-- *DLMF 9.6.13*:
$`I_{1/3}(\zeta) = \tfrac{1}{2} \sqrt{3/x}\, (-\sqrt{3} \operatorname{Ai}(x) + \operatorname{Bi}(x))`
with $`x = (3\zeta/2)^{2/3}`, for real $`\zeta \ge 0`. -/
theorem _root_.Real.besselI_one_third_eq_airy {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    Real.besselI (1 / 3) ζ = 1 / 2 * √(3 / x) * (-√3 * Real.airyAi x + Real.airyBi x) :=
  (besselI_one_third_pair hζ).1

/-- *DLMF 9.6.13*:
$`I_{-1/3}(\zeta) = \tfrac{1}{2} \sqrt{3/x}\, (\sqrt{3} \operatorname{Ai}(x) + \operatorname{Bi}(x))`
with $`x = (3\zeta/2)^{2/3}`, for real $`\zeta \ge 0`. -/
theorem _root_.Real.besselI_neg_one_third_eq_airy {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    Real.besselI (-(1 / 3)) ζ = 1 / 2 * √(3 / x) * (√3 * Real.airyAi x + Real.airyBi x) :=
  (besselI_one_third_pair hζ).2

/-- Solve both orders of the inverse I system together. -/
private theorem besselI_two_thirds_pair {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    (Real.besselI (2 / 3) ζ =
      1 / 2 * (√3 / x) * (√3 * deriv Real.airyAi x + deriv Real.airyBi x)) ∧
      (Real.besselI (-(2 / 3)) ζ =
      1 / 2 * (√3 / x) * (-√3 * deriv Real.airyAi x + deriv Real.airyBi x)) := by
  dsimp only
  generalize hx : (3 * ζ / 2) ^ (2 / 3 : ℝ) = x
  rcases real_airyZeta_inverse hζ hx.symm with ⟨rfl, rfl⟩ | ⟨hx0, rfl⟩
  · simp [Real.besselI_zero]
  rw [Real.deriv_airyAi_eq_besselI hx0, Real.deriv_airyBi_eq_besselI hx0]
  have hb := Real.sq_sqrt zero_le_three
  constructor
  · field_simp
    linear_combination (Real.besselI (-(2 / 3)) (Real.airyZeta x) -
        Real.besselI (2 / 3) (Real.airyZeta x)) * hb
  · field_simp
    linear_combination (Real.besselI (2 / 3) (Real.airyZeta x) -
        Real.besselI (-(2 / 3)) (Real.airyZeta x)) * hb

/-- *DLMF 9.6.14*:
$`I_{2/3}(\zeta) = \tfrac{1}{2} (\sqrt{3}/x) (\sqrt{3} \operatorname{Ai}'(x) + \operatorname{Bi}'(x))`
with $`x = (3\zeta/2)^{2/3}`, for real $`\zeta \ge 0`. -/
theorem _root_.Real.besselI_two_thirds_eq_airy {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    Real.besselI (2 / 3) ζ =
      1 / 2 * (√3 / x) * (√3 * deriv Real.airyAi x + deriv Real.airyBi x) :=
  (besselI_two_thirds_pair hζ).1

/-- *DLMF 9.6.14*:
$`I_{-2/3}(\zeta) = \tfrac{1}{2} (\sqrt{3}/x) (-\sqrt{3} \operatorname{Ai}'(x) + \operatorname{Bi}'(x))`
with $`x = (3\zeta/2)^{2/3}`, for real $`\zeta \ge 0`. -/
theorem _root_.Real.besselI_neg_two_thirds_eq_airy {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let x := (3 * ζ / 2) ^ (2 / 3 : ℝ)
    Real.besselI (-(2 / 3)) ζ =
      1 / 2 * (√3 / x) * (-√3 * deriv Real.airyAi x + deriv Real.airyBi x) :=
  (besselI_two_thirds_pair hζ).2

end TauCeti
