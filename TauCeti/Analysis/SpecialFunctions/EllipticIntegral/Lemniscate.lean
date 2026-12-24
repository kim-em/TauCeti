/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ImaginaryModulus
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The lemniscate constant

This file defines Gauss's lemniscate constant
$`\varpi = 2 \int_0^1 (1 - t^4)^{-1/2} \, dt \approx 2.62206`, half the arc length of the lemniscate
of Bernoulli $`(x^2 + y^2)^2 = x^2 - y^2`, and evaluates it by Euler's beta function, by the Gamma
function, by the complete elliptic integral of the first kind at the modulus $`1/\sqrt{2}`, and by
the arithmetic-geometric mean.

The substitution $`u = t^4` turns the defining integral into the beta integral
$`\mathrm{B}(1/4, 1/2) / 4`, so $`\varpi = \mathrm{B}(1/4, 1/2) / 2`. The reflection formula
$`\Gamma(1/4) \Gamma(3/4) = \pi / \sin (\pi / 4) = \pi \sqrt{2}` and $`\Gamma(1/2) = \sqrt{\pi}`
then give the classical closed form $`\varpi = \Gamma(1/4)^2 / (2 \sqrt{2\pi})`.

The substitution $`t = \sin \theta` turns the defining integral into
$`\int_0^{\pi/2} (1 + \sin^2 \theta)^{-1/2} \, d\theta`, and the imaginary-modulus transformation
identifies this with $`K(1/\sqrt{2}) / \sqrt{2}`, so $`\varpi = \sqrt{2} K(1/\sqrt{2})`. Together
with the Gamma evaluation this gives $`K(1/\sqrt{2}) = \Gamma(1/4)^2 / (4 \sqrt{\pi})`, and together
with Gauss's theorem $`K(k) = \pi / (2 M(1, \sqrt{1 - k^2}))` it gives *Gauss's identity*
$`\varpi = \pi / M(1, \sqrt{2})`, where {forward_lean}`M = NNReal.agm`.

## Main definitions

* {forward}`TauCeti.Real.lemniscateConstant` — the lemniscate constant
  $`\varpi = 2 \int_0^1 (1 - t^4)^{-1/2} \, dt`.

## Main results

* {forward}`TauCeti.Real.lemniscateConstant_def` — the defining equation of $`\varpi` as an
  integral;
* {forward}`TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow` — the defining integrand is
  interval integrable on $`[0, 1]`, so the integral is a genuine (improper) integral and not a junk
  value;
* {forward}`TauCeti.Real.lemniscateConstant_eq_beta` — $`\varpi = \mathrm{B}(1/4, 1/2) / 2`;
* {forward}`TauCeti.Real.lemniscateConstant_pos` — $`0 < \varpi`;
* {forward}`TauCeti.Real.lemniscateConstant_eq_Gamma` — $`\varpi = \Gamma(1/4)^2 / (2 \sqrt{2\pi})`;
* {forward}`TauCeti.Real.lemniscateConstant_eq_sqrt_two_mul_legendreK` —
  $`\varpi = \sqrt{2} K(1/\sqrt{2})`;
* {forward}`TauCeti.Real.legendreK_one_div_sqrt_two` —
  $`K(1/\sqrt{2}) = \Gamma(1/4)^2 / (4 \sqrt{\pi})`;
* {forward}`TauCeti.Real.lemniscateConstant_eq_pi_div_agm` — Gauss's identity
  $`\varpi = \pi / M(1, \sqrt{2})`.

## References

* J. M. Borwein and P. B. Borwein, _Pi and the AGM_, Wiley, 1987, Chapter 1.
* NIST _Digital Library of Mathematical Functions_, §19.20(i), {url}`https://dlmf.nist.gov/19.20`.
* J. Todd, The lemniscate constants, _Comm. ACM_ 18 (1975), 14–19.
-/

public section

open ProbabilityTheory Real MeasureTheory Set

namespace TauCeti.Real

/-- Gauss's lemniscate constant $`\varpi = 2 \int_0^1 (1 - t^4)^{-1/2} \, dt`. -/
noncomputable def lemniscateConstant : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ)

/-- The defining equation $`\varpi = 2 \int_0^1 (1 - t^4)^{-1/2} \, dt` of the lemniscate constant.
-/
theorem lemniscateConstant_def :
    lemniscateConstant = 2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := (rfl)

/-- The integrand $`(1 - t^4)^{-1/2}` is the case $`p = 4`, $`b = 1/2` of the integrand
$`(1 - t^p)^{b - 1}` of the power-substituted beta integral. -/
private lemma one_sub_pow_four_rpow_eq (t : ℝ) :
    (1 - t ^ 4) ^ (-1 / 2 : ℝ) = (1 - t ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
  norm_num

/-- The integrand $`(1 - t^4)^{-1/2}` defining the lemniscate constant is interval integrable on
$`[0, 1]`, despite its singularity at $`t = 1`. -/
theorem intervalIntegrable_one_sub_pow_four_rpow :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 4) ^ (-1 / 2 : ℝ)) MeasureTheory.volume 0 1 := by
  simp_rw [one_sub_pow_four_rpow_eq]
  exact intervalIntegrable_one_sub_rpow_rpow (by norm_num) (by norm_num)

/-- The lemniscate constant is half the beta value $`\mathrm{B}(1/4, 1/2)`. -/
theorem lemniscateConstant_eq_beta : lemniscateConstant = beta (1 / 4) (1 / 2) / 2 := by
  rw [lemniscateConstant_def]
  simp_rw [one_sub_pow_four_rpow_eq]
  rw [integral_one_sub_rpow_rpow (by norm_num) (by norm_num)]
  norm_num
  ring

/-- The lemniscate constant is positive. -/
theorem lemniscateConstant_pos : 0 < lemniscateConstant := by
  rw [lemniscateConstant_eq_beta]
  exact half_pos (beta_pos (by norm_num) (by norm_num))

/-- *The Gamma evaluation of the lemniscate constant*: $`\varpi = \Gamma(1/4)^2 / (2 \sqrt{2\pi})`.
-/
theorem lemniscateConstant_eq_Gamma :
    lemniscateConstant = Gamma (1 / 4) ^ 2 / (2 * √(2 * π)) := by
  -- Euler's reflection formula at `1/4` gives `Γ(1/4) Γ(3/4) = π √2`.
  have hrefl : Gamma (1 / 4) * Gamma (3 / 4) = π * √2 := by
    have h := Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show π * (1 / 4) = π / 4 by ring, sin_pi_div_four,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
    rw [h]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hΓ : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
  have h34 : Gamma (3 / 4) = π * √2 / Gamma (1 / 4) := by
    rw [eq_div_iff hΓ.ne', mul_comm, hrefl]
  rw [lemniscateConstant_eq_beta, beta, Gamma_one_half_eq,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, h34, Real.sqrt_mul zero_le_two]
  field_simp
  exact Real.sq_sqrt pi_pos.le

/-- The substitution $`t = \sin \theta`:
$`\int_0^1 (1 - t^4)^{-1/2} \, dt = \int_0^{\pi/2} (1 + \sin^2 \theta)^{-1/2} \, d\theta`. -/
private lemma integral_one_sub_pow_four_rpow_eq_integral_sin :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) =
      ∫ θ in (0 : ℝ)..π / 2, (1 + sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [integral_comp_sin_eq_integral_rpow (abs_zero.trans_le pi_div_two_pos.le)
    (le_of_eq (abs_of_pos pi_div_two_pos)) (fun t ↦ (1 + t ^ 2) ^ (-1 / 2 : ℝ)),
    sin_zero, sin_pi_div_two]
  simp only [smul_eq_mul]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_lt zero_lt_one] at ht
  have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff₀ ht.1.le).mpr ht.2.le
  have hfac : 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) := by ring
  rw [hfac, mul_rpow (sub_nonneg.mpr ht2) (by positivity)]

/-- The square of the modulus $`1/\sqrt{2}`. -/
private lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  simp

/-- The lemniscate constant is $`\sqrt{2}` times the complete elliptic integral of the first kind at
the modulus $`1/\sqrt{2}`: $`\varpi = \sqrt{2} K(1/\sqrt{2})`. -/
theorem lemniscateConstant_eq_sqrt_two_mul_legendreK :
    lemniscateConstant = √2 * legendreK (1 / √2) := by
  have hrefl : ∫ θ in (0 : ℝ)..π / 2, (1 + sin θ ^ 2) ^ (-1 / 2 : ℝ) =
      (√2)⁻¹ * legendreK (1 / √2) := by
    simpa [div_eq_inv_mul, one_add_one_eq_two] using
      integral_one_add_mul_sin_sq_rpow_neg_half_eq_legendreK_div_sqrt 1
  rw [lemniscateConstant_def, integral_one_sub_pow_four_rpow_eq_integral_sin, hrefl, ← mul_assoc,
    ← div_eq_mul_inv, div_sqrt]

/-- *The Gamma evaluation of the complete elliptic integral of the first kind at the modulus
$`1/\sqrt{2}`*: $`K(1/\sqrt{2}) = \Gamma(1/4)^2 / (4 \sqrt{\pi})`. -/
theorem legendreK_one_div_sqrt_two : legendreK (1 / √2) = Gamma (1 / 4) ^ 2 / (4 * √π) := by
  have h2 : 0 < √2 := by positivity
  apply mul_left_cancel₀ h2.ne'
  rw [← lemniscateConstant_eq_sqrt_two_mul_legendreK, lemniscateConstant_eq_Gamma,
    sqrt_mul zero_le_two]
  field_simp
  rw [sq_sqrt zero_le_two]
  ring

/-- *Gauss's identity*: the lemniscate constant is $`\varpi = \pi / M(1, \sqrt{2})`, where $`M` is
the arithmetic-geometric mean {name}`NNReal.agm`. -/
theorem lemniscateConstant_eq_pi_div_agm :
    lemniscateConstant = π / NNReal.agm 1 (NNReal.sqrt 2) := by
  have h2 : 0 < √2 := by positivity
  set s : NNReal := (√(1 - (1 / √2) ^ 2)).toNNReal with hs_def
  have hs : (s : ℝ) = (√2)⁻¹ := by
    rw [hs_def, coe_toNNReal _ (sqrt_nonneg _), one_div_sqrt_two_sq,
      show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, sqrt_inv]
  have h1 : s * NNReal.sqrt 2 = 1 := by
    ext
    simp [hs, h2.ne']
  -- homogeneity of the AGM: `M(1, 1/√2) = M(√2, 1) / √2`
  have hagm : NNReal.agm 1 s = s * NNReal.agm 1 (NNReal.sqrt 2) := by
    calc NNReal.agm 1 s = NNReal.agm (s * NNReal.sqrt 2) (s * 1) := by rw [h1, mul_one]
      _ = s * NNReal.agm (NNReal.sqrt 2) 1 := NNReal.agm_mul_distrib
      _ = s * NNReal.agm 1 (NNReal.sqrt 2) := by rw [NNReal.agm_comm]
  have hM : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr two_pos))
  rw [lemniscateConstant_eq_sqrt_two_mul_legendreK,
    legendreK_eq_pi_div_two_mul_agm (by rw [one_div_sqrt_two_sq]; norm_num),
    ← hs_def, hagm, NNReal.coe_mul, hs]
  field_simp
  exact sq_sqrt zero_le_two

end TauCeti.Real
