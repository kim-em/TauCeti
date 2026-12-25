/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrally positive stable law with Laplace exponent $`\lambda^{\alpha}`

For $`1 < \alpha \le 2`, the spectrally positive $`\alpha`-stable law with Laplace exponent
$`\psi(\lambda) = \lambda^{\alpha}`, that is $`\log E e^{-\lambda X} = \lambda^{\alpha}` for
$`\lambda \ge 0`, is Nolan's $`S_0(\alpha, 1, s_{\alpha}, m_{\alpha})` with
$`s_{\alpha} = (-\cos (\pi \alpha / 2))^{1 / \alpha}`
({forward (full := TauCeti.Probability.stableScale)}`stableScale`) and
$`m_{\alpha} = s_{\alpha} \tan(\pi \alpha / 2)`
({forward (full := TauCeti.Probability.stableLocation)}`stableLocation`); its $`S_1` location is
$`0`. This file proves the law-level statements: the Laplace exponent, the characteristic function
$`E e^{itX} = \exp((-it)^{\alpha})` for $`t \ge 0`, and the value of the density at the origin,

$`p_1(0) = \Gamma(1 + 1/\alpha) \sin (\pi / \alpha) / \pi = 1 / (\alpha \Gamma(1 - 1/\alpha))`,

computed from Fourier inversion with the stretched-exponential integral at a complex rate. The
density $`p_t(y) = t^{-1/\alpha} p_1(t^{-1/\alpha} y)`
({forward (full := TauCeti.Probability.stableDensity)}`stableDensity`) is the scaled density of the
law at time $`t` of a spectrally positive $`\alpha`-stable Lévy process.

For $`\alpha = 2`, $`s_2 = 1`, $`m_2 = 0`, the law is the centred normal law of variance $`2`, and
$`p_1(0) = 1 / (2 \sqrt{\pi})`. The definitions are meant for $`1 < \alpha \le 2`; outside this
range they carry no meaning ({name}`Real.toNNReal` clips a negative power to $`0`).

## Main definitions

* {forward}`TauCeti.Probability.stableScale`, {forward}`TauCeti.Probability.stableLocation`:
  $`s_{\alpha}` and $`m_{\alpha}`.
* {forward}`TauCeti.Probability.stableDensity`: $`p_t(y) = t^{-1/\alpha} p_1(t^{-1/\alpha} y)`.

## Main results

* {forward}`TauCeti.Probability.stableS1Location_stableScale_stableLocation`: the $`S_1` location is
  $`0`.
* {forward}`TauCeti.Probability.cgf_id_stableMeasure_stableScale`:
  $`\log E e^{-\lambda X} = \lambda^{\alpha}` for $`\lambda \ge 0`.
* {forward}`TauCeti.Probability.charFun_stableMeasure_stableScale`:
  $`E e^{itX} = \exp((-it)^{\alpha})` for $`t \ge 0`, written $`\exp(t^{\alpha} e^{-i\pi\alpha/2})`.
* {forward}`TauCeti.Probability.stablePDFReal_stableScale_stableLocation_zero`:
  $`p_1(0) = \Gamma(1 + 1/\alpha) \sin (\pi / \alpha) / \pi`.
* {forward}`TauCeti.Probability.stableDensity_one_zero`:
  $`p_1(0) = 1 / (\alpha \Gamma(1 - 1/\alpha))`.

## References

* I. Kortchemski, A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees, in _Séminaire de Probabilités XLV_, Lecture Notes in Math. 2078,
  Springer, 2013, pp. 537–558, (6)–(7), p. 546.
* T. Duquesne and J.-F. Le Gall, _Random trees, Lévy processes and spatial branching processes_,
  Astérisque 281, Société Mathématique de France, 2002, §1.1, p. 19.
* J. P. Nolan, _Univariate Stable Distributions: Models for Heavy Tailed Data_, Springer, 2020,
  chapter 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal Real

namespace TauCeti.Probability

variable {α : ℝ}

/-- The $`S_0` scale $`s_{\alpha} = (-\cos (\pi \alpha / 2))^{1 / \alpha}` of the spectrally
positive {lean}`α`-stable law with Laplace exponent $`\lambda^{\alpha}`. It is meant for
$`1 < \alpha \le 2`, where the base is positive. -/
def stableScale (α : ℝ) : ℝ≥0 :=
  Real.toNNReal ((-Real.cos (π * α / 2)) ^ (1 / α))

/-- The $`S_0` location $`m_{\alpha} = s_{\alpha} \tan(\pi \alpha / 2)` of the spectrally positive
{lean}`α`-stable law with Laplace exponent $`\lambda^{\alpha}`; its $`S_1` location is $`0`. -/
def stableLocation (α : ℝ) : ℝ :=
  stableScale α * Real.tan (π * α / 2)

/-- The density $`p_t(y) = t^{-1/\alpha} p_1(t^{-1/\alpha} y)` at time {lean}`t`, where $`p_1` is
the density $`\operatorname{stablePDFReal}(\alpha, 1, s_{\alpha}, m_{\alpha})` of the spectrally
positive {lean}`α`-stable law with Laplace exponent $`\lambda^{\alpha}`. -/
def stableDensity (α t y : ℝ) : ℝ :=
  t ^ (-1 / α) * stablePDFReal α 1 (stableScale α) (stableLocation α) (t ^ (-1 / α) * y)

theorem stableScale_def (α : ℝ) :
    stableScale α = Real.toNNReal ((-Real.cos (π * α / 2)) ^ (1 / α)) := by
  rw [stableScale]

theorem stableLocation_def (α : ℝ) : stableLocation α = stableScale α * Real.tan (π * α / 2) := by
  rw [stableLocation]

theorem stableDensity_def (α t y : ℝ) : stableDensity α t y =
    t ^ (-1 / α) * stablePDFReal α 1 (stableScale α) (stableLocation α) (t ^ (-1 / α) * y) := by
  rw [stableDensity]

/-- At time $`1` the density is the $`S_0` density
$`\operatorname{stablePDFReal}(\alpha, 1, s_{\alpha}, m_{\alpha})`. -/
@[simp]
theorem stableDensity_one (α y : ℝ) :
    stableDensity α 1 y = stablePDFReal α 1 (stableScale α) (stableLocation α) y := by
  rw [stableDensity_def, Real.one_rpow, one_mul, one_mul]

/-- For $`1 < \alpha \le 2`, $`\pi \alpha / 2 \in (\pi/2, \pi]`, so $`-\cos(\pi(\alpha) / 2) > 0`.
-/
private theorem neg_cos_pos (hα : α ∈ Ioc 1 2) : 0 < -Real.cos (π * α / 2) := by
  have := Real.pi_pos
  refine neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_) <;> nlinarith [hα.1, hα.2]

/-- For $`1 < \alpha \le 2`, $`s_{\alpha} = (-\cos (\pi \alpha / 2))^{1 / \alpha}`. -/
theorem coe_stableScale (hα : α ∈ Ioc 1 2) :
    (stableScale α : ℝ) = (-Real.cos (π * α / 2)) ^ (1 / α) := by
  rw [stableScale_def, Real.coe_toNNReal _ (Real.rpow_nonneg (neg_cos_pos hα).le _)]

/-- For $`1 < \alpha \le 2` the scale $`s_{\alpha}` is positive, as a real number. -/
theorem coe_stableScale_pos (hα : α ∈ Ioc 1 2) : 0 < (stableScale α : ℝ) := by
  rw [coe_stableScale hα]
  exact Real.rpow_pos_of_pos (neg_cos_pos hα) _

/-- For $`1 < \alpha \le 2` the scale $`s_{\alpha}` is positive. -/
theorem stableScale_pos (hα : α ∈ Ioc 1 2) : 0 < stableScale α :=
  NNReal.coe_pos.mp (coe_stableScale_pos hα)

/-- For $`1 < \alpha \le 2`, $`s_{\alpha}^{\alpha} = -\cos(\pi(\alpha) / 2)`. -/
theorem stableScale_rpow (hα : α ∈ Ioc 1 2) :
    (stableScale α : ℝ) ^ α = -Real.cos (π * α / 2) := by
  rw [coe_stableScale hα, one_div, Real.rpow_inv_rpow (neg_cos_pos hα).le (by linarith [hα.1])]

/-- The Gaussian case: $`s_2 = 1`. -/
@[simp]
theorem stableScale_two : stableScale 2 = 1 := by
  simp [stableScale_def]

/-- The Gaussian case: $`m_2 = 0`. -/
@[simp]
theorem stableLocation_two : stableLocation 2 = 0 := by
  rw [stableLocation_def, show π * 2 / 2 = π by ring, Real.tan_pi, mul_zero]

/-- The $`S_1` location of $`S_0(\alpha, 1, s_{\alpha}, m_{\alpha})` is $`0`, for every {lean}`α`.
-/
@[simp]
theorem stableS1Location_stableScale_stableLocation (α : ℝ) :
    stableS1Location α 1 (stableScale α) (stableLocation α) = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · have h0 : stableScale 1 = 0 := by simp [stableScale_def]
    rw [h0, stableS1Location_zero_scale, stableLocation_def, h0, NNReal.coe_zero, zero_mul]
  · rw [stableS1Location_of_ne_one hα, stableLocation_def, one_mul, sub_self]

/-- *The Laplace exponent.* For $`1 < \alpha \le 2` and $`\lambda \ge 0`, the law
$`S_0(\alpha, 1, s_{\alpha}, m_{\alpha})` has $`\log E e^{-\lambda X} = \lambda^{\alpha}`. -/
theorem cgf_id_stableMeasure_stableScale (hα : α ∈ Ioc 1 2) {l : ℝ} (hl : 0 ≤ l) :
    cgf id (stableMeasure α 1 (stableScale α) (stableLocation α)) (-l) = l ^ α := by
  have hcos : Real.cos (π * α / 2) ≠ 0 := by linarith [neg_cos_pos hα]
  rw [cgf_id_stableMeasure_of_ne_one ⟨by linarith [hα.1], hα.2⟩ (by linarith [hα.1]) abs_one _ _
    (by linarith), stableS1Location_stableScale_stableLocation, abs_neg, abs_of_nonneg hl,
    Real.mul_rpow (stableScale α).coe_nonneg hl, stableScale_rpow hα]
  field_simp
  ring

/-- *The characteristic function.* For $`1 < \alpha \le 2` and $`t \ge 0`, the law
$`S_0(\alpha, 1, s_{\alpha}, m_{\alpha})` has
$`E e^{itX} = \exp(t^{\alpha} e^{-i\pi\alpha/2}) = \exp((-it)^{\alpha})`. -/
theorem charFun_stableMeasure_stableScale (hα : α ∈ Ioc 1 2) {t : ℝ} (ht : 0 ≤ t) :
    charFun (stableMeasure α 1 (stableScale α) (stableLocation α)) t =
      cexp ((t ^ α : ℝ) * cexp (-((π * α / 2 : ℝ) * I))) := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  rw [charFun_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp)]
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow hα0]
  have hst : 0 < (stableScale α : ℝ) * t := mul_pos (coe_stableScale_pos hα) ht
  have hcos : Real.cos (π * α / 2) ≠ 0 := by linarith [neg_cos_pos hα]
  have hpow : |(stableScale α : ℝ) * t| ^ α = -Real.cos (π * α / 2) * t ^ α := by
    rw [abs_of_pos hst, Real.mul_rpow (stableScale α).coe_nonneg ht.le, stableScale_rpow hα]
  have he : cexp (-((π * α / 2 : ℝ) * I)) =
      (Real.cos (π * α / 2) : ℂ) - (Real.sin (π * α / 2) : ℂ) * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [stableCharacteristicExponent_of_ne_one_of_ne_zero (by linarith [hα.1]) 1 hst.ne',
    Real.sign_of_pos hst, hpow,
    stableLocation_def, he, Real.tan_eq_sin_div_cos]
  congr 1
  generalize Real.cos (π * α / 2) = c at hcos ⊢
  generalize Real.sin (π * α / 2) = d
  have hc : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos
  push_cast
  field_simp
  ring

/-- For $`1 < \alpha \le 2`, the rate $`b = -e^{-i\pi\alpha/2}` of the characteristic function on
$`t \ge 0` has $`\operatorname{Re} b = -\cos(\pi(\alpha) / 2) > 0`. -/
private theorem re_neg_exp_pos (hα : α ∈ Ioc 1 2) :
    0 < (-cexp (-((π * α / 2 : ℝ) * I))).re := by
  simpa [exp_re] using neg_cos_pos hα

/-- The principal power $`(-e^{-i\pi\alpha/2})^{-1/\alpha} = e^{i(\pi/2 - \pi/\alpha)}`, for
$`1 < \alpha \le 2`. -/
private theorem neg_exp_cpow (hα : α ∈ Ioc 1 2) :
    (-cexp (-((π * α / 2 : ℝ) * I))) ^ (-1 / (α : ℂ)) = cexp ((π / 2 - π / α : ℝ) * I) := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  have hb : -cexp (-((π * α / 2 : ℝ) * I)) = cexp ((π - π * α / 2 : ℝ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, exp_neg]
    ring
  have h1 : -π < (((π - π * α / 2 : ℝ) : ℂ) * I).im := by
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one]
    nlinarith [Real.pi_pos, hα.2]
  have h2 : (((π - π * α / 2 : ℝ) : ℂ) * I).im ≤ π := by
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one]
    nlinarith [Real.pi_pos, hα.1]
  rw [hb, cpow_def_of_ne_zero (exp_ne_zero _), log_exp h1 h2]
  congr 1
  push_cast
  field_simp
  ring

/-- *The density at the origin.* For $`1 < \alpha \le 2`, the density of
$`S_0(\alpha, 1, s_{\alpha}, m_{\alpha})` at $`0` is
$`\Gamma(1 + 1/\alpha) \sin (\pi / \alpha) / \pi`. -/
theorem stablePDFReal_stableScale_stableLocation_zero (hα : α ∈ Ioc 1 2) :
    stablePDFReal α 1 (stableScale α) (stableLocation α) 0 =
      Real.Gamma (1 / α + 1) * Real.sin (π / α) / π := by
  set μ := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hint : Integrable (charFun μ) :=
    integrable_charFun_stableMeasure α 1 (stableScale_pos hα) _
  have hIoi : ∫ t in Ioi (0 : ℝ), charFun μ t =
      cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1) := by
    rw [← neg_exp_cpow hα, ← integral_exp_neg_mul_rpow_Ioi_of_re_pos (by linarith [hα.1])
      (re_neg_exp_pos hα)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [charFun_stableMeasure_stableScale hα ht.le]
    congr 1
    ring
  have hval : (cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1)).re =
      Real.sin (π / α) * Real.Gamma (1 / α + 1) := by
    rw [show (1 / (α : ℂ) + 1) = ((1 / α + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      re_mul_ofReal, exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
  rw [stablePDFReal_def, Measure.charFunDensity_def]
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  -- By evenness of its real part, the integral of the real part of the characteristic function
  -- is twice the real part of its integral over `t > 0`.
  have hre : ∫ t, (charFun μ t).re = (∫ t, charFun μ t).re := integral_re hint
  rw [← hre, integral_re_charFun_eq_two_mul_re_setIntegral_Ioi hint.integrableOn, hIoi, hval]
  field_simp

/-- *$`p_1(0) = 1 / (\alpha \Gamma(1 - 1/\alpha))`.* For $`1 < \alpha \le 2`, the density at time
$`1` of the spectrally positive {lean}`α`-stable law with Laplace exponent $`\lambda^{\alpha}` takes
the value $`1 / (\alpha \Gamma(1 - 1/\alpha))` at the origin; by Euler's reflection formula this is
$`\Gamma(1 + 1/\alpha) \sin (\pi / \alpha) / \pi`
({name}`stablePDFReal_stableScale_stableLocation_zero`). -/
theorem stableDensity_one_zero (hα : α ∈ Ioc 1 2) :
    stableDensity α 1 0 = 1 / (α * Real.Gamma (1 - 1 / α)) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hsin : 0 < Real.sin (π / α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith [hα.1]))
  have hG : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hα.1)
  have hrefl : Real.Gamma (1 / α) * Real.Gamma (1 - 1 / α) = π / Real.sin (π / α) := by
    rw [Real.Gamma_mul_Gamma_one_sub, mul_one_div]
  rw [stableDensity_one, stablePDFReal_stableScale_stableLocation_zero hα,
    Real.Gamma_add_one (one_div_ne_zero hα0.ne'), eq_div_iff (by positivity)]
  field_simp at hrefl ⊢
  linear_combination hrefl

end TauCeti.Probability
