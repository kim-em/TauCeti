/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Edge integrals of functions with Mellin cutoff decay

The Mellin transform $`\mathcal{M}\chi_\varepsilon` of a smoothed cutoff of a $`C^1` bump decays
like $`|s|^{-1} (1 + \varepsilon|s|)^{-1}` on vertical strips to the right of $`0`, uniformly in
$`0 < \varepsilon \le 1`
({name (scope := "TauCeti.Analysis.MellinTransform.SmoothCutoff")}`TauCeti.exists_norm_mellin_smoothCutoff_le`).
Multiplying it by a function bounded by $`M` and by $`x^s` gives a function $`f` with
$`\|f s\| \le K x^{\operatorname{Re} s} / (|s| (1 + \varepsilon|s|))`, $`K = CM`: this is the
integrand of the inverse Mellin integral of a smoothed sum, after its line of integration has been
moved into a region where the Dirichlet series is bounded. The three edges of the U-shaped contour
of
{name (scope := "TauCeti.Analysis.Contour.Residue.Rectangle")}`TauCeti.Contour.integral_vertical_eq_uShaped_symm_add_two_pi_mul_sum_residue`
are then estimated as follows, for $`\varepsilon > 0` and $`T > 0`:

* the two tails $`|t| > T` of the vertical line $`\operatorname{Re} s = \sigma` contribute at most
  $`2K / (\varepsilon T)` when $`\|f(\sigma + it)\| \le K / (|s| (1 + \varepsilon|s|))`;
* the left edge $`\operatorname{Re} s = \sigma > 0`, $`|t| \le T`, contributes at most
  $`4K \log(1 + T/\sigma)` when $`\|f(\sigma + it)\| \le K / |s|`: the decay $`|s|^{-1}` alone gives
  the logarithm, without the factor $`\varepsilon^{-1}`;
* a horizontal edge $`\operatorname{Im} s = T \ne 0`,
  $`\sigma_1 \le \operatorname{Re} s \le \sigma_2`, contributes at most
  $`(\sigma_2 - \sigma_1) K x^{\sigma_2} / (\varepsilon T^2)` for $`x \ge 1` when
  $`\|f(\sigma + iT)\| \le K x^\sigma / (|s| (1 + \varepsilon|s|))`.

## Main results

* {forward}`TauCeti.norm_integral_vertical_tail_le`: the tails of a vertical line.
* {forward}`TauCeti.norm_intervalIntegral_vertical_le`: a symmetric segment of a vertical line.
* {forward}`TauCeti.norm_intervalIntegral_horizontal_le`: a horizontal segment.

## References

* A. Kontorovich, T. Tao et al., _PrimeNumberTheoremAnd_ blueprint, §4.6 (the bounds of the
  integrals $`I_1`–$`I_9` in the proof of the medium-strength prime number theorem),
  {url}`https://github.com/AlexKontorovich/PrimeNumberTheoremAnd`. The formalization in the Tau Ceti
  fork {url}`https://github.com/TauCetiProject/PrimeNumberTheoremAnd`, file
  [PrimeNumberTheoremAnd/MediumPNT.lean](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/df0ccba/PrimeNumberTheoremAnd/MediumPNT.lean)
  at revision [df0ccba](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/commit/df0ccba)
  (I1Bound, I2GenBound, I3GenBound, I5Bound), proves these bounds for the integrand
  $`-\zeta'/\zeta(s)\, \mathcal{M}\chi_\varepsilon(s)\, X^s`; the statements here isolate the
  estimates of the edge integrals from the bounds on the integrand.
-/

public section

open Set MeasureTheory Complex
open scoped Interval

namespace TauCeti

/-- The imaginary part of $`\sigma + tI` is at most its norm. -/
private lemma abs_le_norm_ofReal_add_mul_I (σ t : ℝ) : |t| ≤ ‖(σ : ℂ) + t * I‖ := by
  simpa using abs_im_le_norm ((σ : ℂ) + t * I)

/-- If $`|t| \le \|z\|` and $`\varepsilon \ge 0` then
$`\varepsilon t^2 \le \|z\| (1 + \varepsilon\|z\|)`. -/
private lemma mul_sq_le_norm_mul_one_add {ε t : ℝ} {z : ℂ} (hε : 0 ≤ ε) (ht : |t| ≤ ‖z‖) :
    ε * t ^ 2 ≤ ‖z‖ * (1 + ε * ‖z‖) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht 2) hε
  rw [sq_abs] at h
  nlinarith [norm_nonneg z]

/-- *The tails of a vertical line.* If $`\varepsilon > 0`, $`T > 0` and
$`\|f(\sigma + it)\| \le K / (|s| (1 + \varepsilon|s|))` at $`s = \sigma + it` for $`|t| > T`, then
the integral of $`t \mapsto f(\sigma + it)` over $`|t| > T` has norm at most
$`2K / (\varepsilon T)`. -/
theorem norm_integral_vertical_tail_le {f : ℂ → ℂ} {σ K ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hf : ∀ t : ℝ, T < |t| →
      ‖f (σ + t * I)‖ ≤ K / (‖(σ : ℂ) + t * I‖ * (1 + ε * ‖(σ : ℂ) + t * I‖))) :
    ‖∫ t in {t : ℝ | T < |t|}, f (σ + t * I)‖ ≤ 2 * K / (ε * T) := by
  have hS : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hden {t : ℝ} (ht : T < |t|) : 0 < ε * t ^ 2 := by
    have : t ≠ 0 := abs_pos.mp (hT.trans ht)
    positivity
  have hK : 0 ≤ K := by
    have ht : T < |T + 1| := by rw [abs_of_pos (by linarith)]; linarith
    have hd := (hden ht).trans_le
      (mul_sq_le_norm_mul_one_add hε.le (abs_le_norm_ofReal_add_mul_I σ (T + 1)))
    simpa using (le_div_iff₀ hd).1 ((norm_nonneg _).trans (hf _ ht))
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) {t : ℝ | T < |t|} :=
    Integrable.of_integral_ne_zero <| by
      rw [integral_lt_abs_inv_sq hT.le]
      exact div_ne_zero two_ne_zero hT.ne'
  calc ‖∫ t in {t : ℝ | T < |t|}, f (σ + t * I)‖
      ≤ ∫ t in {t : ℝ | T < |t|}, K / ε * (t ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le (hint.const_mul _)
          (ae_restrict_of_forall_mem hS fun t (ht : T < |t|) ↦ (hf t ht).trans ?_)
        refine (div_le_div_of_nonneg_left hK (hden ht)
          (mul_sq_le_norm_mul_one_add hε.le (abs_le_norm_ofReal_add_mul_I σ t))).trans_eq ?_
        ring
    _ = 2 * K / (ε * T) := by
        rw [integral_const_mul, integral_lt_abs_inv_sq hT.le]
        field_simp

/-- *A symmetric segment of a vertical line.* If $`\sigma > 0`, $`T \ge 0` and
$`\|f(\sigma + it)\| \le K / |\sigma + it|` for $`|t| \le T`, then the integral of
$`t \mapsto f(\sigma + it)` over $`[-T, T]` has norm at most $`4K \log(1 + T/\sigma)`. -/
theorem norm_intervalIntegral_vertical_le {f : ℂ → ℂ} {σ K T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc (-T) T, ‖f (σ + t * I)‖ ≤ K / ‖(σ : ℂ) + t * I‖) :
    ‖∫ t in (-T)..T, f (σ + t * I)‖ ≤ 4 * K * Real.log (1 + T / σ) := by
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hf 0 ⟨by linarith, hT⟩)
    have h0 : ‖(σ : ℂ) + ((0 : ℝ) : ℂ) * I‖ = σ := by simp [abs_of_pos hσ]
    rw [h0] at h
    simpa using (le_div_iff₀ hσ).1 h
  have hc : Continuous fun t : ℝ ↦ (σ + |t|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun t ↦
      (add_pos_of_pos_of_nonneg hσ (abs_nonneg t)).ne'
  calc ‖∫ t in (-T)..T, f (σ + t * I)‖ ≤ ∫ t in (-T)..T, 2 * K * (σ + |t|)⁻¹ := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Filter.Eventually.of_forall fun t ht ↦ (hf t (Ioc_subset_Icc_self ht)).trans ?_)
          ((hc.const_mul _).intervalIntegrable _ _)
        have hre : σ ≤ ‖(σ : ℂ) + t * I‖ := by
          simpa [abs_of_pos hσ] using abs_re_le_norm ((σ : ℂ) + t * I)
        have hpos : 0 < (σ + |t|) / 2 := by positivity
        refine (div_le_div_of_nonneg_left hK hpos
          (by linarith [abs_le_norm_ofReal_add_mul_I σ t])).trans_eq ?_
        field_simp
    _ = 4 * K * Real.log (1 + T / σ) := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_add_abs (notMem_uIcc_of_lt hσ (by linarith)) hT]
        ring

/-- *A horizontal segment.* If $`\sigma_1 \le \sigma_2`, $`T \ne 0`, $`\varepsilon > 0`, $`x \ge 1`
and $`\|f(\sigma + iT)\| \le K x^\sigma / (|s| (1 + \varepsilon|s|))` at $`s = \sigma + iT` for
$`\sigma_1 \le \sigma \le \sigma_2`, then the integral of $`\sigma \mapsto f(\sigma + iT)` over
$`[\sigma_1, \sigma_2]` has norm at most
$`(\sigma_2 - \sigma_1) K x^{\sigma_2} / (\varepsilon T^2)`. -/
theorem norm_intervalIntegral_horizontal_le {f : ℂ → ℂ} {σ₁ σ₂ T K ε x : ℝ} (hσ : σ₁ ≤ σ₂)
    (hT : T ≠ 0) (hε : 0 < ε) (hx : 1 ≤ x)
    (hf : ∀ σ ∈ Icc σ₁ σ₂, ‖f (σ + T * I)‖ ≤
      K * x ^ σ / (‖(σ : ℂ) + T * I‖ * (1 + ε * ‖(σ : ℂ) + T * I‖))) :
    ‖∫ σ in σ₁..σ₂, f (σ + T * I)‖ ≤ (σ₂ - σ₁) * K * x ^ σ₂ / (ε * T ^ 2) := by
  have hden : 0 < ε * T ^ 2 := by positivity
  have hle (σ : ℝ) := mul_sq_le_norm_mul_one_add hε.le (abs_le_norm_ofReal_add_mul_I σ T)
  have hK : 0 ≤ K := by
    have h := (le_div_iff₀ (hden.trans_le (hle σ₁))).1
      ((norm_nonneg _).trans (hf σ₁ ⟨le_rfl, hσ⟩))
    exact nonneg_of_mul_nonneg_left (by simpa using h) (by positivity)
  have hbound : ∀ σ ∈ Ι σ₁ σ₂, ‖f (σ + T * I)‖ ≤ K * x ^ σ₂ / (ε * T ^ 2) := by
    intro σ hσ'
    rw [uIoc_of_le hσ] at hσ'
    refine (hf σ (Ioc_subset_Icc_self hσ')).trans (div_le_div₀ (by positivity) ?_ hden (hle σ))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hσ'.2) hK
  calc ‖∫ σ in σ₁..σ₂, f (σ + T * I)‖ ≤ K * x ^ σ₂ / (ε * T ^ 2) * |σ₂ - σ₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (σ₂ - σ₁) * K * x ^ σ₂ / (ε * T ^ 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hσ)]
        ring

end TauCeti
