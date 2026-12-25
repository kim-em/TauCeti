/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import scripts.DocRoles

set_option doc.verso true

/-!
# Rényi divergence between Gaussian laws of a common variance

For means $`m_0, m_1 \in \mathbb{R}` and a common nonzero variance $`v`, the Hellinger integral of
order $`\alpha` of $`N(m_0, v)` and $`N(m_1, v)` is
$`\exp (\alpha (\alpha - 1) (m_0 - m_1)^2 / (2v))`, and so the Rényi divergence of order
$`\alpha \ne 1` is
{forward_lean (ns := TauCeti)}`ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * v))`: for $`0 \le \alpha`
this is $`\alpha (m_0 - m_1)^2 / (2v)`, linear in the order, while for $`\alpha < 0` it is
truncated to $`0`. Both computations rest on completing the square: the weighted geometric mean
$`\varphi_{m_0}^{\alpha} \varphi_{m_1}^{1-\alpha}` of the two densities is
$`\exp (\alpha (\alpha - 1) (m_0 - m_1)^2 / (2v))` times the density of
$`N(\alpha m_0 + (1 - \alpha) m_1, v)`
({name}`TauCeti.Probability.gaussianPDF_rpow_mul_rpow_one_sub`), whose integral is $`1`.

These are the values behind the Gaussian mechanism of Rényi differential privacy.

## Main results

* {forward}`TauCeti.hellingerIntegral_gaussianReal`: the Hellinger integral of two Gaussian laws of
  a common nonzero variance, for every real order.
* {forward}`TauCeti.renyiDiv_gaussianReal`: their Rényi divergence
  {forward_lean (ns := TauCeti)}`ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * v))`, for every
  order $`\alpha \ne 1`; this is $`\alpha (m_0 - m_1)^2 / (2v)` for $`0 \le \alpha` and $`0`
  for $`\alpha < 0`.

## References

* T. van Erven and P. Harremoës, _Rényi divergence and Kullback–Leibler divergence_,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: equation (10), p. 4.
* I. Mironov, _Rényi differential privacy_, CSF 2017, arXiv:1702.07476: Proposition 7, p. 8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The Hellinger integral of order {lean}`α` of the Gaussian laws $`N(m_0, v)` and $`N(m_1, v)`
with a common nonzero variance {lean}`v` is $`\exp (\alpha (\alpha - 1) (m_0 - m_1)^2 / (2v))`, for
every real {lean}`α`. -/
theorem hellingerIntegral_gaussianReal (α m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerIntegral α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) := by
  rw [hellingerIntegral_eq_lintegral (gaussianReal_absolutelyContinuous m₀ hv)
    (gaussianReal_absolutelyContinuous m₁ hv)]
  calc ∫⁻ y, (gaussianReal m₀ v).rnDeriv volume y ^ α *
        (gaussianReal m₁ v).rnDeriv volume y ^ (1 - α)
      = ∫⁻ y, ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) *
          gaussianPDF (α * m₀ + (1 - α) * m₁) v y := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_gaussianReal m₀ v, rnDeriv_gaussianReal m₁ v] with y h₀ h₁
        rw [h₀, h₁, Probability.gaussianPDF_rpow_mul_rpow_one_sub m₀ m₁ v]
    _ = ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * v))) := by
        rw [lintegral_const_mul _ (measurable_gaussianPDF _ v), lintegral_gaussianPDF_eq_one _ hv,
          mul_one]

/-- The Rényi divergence of order {lean}`α` between the Gaussian laws $`N(m_0, v)` and $`N(m_1, v)`
with a common nonzero variance {lean}`v` is
{lean}`ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * v))`, for every order $`\alpha \ne 1`: that is,
$`\alpha (m_0 - m_1)^2 / (2v)` for $`0 \le \alpha`, and $`0` for $`\alpha < 0` (van Erven and
Harremoës, (10); Mironov, Proposition 7). -/
theorem renyiDiv_gaussianReal {α : ℝ} (hα : α ≠ 1) (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiDiv α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * v)) := by
  have hH := hellingerIntegral_gaussianReal α m₀ m₁ hv
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top (by simp [hH, Real.exp_pos])
    (by simp [hH]), hH, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  congr 1
  field_simp [sub_ne_zero.mpr hα]

end TauCeti
