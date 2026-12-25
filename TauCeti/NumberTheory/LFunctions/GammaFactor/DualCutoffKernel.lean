/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.GammaFactor.Vertical
public import TauCeti.NumberTheory.LSeries.ApproximateFunctionalEquation
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual Mellin cutoff kernel of an analytic L-function

For an analytic L-function record $`d`, the dual gamma quotient
$`G(w) = \gamma^\vee(1 - w) / \gamma(w)` is holomorphic on every half-plane
$`\operatorname{Re} w < \kappa` with $`\kappa \le 1 + \operatorname{Re} \mu` and
$`\kappa \le 1 + \operatorname{Re} \nu` for all shifts
({name}`TauCeti.LFunctions.AnalyticLFunctionData.differentiableOn_dual_gammaFactor_one_sub_div`) and
has vertical-strip growth
({name}`TauCeti.LFunctions.AnalyticLFunctionData.hasVerticalStripGrowth_dual_gammaFactor_div`). The
contour-shift bounds of {module}`TauCeti.NumberTheory.LSeries.ApproximateFunctionalEquation`
therefore apply to its dual Mellin cutoff kernel $`F_2(\varphi, G, \beta, x)`.

## Main results

* {forward}`TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_rpow`,
  {forward}`TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_one_add_rpow`:
  the bounds $`C x^{-c}` and $`C (1 + x^{-c})` for the dual gamma quotient of an analytic L-function
  record.

## References

* W. Luo, Z. Rudnick and P. Sarnak, _On Selberg's eigenvalue conjecture_, Geom. Funct. Anal. 5
  (1995), 387–401, Lemma 3.1.
-/

public section

open Set

namespace TauCeti.LFunctions.AnalyticLFunctionData

open scoped ContDiff

variable {φ : ℝ → ℂ} {β : ℂ} {κ : ℝ}

/-- *Decay of the dual kernel of an L-function.* For the dual gamma quotient
$`G(w) = \gamma^\vee(1 - w) / \gamma(w)` of an analytic L-function record whose shifts satisfy
$`\kappa \le 1 + \operatorname{Re} \mu` and $`\kappa \le 1 + \operatorname{Re} \nu`, a smooth cutoff
{lean}`φ` with compact positive closed support, $`\operatorname{Re} \beta - \kappa < 2` and every
$`c \ge 0` with $`\operatorname{Re} \beta - \kappa < c`,
$`\|F_2(\varphi, G, \beta, x)\| \le C x^{-c}` for all $`x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : 0 ≤ c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * x ^ (-c) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    d.hasVerticalStripGrowth_dual_gammaFactor_div hβ hc₀ hc0

/-- *Size of the dual kernel of an L-function near $`0`.* For the dual gamma quotient
$`G(w) = \gamma^\vee(1 - w) / \gamma(w)` of an analytic L-function record whose shifts satisfy
$`\kappa \le 1 + \operatorname{Re} \mu` and $`\kappa \le 1 + \operatorname{Re} \nu`, a smooth cutoff
{lean}`φ` with compact positive closed support, $`\operatorname{Re} \beta - \kappa < 2` and every
{lean}`c` with $`\operatorname{Re} \beta - \kappa < c`,
$`\|F_2(\varphi, G, \beta, x)\| \le C (1 + x^{-c})` for all $`x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_one_add_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * (1 + x ^ (-c)) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_one_add_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    d.hasVerticalStripGrowth_dual_gammaFactor_div hβ hc₀

end TauCeti.LFunctions.AnalyticLFunctionData
