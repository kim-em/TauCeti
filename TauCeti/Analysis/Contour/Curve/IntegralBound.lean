/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A decay bound for $`\int (\gamma - w)^{-1} \cdot g` when $`w` is far from the curve

For a curve $`\gamma : \mathbb{R} \to \mathbb{k}` in a normed division ring with
$`\|\gamma t\| \le R` on the integrating interval and a point $`w` with $`R < \|w\|`, the integral
$`\int_a^b (\gamma(t) - w)^{-1} \cdot g(t) \, d\mu` of an interval-integrable weight
$`g : \mathbb{R} \to E` (valued in a normed $`\mathbb{k}`-module) is bounded by
$`\left(\int \|g\| \, d\mu\right) / (\|w\| - R)`: the distance lower bound
$`\|w\| - R \le \|\gamma t - w\|` gives $`\|(\gamma t - w)^{-1}\| \le (\|w\| - R)^{-1}` pointwise,
so the estimate reduces to the $`L^1` norm of $`g`. For $`\mathbb{k} = E = \mathbb{C}` and Lebesgue
measure this is the common decay estimate behind the vanishing at infinity of both the generalized
winding number (weight $`g = \operatorname{deriv}(\gamma)`) and Dixon's
{name (scope := "TauCeti.Analysis.Contour.Dixon.H2.Bound")}`TauCeti.Contour.dixonH2` (weight
$`g = f(\gamma \cdot) \cdot \operatorname{deriv}(\gamma)`); using the $`L^1` norm rather than a
uniform bound on $`g` keeps it applicable to raw curves whose derivative is only
interval-integrable.

## Main results

* {forward}`TauCeti.Contour.norm_integral_inv_sub_smul_le` — the
  $`\left(\int \|g\| \, d\mu\right) / (\|w\| - R)` decay bound.

## Provenance

Factored from the far-field estimates in the AINTLIB LeanModularForms development — the source's
far-field contour-integral bound in {module -checked}`TauCeti.Analysis.Contour.NullHomologous` (the
winding case, weight $`\operatorname{deriv}(\gamma)`) and
{name (scope := "TauCeti.Analysis.Contour.Dixon.H2.Bound")}`TauCeti.Contour.dixonH2_norm_le` in
the source's Dixon theorem file (the Dixon case) — restated for a raw curve on an oriented
interval with an arbitrary interval-integrable weight $`g`, and bounding by the $`L^1` norm of
$`g` rather than a Lipschitz or uniform bound.
-/

public section

open MeasureTheory Set

open scoped Interval

namespace TauCeti.Contour

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕜 E] [NormSMulClass 𝕜 E]

/-- *Decay bound for a Cauchy-type integral far from the curve.* If $`\|\gamma t\| \le R` on
{lean}`Ι a b`, {lean}`g` is interval-integrable with respect to {lean}`μ`, and $`R < \|w\|`, then
{lean}`‖∫ t in a..b, (γ t - w)⁻¹ • g t ∂μ‖ ≤ (∫ t in Ι a b, ‖g t‖ ∂μ) / (‖w‖ - R)`. The bound on
{lean}`γ` is required only on the half-open interval {lean}`Ι a b`. -/
theorem norm_integral_inv_sub_smul_le {γ : ℝ → 𝕜} {g : ℝ → E} {μ : Measure ℝ} {a b R : ℝ} {w : 𝕜}
    (hg : IntervalIntegrable g μ a b) (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R) (hw : R < ‖w‖) :
    ‖∫ t in a..b, (γ t - w)⁻¹ • g t ∂μ‖ ≤ (∫ t in Ι a b, ‖g t‖ ∂μ) / (‖w‖ - R) := by
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc, ← integral_div]
  refine norm_integral_le_of_norm_le (hg.norm.div_const _).def' <|
    ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
  rw [norm_smul, norm_inv, inv_mul_eq_div]
  gcongr
  linarith [hR t ht, norm_sub_norm_le w (γ t), norm_sub_rev w (γ t)]

end TauCeti.Contour
