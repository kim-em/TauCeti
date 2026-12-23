/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Integrand
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.EndpointRatio
import TauCeti.Analysis.Contour.Winding.PrincipalValueRealIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The real formula for the winding number

For a closed piecewise-$`C^1` curve $`\gamma` that avoids a point $`w`, Hungerbühler–Wasem Prop 2.3
evaluates the generalized winding number by the *real* integral

$`n_w(\gamma) = \frac{1}{2\pi} \int_a^b \frac{x \dot{y} - y \dot{x}}{x^2 + y^2} \, dt`,

where $`x + i y = \gamma - w`. This file extends that off-curve case to absolutely continuous
curves, closed or not. Writing $`\gamma - w = x + i y` and $`\gamma' = \dot{x} + i \dot{y}`, the
winding integrand $`(\gamma - w)^{-1} \cdot \gamma'` has imaginary part exactly
$`(x \dot{y} - y \dot{x}) / (x^2 + y^2)` (the real integrand above, here with
denominator $`\operatorname{normSq}(\gamma - w) = x^2 + y^2`, using {name}`Complex.normSq`); this
pointwise piece is
{name (full := TauCeti.Contour.realWindingIntegrand_eq_div)}`realWindingIntegrand_eq_div`. For a
curve that avoids $`w`, the real part of the winding number is therefore the real integral above,
the angle swept by $`\gamma - w` divided by $`2\pi`, and its imaginary part is
$`(\log \|\gamma a - w\| - \log \|\gamma b - w\|) / 2\pi`
({name}`AbsolutelyContinuousOnInterval.im_windingNumber`), which vanishes when the endpoints are
equidistant from $`w`, in particular for a closed curve. This is the off-curve (no principal-value)
case of the real formula; the on-curve bounded-integrand form and the
$`\tfrac{1}{2} \cdot k \cdot |\dot{\Lambda}|` crossing value need the immersion geometry and stay
separate.

## Main results

* {forward}`AbsolutelyContinuousOnInterval.re_windingNumber_eq_real_integral` — the real part of the
  winding number of an absolutely continuous curve off $`w` is the real integral
  $`\frac{1}{2\pi} \int \frac{x \dot{y} - y \dot{x}}{x^2 + y^2}`.
* {forward}`AbsolutelyContinuousOnInterval.windingNumber_eq_real_integral` — the winding number
  itself is that real integral when the endpoints of the curve are equidistant from $`w`, for
  instance when the curve is closed.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 — Prop 2.3.

## Provenance

The pointwise imaginary-part decomposition and the real winding formula are migrated and cleaned
from the AINTLIB LeanModularForms generalized-winding-number development, restated here for a raw
$`\gamma : \mathbb{R} \to \mathbb{C}` on an oriented interval.
-/

public section

open Complex MeasureTheory Set intervalIntegral

open scoped Interval

namespace TauCeti.Contour

/-- *The real part of the winding number as a real integral.* For an absolutely continuous curve
{lean}`γ` on the oriented interval with endpoints {lean}`a`, {lean}`b` that avoids {lean}`w`, closed
or not, the real part of the winding number about {lean}`w` is the real integral

$`\operatorname{Re} n_w(\gamma) = \frac{1}{2\pi} \int_a^b \frac{x \dot{y} - y \dot{x}}{x^2 + y^2} \, dt`,
$`x + i y = \gamma - w`,

the angle swept by $`\gamma - w`, divided by $`2\pi`. -/
theorem _root_.AbsolutelyContinuousOnInterval.re_windingNumber_eq_real_integral {γ : ℝ → ℂ}
    {w : ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hw : w ∉ γ '' Set.uIcc a b) :
    (windingNumber γ a b w).re
      = 1 / (2 * Real.pi) * ∫ t in a..b, realWindingIntegrand (γ t - w) (deriv γ t) := by
  have h_int := hγ.intervalIntegrable_inv_sub_mul_deriv hw
  -- The real integrand is the imaginary part of the index integrand.
  have hreal : (fun t ↦ realWindingIntegrand (γ t - w) (deriv γ t)) =
      fun t ↦ ((γ t - w)⁻¹ * deriv γ t).im := funext fun t ↦ realWindingIntegrand_def _ _
  refine windingNumber_re_eq_real_integral
    (cauchyPVExistsAt_of_avoidance hγ.continuousOn (fun t ht h ↦ hw ⟨t, ht, h⟩) h_int) ?_
  rw [hreal]
  exact ⟨h_int.1.im, h_int.2.im⟩

/-- *The real formula for the winding number*, an absolutely continuous extension of the off-curve
case of Hungerbühler–Wasem Prop 2.3. For an absolutely continuous curve {lean}`γ` on the oriented
interval with endpoints {lean}`a`, {lean}`b` that avoids {lean}`w`, and whose endpoints are
equidistant from {lean}`w`, for instance a closed curve, the generalized winding number about
{lean}`w` is the real integral

$`n_w(\gamma) = \frac{1}{2\pi} \int_a^b \frac{x \dot{y} - y \dot{x}}{x^2 + y^2} \, dt`,
$`x + i y = \gamma - w`,

with no principal value. -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_real_integral {γ : ℝ → ℂ} {w : ℂ}
    {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hγw : ‖γ a - w‖ = ‖γ b - w‖)
    (hw : w ∉ γ '' Set.uIcc a b) :
    windingNumber γ a b w
      = ((1 / (2 * Real.pi)
          * ∫ t in a..b, realWindingIntegrand (γ t - w) (deriv γ t) : ℝ) : ℂ) := by
  -- The real part is the real integral for every curve avoiding `w`, and the imaginary part
  -- `(log ‖γ a − w‖ − log ‖γ b − w‖) / 2π` vanishes for equidistant endpoints.
  apply Complex.ext
  · rw [hγ.re_windingNumber_eq_real_integral hw, Complex.ofReal_re]
  · rw [hγ.im_windingNumber hw, hγw, sub_self, zero_div, Complex.ofReal_im]

end TauCeti.Contour
