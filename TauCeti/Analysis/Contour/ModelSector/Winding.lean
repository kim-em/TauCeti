/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The valence-formula winding values

The generic circular-arc index integrals —
{name (full := TauCeti.Contour.indexIntegral_arc_interval)}`indexIntegral_arc_interval`,
{name (full := TauCeti.Contour.indexIntegral_arc)}`indexIntegral_arc` and
{name (full := TauCeti.Contour.windingNumber_circle)}`windingNumber_circle` — are {name}`circleMap`
results rather than model-sector ones and live in
{module}`TauCeti.Analysis.Contour.Winding.Number.Circle.Basic`, which this module re-exports so that
imports of this path keep working.

What remains here are the two arc values the valence formula names by their points. Their
_statements_ are the generic arc computation at $`\alpha = \pi` and $`\alpha = \pi/3`; the names
record the role each value plays downstream, which is why they sit here rather than in the generic
circle module.

## Main results

* {forward}`TauCeti.Contour.windingNumber_at_i` — the semicircle value $`\frac{1}{2}`, the
  coefficient of $`\operatorname{ord}_i f`.
* {forward}`TauCeti.Contour.windingNumber_at_rho` — the $`\pi/3`-arc value $`1/6`, per corner.

The directory TauCeti/Analysis/Contour/ModelSector retains the genuinely model-sector material:
{module -checked}`TauCeti.Analysis.Contour.ModelSector.Corner` (the two-ray corner) and
{module -checked}`TauCeti.Analysis.Contour.ModelSector.Closed` (the assembled sector and its winding
number).

## Provenance

Migrated and adapted from the AINTLIB LeanModularForms project (the sector-geometry material of its
file ForMathlib/HungerbuhlerWasem/Crossing.lean), here stated as integrals over arcs of Mathlib's
{name}`circleMap`.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997, (2.4).
-/

public section

noncomputable section

namespace TauCeti.Contour

open Complex Metric

/-- *The winding number $`\frac{1}{2}` at $`i`* — the coefficient of $`\operatorname{ord}_i(f)` in
the valence formula. The semicircle ($`[0, \pi]`) specialization of {name}`indexIntegral_arc`
($`\pi / 2\pi = \frac{1}{2}`): $`i` is a _smooth_ boundary point of the fundamental domain, so the
valence contour indents around it by a *semicircle* (opening angle $`\alpha = \pi`). The statement
is the generic arc computation; the point $`i` names its downstream valence-formula role. -/
theorem windingNumber_at_i {z₀ : ℂ} {r : ℝ} (hr : r ≠ 0) : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, deriv (circleMap z₀ r) θ / (circleMap z₀ r θ - z₀)
      = 1 / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [indexIntegral_arc hr]
  field_simp

/-- *The winding number $`1/6` at $`\rho`* — the per-corner coefficient in the valence formula. The
$`[0, \pi/3]` specialization of {name}`indexIntegral_arc` ($`(\pi/3) / 2\pi = 1/6`): $`\rho` is a
$`\pi/3` corner of the fundamental domain, so the contour indents around it by a $`\pi/3` arc, and
the two such corners ($`\rho` and $`\rho+1`) each contribute $`1/6`, summing to the $`1/3`
coefficient of $`\operatorname{ord}_{\rho}(f)`. The statement is the generic arc computation; the
point $`\rho` names its downstream valence-formula role. -/
theorem windingNumber_at_rho {z₀ : ℂ} {r : ℝ} (hr : r ≠ 0) : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(Real.pi / 3), deriv (circleMap z₀ r) θ / (circleMap z₀ r θ - z₀)
      = 1 / 6 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [indexIntegral_arc hr]
  push_cast
  field_simp
  ring

end TauCeti.Contour

end

end
