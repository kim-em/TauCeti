/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of extended-real and planar logarithmic potentials on $`\mathbb{C}`

Relates the extended-real logarithmic potential
{name}`MeasureTheory.ProbabilityMeasure.logPotential` defined on pseudo-extended metric spaces to
the planar Bochner-integral potential {name}`MeasureTheory.Measure.logarithmicPotential` on
$`\mathbb{C}`.

## Main statements

* {forward}`MeasureTheory.ProbabilityMeasure.logPotential_eq_neg_measure_logarithmicPotential`: when
  {forward_lean (ns := MeasureTheory.ProbabilityMeasure)}`fun y : ℂ ↦ Real.log ‖x - y‖` is
  $`\mu`-integrable and
  {forward_lean (ns := MeasureTheory.ProbabilityMeasure)}`(μ : ProbabilityMeasure ℂ) {x} = 0`,
  {forward_lean (ns := MeasureTheory.ProbabilityMeasure)}`(μ : ProbabilityMeasure ℂ).logPotential x`
  equals
  {forward_lean (ns := MeasureTheory.ProbabilityMeasure)}`-(μ : Measure ℂ).logarithmicPotential x`.
-/

public section

open MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- On $`\mathbb{C}`, when $`y \mapsto \log \|x - y\|` is integrable and {lean}`μ` has no atom at
{lean}`x`, {lean}`μ.logPotential x` equals {lean}`-(μ : Measure ℂ).logarithmicPotential x`. -/
theorem logPotential_eq_neg_measure_logarithmicPotential (μ : ProbabilityMeasure ℂ) (x : ℂ)
    (hint : Integrable (fun y ↦ Real.log ‖x - y‖) (μ : Measure ℂ))
    (hx : (μ : Measure ℂ) {x} = 0) :
    μ.logPotential x = ((-(μ : Measure ℂ).logarithmicPotential x : ℝ) : EReal) := by
  have hne : ∀ᵐ y ∂(μ : Measure ℂ), dist x y ≠ 0 := by
    have hne' : ∀ᵐ y ∂(μ : Measure ℂ), y ≠ x := ae_iff.mpr (by simpa using hx)
    filter_upwards [hne'] with y hy
    exact dist_ne_zero.mpr (Ne.symm hy)
  have hint' : Integrable (fun y ↦ Real.log (dist x y)) (μ : Measure ℂ) := by
    simpa only [Complex.dist_eq] using hint
  rw [μ.logPotential_eq_integral x hint' hne, Measure.logarithmicPotential_def, integral_neg]
  simp only [Complex.dist_eq]

end MeasureTheory.ProbabilityMeasure
