/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Convolution

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.MarkovChain.RandomWalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative entropy of a convolution

The convolution $`\mu * \nu` is the mixture of the translates $`\operatorname{map}(x + \cdot)(\nu)`
over $`x \sim \mu`, that is, the composition of $`\mu` with the kernel
{name}`MeasureTheory.Measure.additiveWalk` of $`\nu`. Convexity of relative entropy along a mixture
({name}`TauCeti.klDiv_comp_le_lintegral`) therefore bounds the relative entropy of $`\mu * \nu`
against a fixed finite measure by the average of the relative entropies of the translates.

## Main statements

* {forward}`TauCeti.klDiv_conv_le_lintegral`:
  {forward_lean (ns := TauCeti)}`∀ {M : Type*} [MeasurableSpace M] [AddMonoid M] (μ ν ρ : MeasureTheory.Measure M), InformationTheory.klDiv (MeasureTheory.Measure.conv μ ν) ρ ≤ MeasureTheory.lintegral μ (fun x => InformationTheory.klDiv (ν.map (x + ·)) ρ)`.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory

namespace TauCeti

/-- *Convexity of relative entropy along translates.* The convolution $`\mu * \nu` is the mixture of
the translates $`\operatorname{map}(x + \cdot)(\nu)` over $`x \sim \mu`, so its relative entropy
against a fixed finite measure {lean}`ρ` is at most the average of the relative entropies of those
translates. -/
theorem klDiv_conv_le_lintegral {M : Type*} [MeasurableSpace M] [AddMonoid M] [MeasurableAdd₂ M]
    [MeasurableSpace.CountablyGenerated M] (μ ν ρ : Measure M) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    klDiv (μ ∗ ν) ρ ≤ ∫⁻ x, klDiv (ν.map (x + ·)) ρ ∂μ := by
  have hκμ : Measure.additiveWalk ν ∘ₘ μ = μ ∗ ν := by
    rw [funext (Measure.additiveWalk_apply ν)]
    simpa only [id_eq, Measure.map_id] using Measure.bind_map_add_eq_conv μ ν measurable_id
  simpa only [hκμ, Measure.additiveWalk_apply] using
    klDiv_comp_le_lintegral (κ := Measure.additiveWalk ν) (μ := μ) ρ

end TauCeti
