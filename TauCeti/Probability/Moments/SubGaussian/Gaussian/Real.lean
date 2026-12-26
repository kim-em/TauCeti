/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
import scripts.DocRoles

set_option doc.verso true

/-!
# Centred real Gaussian variables are sub-Gaussian

A real random variable with law {forward_lean (ns := ProbabilityTheory.HasLaw)}`gaussianReal 0 v` is
sub-Gaussian with variance proxy $`v`: its moment-generating function is exactly
$`\exp (v \cdot t^2 / 2)`.

## Main results

* {forward}`ProbabilityTheory.HasLaw.hasSubgaussianMGF`

## References

* R. Vershynin, _High-Dimensional Probability_ (2018), §2.5.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- A random variable with centred Gaussian law {lean}`gaussianReal 0 v` is {lean}`v`-sub-Gaussian.
-/
theorem HasLaw.hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) : HasSubgaussianMGF X v μ := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  exact ⟨integrable_exp_mul_gaussianReal, fun t ↦ by simp [mgf_id_gaussianReal]⟩

end ProbabilityTheory
