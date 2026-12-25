/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poisson mass at a real parameter

The Poisson mass $`e^{-\theta} \theta^x / x!` is defined here for every real $`\theta`, so that it
can be integrated against a prior on all of $`\mathbb{R}`, as in empirical Bayes. For
$`\theta \ge 0` it is the mass of Mathlib's
{name (full := ProbabilityTheory.poissonMeasure)}`poissonMeasure` at $`x`. For every real $`\theta`
the masses sum to $`1`, being the exponential series of $`\theta` times $`e^{-\theta}`; for
$`\theta < 0` some masses are negative.

## Main definitions

* {forward_lean}`Real.poissonMass θ x`: the Poisson mass $`e^{-\theta} \theta^x / x!`.

## Main results

* {forward}`Real.poissonMass_eq_poissonMeasure_real_singleton`: for $`\theta \ge 0` it is the mass
  of $`\operatorname{poissonMeasure}(\theta)` at $`x`.
* {forward}`Real.hasSum_poissonMass`: the masses sum to $`1` for every real $`\theta`.

The definition is adapted from the lean-CKSD project ({url}`https://github.com/bjbraams/lean-CKSD`),
file [CKSD/Bayes/Basic.lean](https://github.com/bjbraams/lean-CKSD/blob/main/CKSD/Bayes/Basic.lean).

## References

* G. Casella and R. L. Berger, _Statistical Inference_, 2nd ed., Duxbury (2002), §3.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace Real

/-- The *Poisson mass* $`e^{-\theta} \theta^x / x!`, for an arbitrary real parameter {lean}`θ`. For
$`\theta \ge 0` it is the mass of {forward_lean}`poissonMeasure θ` at {lean}`x`. -/
noncomputable def poissonMass (θ : ℝ) (x : ℕ) : ℝ :=
  exp (-θ) * θ ^ x / x !

theorem poissonMass_def (θ : ℝ) (x : ℕ) : poissonMass θ x = exp (-θ) * θ ^ x / x ! := (rfl)

/-- For $`\theta \ge 0`, the Poisson mass is the mass of Mathlib's Poisson law at a point. -/
theorem poissonMass_eq_poissonMeasure_real_singleton {θ : ℝ} (hθ : 0 ≤ θ) (x : ℕ) :
    poissonMass θ x = (poissonMeasure θ.toNNReal).real {x} := by
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal θ hθ, poissonMass_def]

/-- The Poisson masses sum to $`1` for every real {lean}`θ`, including negative {lean}`θ`. -/
theorem hasSum_poissonMass (θ : ℝ) : HasSum (poissonMass θ) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp θ).mul_left (exp (-θ)) using 1
  · ext x
    simp_rw [poissonMass_def, mul_div_assoc]
  · simp [← exp_eq_exp_ℝ, ← exp_add]

/-- The Poisson masses sum to $`1` for every real {lean}`θ`. -/
theorem tsum_poissonMass (θ : ℝ) : ∑' x, poissonMass θ x = 1 :=
  (hasSum_poissonMass θ).tsum_eq

end Real
