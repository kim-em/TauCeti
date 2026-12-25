/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.InfinitelyDivisible.Gaussian
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lévy–Khintchine triplet of Brownian motion with drift

For a pre-Brownian motion $`X`, the law at time $`1` of Brownian motion with drift $`b` and variance
$`\sigma^2`, $`t \mapsto b t + \sigma X t`, is $`N(b, \sigma^2)`, so it has the triplet
$`(b, \sigma^2, 0)`.

## Main results

* {forward}`ProbabilityTheory.IsPreBrownianReal.hasLevyTriplet_map_const_add_const_mul`: the law of
  $`b + \sigma X 1` has the triplet $`(b, \sigma^2, 0)`.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- *Brownian motion with drift.* For a pre-Brownian motion {lean}`X`, the law at time $`1` of the
process $`t \mapsto b t + \sigma X t` has the triplet $`(b, \sigma^2, 0)`. When every coordinate
$`X(t)` is measurable, this process is a Lévy process in law, by
{name (scope := "TauCeti.Probability.LevyProcesses.Basic")}`TauCeti.IsLevyProcessInLaw.of_isPreBrownianReal`
and {name (scope := "TauCeti.Probability.LevyProcesses.Basic")}`TauCeti.IsLevyProcessInLaw.affine`.
-/
theorem hasLevyTriplet_map_const_add_const_mul (hB : IsPreBrownianReal X P) (b σ : ℝ) :
    HasLevyTriplet (P.map fun ω ↦ b + σ * X 1 ω)
      (LevyTriplet.gaussian b (.mk (σ ^ 2) (sq_nonneg σ))) := by
  simpa using (hB.hasLaw_eval 1).hasLevyTriplet_map_const_add_const_mul b σ

end ProbabilityTheory.IsPreBrownianReal
