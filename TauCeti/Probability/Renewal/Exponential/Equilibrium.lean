/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Equilibrium
public import TauCeti.Probability.Distributions.Exponential.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The equilibrium excess law of exponential increments

The equilibrium excess-life law of an increment law $`F` of mean $`\mu` has density
$`P(T > s) / \mu` on the positive half-line; for a nonlattice law it is the limiting law of the
excess $`E_t` as $`t \to \infty`. For the exponential law of rate $`r` this density is
$`r e^{-r s}`, so the equilibrium excess law is the exponential law itself. The excess of an
exponential renewal process has the exponential law at every deterministic time
({name (scope := "TauCeti.Probability.Renewal.Excess.Memoryless")}`TauCeti.Probability.hasLaw_renewalExcess_expMeasure`),
so the process is already in equilibrium at time zero: the excess-life limit theorem holds exactly,
with no passage to the limit.

## Main statements

* {forward}`TauCeti.Probability.equilibriumExcessLaw_nnrealExpMeasure`: the equilibrium excess law
  of {forward_lean (ns := TauCeti.Probability)}`nnrealExpMeasure r` is
  $`\operatorname{expMeasure}(r)`, for every rate.

## References

* William Feller, _An Introduction to Probability Theory and Its Applications_, vol. II,
  second edition, Wiley, 1971, Chapter XI, §4.
* V. Tassion, _Applied Stochastic Processes_, ETH Zürich lecture notes (2025), Section 6.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- *The exponential law is its own equilibrium excess law.* For the exponential law of rate
{lean}`r` on $`\mathbb{R}\ge0`, the equilibrium excess density
$`P(T > s) / \mathbb{E} T = r e^{-r s}` is the exponential density. At a nonpositive rate both
measures are zero. -/
@[simp]
theorem equilibriumExcessLaw_nnrealExpMeasure (r : ℝ) :
    (nnrealExpMeasure r).equilibriumExcessLaw = expMeasure r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [nnrealExpMeasure_def, expMeasure_of_nonpos hr]
  rw [Measure.equilibriumExcessLaw_def, expMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
  -- The tail is `e^{-r t}` and the mean is `1 / r`, so the density `r e^{-r t}` remains.
  rw [nnrealExpMeasure_setOf_lt hr, lintegral_coe_nnrealExpMeasure, exponentialPDF_eq]
  simp [ht.le, hr, ENNReal.ofReal_mul hr.le]

end TauCeti.Probability
