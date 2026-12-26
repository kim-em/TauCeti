/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The midpoint of the unit interval

Mathlib's {name}`unitInterval.half` is the point $`1 / 2` of the unit interval
{forward_lean}`I = Set.Icc (0 : ℝ) 1`, for instance the parameter of a fair coin in Mathlib's
{name (scope := "Mathlib.Probability.Distributions.Bernoulli")}`ProbabilityTheory.bernoulliMeasure`
and {name (scope := "Mathlib.Probability.Distributions.Binomial")}`ProbabilityTheory.binomial`. This
file records that the inclusion {name}`unitInterval.toNNReal` sends it to $`2^{-1}`, and makes
Mathlib's {name}`unitInterval.symm_half` (the reversal $`\sigma` fixes it) a simp lemma.

## Main declarations

* {forward}`unitInterval.toNNReal_half`: the value of {name}`unitInterval.half` in
  $`\mathbb{R}\ge0`.
-/

public section

open scoped unitInterval NNReal

namespace unitInterval

/-- The inclusion of the unit interval into $`\mathbb{R}\ge0` sends {name}`unitInterval.half` to
$`2^{-1}`. -/
@[simp]
theorem toNNReal_half : toNNReal half = 2⁻¹ := by
  ext
  simp

attribute [simp] symm_half

end unitInterval
