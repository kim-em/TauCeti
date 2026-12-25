/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The transportation inequality $`T_1`

A measure $`\mu` on an extended pseudometric space satisfies the transportation inequality $`T_1(C)`
when $`W_1(\nu, \mu) \le \sqrt{2 C D(\nu \| \mu)}` for every probability measure $`\nu` of finite
relative entropy with respect to $`\mu`: the $`1`-Wasserstein distance to $`\mu` is controlled by
the relative entropy. This file gives the definition and its elementary API; the Bobkov–Götze
characterization by sub-Gaussian concentration is in
{module -checked}`TauCeti.Probability.Concentration.EntropyMethod.BobkovGotze`.

## Main definitions

* {forward}`TauCeti.SatisfiesT1`: the transportation inequality $`T_1(C)`, stated as
  $`W_1(\nu, \mu)^2 \le 2 C D(\nu \| \mu)` in $`\mathbb{R}\ge0\infty` for the probability measures
  $`\nu` of finite relative entropy.

## Main results

* {forward}`TauCeti.SatisfiesT1.apply`: the bound for one probability measure $`\nu` of finite
  relative entropy.
* {forward}`TauCeti.SatisfiesT1.mono`: $`T_1(C)` implies $`T_1(C')` for $`C \le C'`.
* {forward}`TauCeti.satisfiesT1_iff_le_sqrt`: the square root form of $`T_1(C)`.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped NNReal ENNReal

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X} {C : ℝ≥0}

/-- A measure {lean}`μ` satisfies the *transportation inequality* $`T_1(C)` when
$`W_1(\nu, \mu)^2 \le 2 C D(\nu \| \mu)` for every probability measure $`\nu` of finite relative
entropy with respect to {lean}`μ`, with $`W_1` the $`1`-Wasserstein distance and all quantities in
$`\mathbb{R}\ge0\infty`.

For $`C > 0` the restriction to finite relative entropy changes nothing, since the right side is
$`\infty` otherwise. For $`C = 0` it keeps the inequality meaningful: in $`\mathbb{R}\ge0\infty`,
$`2 \cdot 0 \cdot \infty = 0`, so without it $`T_1(0)` would demand $`W_1(\nu, \mu) = 0` for every
$`\nu`, the singular ones included. -/
def SatisfiesT1 (μ : Measure X) (C : ℝ≥0) : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
    wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ

/-- The transportation inequality $`T_1(C)`, unfolded. -/
theorem satisfiesT1_def :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ :=
  Iff.rfl

/-- Under $`T_1(C)`, every probability measure {lean}`ν` of finite relative entropy with respect to
{lean}`μ` satisfies $`W_1(\nu, \mu)^2 \le 2 C D(\nu \| \mu)`. -/
theorem SatisfiesT1.apply (h : SatisfiesT1 μ C) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : klDiv ν μ ≠ ∞) : wassersteinEDist 1 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ :=
  satisfiesT1_def.1 h ν inferInstance hν

/-- The transportation inequality $`T_1(C)` implies $`T_1(C')` for $`C \le C'`. -/
theorem SatisfiesT1.mono {C' : ℝ≥0} (h : SatisfiesT1 μ C) (hC : C ≤ C') : SatisfiesT1 μ C' :=
  satisfiesT1_def.2 fun _ _ hfin ↦ (h.apply hfin).trans (by gcongr)

/-- The transportation inequality $`T_1(C)` in square root form:
$`W_1(\nu, \mu) \le \sqrt{2 C D(\nu \| \mu)}` for every probability measure $`\nu` of finite
relative entropy. -/
theorem satisfiesT1_iff_le_sqrt :
    SatisfiesT1 μ C ↔ ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 1 ν μ ≤ ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) := by
  refine forall₃_congr fun ν _ hν ↦ ?_
  have h2 : 2 * (C : ℝ≥0∞) * klDiv ν μ = ENNReal.ofReal √(2 * C * (klDiv ν μ).toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_toReal hν, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  rw [h2, ENNReal.pow_le_pow_left_iff two_ne_zero]

end TauCeti
