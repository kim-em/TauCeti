/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.BoundedLipschitzDist
import Mathlib.MeasureTheory.Integral.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditional convergence in law of random laws

A random law is a map $`L : \Omega \to \operatorname{Measure}(Y)` from a measure space
$`(\Omega, \mu)` to the measures on a pseudoemetric space $`Y`; no measurability in $`\omega` is
required. A sequence of random laws $`L(n)` converges in law to a measure $`\nu`

* _in outer probability_ if, for every $`\varepsilon > 0`,
  $`\mu\{\omega \mid \varepsilon < \operatorname{boundedLipschitzDist}(L(n, \omega), \nu)\}` tends
  to $`0`;
* _outer almost surely_ if $`\operatorname{boundedLipschitzDist}(L(n, \omega), \nu)` tends to $`0`
  for $`\mu`-almost every $`\omega`.

Since Mathlib's $`\mu s` of a set $`s` that need not be measurable is its outer measure, the first
mode needs no measurability hypothesis, and the second asks for a null set containing the
exceptional set. This is how conditional statements, such as the consistency of the bootstrap,
are stated: the bootstrap law of a statistic given the data is a random law.

If the distances $`\omega \mapsto \operatorname{boundedLipschitzDist}(L(n, \omega), \nu)` are almost
everywhere measurable and $`\mu` is finite, the almost sure mode implies the mode in outer
probability. Without measurability this is not claimed: outer measure is not continuous along
decreasing sequences of nonmeasurable sets.

## Main definitions

* {forward}`TauCeti.TendstoInLawInProbability` applied to μ, L and ν: conditional convergence in law
  in outer probability.
* {forward}`TauCeti.TendstoInLawAlmostSurely` applied to μ, L and ν: conditional convergence in law
  outer almost surely.

## Main results

* {forward}`TauCeti.TendstoInLawAlmostSurely.tendstoInLawInProbability`: for a finite measure and
  almost everywhere measurable distances, the almost sure mode implies the mode in outer
  probability.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §23.2.1,
  pp. 332–333.
* A. W. van der Vaart, J. A. Wellner, _Weak Convergence and Empirical Processes_, Springer, 1996,
  Section 1.9.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω Y : Type*} [MeasurableSpace Ω]

variable [MeasurableSpace Y] [PseudoEMetricSpace Y]

/-- Random laws $`L n \omega` on a pseudoemetric space *converge in law to {lean}`ν` in outer
probability* under {lean}`μ` if, for every $`\varepsilon > 0`, the outer probability that the
bounded Lipschitz distance from $`L n \omega` to {lean}`ν` exceeds $`\varepsilon` tends to $`0`. No
measurability in $`\omega` is required. -/
def TendstoInLawInProbability (μ : Measure Ω) (L : ℕ → Ω → Measure Y) (ν : Measure Y) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ μ {ω | ε < boundedLipschitzDist (L n ω) ν}) atTop (𝓝 0)

/-- Random laws $`L n \omega` on a pseudoemetric space *converge in law to {lean}`ν` outer almost
surely* under {lean}`μ` if the bounded Lipschitz distance from $`L n \omega` to {lean}`ν` tends to
$`0` for {lean}`μ`-almost every $`\omega`, that is, outside a {lean}`μ`-null set. No measurability
in $`\omega` is required. -/
def TendstoInLawAlmostSurely (μ : Measure Ω) (L : ℕ → Ω → Measure Y) (ν : Measure Y) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun n ↦ boundedLipschitzDist (L n ω) ν) atTop (𝓝 0)

variable {μ : Measure Ω} {L : ℕ → Ω → Measure Y} {ν : Measure Y}

/-- The defining property of conditional convergence in law in outer probability. -/
theorem tendstoInLawInProbability_def :
    TendstoInLawInProbability μ L ν ↔ ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ μ {ω | ε < boundedLipschitzDist (L n ω) ν}) atTop (𝓝 0) :=
  Iff.rfl

/-- The defining property of conditional convergence in law outer almost surely. -/
theorem tendstoInLawAlmostSurely_def :
    TendstoInLawAlmostSurely μ L ν ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ boundedLipschitzDist (L n ω) ν) atTop (𝓝 0) :=
  Iff.rfl

/-- For a finite measure {lean}`μ` and almost everywhere measurable distances
$`\omega \mapsto \operatorname{boundedLipschitzDist}(L(n, \omega), \nu)`, conditional convergence in
law outer almost surely implies conditional convergence in law in outer probability. -/
theorem TendstoInLawAlmostSurely.tendstoInLawInProbability [IsFiniteMeasure μ]
    (hL : ∀ n, AEMeasurable (fun ω ↦ boundedLipschitzDist (L n ω) ν) μ)
    (h : TendstoInLawAlmostSurely μ L ν) : TendstoInLawInProbability μ L ν := by
  intro ε hε
  have hmk : ∀ᵐ ω ∂μ, ∀ n, boundedLipschitzDist (L n ω) ν = (hL n).mk _ ω :=
    ae_all_iff.2 fun n ↦ (hL n).ae_eq_mk
  have hcongr (n : ℕ) : μ {ω | ε < boundedLipschitzDist (L n ω) ν} = μ {ω | ε < (hL n).mk _ ω} :=
    measure_congr <| Eventually.set_eq <| (hL n).ae_eq_mk.mono fun ω hω ↦ by simp [hω]
  simp_rw [hcongr, ← measure_empty (μ := μ)]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
    (fun n ↦ measurableSet_lt measurable_const (hL n).measurable_mk) ?_
  filter_upwards [h, hmk] with ω hω hω'
  filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
  simp [← hω' n, hn.le]

end TauCeti
