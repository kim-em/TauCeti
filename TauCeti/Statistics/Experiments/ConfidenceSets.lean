/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Statistics.Experiments.Tests
import scripts.DocRoles

set_option doc.verso true

/-!
# Confidence sets and their duality with tests

A confidence set for a family of laws $`P : \Theta \to \operatorname{Measure}(X)` assigns to each
observation $`x` a set $`C(x)` of parameters. It has coverage $`1 - \alpha` when for every $`\theta`
the event $`\{x \mid \theta \in C(x)\}` is measurable and has $`P \theta`-probability at least
$`1 - \alpha`.

Confidence sets and tests are dual. Given for each $`\theta` a nonrandomized test of the point null
hypothesis $`\{\theta\}`, with rejection region $`\operatorname{reject}(\theta)`, the set of
parameters that are not rejected at $`x` is a confidence set; it has coverage $`1 - \alpha` exactly
when every test has level $`\alpha`. Conversely a confidence set $`C` gives the tests rejecting
$`\theta` on $`\{x \mid \theta \notin C(x)\}`.

## Main definitions

* {forward}`TauCeti.HasConfidenceCoverage` of $`P`, $`C` and $`\alpha`: $`C` has coverage
  $`1 - \alpha`. It is used through {forward}`TauCeti.hasConfidenceCoverage_iff`, the constructor
  {forward}`TauCeti.HasConfidenceCoverage.mk` and the accessors
  {forward}`TauCeti.HasConfidenceCoverage.measurableSet` and
  {forward}`TauCeti.HasConfidenceCoverage.le_measureReal`.
* {forward}`TauCeti.confidenceSetOfTests` applied to a family of rejection regions
  $`\operatorname{reject}`: the confidence set
  $`x \mapsto \{\theta \mid x \notin \operatorname{reject}(\theta)\}`.

## Main results

* {forward}`TauCeti.hasConfidenceCoverage_iff_forall_hasTestLevel`: $`C` has coverage $`1 - \alpha`
  iff for every $`\theta` the indicator of $`\{x \mid \theta \notin C(x)\}` is a test of level
  $`\alpha` for $`\{\theta\}`.
* {forward}`TauCeti.HasConfidenceCoverage.hasTestLevel`: a confidence set of coverage $`1 - \alpha`
  gives level-$`\alpha` tests.
* {forward}`TauCeti.hasConfidenceCoverage_confidenceSetOfTests`: inverting level-$`\alpha` tests
  gives a confidence set of coverage $`1 - \alpha`.
* {forward}`TauCeti.HasConfidenceCoverage.mono`, {forward}`TauCeti.hasConfidenceCoverage_empty_iff`,
  {forward}`TauCeti.hasConfidenceCoverage_univ_iff`: coverage $`1 - \alpha` implies coverage
  $`1 - \beta` for $`\alpha \le \beta`; the empty confidence set has coverage $`1 - \alpha` iff
  $`1 \le \alpha`, and the trivial one iff $`0 \le \alpha`.

## References

* M. J. Schervish, _Theory of Statistics_, Springer (1995), Definition 5.47 and
  Proposition 5.48.

The definitions and the test-to-confidence-set direction are adapted from the lean-CKSD project
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Inference/Model.lean.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {Θ X : Type*} [MeasurableSpace X] {P : Θ → Measure X}

/-- The confidence set {lean}`C` has *coverage* $`1 - \alpha`: for every $`\theta` the event
$`\{x \mid \theta \in C(x)\}` is measurable and has $`P \theta`-probability at least $`1 - \alpha`.
-/
def HasConfidenceCoverage (P : Θ → Measure X) (C : X → Set Θ) (α : ℝ) : Prop :=
  ∀ θ, MeasurableSet {x | θ ∈ C x} ∧ 1 - α ≤ (P θ).real {x | θ ∈ C x}

section API

variable {C : X → Set Θ} {α β : ℝ}

/-- The defining property of {name}`HasConfidenceCoverage`. -/
theorem hasConfidenceCoverage_iff :
    HasConfidenceCoverage P C α ↔
      ∀ θ, MeasurableSet {x | θ ∈ C x} ∧ 1 - α ≤ (P θ).real {x | θ ∈ C x} := Iff.rfl

namespace HasConfidenceCoverage

/-- Coverage $`1 - \alpha` from measurability and the probability bound at every {lean}`θ`. -/
theorem mk (hm : ∀ θ, MeasurableSet {x | θ ∈ C x})
    (hle : ∀ θ, 1 - α ≤ (P θ).real {x | θ ∈ C x}) : HasConfidenceCoverage P C α :=
  hasConfidenceCoverage_iff.2 fun θ ↦ ⟨hm θ, hle θ⟩

/-- For a confidence set with coverage, the event that it covers {lean}`θ` is measurable. -/
theorem measurableSet (h : HasConfidenceCoverage P C α) (θ : Θ) :
    MeasurableSet {x | θ ∈ C x} :=
  (hasConfidenceCoverage_iff.1 h θ).1

/-- A confidence set of coverage $`1 - \alpha` covers {lean}`θ` with {lean}`P θ`-probability at
least $`1 - \alpha`. -/
theorem le_measureReal (h : HasConfidenceCoverage P C α) (θ : Θ) :
    1 - α ≤ (P θ).real {x | θ ∈ C x} :=
  (hasConfidenceCoverage_iff.1 h θ).2

/-- Coverage $`1 - \alpha` implies coverage $`1 - \beta` for every $`\beta \ge \alpha`. -/
theorem mono (h : HasConfidenceCoverage P C α) (hαβ : α ≤ β) : HasConfidenceCoverage P C β :=
  .mk h.measurableSet fun θ ↦ (sub_le_sub_left hαβ 1).trans (h.le_measureReal θ)

end HasConfidenceCoverage

/-- The empty confidence set has coverage $`1 - \alpha` iff $`1 \le \alpha`, for a nonempty
parameter type. -/
@[simp]
theorem hasConfidenceCoverage_empty_iff [Nonempty Θ] :
    HasConfidenceCoverage P (fun _ ↦ ∅) α ↔ 1 ≤ α := by
  simp [hasConfidenceCoverage_iff]

/-- The confidence set of all parameters has coverage $`1 - \alpha` iff $`0 \le \alpha`, for a
nonempty parameter type and probability laws. -/
@[simp]
theorem hasConfidenceCoverage_univ_iff [Nonempty Θ] [∀ θ, IsProbabilityMeasure (P θ)] :
    HasConfidenceCoverage P (fun _ ↦ univ) α ↔ 0 ≤ α := by
  simp [hasConfidenceCoverage_iff]

end API

/-- The confidence set obtained by *inverting tests* with rejection regions
$`\operatorname{reject}(\theta)`: at {lean}`x` it contains the parameters $`\theta` whose test does
not reject. -/
def confidenceSetOfTests (reject : Θ → Set X) (x : X) : Set Θ :=
  {θ | x ∉ reject θ}

omit [MeasurableSpace X] in
/-- A parameter lies in the inverted confidence set at {lean}`x` iff its test does not reject at
{lean}`x`. -/
@[simp]
theorem mem_confidenceSetOfTests {reject : Θ → Set X} {x : X} {θ : Θ} :
    θ ∈ confidenceSetOfTests reject x ↔ x ∉ reject θ := Iff.rfl

/-- *Duality of confidence sets and tests*: {lean}`C` has coverage $`1 - \alpha` iff for every
$`\theta` the nonrandomized test rejecting on $`\{x \mid \theta \notin C(x)\}` has level {lean}`α`
for the null hypothesis $`\{\theta\}`. -/
theorem hasConfidenceCoverage_iff_forall_hasTestLevel [∀ θ, IsProbabilityMeasure (P θ)]
    {C : X → Set Θ} {α : ℝ} :
    HasConfidenceCoverage P C α ↔
      ∀ θ, HasTestLevel P {θ} α ({x | θ ∉ C x}.indicator 1) := by
  refine forall_congr' fun θ ↦ ?_
  have hcompl : {x | θ ∉ C x} = {x | θ ∈ C x}ᶜ := rfl
  rw [hasTestLevel_iff, hcompl, isStatisticalTest_indicator_one_iff, MeasurableSet.compl_iff,
    forall_mem_singleton]
  refine and_congr_right fun hm ↦ ?_
  rw [testPower_indicator_one hm.compl, measureReal_compl hm, probReal_univ, sub_le_comm]

/-- A confidence set {lean}`C` of coverage $`1 - \alpha` gives, at every {lean}`θ` whose law
{lean}`P θ` is a probability measure, the nonrandomized test of level {lean}`α` for the null
hypothesis $`\{\theta\}` that rejects on {lean}`{x | θ ∉ C x}`. Only the law at {lean}`θ` needs to
be normalized. -/
theorem HasConfidenceCoverage.hasTestLevel {C : X → Set Θ} {α : ℝ}
    (h : HasConfidenceCoverage P C α) (θ : Θ) [IsProbabilityMeasure (P θ)] :
    HasTestLevel P {θ} α ({x | θ ∉ C x}.indicator 1) := by
  have hcompl : {x | θ ∉ C x} = {x | θ ∈ C x}ᶜ := rfl
  have hm := (h.measurableSet θ).compl
  rw [hcompl]
  refine .mk (isStatisticalTest_indicator_one_iff.2 hm) fun θ' hθ' ↦ ?_
  rw [mem_singleton_iff.1 hθ', testPower_indicator_one hm, measureReal_compl (h.measurableSet θ),
    probReal_univ]
  linarith [h.le_measureReal θ]

/-- *Inverting level-{lean}`α` tests*: if for every {lean}`θ` the nonrandomized test with rejection
region {lean}`reject θ` has level {lean}`α` for the null hypothesis $`\{\theta\}`, then the
parameters not rejected at $`x` form a confidence set of coverage $`1 - \alpha`. -/
theorem hasConfidenceCoverage_confidenceSetOfTests [∀ θ, IsProbabilityMeasure (P θ)]
    {reject : Θ → Set X} {α : ℝ} (h : ∀ θ, HasTestLevel P {θ} α ((reject θ).indicator 1)) :
    HasConfidenceCoverage P (confidenceSetOfTests reject) α :=
  hasConfidenceCoverage_iff_forall_hasTestLevel.2 fun θ ↦ by
    simpa only [mem_confidenceSetOfTests, not_not, ofPred_mem_eq] using h θ

end TauCeti
