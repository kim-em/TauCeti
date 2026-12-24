/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.ShannonMcMillanBreiman
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The Shannon–McMillan–Breiman theorem in $`\mathbb{R}\ge0\infty`

The Shannon–McMillan–Breiman theorem for a finite partition
({name}`TauCeti.ae_tendsto_neg_log_measureReal_div_informationRate`) is stated with the real
information $`-\log \mu(P^n(x))`, where $`P^n(x)` is the atom of the length-$`n` itinerary
containing $`x` and $`\log 0 = 0`. This file states it with the extended information
$`\operatorname{atomInformation}(\mu(P^n(x))) / n` in $`\mathbb{R}\ge0\infty`, which is $`\infty` on
atoms of measure zero, and proves that the two forms agree: almost every point lies only in atoms of
positive measure, where
$`\operatorname{atomInformation}(\mu(s)) = \operatorname{ENNReal.ofReal}(-\log \mu(s))`
({forward}`TauCeti.atomInformation_div_eq_ofReal_neg_log_measureReal_div`). The limit is
{name}`ENNReal.ofReal` of $`g_P`
({forward}`TauCeti.ae_tendsto_atomInformation_div_informationRate`), and for ergodic $`T` the
entropy rate $`h_{\mu}(T, P)` itself
({forward}`TauCeti.ae_tendsto_atomInformation_div_partitionEntropyRate`).

## Main results

* {forward}`TauCeti.atomInformation_div_eq_ofReal_neg_log_measureReal_div`: agreement of the
  extended and the real information quotients on sets of positive measure.
* {forward}`TauCeti.ae_tendsto_atomInformation_div_informationRate`,
  {forward}`TauCeti.ae_tendsto_atomInformation_div_partitionEntropyRate`: the theorem in
  $`\mathbb{R}\ge0\infty`.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- For a set {lean}`s` of positive measure and $`n \ne 0`, the extended information quotient
{lean}`atomInformation (μ s) / n` is {lean}`ENNReal.ofReal (-log (μ.real s) / n)`. For $`n = 0` the
left side is $`\infty` unless {lean}`1 ≤ μ s`, while the right side is $`0`. -/
theorem atomInformation_div_eq_ofReal_neg_log_measureReal_div {s : Set X} (hs : μ s ≠ 0) {n : ℕ}
    (hn : n ≠ 0) :
    atomInformation (μ s) / n = ENNReal.ofReal (-log (μ.real s) / n) := by
  rw [atomInformation_of_ne_zero hs, measureReal_def,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), ENNReal.ofReal_natCast]

section SMB

variable [MeasurableSpace ι] {T : X → X} {a : X → ι}

/-- *The Shannon–McMillan–Breiman theorem in $`\mathbb{R}\ge0\infty`.* For a measure-preserving map
{lean}`T` of a probability space and a measurable label {lean}`a` with finitely many values,
$`\operatorname{atomInformation}(\mu(P^n(x))) / n` converges almost everywhere to
{name}`ENNReal.ofReal` of {lean}`TauCeti.informationRate μ T a` at $`x`. -/
theorem ae_tendsto_atomInformation_div_informationRate [Finite ι] [MeasurableSingletonClass ι]
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (ha : Measurable a) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        atomInformation (μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) /
          n) atTop (𝓝 (ENNReal.ofReal (informationRate μ T a x))) := by
  have hpos : ∀ᵐ x ∂μ, ∀ n,
      μ.real (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≠ 0 :=
    ae_all_iff.2 fun n ↦ ae_measureReal_preimage_ne_zero
  filter_upwards [ae_tendsto_neg_log_measureReal_div_informationRate hT ha, hpos] with x hx hpos
  refine ((ENNReal.continuous_ofReal.tendsto _).comp hx).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hμ : μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}) ≠ 0 :=
    fun h ↦ hpos n (by simp [Measure.real, h])
  rw [Function.comp_apply, atomInformation_div_eq_ofReal_neg_log_measureReal_div hμ hn]

/-- *The Shannon–McMillan–Breiman theorem in $`\mathbb{R}\ge0\infty`, ergodic form.* For an ergodic
measure-preserving map {lean}`T` of a probability space and a measurable label {lean}`a` with
finitely many values, $`\operatorname{atomInformation}(\mu(P^n(x))) / n` converges almost everywhere
to the entropy rate $`h_{\mu}(T, P)`. -/
theorem ae_tendsto_atomInformation_div_partitionEntropyRate [Finite ι]
    [MeasurableSingletonClass ι] [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦
        atomInformation (μ (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) /
          n) atTop (𝓝 (partitionEntropyRate μ T a)) := by
  filter_upwards [ae_tendsto_atomInformation_div_informationRate hT.toMeasurePreserving ha,
    informationRate_ae_eq_partitionEntropyRate hT ha] with x hx hc
  rwa [hc, ENNReal.ofReal_toReal (partitionEntropyRate_ne_top_of_finite a)] at hx

end SMB

end TauCeti
