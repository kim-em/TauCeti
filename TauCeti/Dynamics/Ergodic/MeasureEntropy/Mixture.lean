/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.InformationTheory.PartitionEntropy.Mixture
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import scripts.DocRoles

set_option doc.verso true

/-!
# Entropy of mixtures of invariant probabilities

For probability measures $`\mu`, $`\nu` and $`a \in [0, 1]` (in $`\mathbb{R}\ge0\infty`), write
$`m = a \cdot \mu + (1 - a) \cdot \nu` for their mixture. For a measurable countable label $`\xi`,
the entropy $`H_m(\xi)` lies between $`a H_{\mu}(\xi) + (1 - a) H_{\nu}(\xi)` and that value plus
the bounded error
$`\operatorname{binEntropy}(a) = \operatorname{negMulLog}(a) + \operatorname{negMulLog}(1 - a)`
({name}`TauCeti.mul_add_mul_le_countablePartitionEntropy_smul_add_smul` and
{name}`TauCeti.countablePartitionEntropy_smul_add_smul_le`). Applied to itineraries and divided by
$`n`, the error disappears, so entropy rates are affine in the measure:
$`h_m(T, \xi) = a h_{\mu}(T, \xi) + (1 - a) h_{\nu}(T, \xi)` when $`T` preserves $`\mu` and $`\nu`.
Taking suprema gives $`h_m(T) \le a h_{\mu}(T) + (1 - a) h_{\nu}(T)`.

The reverse inequality needs a single label that is good for $`\mu` and for $`\nu` at once. By the
finite-partition formula ({name}`TauCeti.measureEntropy_eq_iSup_fin`) it suffices to compare finite
labels $`\xi` and $`\eta`: their join $`x \mapsto (\xi x, \eta x)` refines both, so
$`a h_{\mu}(T, \xi) + (1 - a) h_{\nu}(T, \eta) \le a h_{\mu}(T, \xi \lor \eta) + (1 - a) h_{\nu}(T, \xi \lor \eta) = h_m(T, \xi \lor \eta)`.
Together, the Kolmogorov–Sinai entropy is affine on invariant probabilities.

## Main results

* {forward}`TauCeti.partitionEntropyRate_smul_add_smul`:
  $`h_m(T, \xi) = a h_{\mu}(T, \xi) + (1 - a) h_{\nu}(T, \xi)`.
* {forward}`TauCeti.measureEntropy_smul_add_smul_le`:
  $`h_m(T) \le a h_{\mu}(T) + (1 - a) h_{\nu}(T)`.
* {forward}`TauCeti.le_measureEntropy_smul_add_smul`:
  $`a h_{\mu}(T) + (1 - a) h_{\nu}(T) \le h_m(T)`.
* {forward}`TauCeti.measureEntropy_smul_add_smul`: $`h_m(T) = a h_{\mu}(T) + (1 - a) h_{\nu}(T)`.

## References

* O. Sarig, _Lecture Notes on Ergodic Theory_, 2023, Problem 4.6, p. 130.
-/

public section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {mX : MeasurableSpace X} {μ ν : Measure X} {a : ℝ≥0∞}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {T : X → X}

/-- *Affinity of entropy rates.* For a map preserving the probability measures {lean}`μ` and
{lean}`ν` and a measurable countable label {lean}`ξ`, the entropy rate under the mixture
$`a \cdot \mu + (1 - a) \cdot \nu` is $`a h_{\mu}(T, \xi) + (1 - a) h_{\nu}(T, \xi)`. -/
theorem partitionEntropyRate_smul_add_smul (ha : a ≤ 1) (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) {ξ : X → ι} (hξ : Measurable ξ) :
    partitionEntropyRate (a • μ + (1 - a) • ν) T ξ =
      a * partitionEntropyRate μ T ξ + (1 - a) * partitionEntropyRate ν T ξ := by
  have ha' : a ≠ ∞ := ha.trans_lt ENNReal.one_lt_top |>.ne
  have := MeasureTheory.isProbabilityMeasure_smul_add_smul (add_tsub_cancel_of_le ha) μ ν
  set c := ENNReal.ofReal (binEntropy a.toReal)
  have hb := measurable_iteratedPartitionLabel hμ.measurable hξ
  set g : ℕ → ℝ≥0∞ := fun n ↦
    a * (countablePartitionEntropy μ (iteratedPartitionLabel T ξ n) / n) +
      (1 - a) * (countablePartitionEntropy ν (iteratedPartitionLabel T ξ n) / n)
  have hg : Tendsto g atTop
      (𝓝 (a * partitionEntropyRate μ T ξ + (1 - a) * partitionEntropyRate ν T ξ)) :=
    (ENNReal.Tendsto.const_mul (tendsto_partitionEntropyRate hμ hξ) (Or.inr ha')).add
      (ENNReal.Tendsto.const_mul (tendsto_partitionEntropyRate hν hξ) (Or.inr (by simp)))
  have hc : Tendsto (fun n : ℕ ↦ c * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofReal_ne_top)
  have hgc := hg.add hc
  rw [add_zero] at hgc
  have hsplit : ∀ n : ℕ, (a * countablePartitionEntropy μ (iteratedPartitionLabel T ξ n) +
      (1 - a) * countablePartitionEntropy ν (iteratedPartitionLabel T ξ n)) / n = g n :=
    fun n ↦ by simp only [g, ENNReal.add_div, mul_div_assoc]
  refine tendsto_nhds_unique
    (tendsto_partitionEntropyRate ((hμ.smul_measure a).add_measure (hν.smul_measure (1 - a))) hξ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hg hgc (fun n ↦ ?_) (fun n ↦ ?_))
  · rw [← hsplit]
    exact ENNReal.div_le_div_right
      (mul_add_mul_le_countablePartitionEntropy_smul_add_smul ha _) _
  · refine (ENNReal.div_le_div_right
      (countablePartitionEntropy_smul_add_smul_le ha (hb n)) _).trans_eq ?_
    rw [ENNReal.add_div, hsplit, div_eq_mul_inv]

/-- *Upper bound for mixtures.* For a map preserving the probability measures {lean}`μ` and
{lean}`ν`, $`h_{a \mu + (1 - a) \nu}(T) \le a h_{\mu}(T) + (1 - a) h_{\nu}(T)`. -/
theorem measureEntropy_smul_add_smul_le (ha : a ≤ 1) (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) :
    measureEntropy (a • μ + (1 - a) • ν) T ≤
      a * measureEntropy μ T + (1 - a) * measureEntropy ν T := by
  refine measureEntropy_le_iff.2 fun ξ hξ hfin ↦ ?_
  rw [partitionEntropyRate_smul_add_smul ha hμ hν hξ]
  have hlow := mul_add_mul_le_countablePartitionEntropy_smul_add_smul (μ := μ) (ν := ν) ha ξ
  refine add_le_add ?_ ?_
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    gcongr
    exact partitionEntropyRate_le_measureEntropy hξ (ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top hfin (le_add_right le_rfl |>.trans hlow)) ha0).ne
  · rcases eq_or_ne (1 - a) 0 with h0 | hb0
    · simp [h0]
    gcongr
    exact partitionEntropyRate_le_measureEntropy hξ (ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top hfin (le_add_left le_rfl |>.trans hlow)) hb0).ne

/-- The Kolmogorov–Sinai entropy of a measure-preserving map of a probability space is the
supremum of the entropy rates of its measurable finite labels, indexed by a nonempty type. -/
private theorem measureEntropy_eq_iSup_sigma (hT : MeasurePreserving T μ μ) :
    measureEntropy μ T =
      ⨆ p : Σ n : ℕ, {ξ : X → Fin n // Measurable ξ}, partitionEntropyRate μ T p.snd.val := by
  rw [measureEntropy_eq_iSup_fin hT, iSup_sigma]
  simp only [iSup_subtype]

/-- *Lower bound for mixtures.* For a map preserving the probability measures {lean}`μ` and
{lean}`ν`, $`a h_{\mu}(T) + (1 - a) h_{\nu}(T) \le h_{a \mu + (1 - a) \nu}(T)`. -/
theorem le_measureEntropy_smul_add_smul (ha : a ≤ 1) (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) :
    a * measureEntropy μ T + (1 - a) * measureEntropy ν T ≤
      measureEntropy (a • μ + (1 - a) • ν) T := by
  have : Nonempty (Σ n : ℕ, {ξ : X → Fin n // Measurable ξ}) :=
    ⟨⟨1, fun _ ↦ 0, measurable_const⟩⟩
  rw [measureEntropy_eq_iSup_sigma hμ, measureEntropy_eq_iSup_sigma hν, ENNReal.mul_iSup,
    ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun ⟨n, ξ, hξ⟩ ⟨k, η, hη⟩ ↦ ?_
  have hζ : Measurable fun x ↦ (ξ x, η x) := hξ.prodMk hη
  calc a * partitionEntropyRate μ T ξ + (1 - a) * partitionEntropyRate ν T η
      ≤ a * partitionEntropyRate μ T (fun x ↦ (ξ x, η x)) +
          (1 - a) * partitionEntropyRate ν T (fun x ↦ (ξ x, η x)) := by
        gcongr
        · exact partitionEntropyRate_comp_le T (fun x ↦ (ξ x, η x)) Prod.fst
        · exact partitionEntropyRate_comp_le T (fun x ↦ (ξ x, η x)) Prod.snd
    _ = partitionEntropyRate (a • μ + (1 - a) • ν) T (fun x ↦ (ξ x, η x)) :=
        (partitionEntropyRate_smul_add_smul ha hμ hν hζ).symm
    _ ≤ measureEntropy (a • μ + (1 - a) • ν) T :=
        partitionEntropyRate_le_measureEntropy_of_finite T hζ

/-- *Affinity of the Kolmogorov–Sinai entropy.* For a map preserving the probability measures
{lean}`μ` and {lean}`ν` and $`a \in [0, 1]`,
$`h_{a \mu + (1 - a) \nu}(T) = a h_{\mu}(T) + (1 - a) h_{\nu}(T)`. -/
theorem measureEntropy_smul_add_smul (ha : a ≤ 1) (hμ : MeasurePreserving T μ μ)
    (hν : MeasurePreserving T ν ν) :
    measureEntropy (a • μ + (1 - a) • ν) T =
      a * measureEntropy μ T + (1 - a) * measureEntropy ν T :=
  (measureEntropy_smul_add_smul_le ha hμ hν).antisymm (le_measureEntropy_smul_add_smul ha hμ hν)

end TauCeti
