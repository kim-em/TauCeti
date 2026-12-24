/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.IncreasingSigmaAlgebras
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
public import TauCeti.InformationTheory.PartitionEntropy.Mismatch
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.MeasureTheory.Measure.MonotoneApproximation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kolmogorov–Sinai theorem for one-sided generators

A measurable countable label $`\xi` of finite entropy is a one-sided generator of a
measure-preserving map $`T` when the σ-algebras of the labels $`\xi \circ T^k`, $`k : \mathbb{N}`,
generate the σ-algebra of $`X` modulo $`\mu`-null sets. The Kolmogorov–Sinai theorem says that the
entropy rate of such a generator is the Kolmogorov–Sinai entropy: $`h_{\mu}(T) = h_{\mu}(T, \xi)`.

The proof approximates every finite label $`\eta` by labels $`b` that factor through a finite
itinerary of $`\xi` ({name}`TauCeti.exists_measure_ne_le_of_monotone`, applied to the increasing
σ-algebras of the itineraries): the probability that $`\eta` and $`b` disagree can be made
arbitrarily small, and then so can the conditional entropy $`H(\eta | b)`
({name}`TauCeti.tendsto_countablePartitionEntropy_mismatchLabel`). The bound
$`h(T, \eta) \le h(T, b) + H(\eta | b)` of
{name}`TauCeti.partitionEntropyRate_le_add_conditionalPartitionEntropy`, the bound
$`h(T, \operatorname{join}_N \xi) \le h(T, \xi)` of
{name}`TauCeti.partitionEntropyRate_iteratedPartitionLabel_le`, and the finite-partition formula
{name}`TauCeti.measureEntropy_eq_iSup_fin` then give the theorem.

The approximation and the rate bound hold for any increasing sequence of labels whose σ-algebras
generate ({forward}`TauCeti.exists_measure_ne_comp_le_of_monotone`,
{name}`TauCeti.partitionEntropyRate_le_of_monotone_comap`); the two-sided theorem in
{module -checked}`TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator` applies them to
windows.

## Main results

* {forward}`TauCeti.exists_measure_ne_comp_le_of_monotone`: approximation through increasing
  generating labels.
* {forward}`TauCeti.exists_measure_ne_comp_iteratedPartitionLabel_le`: for a one-sided generator
  $`\xi`, every measurable finite label agrees, outside a set of small measure, with a label
  factoring through an itinerary of $`\xi`.
* {forward}`TauCeti.partitionEntropyRate_le_of_generator`: $`h(T, \eta) \le h(T, \xi)` for every
  measurable finite label $`\eta` and one-sided generator $`\xi`.
* {forward}`TauCeti.measureEntropy_eq_partitionEntropyRate_of_generator`: the Kolmogorov–Sinai
  theorem for one-sided generators.

## References

* O. Sarig, _Lecture Notes on Ergodic Theory_, 2023, Definition 4.4 and Theorem 4.4, p. 111
  (a one-sided generator there is a strong generator). Entropies there are in base 2; here they
  use natural logarithms.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {mX : MeasurableSpace X} {μ : Measure X} {T : X → X}

/-- *Approximation through an increasing sequence of labels.* Let $`\zeta N` be measurable labels
whose σ-algebras increase and generate the σ-algebra of {lean}`X` modulo {lean}`μ`-null sets. Every
measurable label {lean}`η` into a finite type is approximated by labels factoring through some
$`\zeta N`: for $`\varepsilon > 0` there are $`N` and $`g` with
$`\mu\{\eta \ne g \circ \zeta N\} \le \operatorname{card}(\kappa) \cdot \varepsilon`. -/
theorem exists_measure_ne_comp_le_of_monotone [IsFiniteMeasure μ] {α : ℕ → Type*}
    [∀ N, MeasurableSpace (α N)] {ζ : ∀ N, X → α N} (hζ : ∀ N, Measurable (ζ N))
    (hmono : Monotone fun N ↦ MeasurableSpace.comap (ζ N) inferInstance)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ N, MeasurableSpace.comap (ζ N) inferInstance] t ∧ s =ᵐ[μ] t)
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ}
    (hη : Measurable η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (g : α N → κ), μ {x | η x ≠ g (ζ N x)} ≤ Fintype.card κ * ε := by
  obtain ⟨N, b, hb, hlt⟩ :=
    exists_measure_ne_le_of_monotone hmono (fun N ↦ (hζ N).comap_le) hgen hη hε
  -- Each fiber of `b` is measurable for the σ-algebra of `ζ N`, so `b` factors through `ζ N`.
  have hbm : Measurable[MeasurableSpace.comap (ζ N) inferInstance] b := by
    let := MeasurableSpace.comap (ζ N) inferInstance
    exact measurable_to_countable' hb
  refine ⟨N, Function.extend (ζ N) b fun _ ↦ Classical.arbitrary κ, ?_⟩
  simpa only [hbm.factorsThrough.extend_apply] using hlt

/-- *Approximation through itineraries.* Let {lean}`ξ` be a measurable label whose shifted labels
$`\xi \circ T^k` generate the σ-algebra of {lean}`X` modulo {lean}`μ`-null sets. Every measurable
label {lean}`η` into a finite type is approximated by labels factoring through an itinerary of
{lean}`ξ`: for $`\varepsilon > 0` there are $`N` and $`g` with
$`\mu\{\eta \ne g \circ \operatorname{join}_N \xi\} \le \operatorname{card}(\kappa) \cdot \varepsilon`.
-/
theorem exists_measure_ne_comp_iteratedPartitionLabel_le [IsFiniteMeasure μ] (hT : Measurable T)
    [MeasurableSpace ι] {ξ : X → ι} (hξ : Measurable ξ)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) ‹_›] t ∧ s =ᵐ[μ] t)
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ}
    (hη : Measurable η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (g : (Fin N → ι) → κ),
      μ {x | η x ≠ g (iteratedPartitionLabel T ξ N x)} ≤ Fintype.card κ * ε :=
  exists_measure_ne_comp_le_of_monotone (measurable_iteratedPartitionLabel hT hξ)
    (monotone_comap_iteratedPartitionLabel T ξ)
    (fun s hs ↦ (hgen s hs).imp fun _ ht ↦
      ⟨iSup_comap_iterate_le_iSup_comap_iteratedPartitionLabel T ξ _ ht.1, ht.2⟩) hη hε

/-- The entropy rate of a measurable finite label is at most that of a one-sided generator. -/
theorem partitionEntropyRate_le_of_generator [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ξ : X → ι} (hξ : Measurable ξ)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) ‹_›] t ∧ s =ᵐ[μ] t)
    [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {η : X → κ}
    (hη : Measurable η) :
    partitionEntropyRate μ T η ≤ partitionEntropyRate μ T ξ :=
  partitionEntropyRate_le_of_monotone_comap hT (measurable_iteratedPartitionLabel hT.measurable hξ)
    (monotone_comap_iteratedPartitionLabel T ξ)
    (fun s hs ↦ (hgen s hs).imp fun _ ht ↦
      ⟨iSup_comap_iterate_le_iSup_comap_iteratedPartitionLabel T ξ _ ht.1, ht.2⟩)
    (partitionEntropyRate_iteratedPartitionLabel_le hT hξ) hη

/-- *The Kolmogorov–Sinai theorem.* Let {lean}`T` preserve a probability measure {lean}`μ`, and let
{lean}`ξ` be a measurable countable label of finite entropy that is a one-sided generator: the
σ-algebras of the labels $`\xi \circ T^k`, $`k : \mathbb{N}`, generate the σ-algebra of {lean}`X`
modulo {lean}`μ`-null sets. Then the Kolmogorov–Sinai entropy is the entropy rate of {lean}`ξ`
(Sarig 2023, Theorem 4.4). -/
theorem measureEntropy_eq_partitionEntropyRate_of_generator [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ξ : X → ι} (hξ : Measurable ξ) (hH : countablePartitionEntropy μ ξ ≠ ∞)
    (hgen : ∀ s : Set X, MeasurableSet s → ∃ t : Set X,
      MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap (fun x ↦ ξ (T^[k] x)) ‹_›] t ∧ s =ᵐ[μ] t) :
    measureEntropy μ T = partitionEntropyRate μ T ξ := by
  refine le_antisymm ?_ (partitionEntropyRate_le_measureEntropy_of_countable T hξ hH)
  rw [measureEntropy_eq_iSup_fin hT]
  exact iSup₂_le fun n η ↦ iSup_le fun hη ↦ partitionEntropyRate_le_of_generator hT hξ hgen hη

end TauCeti
