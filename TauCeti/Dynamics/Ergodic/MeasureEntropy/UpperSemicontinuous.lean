/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Expansive
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Dynamics.Ergodic.MeasureEntropy.WeakConvergence
import TauCeti.InformationTheory.LabelEntropy.WeakConvergence
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Measure.SmallPartition
import scripts.DocRoles

set_option doc.verso true

/-!
# Upper semicontinuity of the entropy map for expansive maps

On the invariant probabilities of a continuous map, carrying the weak topology, the Kolmogorov–Sinai
entropy $`\nu \mapsto h_{\nu}(T)` need not be upper semicontinuous. It is when the map is expansive.
Upper semicontinuity is what turns the variational principle into the existence of equilibrium
states and of measures of maximal entropy.

The entropy rate of a finite label is the infimum over $`n` of $`H_{\eta}(\xi^n) / n`. If the atoms
of $`\xi` have $`\nu`-null frontiers, so do the atoms of each itinerary $`\xi^n` for invariant
$`\nu`, so weak convergence $`\eta \to \nu` gives $`H_{\eta}(\xi^n) \to H_{\nu}(\xi^n)` for each
$`n`. An infimum of functions continuous at $`\nu` is upper semicontinuous at $`\nu`. For expansive
dynamics every label with atoms smaller than an expansivity constant is a generator for every
invariant probability, so its rate is the entropy, and around each $`\nu` such a label with
$`\nu`-null frontiers exists.

## Main results

* {forward}`TauCeti.upperSemicontinuousAt_partitionEntropyRate`: for a continuous map and a finite
  label whose atoms have null frontiers for an invariant probability $`\nu`, the entropy rate of the
  label is upper semicontinuous at $`\nu`.
* {forward}`TauCeti.IsPositivelyExpansive.upperSemicontinuousOn_measureEntropy`: the entropy map of
  a continuous positively expansive map of a compact metric space is upper semicontinuous on its
  invariant probabilities.
* {forward}`TauCeti.IsExpansive.upperSemicontinuousOn_measureEntropy`: the same for an expansive
  homeomorphism, given as a continuous permutation.

## References

* P. Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 8.2.
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

section Rate

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] [Finite ι] {T : X → X}

/-- For a continuous map {lean}`T`, the entropy rate of a finite label {lean}`a` is upper
semicontinuous, in the weak topology on probability measures, at every invariant probability
{lean}`ν` for which the atoms of {lean}`a` have null frontiers. -/
theorem upperSemicontinuousAt_partitionEntropyRate (hT : Continuous T)
    {ν : ProbabilityMeasure X} (hν : MeasurePreserving T ν ν) {a : X → ι}
    (ha : ∀ i, (ν : Measure X) (frontier (a ⁻¹' {i})) = 0) :
    UpperSemicontinuousAt
      (fun η : ProbabilityMeasure X ↦ partitionEntropyRate (η : Measure X) T a) ν := by
  have := Fintype.ofFinite ι
  simp only [partitionEntropyRate_def]
  refine upperSemicontinuousAt_iInf fun n ↦ ContinuousAt.upperSemicontinuousAt ?_
  have h := tendsto_labelEntropy_of_null_frontier tendsto_id (iteratedPartitionLabel T a (n + 1))
    (null_frontier_preimage_iteratedPartitionLabel hT hν ha)
  simp only [ContinuousAt, countablePartitionEntropy_eq_ofReal_labelEntropy]
  exact ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal h) (.inr (Nat.cast_add_one_ne_zero n))

end Rate

section Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {δ : ℝ}

/-- If every finite measurable label whose fibres have diameter at most $`\delta > 0` computes the
entropy of every invariant probability, then entropy is upper semicontinuous on the invariant
probabilities. -/
private theorem upperSemicontinuousOn_measureEntropy_of_forall_small (hT : Continuous T)
    (hδ : 0 < δ)
    (h : ∀ (m : ℕ) (a : X → Fin m), Measurable a → (∀ x y, a x = a y → dist x y ≤ δ) →
      ∀ η ∈ invariantProbabilities T,
        measureEntropy (η : Measure X) T = partitionEntropyRate (η : Measure X) T a) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T) := by
  intro ν hν
  obtain ⟨m, a, ha, hdiam, hnull⟩ := (ν : Measure X).exists_partition_diam_lt_null_frontier hδ
  have hsmall (x y : X) (hxy : a x = a y) : dist x y ≤ δ :=
    (dist_le_diam_of_mem isBounded_of_compactSpace rfl hxy.symm).trans (hdiam _).le
  have husc := continuous_coe_ennreal_ereal.continuousAt.comp_upperSemicontinuousAt
    (upperSemicontinuousAt_partitionEntropyRate hT (mem_invariantProbabilities.1 hν) hnull)
    fun _ _ hle ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 hle
  refine (husc.upperSemicontinuousWithinAt _).congr_of_eventuallyEq hν ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp [h m a ha hsmall η hη]

/-- The entropy map $`\nu \mapsto h_{\nu}(T)` of a continuous positively expansive map of a compact
metric space is upper semicontinuous on the invariant probabilities, with the weak topology. -/
theorem IsPositivelyExpansive.upperSemicontinuousOn_measureEntropy
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T) :=
  upperSemicontinuousOn_measureEntropy_of_forall_small hT hδ fun _ _ ha hsmall _ hη ↦
    h.measureEntropy_eq_partitionEntropyRate_of_finite (mem_invariantProbabilities.1 hη) ha hsmall

/-- The entropy map $`\nu \mapsto h_{\nu}(T)` of an expansive homeomorphism {lean}`T` of a compact
metric space is upper semicontinuous on the invariant probabilities, with the weak topology. The
inverse of the continuous permutation {lean}`T` is automatically continuous, since {lean}`X` is
compact and Hausdorff. -/
theorem IsExpansive.upperSemicontinuousOn_measureEntropy {T : Equiv.Perm X}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T) := by
  let e : X ≃ᵐ X := (hT.homeoOfEquivCompactToT2 (f := T)).toMeasurableEquiv
  exact upperSemicontinuousOn_measureEntropy_of_forall_small hT hδ fun _ _ ha hsmall _ hη ↦
    h.measureEntropy_eq_partitionEntropyRate_of_finite (e := e)
      (mem_invariantProbabilities.1 hη) ha hsmall

end Metric

end TauCeti
