/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutoffs nested between cutoffs in a chart

Localizing an operator in a chart $`e` repeatedly needs a cutoff between two given ones. If
$`\psi = 1` near the support of $`\varphi`, some cutoff $`\chi` is $`1` near the support of
$`\varphi` while, read on the manifold through the chart, $`\chi \psi = \chi` and $`1 - \psi` and
$`\chi` have disjoint supports
({forward}`OpenPartialHomeomorph.exists_complexCutoffPullback_mul_eq_and_disjoint`). A
pseudodifferential operator $`P` then splits as
$`(1 - \psi) P = (1 - \psi) P \chi + (1 - \psi) P (1 - \chi)`, where $`(1 - \psi) P \chi` is
smoothing.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold Distributions

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {e : OpenPartialHomeomorph M E}

/-- *A cutoff around a test of any order.* If $`\psi = 1` near the support of {lean}`φ`, a cutoff
$`\chi` is $`1` near the support of {lean}`φ` while, read on {lean}`M` through the chart,
$`\psi = 1` on the support of $`\chi` ($`\chi \psi = \chi`) and $`1 - \psi` and $`\chi` have
disjoint supports. -/
theorem exists_complexCutoffPullback_mul_eq_and_disjoint
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
    {φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)} {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hφψ : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1) :
    ∃ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ), (∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) ∧
      e.complexCutoffPullback he χ 1 * e.complexCutoffPullback he ψ 1 =
        e.complexCutoffPullback he χ 1 ∧
      Disjoint (tsupport ⇑(1 - e.complexCutoffPullback he ψ 1))
        (tsupport (e.complexCutoffPullback he χ 1)) := by
  obtain ⟨χ, -, hχφ, hψχ⟩ := φ.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤)
    (W := {y | ψ y = 1}) hφψ
  exact ⟨χ, hχφ,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun _ hy ↦ Set.mem_ofPred.1 (subset_of_mem_nhdsSet hψχ hy),
    (disjoint_tsupport_complexCutoffPullback_one_sub he hψχ).symm⟩

end OpenPartialHomeomorph
