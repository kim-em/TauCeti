/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the reduced boundary lie in the support of $`H^{n-1} \llcorner \partial^* s`

Let $`\Omega` be an open set of a finite-dimensional real inner product space $`E` of dimension
$`n \ge 2` and $`s` a set. Every point $`x` of the reduced boundary $`\partial\cdot s` lies in the
support of the measure $`H^{n-1} \llcorner \partial^* s`
({forward}`TauCeti.reducedBoundary_subset_support_restrict`): $`x` lies in the support of the
perimeter measure $`|D\chi_s|` ({name}`TauCeti.variationMeasure_preimage_closedBall_ne_zero`), which
is $`H^{n-1} \llcorner \partial^* s` by De Giorgi's theorem
({name}`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`).

Consequently $`\partial\cdot s` lies in the closure of any set $`T` containing $`H^{n-1}`-almost
every point of $`\partial\cdot s` ({forward}`TauCeti.reducedBoundary_subset_closure_inter_of_ae`),
so the closure of $`\partial\cdot s` is the closure of $`\partial\cdot s \cap T`
({forward}`TauCeti.closure_reducedBoundary_eq_closure_inter_of_ae`): the closure of the reduced
boundary does not see $`H^{n-1}`-null subsets of it.
-/

public section

open MeasureTheory TopologicalSpace Set Metric Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {s T : Set E}

/-- *The reduced boundary lies in the support of its Hausdorff measure.* In dimension $`n \ge 2`,
every point of $`\partial\cdot s` lies in the support of $`H^{n-1} \llcorner \partial^* s`. -/
theorem reducedBoundary_subset_support_restrict (hn : 2 ≤ finrank ℝ E) :
    reducedBoundary volume Ω s ⊆
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)).support := by
  intro x hx
  rw [Metric.nhds_basis_closedBall.mem_measureSupport]
  intro r hr
  rw [restrict_reducedBoundary_apply hn measurableSet_closedBall, pos_iff_ne_zero]
  exact variationMeasure_preimage_closedBall_ne_zero hx hr

/-- In dimension $`n \ge 2`, the reduced boundary $`\partial\cdot s` lies in the closure of
$`\partial\cdot s \cap T` for every set {lean}`T` containing $`H^{n-1}`-almost every point of
$`\partial\cdot s`. -/
theorem reducedBoundary_subset_closure_inter_of_ae (hn : 2 ≤ finrank ℝ E)
    (hT : ∀ᵐ y ∂μHE[finrank ℝ E - 1], y ∈ reducedBoundary volume Ω s → y ∈ T) :
    reducedBoundary volume Ω s ⊆ closure (reducedBoundary volume Ω s ∩ T) := by
  intro x hx
  have hx' := reducedBoundary_subset_support_restrict hn hx
  have hae : reducedBoundary volume Ω s =ᵐ[μHE[finrank ℝ E - 1]]
      (reducedBoundary volume Ω s ∩ T : Set E) := by
    filter_upwards [hT] with y hy
    exact ⟨fun h => ⟨h, hy h⟩, fun h => h.1⟩
  rw [Measure.restrict_congr_set hae] at hx'
  exact (Measure.support_restrict_subset hx').1

/-- In dimension $`n \ge 2`, the closure of the reduced boundary $`\partial\cdot s` is the closure
of $`\partial\cdot s \cap T` for every set {lean}`T` containing $`H^{n-1}`-almost every point of
$`\partial\cdot s`. -/
theorem closure_reducedBoundary_eq_closure_inter_of_ae (hn : 2 ≤ finrank ℝ E)
    (hT : ∀ᵐ y ∂μHE[finrank ℝ E - 1], y ∈ reducedBoundary volume Ω s → y ∈ T) :
    closure (reducedBoundary volume Ω s) = closure (reducedBoundary volume Ω s ∩ T) :=
  (closure_minimal (reducedBoundary_subset_closure_inter_of_ae hn hT) isClosed_closure).antisymm
    (closure_mono inter_subset_left)

end TauCeti
