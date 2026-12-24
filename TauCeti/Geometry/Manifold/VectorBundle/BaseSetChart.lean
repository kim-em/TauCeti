/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import scripts.DocRoles

set_option doc.verso true

/-!
# Preferred charts restricted to a trivialization domain

Over any nontrivially normed field, for a fibre bundle on a manifold with boundaryless model,
{forward}`TauCeti.baseSetChart` reads the preferred chart on the base set of the preferred
trivialization. Its coordinate map and inverse are those of the extended chart
({forward}`TauCeti.coe_baseSetChart`, {forward}`TauCeti.coe_baseSetChart_symm`). The target consists
of those chart coordinates whose inverse lies in the base set
({forward}`TauCeti.baseSetChart_target`). If the model is the normed space itself, the chart belongs
to the maximal atlas ({forward}`TauCeti.baseSetChart_mem_maximalAtlas`).
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace F]
  (V : M → Type*) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]

private theorem restr_chartAt_mem_maximalAtlas {n : ℕ∞ω} [IsManifold I n M] (x : M) :
    (chartAt H x).restr (trivializationAt F V x).baseSet ∈ IsManifold.maximalAtlas I n M :=
  restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x)
    (trivializationAt F V x).open_baseSet

variable [I.Boundaryless]

variable (I F) in
/-- The chart at {lean}`x`, restricted to the base set of the trivialization at {lean}`x` and read
in the model space. It is an open partial homeomorphism since the model is boundaryless. -/
def baseSetChart (x : M) : OpenPartialHomeomorph M E :=
  ((chartAt H x).restr (trivializationAt F V x).baseSet).extendTrans I (Homeomorph.refl E)

/-- The source of {lean}`baseSetChart F I V x` is the part of the chart source over the base set. -/
theorem baseSetChart_source (x : M) :
    (baseSetChart F I V x).source = (chartAt H x).source ∩ (trivializationAt F V x).baseSet := by
  rw [baseSetChart, OpenPartialHomeomorph.extendTrans_source,
    OpenPartialHomeomorph.restr_source' _ _ (trivializationAt F V x).open_baseSet]

/-- As a function, {lean}`baseSetChart F I V x` is the extended chart at {lean}`x`. -/
@[simp] theorem coe_baseSetChart (x : M) : ⇑(baseSetChart F I V x) = extChartAt I x := by
  rw [baseSetChart, OpenPartialHomeomorph.coe_extendTrans_refl, OpenPartialHomeomorph.extend_coe,
    extChartAt_coe, OpenPartialHomeomorph.restr_apply]

/-- As a function, the inverse of {lean}`baseSetChart F I V x` is the inverse of the extended chart,
even outside the restricted target. -/
@[simp]
theorem coe_baseSetChart_symm (x : M) : ⇑(baseSetChart F I V x).symm = (extChartAt I x).symm := by
  rw [baseSetChart, OpenPartialHomeomorph.coe_extendTrans_refl_symm,
    OpenPartialHomeomorph.extend_coe_symm, extChartAt_coe_symm,
    OpenPartialHomeomorph.restr_symm_apply]

/-- {lean}`baseSetChart F I V x` agrees with the extended chart at {lean}`x` on its source, the form
in which restrictions of the extended chart at {lean}`x` are taken as hypotheses. -/
theorem eqOn_baseSetChart_extChartAt (x : M) :
    EqOn (baseSetChart F I V x) (extChartAt I x) (baseSetChart F I V x).source :=
  fun y _ ↦ congrFun (coe_baseSetChart V x) y

/-- The extended chart at {lean}`x` inverts {lean}`baseSetChart F I V x` on its target. -/
theorem extChartAt_baseSetChart_symm (x : M) {z : E} (hz : z ∈ (baseSetChart F I V x).target) :
    extChartAt I x ((baseSetChart F I V x).symm z) = z := by
  rw [← coe_baseSetChart (F := F) V x, (baseSetChart F I V x).right_inv hz]

/-- The target of {lean}`baseSetChart F I V x` is the part of the target of the extended chart at
{lean}`x` whose preimage lies over the base set of the trivialization at {lean}`x`. -/
theorem baseSetChart_target (x : M) :
    (baseSetChart F I V x).target =
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (trivializationAt F V x).baseSet := by
  rw [← (baseSetChart F I V x).image_source_eq_target, coe_baseSetChart,
    baseSetChart_source, ← extChartAt_source I, PartialEquiv.image_source_inter_eq']

/-- The point {lean}`x` lies in the source of {lean}`baseSetChart F I V x`. -/
theorem mem_baseSetChart_source (x : M) : x ∈ (baseSetChart F I V x).source := by
  rw [baseSetChart_source]
  exact ⟨mem_chart_source H x, FiberBundle.mem_baseSet_trivializationAt' x⟩

/-- The source of {lean}`baseSetChart F I V x` lies in the base set of the trivialization at
{lean}`x`. -/
theorem baseSetChart_source_subset (x : M) :
    (baseSetChart F I V x).source ⊆ (trivializationAt F V x).baseSet := by
  rw [baseSetChart_source]
  exact inter_subset_right

/-- {lean}`baseSetChart F I V x` is $`C^n` on its source. -/
theorem contMDiffOn_baseSetChart {n : ℕ∞ω} [IsManifold I n M] (x : M) :
    ContMDiffOn I 𝓘(𝕜, E) n (baseSetChart F I V x) (baseSetChart F I V x).source :=
  OpenPartialHomeomorph.contMDiffOn_extendTrans _ (restr_chartAt_mem_maximalAtlas V x)
    contDiff_id.contDiffOn

/-- The inverse of {name}`TauCeti.baseSetChart` applied to $`F`, $`I`, $`V` and $`x` is $`C^n` on
its target. -/
theorem contMDiffOn_baseSetChart_symm {n : ℕ∞ω} [IsManifold I n M] (x : M) :
    ContMDiffOn 𝓘(𝕜, E) I n (baseSetChart F I V x).symm (baseSetChart F I V x).target :=
  OpenPartialHomeomorph.contMDiffOn_extendTrans_symm _ (restr_chartAt_mem_maximalAtlas V x)
    contDiff_id.contDiffOn

end

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E M F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace F]
  (V : M → Type*) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]

/-- On a manifold modelled on the normed space {lean}`E` itself, {lean}`baseSetChart F 𝓘(𝕜, E) V x`
belongs to the maximal atlas. It restricts the chart at {lean}`x` to the trivialization domain at
{lean}`x`. -/
theorem baseSetChart_mem_maximalAtlas {n : ℕ∞ω} [IsManifold 𝓘(𝕜, E) n M] (x : M) :
    baseSetChart F 𝓘(𝕜, E) V x ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M :=
  (contDiffGroupoid n 𝓘(𝕜, E)).mem_maximalAtlas_of_eqOnSource
    (e := (chartAt E x).restr (trivializationAt F V x).baseSet)
    ⟨by rw [baseSetChart_source,
      OpenPartialHomeomorph.restr_source' _ _ (trivializationAt F V x).open_baseSet],
      fun y _ ↦ by simp⟩
    (restr_chartAt_mem_maximalAtlas V x)

end TauCeti
