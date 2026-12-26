/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Topology.Compactification.OnePoint.ComplSingleton
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero

import TauCeti.Topology.Compactness.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions vanishing at infinity on one-point compactifications

Mathlib constructs the zero-extension
{name}`ZeroAtInftyContinuousMap.toOnePoint`, of type
$`C_0(X, R) \to C(\operatorname{OnePoint} X, R)`, for an $`R_1` space $`X`, and
{name}`TauCeti.onePointComplSingletonHomeomorph` identifies
$`\operatorname{OnePoint}\{x : K \mid x \ne x_0\}` with any compact Hausdorff space $`K` by sending
$`\infty` to $`x_0`.

This file supplies metric, norm, and boundary behavior results for one-point compactifications:

* {forward}`ZeroAtInftyContinuousMap.range_toOnePoint`,
  {forward}`ZeroAtInftyContinuousMap.isometry_toOnePoint`, and
  {forward}`ZeroAtInftyContinuousMap.norm_toOnePoint`: the image of
  {name (full := ZeroAtInftyContinuousMap.toOnePoint)}`toOnePoint` is the set of continuous
  functions vanishing at $`\infty`, and
  {name (full := ZeroAtInftyContinuousMap.toOnePoint)}`toOnePoint` is an isometry preserving the
  supremum norm;
* {forward}`ZeroAtInftyContinuousMap.toContinuousMap_extendZero_complSingleton`: for compact
  Hausdorff $`K`, extending $`g : C_0(\{x : K \mid x \ne x_0\}, \beta)` by zero at $`x_0` via
  {name}`ZeroAtInftyContinuousMap.extendZero` agrees with
  {name (full := ZeroAtInftyContinuousMap.toOnePoint)}`toOnePoint` of $`g` precomposed with the
  inverse ({name}`Homeomorph.symm`) of {name}`TauCeti.onePointComplSingletonHomeomorph` at $`x_0`;
* {forward}`ContinuousMap.tendsto_restrict_complSingleton_cocompact`: restricting $`F : C(K, \beta)`
  on a compact space $`K` to {forward_lean}`{x : K // x ≠ x₀}` approaches $`F x_0` along the
  cocompact filter.
-/

public section

open Filter Function Set Topology OnePoint
open scoped ZeroAtInfty BoundedContinuousFunction

namespace ZeroAtInftyContinuousMap

section OnePoint

variable {X β E : Type*} [TopologicalSpace X] [R1Space X]

/-- The image of {name}`ZeroAtInftyContinuousMap.toOnePoint` consists precisely of the continuous
functions on {lean}`OnePoint X` that vanish at $`\infty`. -/
theorem range_toOnePoint [TopologicalSpace β] [Zero β] :
    Set.range (toOnePoint : C₀(X, β) → C(OnePoint X, β)) = {g : C(OnePoint X, β) | g ∞ = 0} := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact toOnePoint_infty f
  · refine ⟨⟨g.comp ⟨(↑), OnePoint.continuous_coe⟩, ?_⟩, ?_⟩
    · rw [← coclosedCompact_eq_cocompact, ← hg]
      exact (g.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty
    · ext p
      induction p using OnePoint.rec with
      | infty => exact hg.symm
      | coe x => rfl

/-- Extension by zero to {lean}`OnePoint X` is an isometry. -/
theorem isometry_toOnePoint [PseudoMetricSpace β] [Zero β] :
    Isometry (toOnePoint : C₀(X, β) → C(OnePoint X, β)) :=
  Isometry.of_dist_eq fun f g ↦ by
    refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 fun p ↦ ?_) ?_
    · induction p using OnePoint.rec with
      | infty => simp [dist_nonneg]
      | coe x =>
        rw [← dist_toBCF_eq_dist]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
    · rw [← dist_toBCF_eq_dist]
      exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦
        ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint) (x : OnePoint X)

/-- Extension by zero to the one-point compactification preserves the supremum norm. -/
@[simp]
theorem norm_toOnePoint [SeminormedAddCommGroup E] (f : C₀(X, E)) :
    ‖f.toOnePoint‖ = ‖f‖ :=
  isometry_toOnePoint.norm_map_of_map_zero toOnePoint_zero f

/-- Extending {lean}`g : C₀({x : K // x ≠ x₀}, β)` by zero across {lean}`x₀` via
{name}`ZeroAtInftyContinuousMap.extendZero` agrees with {lean}`g.toOnePoint` composed with
{lean}`(TauCeti.onePointComplSingletonHomeomorph x₀).symm`. -/
theorem toContinuousMap_extendZero_complSingleton {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace β] [Zero β] {x₀ : K}
    (g : C₀({x : K // x ≠ x₀}, β)) :
    (extendZero (TauCeti.isOpenEmbedding_complSingleton x₀ isClosed_singleton)
      g).toContinuousMap =
      g.toOnePoint.comp (TauCeti.onePointComplSingletonHomeomorph x₀).symm.toContinuousMap := by
  ext x
  by_cases hx : x = x₀
  · subst hx
    simp [TauCeti.onePointComplSingletonHomeomorph_symm_apply_self]
  · simp [extendZero_apply (TauCeti.isOpenEmbedding_complSingleton x₀ isClosed_singleton) g
      ⟨x, hx⟩,
      TauCeti.onePointComplSingletonHomeomorph_symm_apply_of_ne hx]

end OnePoint

end ZeroAtInftyContinuousMap

namespace ContinuousMap

/-- Restricting any $`F : C(K, \beta)` to {lean}`{x : K // x ≠ x₀}` approaches {lean}`F x₀` along
the cocompact filter. -/
theorem tendsto_restrict_complSingleton_cocompact {K β : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace β] (F : C(K, β)) (x₀ : K) :
    Tendsto (fun x : {x : K // x ≠ x₀} ↦ F x.val) (cocompact {x : K // x ≠ x₀}) (𝓝 (F x₀)) :=
  (F.continuous.tendsto x₀).comp (TauCeti.tendsto_subtypeVal_cocompact_nhds x₀)

end ContinuousMap
