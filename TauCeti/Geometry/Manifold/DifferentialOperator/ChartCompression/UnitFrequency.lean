/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit frequencies over chart cutoffs

Let $`M` be a manifold modelled on a complete real inner product space $`E`, and $`c_i` finitely
many charts of the maximal atlas with cutoffs $`\theta_i` whose pullbacks to $`M`
({name}`OpenPartialHomeomorph.cutoffPullback`) add up to $`1` at a point $`x`. Every nonzero
covector $`\xi \in T^*_x M` is then read, in one of these charts at a point of the support of its
cutoff, as a positive multiple of the covector $`\langle u, \cdot \rangle \circ dc_i` of a unit
frequency $`u` ({forward}`TauCeti.exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv`). This combines
{name}`TauCeti.exists_mem_tsupport_of_sum_cutoffPullback_eq_one` with the reading of covectors as
frequencies in a chart ({name}`TauCeti.innerSL_toDual_symm_comp_inverse_mvfderiv`).

Positively homogeneous symbols on the cotangent bundle are determined by their values at such unit
frequencies, so this reduces estimates on them over all nonzero covectors to estimates on the
compact sets $`\operatorname{tsupport}(\theta_i) \times \{\lVert u \rVert = 1\}` in the charts.
-/

public section

open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

/-- *Unit frequencies over the chart cutoffs.* Let $`c_i` be charts with cutoffs $`\theta_i` whose
pullbacks add up to $`1` at a point {lean}`x`. Every nonzero covector {lean}`ξ` at {lean}`x` is, for
some $`i`, taken at a point $`x = c_i^{-1} y` with $`y` in the support of $`\theta_i`, and is a
positive multiple $`r \cdot (\langle u, \cdot \rangle \circ dc_i)` of the covector of a unit
frequency $`u` in the chart $`c_i`.
-/
theorem exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv {ι : Type*} [Fintype ι]
    {c : ι → OpenPartialHomeomorph M E} (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    {x : M} (hθ : ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ∃ i, ∃ y ∈ tsupport (θ i), (c i).symm y = x ∧ ∃ u : E, ‖u‖ = 1 ∧
      ∃ r : ℝ, 0 < r ∧ ξ = r • (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, E) (c i) x) := by
  obtain ⟨i, hx, hxθ⟩ := exists_mem_tsupport_of_sum_cutoffPullback_eq_one hc hθ
  have hc₁ : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (hc i)
  -- Normalize the frequency `η` of `ξ` in the chart to the unit sphere.
  set η := (InnerProductSpace.toDual ℝ E).symm (ξ.comp (mvfderiv 𝓘(ℝ, E) (c i) x).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ hx hξ
  refine ⟨i, c i x, hxθ, (c i).left_inv hx, ‖η‖⁻¹ • η, norm_smul_inv_norm hη, ‖η‖,
    norm_pos_iff.2 hη, ?_⟩
  rw [map_smul, ContinuousLinearMap.smul_comp,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hη), innerSL_toDual_symm_comp_inverse_mvfderiv hc₁ hx ξ]

end TauCeti
