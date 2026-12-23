/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.LocallyConvex.Bounded
public import TauCeti.Topology.Algebra.Group.Neighborhood
import scripts.DocRoles

set_option doc.verso true

/-!
# The gauge centred at a point

The gauge of a set $`s` centred at a point $`p` is the gauge of the translate
$`(p + \cdot)^{-1}(s) = \{v \mid p + v \in s\}`, evaluated at $`x - p`. This file transports the
basic properties of Mathlib's gauge, which is centred at $`0`, to an arbitrary centre $`p`, using
the translation lemmas {name}`TauCeti.preimage_add_mem_nhds_zero` and
{name}`TauCeti.frontier_preimage_add` from {module}`TauCeti.Topology.Algebra.Group.Neighborhood`:

* {forward}`TauCeti.gauge_preimage_add_sub_pos_iff`: for a bounded neighbourhood of $`p` the gauge
  centred at $`p` is positive exactly off $`p`, using {name}`Bornology.IsVonNBounded.preimage_add`
  from {module}`TauCeti.Analysis.LocallyConvex.Bounded`;
* {forward}`TauCeti.gauge_preimage_add_sub_eq_one_iff_mem_frontier`: for a convex neighbourhood of
  $`p` the gauge centred at $`p` takes the value one exactly on the frontier;
* {forward}`TauCeti.le_gauge_preimage_add_of_subset_closedBall`: if
  $`s \subseteq \operatorname{closedBall}(p, R)`, the gauge centred at $`p` is at least
  $`\|x - p\| / R`;
* {forward}`TauCeti.gauge_preimage_add_sub_le_of_closedBall_subset`: conversely, if the closed ball
  of radius $`\delta` about $`x` lies in $`s`, the gauge centred at $`p` is at most
  $`\|x - p\| / (\|x - p\| + \delta)` at $`x`; when moreover
  $`s \subseteq \operatorname{closedBall}(p, R)`, this bounds the gauge by $`R / (R + \delta) < 1`
  at the points of $`s` at distance more than $`\delta` from the complement;
* {forward}`Convex.lipschitzWith_gauge_preimage_add`: if $`\operatorname{ball}(p, r) \subseteq s`
  for a convex $`s`, the gauge centred at $`p` is $`r^{-1}`-Lipschitz.
-/

public section

open Set Metric Topology Bornology
open scoped NNReal

namespace TauCeti

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E} {p x : E}

/-- The gauge of a von Neumann bounded neighbourhood {lean}`s` of {lean}`p`, centred at {lean}`p`,
is positive exactly off {lean}`p`. -/
theorem gauge_preimage_add_sub_pos_iff [T1Space E] (hp : s ∈ 𝓝 p) (hb : IsVonNBounded ℝ s) :
    0 < gauge ((p + ·) ⁻¹' s) (x - p) ↔ x ≠ p := by
  rw [gauge_pos (absorbent_nhds_zero (preimage_add_mem_nhds_zero hp))
    (hb.preimage_add p), sub_ne_zero]

/-- A point lies on the frontier of a convex neighbourhood {lean}`s` of {lean}`p` exactly when the
gauge of {lean}`s` centred at {lean}`p` takes the value one there. -/
theorem gauge_preimage_add_sub_eq_one_iff_mem_frontier (hs : Convex ℝ s) (hp : s ∈ 𝓝 p) :
    gauge ((p + ·) ⁻¹' s) (x - p) = 1 ↔ x ∈ frontier s := by
  rw [gauge_eq_one_iff_mem_frontier (hs.translate_preimage_right p)
    (preimage_add_mem_nhds_zero hp), frontier_preimage_add]
  simp

end TopologicalVectorSpace

/-- If a neighbourhood {lean}`s` of {lean}`p` lies in {lean}`closedBall p R`, the gauge of {lean}`s`
centred at {lean}`p` is at least $`\|x - p\| / R`. -/
theorem le_gauge_preimage_add_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {p x : E} {R : ℝ} (hp : s ∈ 𝓝 p) (hR : s ⊆ closedBall p R) :
    ‖x - p‖ / R ≤ gauge ((p + ·) ⁻¹' s) (x - p) :=
  le_gauge_of_subset_closedBall (absorbent_nhds_zero (preimage_add_mem_nhds_zero hp))
    (by simpa using hR (mem_of_mem_nhds hp)) fun v hv ↦ by
      simpa [dist_eq_norm] using hR hv

/-- If the closed ball of radius $`\delta \ge 0` about {lean}`x` lies in {lean}`s`, the gauge of
{lean}`s` centred at {lean}`p` is at most $`\|x - p\| / (\|x - p\| + \delta)` at {lean}`x`: the
point {lean}`x` lies that fraction of the way from {lean}`p` to the point of {lean}`s` at distance
{lean}`δ` beyond {lean}`x`. -/
theorem gauge_preimage_add_sub_le_of_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {p x : E} {δ : ℝ} (hδ : 0 ≤ δ) (hs : closedBall x δ ⊆ s) :
    gauge ((p + ·) ⁻¹' s) (x - p) ≤ ‖x - p‖ / (‖x - p‖ + δ) := by
  rcases eq_or_ne x p with rfl | hxp
  · simp
  have hn : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  refine gauge_le_of_mem (by positivity) ?_
  rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity), inv_div, mem_preimage]
  refine hs ?_
  have hv : p + ((‖x - p‖ + δ) / ‖x - p‖) • (x - p) - x = (δ / ‖x - p‖) • (x - p) := by
    match_scalars <;> field_simp <;> ring
  simp [dist_eq_norm, hv, norm_smul, abs_of_nonneg hδ, hn.ne']

end TauCeti

/-- If {lean}`ball p r ⊆ s` for a convex {lean}`s` and $`r > 0`, the gauge of {lean}`s` centred at
{lean}`p` is $`r^{-1}`-Lipschitz. -/
theorem Convex.lipschitzWith_gauge_preimage_add {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {p : E} {r : ℝ≥0} (hs : Convex ℝ s) (hr : 0 < r)
    (hball : ball p r ⊆ s) : LipschitzWith r⁻¹ (gauge ((p + ·) ⁻¹' s)) :=
  (hs.translate_preimage_right p).lipschitzWith_gauge hr fun v hv ↦
    hball (by simpa [mem_ball, dist_eq_norm] using hv)
