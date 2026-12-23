/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform distance from an avoided point to a continuous curve

For a curve $`\gamma : \mathbb{R} \to E` into a normed group, continuous on a compact interval
$`[a, b]` and avoiding a point $`w`, the image $`\gamma '' [a, b]` is compact and misses $`w`, so
$`w` stays a positive distance from it; this gives a uniform positive lower bound $`\rho` on
$`\|\gamma t - w\|` over $`[a, b]`.

## Main results

* {forward}`TauCeti.Contour.exists_curve_dist_lower_bound` — the uniform positive distance lower
  bound.
* {forward}`TauCeti.Contour.exists_ball_dist_curve_lower_bound` — the same lower bound made uniform
  over a whole ball of points around the avoided point.
* {forward}`TauCeti.Contour.exists_mem_off_curve` — an open set containing a curve contains a point
  off the curve: the compact image cannot exhaust a nonempty open subset of a noncompact
  preconnected Hausdorff space such as $`\mathbb{C}`.
* {forward}`TauCeti.Contour.isClosed_setOfPred_mem_uIcc_dist_le` and its norm spelling
  {forward}`TauCeti.Contour.isClosed_setOfPred_mem_uIcc_norm_sub_le` — the parameters at which a
  curve stays within $`\varepsilon` of a point form a closed set. Where the lemmas above give lower
  bounds on the distance to an avoided point, this one describes the near-point parameter set
  itself, which is what the excision arguments of the principal-value theory need.

These small support lemmas are shared by the argument-lift partition
({name (scope := "TauCeti.Analysis.Contour.Argument.Lift")}`TauCeti.Contour.exists_uniform_modulus_avoiding`,
feeding the integer-valuedness of the winding number), by the continuity of the winding number in
the point
({name (scope := "TauCeti.Analysis.Contour.Winding.Continuity")}`TauCeti.Contour.continuousAt_windingNumber_of_avoidance`),
and by the homology form of Cauchy's theorem
({name (scope := "TauCeti.Analysis.Contour.HomologyCauchy")}`TauCeti.Contour.homologyCauchyTheorem`),
whose Dixon-style proof picks its base point off the curve via
{forward (full := TauCeti.Contour.exists_mem_off_curve)}`exists_mem_off_curve`.
-/

public section

open Set

namespace TauCeti.Contour

variable {E : Type*}

section Normed

variable [NormedAddCommGroup E]

/-- *Uniform positive distance from an avoided point to a curve.* If {lean}`γ` is continuous on the
interval with endpoints {lean}`a`, {lean}`b` and avoids {lean}`w` there, then there is $`\rho > 0`
with $`\rho \le \|\gamma t - w\|` for every $`t` in {lean}`Set.uIcc a b` (one may take $`\rho` equal
to {lean}`Metric.infDist w (γ '' Set.uIcc a b)`). Stated on the oriented interval
{lean}`Set.uIcc a b`, matching the winding-number API. -/
theorem exists_curve_dist_lower_bound {γ : ℝ → E} {w : E} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (h_avoid : ∀ t ∈ uIcc a b, γ t ≠ w) :
    ∃ ρ > 0, ∀ t ∈ uIcc a b, ρ ≤ ‖γ t - w‖ := by
  have h_image_compact : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hγ
  have h_image_nonempty : (γ '' uIcc a b).Nonempty := ⟨γ a, mem_image_of_mem _ left_mem_uIcc⟩
  have h_w_not_mem : w ∉ γ '' uIcc a b := fun ⟨t, ht, heq⟩ ↦ h_avoid t ht heq
  refine ⟨Metric.infDist w (γ '' uIcc a b),
    (h_image_compact.isClosed.notMem_iff_infDist_pos h_image_nonempty).mp h_w_not_mem,
    fun t ht ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem (mem_image_of_mem γ ht)

/-- *Uniform distance to the curve on a neighbourhood of an avoided point.* If {lean}`γ` is
continuous on the interval with endpoints {lean}`a`, {lean}`b` and avoids {lean}`w₀` there, then
there is a radius $`\varepsilon > 0` such that every $`w` within $`\varepsilon` of {lean}`w₀` stays
at distance at least $`\varepsilon` from the whole curve: for all $`t` in {lean}`Set.uIcc a b`,
$`\varepsilon \le \|\gamma t - w\|`. Stated on the oriented interval {lean}`Set.uIcc a b`. -/
theorem exists_ball_dist_curve_lower_bound {γ : ℝ → E} {w₀ : E} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (h_avoid : ∀ t ∈ uIcc a b, γ t ≠ w₀) :
    ∃ ε > 0, ∀ w ∈ Metric.ball w₀ ε, ∀ t ∈ uIcc a b, ε ≤ ‖γ t - w‖ := by
  obtain ⟨ρ, hρ_pos, h_dist_lb⟩ := exists_curve_dist_lower_bound hγ h_avoid
  refine ⟨ρ / 2, half_pos hρ_pos, fun w hw t ht ↦ ?_⟩
  have h := h_dist_lb t ht
  rw [Metric.mem_ball] at hw
  rw [← dist_eq_norm] at h ⊢
  linarith [dist_triangle (γ t) w w₀]

end Normed

/-- *An open set containing a curve contains a point off the curve.* If {lean}`γ` is continuous on
the interval with endpoints {lean}`a`, {lean}`b` and maps it into an open set {lean}`Ω` of a
preconnected, noncompact Hausdorff space, then some $`w_0 \in \Omega` is not on the curve. In the
complex plane this supplies the base point off the curve that Dixon's proof of the homology Cauchy
theorem requires. -/
theorem exists_mem_off_curve [TopologicalSpace E] [T2Space E] [PreconnectedSpace E]
    [NoncompactSpace E] {γ : ℝ → E} {Ω : Set E} {a b : ℝ} (hΩ : IsOpen Ω)
    (hγ : ContinuousOn γ (uIcc a b)) (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) :
    ∃ w₀ ∈ Ω, ∀ t ∈ uIcc a b, γ t ≠ w₀ := by
  by_contra! hcon
  have hcompact : IsCompact Ω := by
    rw [← (image_subset_iff.mpr hγΩ).antisymm hcon]
    exact isCompact_uIcc.image_of_continuousOn hγ
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcompact.isClosed, hΩ⟩ ⟨γ a, hγΩ a left_mem_uIcc⟩
  exact noncompact_univ E (huniv ▸ hcompact)

/-- *The set where a curve stays near a point is closed.* For a curve continuous on $`[[a, b]]` into
a pseudo metric space, the set of parameters at which it stays within {lean}`ε` of a point {lean}`s`
is closed. -/
theorem isClosed_setOfPred_mem_uIcc_dist_le [PseudoMetricSpace E] {γ : ℝ → E}
    {a b : ℝ} (hγ_cont : ContinuousOn γ (uIcc a b)) (s : E) (ε : ℝ) :
    IsClosed {t ∈ uIcc a b | dist (γ t) s ≤ ε} :=
  isCompact_uIcc.isClosed.isClosed_le
    ((continuous_id.dist continuous_const).comp_continuousOn hγ_cont) continuousOn_const

/-- The norm spelling of {name}`isClosed_setOfPred_mem_uIcc_dist_le`, which is the form the contour
arguments use. -/
theorem isClosed_setOfPred_mem_uIcc_norm_sub_le [SeminormedAddCommGroup E]
    {γ : ℝ → E} {a b : ℝ} (hγ_cont : ContinuousOn γ (uIcc a b)) (s : E) (ε : ℝ) :
    IsClosed {t ∈ uIcc a b | ‖γ t - s‖ ≤ ε} := by
  simpa [dist_eq_norm] using isClosed_setOfPred_mem_uIcc_dist_le hγ_cont s ε

end TauCeti.Contour
