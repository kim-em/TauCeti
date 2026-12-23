/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactly supported maps and normed groups

The topological support of a compactly supported map on a seminormed group lies inside some ball
around the origin ({forward}`HasCompactSupport.exists_pos_le_norm_notMem_tsupport`). This
strengthens Mathlib's {name}`HasCompactSupport.exists_pos_le_norm`, which only gives vanishing of
the map itself, so that it also applies to derivatives of the map.

On a proper normed group, a compactly supported function on $`\mathbb{R}` composed with
$`x \mapsto \|x\|` or with $`x \mapsto \|x\|^2` is compactly supported
({forward}`HasCompactSupport.comp_norm`, {forward}`HasCompactSupport.comp_norm_sq`). A function on
$`\mathbb{R}` supported in $`(r, R)` composed with $`x \mapsto \|x\|` is supported in the open shell
$`\operatorname{ball}(0, R) \setminus \operatorname{closedBall}(0, r)`
({forward}`TauCeti.tsupport_comp_norm_subset`).

A map from any topological space to a normed group that is continuous on an open set $`s` and has
compact support inside $`s` is bounded on $`s`
({forward}`ContinuousOn.exists_forall_norm_le_of_hasCompactSupport`).
-/

public section

open Metric Filter Set

/-- A compactly supported map has topological support inside some open ball of positive radius
around the origin. -/
theorem HasCompactSupport.exists_pos_le_norm_notMem_tsupport {X Y : Type*}
    [SeminormedAddGroup X] [Zero Y] {g : X → Y} (hg : HasCompactSupport g) :
    ∃ R > 0, ∀ x, R ≤ ‖x‖ → x ∉ tsupport g := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_ball 0
  refine ⟨max R 1, by positivity, fun x hx h ↦ ?_⟩
  have := mem_ball_zero_iff.1 (hR h)
  linarith [le_max_left R 1]

namespace TauCeti

/-- A function {lean}`ψ` on $`\mathbb{R}` supported in $`(r, R)` gives a radial function
$`x \mapsto \psi \|x\|` supported in the open shell
$`\operatorname{ball}(0, R) \setminus \operatorname{closedBall}(0, r)`. -/
theorem tsupport_comp_norm_subset {E M : Type*} [SeminormedAddGroup E] [Zero M] {r R : ℝ}
    {ψ : ℝ → M} (hψs : tsupport ψ ⊆ Ioo r R) :
    tsupport (fun x : E ↦ ψ ‖x‖) ⊆ ball (0 : E) R \ closedBall 0 r := fun x hx ↦ by
  simpa [and_comm] using hψs (tsupport_comp_subset_preimage ψ continuous_norm hx)

end TauCeti

/-- A function of $`\|x\|` built from a compactly supported function on $`\mathbb{R}` is compactly
supported on a proper normed group. -/
theorem HasCompactSupport.comp_norm {E M : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [Zero M] {f : ℝ → M} (hf : HasCompactSupport f) :
    HasCompactSupport fun x : E ↦ f ‖x‖ := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hf ⊢
  exact tendsto_norm_cocompact_atTop.eventually (hf.filter_mono atTop_le_cocompact)

/-- A function of $`\|x\|^2` built from a compactly supported function on $`\mathbb{R}` is compactly
supported on a proper normed group. -/
theorem HasCompactSupport.comp_norm_sq {E M : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [Zero M] {f : ℝ → M} (hf : HasCompactSupport f) :
    HasCompactSupport fun x : E ↦ f (‖x‖ ^ 2) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hf ⊢
  exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).eventually
    (hf.filter_mono atTop_le_cocompact)

/-- A map continuous on an open set {lean}`s`, with compact support inside {lean}`s`, is bounded on
{lean}`s`. -/
theorem ContinuousOn.exists_forall_norm_le_of_hasCompactSupport {X E : Type*} [TopologicalSpace X]
    [NormedAddGroup E] {f : X → E} {s : Set X} (hf : ContinuousOn f s) (hs : IsOpen s)
    (hc : HasCompactSupport f) (hfs : tsupport f ⊆ s) : ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.continuous_of_tsupport_subset hs hfs).bounded_above_of_compact_support hc
  exact ⟨C, fun x _ ↦ hC x⟩
