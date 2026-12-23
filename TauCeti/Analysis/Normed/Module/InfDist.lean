/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Frontier
import scripts.DocRoles

set_option doc.verso true

/-!
# Distance to the frontier of a set

In a real seminormed space, the distance from any point $`x \in \operatorname{closure}(s)` to
$`\operatorname{frontier}(s)` equals its distance to $`s^c`, both in $`\mathbb{R}\ge0\infty`
({forward}`TauCeti.infEDist_frontier_eq_infEDist_compl`) and in $`\mathbb{R}`
({forward}`TauCeti.infDist_frontier_eq_infDist_compl`).

One inequality holds topologically because
$`\operatorname{frontier}(s) \subseteq \operatorname{closure}(s^c)`. For the reverse inequality,
when $`x \in s` and $`y \in s^c`, the segment $`\operatorname{segment}(\mathbb{R}, x, y)` is
preconnected and straddles $`s`, so {name}`IsPreconnected.inter_frontier_nonempty` yields a point
$`p \in \operatorname{segment}(\mathbb{R}, x, y) \cap \operatorname{frontier}(s)`, which is no
farther from $`x` than $`y` by {name}`segment_subset_closedBall_left`; when
$`x \in \operatorname{closure}(s) \setminus s`, $`x` already belongs to both
$`\operatorname{frontier}(s)` and $`s^c`. Because the argument compares infima directly along
segments rather than choosing a nearest complement point, neither completeness nor finite
dimensionality is required, unlike
{name (scope := "Mathlib.Analysis.Normed.Module.FiniteDimension")}`exists_mem_frontier_infDist_compl_eq_dist`.

This identity converts boundary-distance statements (such as preservation of distance to
$`\operatorname{frontier}(\Omega)` under holomorphic hulls in
{module -checked}`TauCeti.Analysis.Complex.Runge.Hull`) into complement-distance statements amenable
to separation by $`(w - \zeta)^{-1}` with $`\zeta \in \Omega^c`.

For a bounded set $`K` and a submodule $`W`, the distances $`\operatorname{infDist}(v, W)` with
$`v \in K` are bounded, since each is at most $`\|v\|`, so each of them is at most their supremum
over $`K` ({forward}`Bornology.IsBounded.infDist_le_iSup_infDist`).

## Main results

* {forward}`TauCeti.infEDist_frontier_eq_infEDist_compl`: for $`x \in \operatorname{closure}(s)`,
  $`\operatorname{infEDist}(x, \operatorname{frontier}(s)) = \operatorname{infEDist}(x, s^c)`.
* {forward}`TauCeti.infDist_frontier_eq_infDist_compl`: for $`x \in \operatorname{closure}(s)`,
  $`\operatorname{infDist}(x, \operatorname{frontier}(s)) = \operatorname{infDist}(x, s^c)`.
* {forward}`TauCeti.exists_ball_subset_inter_ball_of_mem_closure`: if every ball of radius
  $`\rho \le R` centred on $`\operatorname{frontier}(s)` contains a ball of radius $`c \rho` in
  $`s`, with $`c \le 1`, then every ball of radius $`r \le 2 R` centred in
  $`\operatorname{closure}(s)` contains a ball of radius $`c r / 2` in $`s`. This carries an
  interior corkscrew condition from the frontier of a domain to all points of its closure.
* {forward}`Bornology.IsBounded.infDist_le_iSup_infDist`: the distance of a point of a bounded set
  $`K` to a submodule is at most the supremum of these distances over $`K`.
-/

public section

namespace TauCeti

open Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}

/-- For any point {lean}`x ∈ closure s` in a real seminormed space, the extended distance from
{lean}`x` to {lean}`frontier s` equals its extended distance to $`s^c`. -/
theorem infEDist_frontier_eq_infEDist_compl (hx : x ∈ closure s) :
    infEDist x (frontier s) = infEDist x sᶜ := by
  refine le_antisymm ?_ ?_
  · by_cases hxs : x ∈ s
    · refine le_infEDist.mpr fun y hy => ?_
      obtain ⟨p, hp_seg, hp_fr⟩ :=
        (convex_segment x y).isPreconnected.inter_frontier_nonempty
          ⟨x, left_mem_segment ℝ x y, hxs⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
      refine (infEDist_le_edist_of_mem hp_fr).trans ?_
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (dist_comm p x ▸ mem_closedBall.mp (segment_subset_closedBall_left x y hp_seg))
    · have hx_fr : x ∈ frontier s := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hx, subset_closure (mem_compl hxs)⟩
      simp [infEDist_zero_of_mem hx_fr]
  · rw [← infEDist_closure]
    exact infEDist_anti fun _ hw => by
      rw [frontier_eq_closure_inter_closure] at hw
      exact hw.2

/-- For any point {lean}`x ∈ closure s` in a real seminormed space, the real distance from {lean}`x`
to {lean}`frontier s` equals its real distance to $`s^c`. -/
theorem infDist_frontier_eq_infDist_compl (hx : x ∈ closure s) :
    infDist x (frontier s) = infDist x sᶜ := by
  rw [infDist, infDist, infEDist_frontier_eq_infEDist_compl hx]

/-- *Corkscrew balls away from the frontier.* Let {lean}`s` be a set in a real seminormed space such
that every ball $`B(y, \rho)` centred on its frontier, with $`0 < \rho \le R`, contains a ball of
radius $`c \rho` lying in {lean}`s`, where $`c \le 1`. Then every ball $`B(x, r)` centred in the
closure of {lean}`s`, with $`0 < r \le 2 R`, contains a ball of radius $`c r / 2` lying in
{lean}`s`.
-/
theorem exists_ball_subset_inter_ball_of_mem_closure {c R : ℝ} (hc : c ≤ 1)
    (hs : ∀ y ∈ frontier s, ∀ ρ, 0 < ρ → ρ ≤ R → ∃ w, ball w (c * ρ) ⊆ ball y ρ ∩ s)
    (hx : x ∈ closure s) {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ∃ w, ball w (c / 2 * r) ⊆ ball x r ∩ s := by
  by_cases hsub : ball x (r / 2) ⊆ s
  · -- The ball `B(x, r / 2)` lies in `s`.
    have hball : ball x (c / 2 * r) ⊆ ball x (r / 2) := ball_subset_ball (by nlinarith)
    exact ⟨x, fun v hv => ⟨ball_subset_ball (by linarith) (hball hv), hsub (hball hv)⟩⟩
  · -- A frontier point `y` within `r / 2` of `x`, and the ball at `y` of scale `r / 2`.
    obtain ⟨u, hus, hux⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
    obtain ⟨y, hyx, hy⟩ := (convex_ball x (r / 2)).isPreconnected.inter_frontier_nonempty
      ⟨u, by rwa [mem_ball, dist_comm], hus⟩ (not_subset.1 hsub)
    obtain ⟨w, hw⟩ := hs y hy (r / 2) (half_pos hr) (by linarith)
    refine ⟨w, fun v hv => ?_⟩
    rw [show c / 2 * r = c * (r / 2) by ring] at hv
    obtain ⟨hvy, hvs⟩ := hw hv
    refine ⟨?_, hvs⟩
    rw [mem_ball] at hvy hyx ⊢
    linarith [dist_triangle v y x]

/-- The distance of a point of a bounded set {lean}`K` to a submodule {lean}`W` is at most the
largest such distance over {lean}`K`. -/
theorem _root_.Bornology.IsBounded.infDist_le_iSup_infDist {F 𝕜 : Type*}
    [SeminormedAddCommGroup F] [Semiring 𝕜] [Module 𝕜 F] {K : Set F} (hK : Bornology.IsBounded K)
    {v : F} (hv : v ∈ K) (W : Submodule 𝕜 F) :
    infDist v (W : Set F) ≤ ⨆ w : K, infDist (w : F) (W : Set F) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_le
  refine le_ciSup (f := fun w : K ↦ infDist (w : F) (W : Set F)) ⟨C, ?_⟩ ⟨v, hv⟩
  rintro _ ⟨w, rfl⟩
  exact (infDist_le_norm_of_zero_mem W.zero_mem _).trans (hC w w.prop)

end TauCeti
