/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Little.Basic
public import TauCeti.Analysis.Calculus.FDeriv.HolderQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import scripts.DocRoles

set_option doc.verso true

/-!
# The cusp is at distance one from the little Hölder space

For $`0 < \alpha \le 1`, the cusp $`x \mapsto \|x\|^{\alpha}` has $`\alpha`-Hölder difference
quotient $`\|x\|^{\alpha} / \|x\|^{\alpha} = 1` between $`0` and every other point. A function $`g`
whose quotients at a point $`x_0`,
$`\operatorname{dist}(g(x), g(x_0)) / \operatorname{dist}(x, x_0)^{\alpha}`, tend to $`0` cannot
cancel this: if $`f` has quotient at least $`1` at $`x_0`
($`\operatorname{dist}(x, x_0)^{\alpha} \le \operatorname{dist}(f(x), f(x_0))` near $`x_0`), then on
every neighbourhood of $`x_0` the $`\alpha`-Hölder constant of $`f - g` is at least $`1`
({forward}`TauCeti.one_le_of_holderOnWith_sub`). The quotients of $`g` at $`x_0` tend to $`0`

* when $`g` is little $`\alpha`-Hölder
  ({name}`TauCeti.MemLittleHolder.tendsto_dist_div_rpow_nhdsNE`), and
* when $`\alpha < 1` and $`g` is differentiable at $`x_0`, since then
  $`\operatorname{dist}(g(x), g(x_0))` is $`O(\operatorname{dist} x x_0)`
  ({name}`DifferentiableAt.tendsto_dist_div_rpow_nhdsNE`).

For the truncated cusp $`f = \min (\|x\|^{\alpha}) 1 \cdot v` along a unit vector $`v`
({name}`TauCeti.HolderSpace.truncatedCusp`), a bounded $`\alpha`-Hölder function which is not little
Hölder, this gives $`1 \le \|f - g\|` in the Hölder norm $`\sup \|\cdot\| + [\cdot]_{\alpha}` for
every element $`g` of the little Hölder space $`h^{0,\alpha}`
({forward}`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`), so its distance to that closed
subspace is at least $`1` ({forward}`TauCeti.HolderSpace.one_le_infDist_truncatedCusp`). In
particular, for $`\alpha < 1`, the truncated cusp cannot be approximated in the Hölder norm by
smooth Lipschitz functions, which lie in $`h^{0,\alpha}`
({name}`TauCeti.HolderSpace.littleHolder_eq_closure`), nor by any Hölder function differentiable at
$`0` ({forward}`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`). The bound
$`1` on the local Hölder constant in {forward}`TauCeti.one_le_of_holderOnWith_sub` is sharp: for the
cusp $`|x|^{\alpha}` on $`(-1, 1)` in $`\mathbb{R}` and $`g = 0`, the best $`\alpha`-Hölder constant
is exactly $`1`
({name (scope := "TauCeti.Analysis.Holder.Examples")}`TauCeti.holderOnWith_abs_rpow_Ioo_iff`).
Sharpness of the norm and distance bounds for the truncated cusp is not claimed.

## Main results

* {forward}`TauCeti.one_le_of_holderOnWith_sub`: a function with quotient at least $`1` at $`x_0`,
  minus one whose quotients at $`x_0` tend to $`0`, has $`\alpha`-Hölder constant at least $`1` near
  $`x_0`.
* {forward}`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub`,
  {forward}`TauCeti.HolderSpace.one_le_infDist_truncatedCusp`: the truncated cusp is at distance at
  least $`1` from the little Hölder space.
* {forward}`TauCeti.HolderSpace.one_le_norm_truncatedCusp_sub_of_differentiableAt`: for
  $`\alpha < 1`, the truncated cusp is at distance at least $`1` from every Hölder function
  differentiable at $`0`.

## References

* A. Lunardi, _Analytic Semigroups and Optimal Regularity in Parabolic Problems_, Birkhäuser
  (1995), Chapter 0 (little Hölder spaces as closures of smooth functions).
-/

public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {α : ℝ≥0}

/-- *Hölder quotients that tend to zero do not cancel a quotient one.* Let {lean}`f` have
{lean}`α`-Hölder difference quotient at least $`1` at {lean}`x₀`,
$`\operatorname{dist}(x, x_0)^{\alpha} \le \operatorname{dist}(f(x), f(x_0))` for $`x \ne x_0` near
{lean}`x₀`, as the cusp $`\|x\|^{\alpha}` has at $`0`, and let the quotients
$`\operatorname{dist}(g(x), g(x_0)) / \operatorname{dist}(x, x_0)^{\alpha}` of {lean}`g` tend to
$`0`. Then on every neighbourhood of {lean}`x₀` the {lean}`α`-Hölder constant of $`f - g` is at
least $`1`. -/
theorem one_le_of_holderOnWith_sub {X Y : Type*} [MetricSpace X] [SeminormedAddCommGroup Y]
    {f g : X → Y} {x₀ : X} [(𝓝[≠] x₀).NeBot] {C : ℝ≥0} {s : Set X} (hs : s ∈ 𝓝 x₀)
    (hf : ∀ᶠ x in 𝓝[≠] x₀, dist x x₀ ^ (α : ℝ) ≤ dist (f x) (f x₀))
    (hg : Tendsto (fun x ↦ dist (g x) (g x₀) / dist x x₀ ^ (α : ℝ)) (𝓝[≠] x₀) (𝓝 0))
    (h : HolderOnWith C α (fun x ↦ f x - g x) s) : 1 ≤ C := by
  by_contra hC
  have hε : (0 : ℝ) < 1 - C := sub_pos.2 (by exact_mod_cast not_le.1 hC)
  have hs' : ∀ᶠ x in 𝓝[≠] x₀, x ∈ s := mem_nhdsWithin_of_mem_nhds hs
  have hne : ∀ᶠ x in 𝓝[≠] x₀, x ≠ x₀ := self_mem_nhdsWithin
  -- Pick `x ≠ x₀` in `s` where `f` has quotient `1` and `g` has quotient below `1 - C`.
  obtain ⟨x, hxf, hxg, hxs, hx⟩ :=
    (hf.and <| (hg.eventually (gt_mem_nhds hε)).and <| hs'.and hne).exists
  have hpos : 0 < dist x x₀ ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hx) _
  rw [div_lt_iff₀ hpos] at hxg
  have h₁ := h.dist_le hxs (mem_of_mem_nhds hs)
  have h₂ : dist (f x) (f x₀) ≤ dist (f x - g x) (f x₀ - g x₀) + dist (g x) (g x₀) := by
    simpa using dist_add_add_le (f x - g x) (g x) (f x₀ - g x₀) (g x₀)
  linarith

/-! ### The truncated cusp -/

namespace HolderSpace

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hα0 : 0 < α) (hα1 : α ≤ 1) {v : Y} (hv : ‖v‖ = 1)

omit [NormedSpace ℝ E] [Nontrivial E] in
include hα0 hα1 hv in
/-- The truncated cusp has {lean}`α`-Hölder difference quotient $`1` at $`0`. -/
private theorem eventually_dist_truncatedCusp :
    ∀ᶠ x in 𝓝[≠] (0 : E), dist ((truncatedCusp hα0 hα1 hv : HolderSpace α E Y) x)
      ((truncatedCusp hα0 hα1 hv : HolderSpace α E Y) 0) = dist x 0 ^ (α : ℝ) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E) one_pos)] with x hx
  have h0 : (truncatedCusp hα0 hα1 hv : HolderSpace α E Y) 0 = 0 := by
    simp [Real.zero_rpow (NNReal.coe_pos.2 hα0).ne']
  rw [h0, dist_zero_right, dist_zero_right]
  exact eqOn_norm_truncatedCusp hα0 hα1 hv hx

include hα0 hα1 hv in
/-- The truncated cusp is at distance at least $`1` in the Hölder norm from every {lean}`α`-Hölder
function whose {lean}`α`-Hölder difference quotients at $`0` tend to $`0`. -/
theorem one_le_norm_truncatedCusp_sub_of_tendsto {g : HolderSpace α E Y}
    (hg : Tendsto (fun x ↦ dist (g x) (g 0) / dist x 0 ^ (α : ℝ)) (𝓝[≠] (0 : E)) (𝓝 0)) :
    1 ≤ ‖truncatedCusp hα0 hα1 hv - g‖ := by
  set f : HolderSpace α E Y := truncatedCusp hα0 hα1 hv
  have h : HolderOnWith ‖f - g‖₊ α (fun x ↦ f x - g x) univ := by
    rw [← funext (HolderSpace.sub_apply f g)]
    exact (f - g).holderWith_nnnorm.holderOnWith univ
  exact_mod_cast one_le_of_holderOnWith_sub univ_mem
    ((eventually_dist_truncatedCusp hα0 hα1 hv).mono fun _ hx ↦ hx.ge) hg h

include hα0 hα1 hv in
/-- *The truncated cusp is at distance at least $`1` from the little Hölder space*: for every
element {lean}`g` of $`h^{0,\alpha}`, the Hölder norm of {lean}`truncatedCusp hα0 hα1 hv - g` is at
least $`1`. -/
theorem one_le_norm_truncatedCusp_sub {g : HolderSpace α E Y} (hg : g ∈ littleHolder α E Y) :
    1 ≤ ‖truncatedCusp hα0 hα1 hv - g‖ :=
  one_le_norm_truncatedCusp_sub_of_tendsto hα0 hα1 hv
    ((mem_littleHolder_iff.1 hg).tendsto_dist_div_rpow_nhdsNE 0)

include hα0 hα1 hv in
/-- The distance from the truncated cusp to the little Hölder space $`h^{0,\alpha}` is at least
$`1`. -/
theorem one_le_infDist_truncatedCusp :
    1 ≤ infDist (truncatedCusp hα0 hα1 hv) (littleHolder α E Y : Set (HolderSpace α E Y)) := by
  by_contra h
  obtain ⟨g, hg, hlt⟩ :=
    (infDist_lt_iff ⟨0, (littleHolder α E Y).zero_mem⟩).1 (not_le.1 h)
  rw [dist_eq_norm] at hlt
  exact (one_le_norm_truncatedCusp_sub hα0 hα1 hv hg).not_gt hlt

include hα0 hv in
/-- *Smooth functions do not approximate the truncated cusp.* For $`0 < \alpha < 1`, the truncated
cusp is at distance at least $`1` in the Hölder norm from every {lean}`α`-Hölder function
differentiable at $`0`. -/
theorem one_le_norm_truncatedCusp_sub_of_differentiableAt (hα : α < 1) {g : HolderSpace α E Y}
    (hg : DifferentiableAt ℝ g 0) : 1 ≤ ‖truncatedCusp hα0 hα.le hv - g‖ :=
  one_le_norm_truncatedCusp_sub_of_tendsto hα0 hα.le hv (hg.tendsto_dist_div_rpow_nhdsNE hα)

end HolderSpace

end TauCeti
