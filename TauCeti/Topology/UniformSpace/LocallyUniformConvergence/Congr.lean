/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally uniform convergence of families that eventually agree near each point

Mathlib's {name}`TendstoLocallyUniformlyOn.congr` replaces a locally uniformly convergent family
$`F` by a family $`G` with $`F(i) = G(i)` on the whole set for every index. Locally uniform
convergence on $`s` is a condition near each point of $`s`, so it passes to a family $`G` which,
near every point $`x` of $`s`, eventually agrees with $`F`: on the product filter
$`p \times^{\mathrm{s}} \mathcal{N}[s](x)` of the index filter and the neighbourhoods of $`x` within
$`s` ({forward}`TendstoLocallyUniformlyOn.congr_eventually`), or on a fixed neighbourhood of $`x`
within $`s` for all indices eventually ({forward}`TendstoLocallyUniformlyOn.congr_eventually_eqOn`).
The families need not agree at any single index on the whole of $`s`: for instance when $`G(i)` is
$`F(i)` precomposed with a truncation that is the identity beyond a height tending to $`-\infty`
with $`i`, or for the translates $`u_n(\cdot + R_n)` of maps $`u_n` modified far out, with
$`R_n \to \infty`, whose germs at a given point eventually agree. In particular, locally uniform
convergence on the whole space survives changing the family where a continuous real function $`g`
satisfies $`g \le -c_i`, for offsets $`c_i \to \infty`
({forward}`TendstoLocallyUniformly.congr_of_tendsto_atTop`).
-/

public section

open Filter Set Topology

/-- *Locally uniform convergence passes to a family that eventually agrees near every point.* If
{lean}`F` converges to {lean}`f` locally uniformly on {lean}`s` along {lean}`p`, and near every
point $`x \in s` the family {lean}`G` eventually agrees with {lean}`F`, on the product filter
{lean}`p ×ˢ 𝓝[s] x`, then {lean}`G` converges to {lean}`f` locally uniformly on {lean}`s` along
{lean}`p`. -/
theorem TendstoLocallyUniformlyOn.congr_eventually {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (hF : TendstoLocallyUniformlyOn F f p s)
    (hFG : ∀ x ∈ s, ∀ᶠ q : ι × α in p ×ˢ 𝓝[s] x, F q.1 q.2 = G q.1 q.2) :
    TendstoLocallyUniformlyOn G f p s :=
  tendstoLocallyUniformlyOn_iff_filter.2 fun x hx ↦
    ((tendstoLocallyUniformlyOn_iff_filter.1 hF) x hx).congr (hFG x hx)

/-- Locally uniform convergence passes to a family {lean}`G` that, near each point of {lean}`s`,
eventually agrees with {lean}`F`: if every point of {lean}`s` has a neighbourhood within {lean}`s`
on which $`F(i) = G(i)` for all $`i` eventually along {lean}`p`, then {lean}`G` converges locally
uniformly to the limit of {lean}`F`. -/
theorem TendstoLocallyUniformlyOn.congr_eventually_eqOn {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f p s)
    (hFG : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ∀ᶠ i in p, EqOn (F i) (G i) t) :
    TendstoLocallyUniformlyOn G f p s := by
  intro u hu x hx
  obtain ⟨t, ht, hF⟩ := h u hu x hx
  obtain ⟨t', ht', hFG'⟩ := hFG x hx
  refine ⟨t ∩ t', inter_mem ht ht', ?_⟩
  filter_upwards [hF, hFG'] with i hi hi' y hy
  rw [← hi' hy.2]
  exact hi y hy.1

/-- *Locally uniform convergence survives changes on receding sublevel sets.* If {lean}`F` converges
to {lean}`f` locally uniformly along {lean}`p`, and $`G(i)` agrees with $`F(i)` wherever
$`-c_i < g`, for a continuous real function {lean}`g` and offsets $`c_i \to \infty`, then {lean}`G`
converges to {lean}`f` locally uniformly. -/
theorem TendstoLocallyUniformly.congr_of_tendsto_atTop {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {g : α → ℝ} {c : ι → ℝ}
    (h : TendstoLocallyUniformly F f p) (hg : Continuous g) (hc : Tendsto c p atTop)
    (hFG : ∀ i x, -c i < g x → F i x = G i x) : TendstoLocallyUniformly G f p := by
  rw [← tendstoLocallyUniformlyOn_univ] at h ⊢
  refine h.congr_eventually_eqOn fun x _ ↦ ⟨{y | g x - 1 < g y}, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact (isOpen_lt continuous_const hg).mem_nhds (sub_one_lt _)
  · filter_upwards [hc.eventually (eventually_gt_atTop (1 - g x))] with i hi y hy
    exact hFG i y (by linarith [show g x - 1 < g y from hy])
