/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Separation.Hausdorff
import scripts.DocRoles

set_option doc.verso true

/-!
# Ratios and poles in topological groups with zero

* {forward}`TauCeti.tendsto_add_two_div_of_tendsto_add_one_div`: if $`g(n + 1) / g(n) \to r` for an
  eventually nonzero sequence $`g`, then $`g(n + 2) / g(n) \to r \cdot r`.
* {forward}`TauCeti.not_continuousAt_of_tendsto_zero_of_tendsto_mul`: the pole criterion: a function
  $`f` for which a factor $`g` tending to $`0` makes $`g \cdot f` tend to a nonzero limit along a
  nontrivial filter $`l \le \mathcal{N} a` is not continuous at $`a`. This needs only a Hausdorff
  multiplication with continuous product and an absorbing zero.
* {forward}`TauCeti.not_continuousAt_of_tendsto_mul_nhdsNE`: the criterion along the punctured
  neighbourhoods of a non-isolated point $`a` (at an isolated point the punctured filter is trivial,
  the limit hypothesis holds vacuously, and every function is continuous).
-/

public section

namespace TauCeti

open Filter Topology

/-- If the ratios $`g(n + 1) / g(n)` of an eventually nonzero sequence in a topological group with
zero tend to {lean}`r`, the ratios $`g(n + 2) / g(n)` tend to $`r \cdot r`. -/
theorem tendsto_add_two_div_of_tendsto_add_one_div {G₀ : Type*} [GroupWithZero G₀]
    [TopologicalSpace G₀] [ContinuousMul G₀] {g : ℕ → G₀} {r : G₀} (hne : ∀ᶠ n in atTop, g n ≠ 0)
    (h : Tendsto (fun n => g (n + 1) / g n) atTop (nhds r)) :
    Tendsto (fun n => g (n + 2) / g n) atTop (nhds (r * r)) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).mul h).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hne] with n hn
  exact div_mul_div_cancel₀ hn

/-- Pole criterion: if {lean}`g` tends to $`0` along a nontrivial filter {lean}`l` finer than the
neighbourhoods of {lean}`a`, while $`g \cdot f` tends to a nonzero limit along {lean}`l`, then
{lean}`f` is not continuous at {lean}`a`, whatever value it takes there. (The filter must be
nontrivial: along {lean}`(⊥ : Filter X)` every limit statement holds.) -/
theorem not_continuousAt_of_tendsto_zero_of_tendsto_mul {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    {l : Filter X} [l.NeBot] (hl : l ≤ 𝓝 a) (hg : Tendsto g l (𝓝 0)) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) l (𝓝 c)) : ¬ ContinuousAt f a := by
  intro hf
  have h0 := hg.mul (hf.tendsto.mono_left hl)
  rw [zero_mul] at h0
  exact hc (tendsto_nhds_unique h h0)

/-- The pole criterion along punctured neighbourhoods of a non-isolated point: if {lean}`g` is
continuous at {lean}`a` with {lean}`g a = 0` and $`g \cdot f` tends to a nonzero limit along
$`\mathcal{N}[\ne] a`, then {lean}`f` is not continuous at {lean}`a`. (At an isolated point
$`\mathcal{N}[\ne] a` is trivial, so the hypothesis holds vacuously while every function is
continuous; the instance {lean}`[(𝓝[≠] a).NeBot]` excludes this.) -/
theorem not_continuousAt_of_tendsto_mul_nhdsNE {X R : Type*} [TopologicalSpace X]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R] [T2Space R] {f g : X → R} {a : X}
    [(𝓝[≠] a).NeBot] (hg : ContinuousAt g a) (hga : g a = 0) {c : R} (hc : c ≠ 0)
    (h : Tendsto (fun x ↦ g x * f x) (𝓝[≠] a) (𝓝 c)) : ¬ ContinuousAt f a :=
  not_continuousAt_of_tendsto_zero_of_tendsto_mul nhdsWithin_le_nhds
    (hga ▸ hg.tendsto.mono_left nhdsWithin_le_nhds) hc h

end TauCeti
