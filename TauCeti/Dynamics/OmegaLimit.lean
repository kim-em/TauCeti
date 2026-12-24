/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
import TauCeti.Topology.MapClusterPt
import scripts.DocRoles

set_option doc.verso true

/-!
# Limit sets of a family of maps

Let $`\phi : \tau \to \alpha \to \beta` be a family of maps indexed by times and $`f` a filter on
the times. Mathlib's $`\operatorname{omegaLimit}(f, \phi, s)`, written $`\omega f \phi s`, is the
set of points approached by $`\phi t x`, $`x \in s`, along $`f`. This file adds the basic facts
about these limit sets that need no structure on the times: a limit set lies in every closed set
into which $`s` is eventually carried, and so is compact when that set is compact; and the limit set
of a convergent trajectory is the singleton of its limit. The limit sets of a point of a flow over a
general monoid of times are in {module -checked}`TauCeti.Dynamics.Flow.OmegaLimit`.

## Main results

* {forward}`TauCeti.omegaLimit_subset_of_isClosed_absorbing`: a limit set lies in every closed set
  into which the maps $`\phi t` eventually carry $`s`.
* {forward}`TauCeti.isCompact_omegaLimit_of_isCompact_absorbing`: the limit set of a set eventually
  carried into a compact subset of a Hausdorff space is compact.
* {forward}`TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto`: the limit set of a trajectory
  converging along a nontrivial filter in a Hausdorff space is the singleton of its limit.
* {forward}`TauCeti.isCompact_omegaLimit_of_eventually_mem`: the limit set of a trajectory that is
  eventually in a compact subset $`K` of a Hausdorff space is a compact subset of $`K`, nonempty for
  a nontrivial filter, and the trajectory is eventually in each of its open neighbourhoods.

## References

* G. Teschl, _Ordinary Differential Equations and Dynamical Systems_, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3.
-/

public section

open Filter Set Topology
open scoped omegaLimit

namespace TauCeti

variable {τ α β : Type*} [TopologicalSpace β] {f : Filter τ} {ϕ : τ → α → β} {s : Set α}
  {c : Set β}

/-- The limit set of a set {lean}`s` that the maps $`\phi t` eventually carry into a closed set
{lean}`c` lies in {lean}`c`. -/
theorem omegaLimit_subset_of_isClosed_absorbing (hc : IsClosed c)
    (hs : ∀ᶠ t in f, MapsTo (ϕ t) s c) : ω f ϕ s ⊆ c :=
  (omegaLimit_subset_closure_image2 f ϕ s hs).trans
    (closure_minimal (image2_subset_iff.2 fun _ ht _ hx ↦ ht hx) hc)

/-- The limit set of a set {lean}`s` that the maps $`\phi t` eventually carry into a compact subset
{lean}`c` of a Hausdorff space is compact. It lies in {lean}`c` by
{name}`TauCeti.omegaLimit_subset_of_isClosed_absorbing`; it is nonempty for a nontrivial filter and
nonempty {lean}`s` by Mathlib's {name}`nonempty_omegaLimit_of_isCompact_absorbing`, and it attracts
{lean}`s` by Mathlib's
{name}`eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset`. -/
theorem isCompact_omegaLimit_of_isCompact_absorbing [T2Space β] (hc : IsCompact c)
    (hs : ∀ᶠ t in f, MapsTo (ϕ t) s c) : IsCompact (ω f ϕ s) :=
  hc.of_isClosed_subset (isClosed_omegaLimit f ϕ s)
    (omegaLimit_subset_of_isClosed_absorbing hc.isClosed hs)

/-- If the trajectory of {lean}`x` converges to {lean}`p` along a nontrivial filter in a Hausdorff
space, its ω-limit set is exactly {lean}`({p} : Set β)`. -/
theorem omegaLimit_singleton_eq_singleton_of_tendsto [T2Space β] (ϕ : τ → α → β) [NeBot f]
    {x : α} {p : β} (h : Tendsto (fun t ↦ ϕ t x) f (𝓝 p)) : ω f ϕ {x} = {p} := by
  calc
    ω f ϕ {x} = {q | MapClusterPt q f (fun t ↦ ϕ t x)} :=
      Set.ext fun q ↦ mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x q
    _ = {p} := h.setOf_mapClusterPt_eq_singleton

/-- *ω-limit sets of eventually compact trajectories.* If $`\phi t x` lies in a compact subset
{lean}`K` of a Hausdorff space for {lean}`f`-eventually all $`t`, then the ω-limit set of {lean}`x`
is a compact subset of {lean}`K`, nonempty when {lean}`f` is nontrivial, and the trajectory is
eventually in every open set containing it. See Teschl, _Ordinary Differential Equations and
Dynamical Systems_, Lemma 6.7, for flows of vector fields. -/
theorem isCompact_omegaLimit_of_eventually_mem [T2Space β] (ϕ : τ → α → β) (f : Filter τ) (x : α)
    {K : Set β} (hK : IsCompact K) (hx : ∀ᶠ t in f, ϕ t x ∈ K) :
    IsCompact (ω f ϕ {x}) ∧ ω f ϕ {x} ⊆ K ∧ (f.NeBot → (ω f ϕ {x}).Nonempty) ∧
      ∀ U : Set β, IsOpen U → ω f ϕ {x} ⊆ U → ∀ᶠ t in f, ϕ t x ∈ U := by
  have hL : ω f ϕ {x} ⊆ K := fun y hy ↦
    hK.isClosed.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x y).mp hy) hx
  refine ⟨hK.of_isClosed_subset (isClosed_omegaLimit _ _ _) hL, hL, fun _ ↦ ?_, fun U hU hLU ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (u := fun t ↦ ϕ t x) (le_principal_iff.mpr hx)
    exact ⟨y, (mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x y).mpr hy⟩
  · exact (eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset _ _ _ hK
      (hx.mono fun _ ht ↦ mapsTo_singleton.mpr ht) hU hLU).mono fun _ ht ↦ mapsTo_singleton.mp ht

end TauCeti
