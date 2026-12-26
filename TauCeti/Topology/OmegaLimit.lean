/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Topology.MapClusterPt
import Mathlib.Dynamics.OmegaLimit
import TauCeti.Topology.Connected.TotallyDisconnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The ω-limit set of a curve

For a curve $`u : \mathbb{R} \to X`, the ω-limit set is the cluster set along
{name (full := Filter.atTop)}`atTop`, equivalently the nested intersection of the closed tails
$`\overline{u([T, \infty))}` for $`T \ge a`. We use {name}`MapClusterPt` because a curve supplies
only a time parameter, whereas Mathlib’s {name}`omegaLimit` also takes a set of initial points. In a
Hausdorff space the ω-limit set is preconnected if $`u` is continuous on $`[a, \infty)` and maps
that half-line into a compact set.

This file is written for the Morse-theoretic
{module -checked}`TauCeti.Analysis.Calculus.Morse.Convergence`, where the ω-limit set of a negative
gradient trajectory is shown to consist of critical points and, being preconnected inside a finite
critical locus, to be a single point.

## Main results

* {forward}`TauCeti.setOf_mapClusterPt_atTop_eq_iInter` — the ω-limit set of a curve is the
  intersection of the closures of its tails.
* {forward}`TauCeti.isPreconnected_setOf_mapClusterPt_atTop` — the ω-limit set of a curve in a
  Hausdorff space is preconnected if it is continuous on $`[a, \infty)` and maps $`[a, \infty)` into
  a compact set $`K`.
* {forward}`TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected` —
  such a curve whose ω-limit set lies in a totally disconnected set converges to a point of that
  set.
* {forward}`TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset` — the case of a finite set.
* {forward}`Flow.mapClusterPt_atTop_flow` — the ω-limit set of an orbit of a flow of $`\mathbb{R}`
  is invariant under the flow.

## References

* M. Audin, M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014, Chapter 2.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X] {u : ℝ → X} {K : Set X} {a : ℝ}

/-- *The ω-limit set of a curve is the intersection of the closures of its tails.* The intersection
may be taken over the tails starting at any time $`T \ge a`, since those still form a basis of
{name}`atTop`; the half-line {lean}`Set.Ici a` is the domain on which the curve is later assumed
continuous. -/
theorem setOf_mapClusterPt_atTop_eq_iInter (u : ℝ → X) (a : ℝ) :
    {x | MapClusterPt x atTop u} = ⋂ T : ↥(Ici a), closure (u '' Ici (T : ℝ)) := by
  ext x
  simp only [mem_ofPred_eq, MapClusterPt, clusterPt_iff_forall_mem_closure, mem_iInter]
  refine ⟨fun h T => h _ (image_mem_map (Ici_mem_atTop _)), fun h s hs => ?_⟩
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp (mem_map.mp hs)
  refine closure_mono ?_ (h ⟨max T a, mem_Ici.mpr (le_max_right T a)⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hT t ((le_max_left _ _).trans ht)

/-- The ω-limit set of a curve in a Hausdorff space is preconnected if the curve is continuous
on a half-line and maps it into a compact set. -/
theorem isPreconnected_setOf_mapClusterPt_atTop [T2Space X] (hK : IsCompact K)
    (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) :
    IsPreconnected {x | MapClusterPt x atTop u} := by
  have hev : ∀ᶠ t in atTop, u t ∈ K := (eventually_ge_atTop a).mono hmaps
  exact ((atTop_basis' a).isConnected_setOf_mapClusterPt
    (fun _ _ ↦ isPreconnected_Ici) (fun _ ht ↦ hu.mono (Ici_subset_Ici.mpr ht))
    hK hev).isPreconnected

/-- *A curve whose ω-limit points lie in a totally disconnected set converges.* If a curve,
continuous on a half-line $`[a, \infty)`, maps it into a compact set and its ω-limit set lies in a
totally disconnected set {lean}`C`, then it converges to a point of {lean}`C`: its ω-limit set is
nonempty and preconnected, hence a single point. This applies for instance when the points of
{lean}`C` are isolated in {lean}`C` ({lean}`IsDiscrete C`), as for the nondegenerate periodic orbits
of a time-periodic vector field in the space of loops. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected [T2Space X]
    (hK : IsCompact K) (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) {C : Set X}
    (hC : IsTotallyDisconnected C) (hsub : {x | MapClusterPt x atTop u} ⊆ C) :
    ∃ x ∈ C, Tendsto u atTop (𝓝 x) := by
  have hev : ∀ᶠ t in atTop, u t ∈ K := by
    filter_upwards [eventually_ge_atTop a] with t ht using hmaps ht
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hev)
  have hone : ∀ x ∈ K, MapClusterPt x atTop u → x = p := fun x _ hx ↦
    hC _ hsub (isPreconnected_setOf_mapClusterPt_atTop hK hu hmaps) hx hp
  exact ⟨p, hsub hp, hK.tendsto_nhds_of_unique_mapClusterPt hev hone⟩

/-- *A curve with finitely many ω-limit points converges.* If a curve, continuous on a half-line
$`[a, \infty)`, maps it into a compact set and its ω-limit set lies in a finite set {lean}`C`, then
it converges to a point of {lean}`C`: its ω-limit set is nonempty and preconnected, hence a single
point. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_subset [T2Space X] (hK : IsCompact K)
    (hu : ContinuousOn u (Ici a)) (hmaps : MapsTo u (Ici a) K) {C : Set X} (hC : C.Finite)
    (hsub : {x | MapClusterPt x atTop u} ⊆ C) : ∃ x ∈ C, Tendsto u atTop (𝓝 x) :=
  exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected hK hu hmaps
    hC.isDiscrete.isTotallyDisconnected hsub

end TauCeti

namespace Flow

open Filter Topology

/-- *The ω-limit set of an orbit of a flow is invariant.* If {lean}`z` is a cluster point at
$`+\infty` of the orbit $`t \mapsto \varphi t y` of a flow of $`\mathbb{R}`, so is {lean}`φ s z` for
every time {lean}`s`. This is Mathlib's {name}`Flow.isInvariant_omegaLimit` for the ω-limit set of
the single point {lean}`y`. -/
theorem mapClusterPt_atTop_flow {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {y z : α}
    (hz : MapClusterPt z atTop fun t ↦ φ t y) (s : ℝ) :
    MapClusterPt (φ s z) atTop fun t ↦ φ t y := by
  have hω := (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y z).2 hz
  exact (mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := φ) y _).1
    (isInvariant_omegaLimit atTop φ {y} (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) s hω)

end Flow
