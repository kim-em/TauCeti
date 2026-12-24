/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint.Persistence
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.CompactOpen
import TauCeti.Topology.CompactOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Persistence of the fixed-point index under perturbations in a chart

Let $`g` be a continuous self-map of a manifold $`M`, perturbed to $`g \circ \Phi`, where $`\Phi` is
the identity outside a closed subset $`L` of the source of a partial diffeomorphism
$`\kappa : M \to V` and is read through $`\kappa` as a map $`\psi` of $`V` with
$`\|\psi z - z\| \le \varepsilon`: the perturbations of Robinson's argument making the periodic
points of an area-preserving surface map nondegenerate, one chart ball at a time
({name}`TauCeti.IsStableUnderChartPerturbation`). This file shows that these perturbations keep the
fixed-point index of every compact isolated part of the fixed set of an iterate $`g^k`.

Let $`M` be a Euclidean neighbourhood retract, such as a compact manifold, and $`U \subseteq M` an
open set with compact closure. That $`g^k` has no fixed point on the frontier of $`U` and has
fixed-point index $`m` on $`U` is a property of $`g` stable under perturbations in charts
({forward}`TauCeti.isStableUnderChartPerturbation_retractFixedPointIndex_iterate`). As
$`\varepsilon \to 0`, the iterates $`(g \circ \Phi)^k` tend to $`g^k` in the compact-open topology
of $`C(M, M)`, uniformly in the perturbations of size $`\varepsilon`
({name}`Continuous.eventually_forall_mk_iterate_comp_mem`); the index is locally constant in the
compact-open topology ({name}`ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq`),
and so is the absence of fixed points on the compact frontier
({name}`ContinuousMap.eventually_forall_apply_ne`).

So the perturbations making the periodic points of a map nondegenerate can be chosen to keep any
finitely many such indices, which then become signed counts of nondegenerate fixed points. This is
how the index of a degenerate compact fixed set is computed by a nondegenerate perturbation.

## Main results

* {forward}`TauCeti.isStableUnderChartPerturbation_retractFixedPointIndex_iterate`: isolation and
  the fixed-point index of the fixed points of $`g^k` in $`U` are stable under perturbations in
  charts.

## References

* R. C. Robinson, _Generic properties of conservative systems_, Amer. J. Math. 92 (1970),
  562–603.
* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §5.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

section Stable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *The fixed-point index of an isolated part of the fixed set is stable under perturbations in
charts.* Let {lean}`M` be a Euclidean neighbourhood retract, such as a compact manifold, {lean}`U`
an open subset of {lean}`M` with compact closure, {lean}`k` a period and {lean}`m` an integer. That
the iterate $`g^k` of a continuous map {lean}`g` has no fixed point on the frontier of {lean}`U` and
has fixed-point index {lean}`m` on {lean}`U` is a property of {lean}`g` stable under perturbations
in charts. -/
theorem isStableUnderChartPerturbation_retractFixedPointIndex_iterate
    [IsEuclideanNeighborhoodRetract M] {U : Opens M} (hU : IsCompact (closure (U : Set M)))
    (k : ℕ) (m : ℤ) :
    IsStableUnderChartPerturbation I V fun g ↦ ∃ hg : Continuous g,
      (∀ x ∈ frontier (U : Set M), ¬IsFixedPt g^[k] x) ∧
        ((⟨g^[k], hg.iterate k⟩ : C(M, M)).comp U.subtypeVal).retractFixedPointIndex = m := by
  refine isStableUnderChartPerturbation_iff.2 ?_
  rintro g - ⟨hg, hfr, hm⟩ κ L hL hLκ
  have hN := (ContinuousMap.eventually_forall_apply_ne (F₀ := ⟨g^[k], hg.iterate k⟩)
    (hU.of_isClosed_subset isClosed_frontier frontier_subset_closure) hfr).and
      (ContinuousMap.eventually_retractFixedPointIndex_comp_subtypeVal_eq hU hfr)
  filter_upwards [hg.eventually_forall_mk_iterate_comp_mem k hN κ hL hLκ] with ε h Φ ψ hΦ hΦL
    hΦκ h₀ _
  obtain ⟨hfr', hm'⟩ := h Φ ψ hΦ hΦL hΦκ h₀
  exact ⟨hg.comp hΦ, hfr', hm'.trans hm⟩

end Stable

end TauCeti
