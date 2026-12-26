/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Generation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of $`H^1` over a topologically finitely generated group

A continuous $`1`-cocycle into a $`T_1` module is determined by its values on a topological
generating set
({name}`TauCeti.ContCohomology.eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top`). Over a
topologically finitely generated group, restriction to a finite topological generating set is
therefore an injection of the continuous $`1`-cocycles with values in a finite discrete module into
a finite set, so the cocycles form a finite group, and so does $`H^1(G, M)`.

## Main results

* {forward}`TauCeti.IsTopologicallyFinitelyGenerated.finite_Z1` and
  {forward}`TauCeti.IsTopologicallyFinitelyGenerated.finite_H1`: over a topologically finitely
  generated group, $`Z^1(G, M)` and $`H^1(G, M)` are finite for every finite discrete $`G`-module
  $`M`.
-/

public section

namespace TauCeti

open ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- *Finiteness of the continuous $`1`-cocycles.* Over a topologically finitely generated group, the
continuous $`1`-cocycles with values in a finite discrete module form a finite group: restriction to
a finite topological generating set is injective. -/
theorem IsTopologicallyFinitelyGenerated.finite_Z1 (hG : IsTopologicallyFinitelyGenerated G)
    [Finite M] : Finite (Z1 G M) := by
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.1 hG
  refine Finite.of_injective (fun f : Z1 G M ↦ fun x : s ↦ (f : G → M) x) fun f f' h ↦ ?_
  exact Subtype.ext (eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top f.property
      f'.property hs
    fun x hx ↦ congrFun h ⟨x, hx⟩)

/-- *Finiteness of $`H^1`.* Over a topologically finitely generated group, $`H^1(G, M)` is finite
for every finite discrete {lean}`G`-module {lean}`M`. -/
theorem IsTopologicallyFinitelyGenerated.finite_H1 (hG : IsTopologicallyFinitelyGenerated G)
    [ContinuousSMul G M] [Finite M] : Finite (H1 G M) :=
  have := hG.finite_Z1 (M := M)
  Finite.of_surjective _ (QuotientAddGroup.mk'_surjective ((B1 G M).addSubgroupOf (Z1 G M)))

end TauCeti
