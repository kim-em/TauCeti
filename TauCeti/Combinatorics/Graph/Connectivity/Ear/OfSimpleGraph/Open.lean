/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
import scripts.DocRoles

set_option doc.verso true

/-!
# Open ear decompositions of {name}`Graph.ofSimpleGraph`

This file transports Whitney's open ear characterization of $`2`-vertex-connectivity from the
simple-graph API ({name}`SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition`,
{name}`SimpleGraph.IsVertexConnected.exists_isOpen_earDecomposition_initial_eq`, and
{name}`SimpleGraph.IsVertexConnected.exists_isOpen_earDecomposition_mem_edgeSet_initial` in
{module}`TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open`) to the multigraph
{forward_lean}`Graph.ofSimpleGraph H` via the equivalence
{name}`SimpleGraph.earDecompositionTopEquivOfSimpleGraph`.

Under an instance {forward_lean}`Finite H.edgeSet` alone—without separate {forward_lean}`[Finite α]`
or {forward_lean}`[Nonempty α]` hypotheses—every open-ear witness of
{forward_lean}`(⊤ : SimpleGraph.Subgraph H)` transports across
{forward_lean (ns := SimpleGraph.IsVertexConnected)}`earDecompositionTopEquivOfSimpleGraph` to an
open ear decomposition of {forward_lean}`Graph.ofSimpleGraph H` preserving its initial graph.

## Main declarations

* {forward}`SimpleGraph.IsVertexConnected.exists_isOpen_earDecomposition_ofSimpleGraph_initial_eq`:
  Whitney's theorem with prescribed initial cycle on {forward_lean}`Graph.ofSimpleGraph H`.
* {forward}`SimpleGraph.IsVertexConnected.exists_isOpen_earDecomposition_ofSimpleGraph_mem_edgeSet_initial`:
  prescribed-edge open ear decomposition on {forward_lean}`Graph.ofSimpleGraph H`.
* {forward}`SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph`:
  Whitney's open ear characterization on {forward_lean}`Graph.ofSimpleGraph H`.

## References

* H. Whitney, _Congruent graphs and the connectivity of graphs_, Amer. J. Math. 54 (1932),
  150--168.
* R. Diestel, _Graph Theory_, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 3.1.
-/

public section

open scoped Graph

universe u

namespace SimpleGraph

variable {α : Type u}

/-- *Whitney's theorem with prescribed initial cycle on {lean}`Graph.ofSimpleGraph H`.* For any
cycle {lean}`c` in {lean}`Graph.ofSimpleGraph H` where {lean}`H` is a $`2`-vertex-connected simple
graph with finitely many edges, there is an open ear decomposition of {lean}`Graph.ofSimpleGraph H`
whose initial graph is {lean}`(Graph.ofSimpleGraph H).walkGraph c`. Neither {lean}`[Finite α]` nor
{lean}`[Nonempty α]` is required. -/
theorem IsVertexConnected.exists_isOpen_earDecomposition_ofSimpleGraph_initial_eq
    {H : SimpleGraph α} [Finite H.edgeSet] (hH : H.IsVertexConnected 2)
    {u : α} (c : (Graph.ofSimpleGraph H).Walk u u) (hc : c.IsCycle) :
    ∃ d : (Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H),
      d.IsOpen ∧ d.initial = (Graph.ofSimpleGraph H).walkGraph c := by
  obtain ⟨d, hd, hinit⟩ :=
    hH.exists_isOpen_earDecomposition_initial_eq c.toSimpleGraph
      (c.isCycle_toSimpleGraph_iff.mpr hc)
  refine ⟨H.earDecompositionTopEquivOfSimpleGraph d, ?_, ?_⟩
  · simpa using hd
  · rw [earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.initial_copy,
      EarDecomposition.initial_toGraph, hinit, Walk.toGraph_toSubgraph,
      Graph.Walk.toGraph_toSimpleGraph]

/-- *Prescribed-edge open ear decomposition on {lean}`Graph.ofSimpleGraph H`.* Every edge of a
$`2`-vertex-connected simple graph {lean}`H` with finitely many edges belongs to the initial cycle
of some open ear decomposition of {lean}`Graph.ofSimpleGraph H`. Neither {lean}`[Finite α]` nor
{lean}`[Nonempty α]` is required. -/
theorem IsVertexConnected.exists_isOpen_earDecomposition_ofSimpleGraph_mem_edgeSet_initial
    {H : SimpleGraph α} [Finite H.edgeSet] (hH : H.IsVertexConnected 2)
    {e : Sym2 α} (he : e ∈ E(Graph.ofSimpleGraph H)) :
    ∃ d : (Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H),
      d.IsOpen ∧ e ∈ E(d.initial) := by
  obtain ⟨d, hd, hmem⟩ :=
    hH.exists_isOpen_earDecomposition_mem_edgeSet_initial (by simpa using he)
  refine ⟨H.earDecompositionTopEquivOfSimpleGraph d, ?_, ?_⟩
  · simpa using hd
  · rw [earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.initial_copy,
      EarDecomposition.initial_toGraph, Subgraph.edgeSet_toGraph]
    exact hmem

/-- *Whitney's open ear characterization on {lean}`Graph.ofSimpleGraph H`.* A simple graph with
finitely many edges is $`2`-vertex-connected if and only if {lean}`Graph.ofSimpleGraph H` admits an
open ear decomposition. Neither {lean}`[Finite α]` nor {lean}`[Nonempty α]` is required. -/
theorem isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph
    (H : SimpleGraph α) [Finite H.edgeSet] :
    H.IsVertexConnected 2 ↔
      ∃ d : (Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H), d.IsOpen := by
  rw [isVertexConnected_two_iff_exists_isOpen_earDecomposition]
  exact H.earDecompositionTopEquivOfSimpleGraph.exists_congr fun d ↦ by
    rw [earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.isOpen_copy,
      EarDecomposition.isOpen_toGraph]

end SimpleGraph
