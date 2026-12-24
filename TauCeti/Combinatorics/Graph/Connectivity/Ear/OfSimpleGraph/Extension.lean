/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Characterization
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph
import scripts.DocRoles

set_option doc.verso true

/-!
# Data-level ear-decomposition extension via {name}`Graph.ofSimpleGraph`

This file transports data-level ear-decomposition completion ({name}`Graph.EarDecomposition.extend`)
from {module}`TauCeti.Combinatorics.Graph.Connectivity.Ear.Characterization` across
{name}`SimpleGraph.earDecompositionTopEquivOfSimpleGraph` to {name}`SimpleGraph.EarDecomposition`.

In a $`2`-edge-connected simple graph $`H` with finitely many edges
({forward_lean}`[Finite (H : SimpleGraph α).edgeSet]`, without requiring separate
{forward_lean}`[Finite α]` or {forward_lean}`[Nonempty α]` typeclass hypotheses), any existing
partial ear decomposition
{forward_lean}`(d : (H : SimpleGraph α).EarDecomposition (S : H.Subgraph))` completes to a full ear
decomposition of {forward_lean}`(⊤ : (H : SimpleGraph α).Subgraph)` (given $`2`-edge-connectivity,
via {forward}`SimpleGraph.EarDecomposition.extend`) preserving $`d` as a prefix. Applying
{forward (full := SimpleGraph.EarDecomposition.extend)}`extend` to a single vertex or a cycle
constructs full ear decompositions starting from a prescribed vertex or cycle.

## Main declarations

* {forward}`SimpleGraph.EarDecomposition.extend`: in a $`2`-edge-connected simple graph with
  finitely many edges ({forward_lean}`[Finite (H : SimpleGraph α).edgeSet]`, without
  {forward_lean}`[Finite α]` or {forward_lean}`[Nonempty α]`), complete an existing partial ear
  decomposition {forward_lean}`(d : (H : SimpleGraph α).EarDecomposition (S : H.Subgraph))` to
  {forward_lean}`(⊤ : (H : SimpleGraph α).Subgraph)` while preserving $`d` as a prefix
  ({forward}`SimpleGraph.EarDecomposition.prefix_extend`).
* {forward}`SimpleGraph.IsEdgeConnected.earDecompositionOfVertex`,
  {forward}`SimpleGraph.IsEdgeConnected.earDecompositionOfCycle`: in a $`2`-edge-connected simple
  graph with finitely many edges ({forward_lean}`[Finite (H : SimpleGraph α).edgeSet]`, without
  {forward_lean}`[Finite α]` or {forward_lean}`[Nonempty α]`), construct a full ear decomposition of
  {forward_lean}`(⊤ : (H : SimpleGraph α).Subgraph)` starting from a prescribed vertex or cycle.

## References

* H. E. Robbins, _A theorem on graphs, with an application to a problem of traffic control_,
  Amer. Math. Monthly 46 (1939), 281--283.
* R. Diestel, _Graph Theory_, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 3.1.
-/

public section

universe u

namespace SimpleGraph

variable {α : Type u}

namespace EarDecomposition

variable {H : SimpleGraph α} {S : H.Subgraph} [Finite H.edgeSet]

/-- Complete any partial ear decomposition {lean}`d : H.EarDecomposition S` in a $`2`-edge-connected
simple graph with finitely many edges to an ear decomposition of {lean}`⊤ : H.Subgraph`. No separate
{lean}`[Finite α]` instance is required. -/
noncomputable def extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    H.EarDecomposition ⊤ :=
  H.earDecompositionTopEquivOfSimpleGraph.symm
    (d.toGraph.extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH))

/-- Transporting {lean}`d.extend hH` to {lean}`Graph.ofSimpleGraph H` and reindexing along
{name}`Subgraph.toGraph_top` commutes with {name}`Graph.EarDecomposition.extend`. -/
@[simp] theorem toGraph_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).toGraph.copy Subgraph.toGraph_top =
      d.toGraph.extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH) := by
  rw [← earDecompositionTopEquivOfSimpleGraph_apply]
  exact H.earDecompositionTopEquivOfSimpleGraph.apply_symm_apply _

theorem length_le_length_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    d.length ≤ (d.extend hH).length := by
  have h := d.toGraph.length_le_length_extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH)
  rwa [← d.toGraph_extend hH, Graph.EarDecomposition.length_copy, length_toGraph,
    length_toGraph] at h

@[simp] theorem subgraphAfter_extend_castLE (hH : H.IsEdgeConnected 2)
    (d : H.EarDecomposition S) (k : Fin (d.length + 1)) :
    (d.extend hH).subgraphAfter
      (Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) k) = d.subgraphAfter k := by
  apply Subgraph.toGraph_injective
  refine (graphAfter_of_toGraph_copy_eq (d.toGraph_extend hH) _
    (Fin.castLE (Nat.succ_le_succ (d.toGraph.length_le_length_extend _)) k) rfl).trans ?_
  rw [d.toGraph.graphAfter_extend_castLE _ k, graphAfter_toGraph]

@[simp] theorem initial_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).initial = d.initial := by
  simpa only [← subgraphAfter_zero, Fin.castLE_zero] using d.subgraphAfter_extend_castLE hH 0

/-- Extending a partial ear decomposition preserves its initial-stage witness. -/
theorem heq_start_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    HEq (d.extend hH).start d.start :=
  (EarStart.heq_toGraph_iff ((d.extend hH).subgraphAfter_zero.trans
      ((d.initial_extend hH).trans d.subgraphAfter_zero.symm))).mp <|
    (((d.extend hH).toGraph.heq_start_copy Subgraph.toGraph_top).symm.trans
      (Graph.EarDecomposition.heq_start_of_eq (d.toGraph_extend hH))).trans
      (d.toGraph.heq_start_extend _)

@[simp] theorem start_isCycle_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).start.IsCycle ↔ d.start.IsCycle := by
  have h := d.toGraph.start_isCycle_extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH)
  rwa [← d.toGraph_extend hH, Graph.EarDecomposition.start_isCycle_copy,
    start_isCycle_toGraph, start_isCycle_toGraph] at h

@[simp] theorem isVertexStart_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).IsVertexStart ↔ d.IsVertexStart := by simp [isVertexStart_iff]

@[simp] theorem walkAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).walkAt (Fin.castLE (d.length_le_length_extend hH) i) = d.walkAt i := by
  apply H.sigmaWalkEquivOfSimpleGraph.injective
  refine (walkAt_of_toGraph_copy_eq (d.toGraph_extend hH) _
    (Fin.castLE (d.toGraph.length_le_length_extend _) i) rfl).trans ?_
  rw [Graph.EarDecomposition.walkAt_eq, d.toGraph.earAt_extend_castLE _ i,
    ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph, sigmaWalkEquivOfSimpleGraph_apply]

@[simp] theorem kindAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).kindAt (Fin.castLE (d.length_le_length_extend hH) i) = d.kindAt i :=
  kindAt_eq_of_walkAt_eq (d.walkAt_extend_castLE hH i)

/-- Completing a partial ear decomposition preserves all of its displayed ears. -/
@[simp] theorem earAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).earAt (Fin.castLE (d.length_le_length_extend hH) i) =
      (d.earAt i).copy (d.subgraphAfter_extend_castLE hH i.castSucc).symm :=
  Ear.ext (by rw [Ear.toWalk_copy, ← walkAt_def, ← walkAt_def, walkAt_extend_castLE])

/-- Taking the prefix of {lean}`d.extend hH` of length {lean}`d.length` recovers {lean}`d`. -/
theorem prefix_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    ((d.extend hH).prefix
      (Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) (Fin.last d.length))).copy
      ((d.subgraphAfter_extend_castLE hH (Fin.last d.length)).trans d.subgraphAfter_last) = d := by
  let k : Fin ((d.extend hH).length + 1) :=
    Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) (Fin.last d.length)
  let hsub := (d.subgraphAfter_extend_castLE hH (Fin.last d.length)).trans d.subgraphAfter_last
  have hlen : (((d.extend hH).prefix k).copy hsub).length = d.length := by simp [k]
  refine ext hlen (by simp) (by rw [start_copy, start_prefix]; exact d.heq_start_extend hH)
    fun j ↦ ?_
  rw [← d.walkAt_extend_castLE hH (Fin.cast hlen j), ← Fin.castLE_of_eq hlen (h' := hlen.le),
    Fin.castLE_castLE]
  exact (((d.extend hH).prefix k).walkAt_copy hsub j).trans ((d.extend hH).walkAt_prefix k j)

end EarDecomposition

namespace IsEdgeConnected

variable {H : SimpleGraph α} [Finite H.edgeSet]

/-- Construct an ear decomposition of {forward_lean}`(⊤ : (H : SimpleGraph α).Subgraph)` in a
$`2`-edge-connected simple graph with finitely many edges starting at a prescribed vertex {lean}`v`.
-/
noncomputable def earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    H.EarDecomposition ⊤ := (EarDecomposition.vertex H v).extend hH

@[simp] theorem initial_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    (hH.earDecompositionOfVertex v).initial = H.singletonSubgraph v := by
  simp [earDecompositionOfVertex]

@[simp] theorem isVertexStart_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    (hH.earDecompositionOfVertex v).IsVertexStart := by simp [earDecompositionOfVertex]

@[simp] theorem not_start_isCycle_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    ¬ (hH.earDecompositionOfVertex v).start.IsCycle := by
  rw [← EarDecomposition.isVertexStart_iff_not_start_isCycle]; simp

/-- Construct an ear decomposition of {forward_lean}`(⊤ : (H : SimpleGraph α).Subgraph)` in a
$`2`-edge-connected simple graph with finitely many edges starting at a prescribed cycle {lean}`c`.
-/
noncomputable def earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α} (c : H.Walk u u)
    (hc : c.IsCycle) : H.EarDecomposition ⊤ := (EarDecomposition.cycle c hc).extend hH

@[simp] theorem initial_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α} (c : H.Walk u u)
    (hc : c.IsCycle) : (hH.earDecompositionOfCycle c hc).initial = c.toSubgraph := by
  simp [earDecompositionOfCycle]

@[simp] theorem start_isCycle_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α}
    (c : H.Walk u u) (hc : c.IsCycle) : (hH.earDecompositionOfCycle c hc).start.IsCycle := by
  rw [earDecompositionOfCycle, EarDecomposition.start_isCycle_extend]
  exact (EarDecomposition.isOpen_cycle c hc).start_isCycle

@[simp] theorem not_isVertexStart_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α}
    (c : H.Walk u u) (hc : c.IsCycle) : ¬ (hH.earDecompositionOfCycle c hc).IsVertexStart := by
  simp [earDecompositionOfCycle]

end IsEdgeConnected

end SimpleGraph
