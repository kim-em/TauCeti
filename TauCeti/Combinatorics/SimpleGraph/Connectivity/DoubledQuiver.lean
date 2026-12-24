/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bidirected
public import TauCeti.Combinatorics.Network.Isomorphism.Connectivity
public import TauCeti.Combinatorics.Network.Isomorphism.Walk
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flow
public import TauCeti.Combinatorics.SimpleGraph.Walk.MinimumWeight
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Connected
import Mathlib.Algebra.Group.PUnit
import scripts.DocRoles

set_option doc.verso true

/-!
# The bidirected network of a simple graph as its capacitated doubled quiver

In the weighted-multigraph flow and connectivity theory, an undirected simple graph $`G` is studied
through the bidirected arrow family of {forward_lean}`Graph.ofSimpleGraph G`, whose vertices lie in
the full vertex subtype the vertex set of {forward_lean}`Graph.ofSimpleGraph G` and whose arrows
carry their underlying unordered-pair edge identity. In quiver representation theory, the same
directed graph already appears on the type copy {forward_lean}`TauCeti.DoubledQuiver G`, whose
arrows are lifted adjacency proofs and whose total arrows correspond to the darts
{name}`SimpleGraph.Dart` of $`G`.

This file identifies the two constructions, both structurally and with capacities:

* {forward}`TauCeti.DoubledQuiver.capacity` and {forward}`TauCeti.DoubledQuiver.network` equip
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G` with capacities from a pair-capacity
  function {forward_lean}`fun (c : Sym2 V → K) => c`, assigning to each arrow the capacity of its
  underlying undirected edge {name}`TauCeti.DoubledQuiver.edge` and ignoring diagonal values.
* {forward}`TauCeti.DoubledQuiver.bidirectedNetworkIso` constructs the canonical bounded-network
  isomorphism between the bundled bidirected network {name}`Graph.bidirectedNetwork` of
  {forward_lean}`Graph.ofSimpleGraph G` and the network {forward}`TauCeti.DoubledQuiver.network`
  built from the pair capacities.

Through {name}`TauCeti.Network.Iso`, this single isomorphism transports walks, paths, cycles,
internal disjointness, vertex- and edge-deletion reachability, arc and vertex strong connectivity,
arrow assignments, vertex excesses, circulations, acyclic normal forms, cut capacities, and ordinary
flows. In particular, {forward}`TauCeti.DoubledQuiver.exists_flow_val_eq_pairCutCapacity_mem` gives
the undirected max-flow/min-cut theorem with additive-subgroup integrality directly on
{forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G`.

## Main definitions

* {forward}`SimpleGraph.doubledVertexEquiv`, {forward}`SimpleGraph.doubledHomEquiv`,
  {forward}`SimpleGraph.bidirectedTotalHomEquivDart`: vertex, arrow, and dart identifications
  between the bidirected arrow family of {forward_lean}`Graph.ofSimpleGraph G` and
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G`.
* {forward}`TauCeti.DoubledQuiver.Hom`: the explicit arrow-family adapter for
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G`.
* {forward}`TauCeti.DoubledQuiver.capacity`, {forward}`TauCeti.DoubledQuiver.network`: capacities
  and the bundled ordinary network induced on
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G` by pair capacities
  {forward_lean}`fun (c : Sym2 V → K) => c`.
* {forward}`TauCeti.DoubledQuiver.bidirectedNetworkIso`: the canonical bounded-network isomorphism
  from the bidirected network of {forward_lean}`Graph.ofSimpleGraph G` to the network
  {forward}`TauCeti.DoubledQuiver.network` with the same pair capacities.
* {forward}`TauCeti.DoubledQuiver.assignmentEquiv`,
  {forward}`TauCeti.DoubledQuiver.boundedFlowEquiv`, {forward}`TauCeti.DoubledQuiver.flowEquiv`:
  transport of assignments, bounded terminal assignments, and ordinary flows between
  {forward_lean}`(Graph.ofSimpleGraph G).BidirectedHom` and
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G`.

## Main results

* {forward}`TauCeti.DoubledQuiver.mapPath_bidirectedNetworkIso_toBidirected`: transporting the
  multigraph bidirected walk of a walk $`p` from $`u` to $`v` in $`G` along
  {forward (full := TauCeti.DoubledQuiver.bidirectedNetworkIso)}`bidirectedNetworkIso` recovers
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver.walkToPath G p`.
* {forward}`TauCeti.DoubledQuiver.bottleneck_walkToPath`: the directed bottleneck of
  {forward_lean (ns := TauCeti.DoubledQuiver)}`walkToPath G p` is the minimum edge weight of $`p`.
* {forward}`TauCeti.DoubledQuiver.isCycle_iff_isCycle_walkToPath_and_nodup_map_edge_arrows`: an
  undirected cycle of $`G` is a directed cycle of
  {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G` whose arrows have distinct
  underlying undirected edges.
* {forward}`TauCeti.DoubledQuiver.isArcReachable_hom_iff`,
  {forward}`TauCeti.DoubledQuiver.arcConnectivity_hom`,
  {forward}`TauCeti.DoubledQuiver.vertexStrongConnectivity_hom`: the directed connectivity
  predicates and invariants of {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G` agree
  with the undirected edge and vertex connectivity of $`G`.
* {forward}`TauCeti.DoubledQuiver.arrowSum_capacity_eq_edgeCutCapacity` and
  {forward}`TauCeti.DoubledQuiver.arrowSum_capacity_eq_pairCutCapacity`: the directed cut capacity
  on {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G` equals the multigraph cut
  capacity, and equals {name}`TauCeti.pairCutCapacity` when off-diagonal capacities are supported on
  {name}`SimpleGraph.edgeSet` of $`G`.
* {forward}`TauCeti.DoubledQuiver.exists_flow_val_eq_pairCutCapacity_mem` and
  {forward}`TauCeti.DoubledQuiver.exists_flow_val_eq_pairCutCapacity`: undirected max-flow/min-cut
  on {forward_lean (ns := TauCeti.DoubledQuiver)}`DoubledQuiver G`, with and without
  additive-subgroup integrality.
-/

public section

open Finset TauCeti
open scoped Graph TauCeti.Network

universe u v w w'

/-! ### Explicit arrow family on {name}`DoubledQuiver` -/

namespace TauCeti.DoubledQuiver

section Basic

variable {V : Type u} (G : SimpleGraph V)

/-- The explicit arrow family of {lean}`DoubledQuiver G`, exposing its {name}`Quiver` hom types to
the explicit-family {name}`TauCeti.Assignment`, {name}`TauCeti.ArrowWalk`, and
{name}`TauCeti.Network` interfaces. -/
abbrev Hom (i j : DoubledQuiver G) : Type :=
  i ⟶ j

/-- Over graph-labelled vertices, the adjacency arrow family {lean}`G.AdjHom` and the hom types of
{lean}`DoubledQuiver G` are canonically equivalent. -/
def adjHomEquiv (u v : V) : G.AdjHom u v ≃ (vertex G u ⟶ vertex G v) where
  toFun a := arrow G a.down
  invFun e := ⟨by simpa only [vertexEquiv_symm_vertex] using e.down⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

@[simp]
theorem adjHomEquiv_apply {u v : V} (a : G.AdjHom u v) :
    adjHomEquiv G u v a = arrow G a.down :=
  (rfl)

@[simp]
theorem adjHomEquiv_symm_apply {u v : V} (e : vertex G u ⟶ vertex G v) :
    (adjHomEquiv G u v).symm e = ⟨by simpa only [vertexEquiv_symm_vertex] using e.down⟩ :=
  (rfl)

end Basic

/-! ### Capacities and bundled network on {name}`DoubledQuiver` -/

section Capacity

variable {V : Type u} {K : Type w} (G : SimpleGraph V)

/-- The arrow capacities on {lean}`DoubledQuiver G` induced by unordered-pair capacities
{lean}`c : Sym2 V → K`: each arrow carries the capacity of its underlying undirected edge, so
opposite arrows carry equal capacity and diagonal or non-edge values of {lean}`c` are ignored. -/
def capacity (c : Sym2 V → K) : Assignment (Hom G) K :=
  fun _ _ e ↦ c (edge G e)

@[simp]
theorem capacity_apply (c : Sym2 V → K) {i j : DoubledQuiver G} (e : i ⟶ j) :
    capacity G c e = c (edge G e) :=
  (rfl)

/-- Two pair-capacity functions that agree on {lean}`G.edgeSet` induce identical arrow capacities on
{lean}`DoubledQuiver G`; values on the diagonal or away from {lean}`G.edgeSet` have no effect. -/
theorem capacity_congr {c₁ c₂ : Sym2 V → K} (h : ∀ p ∈ G.edgeSet, c₁ p = c₂ p) :
    capacity G c₁ = capacity G c₂ := by
  funext _ _ e
  exact h (edge G e) (edge_mem G e)

/-- Pair capacities that are nonnegative on the edges of {lean}`G` induce nonnegative arrow
capacities on {lean}`DoubledQuiver G`. -/
theorem capacity_nonneg [Zero K] [LE K] {c : Sym2 V → K}
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) : 0 ≤ capacity G c :=
  fun _ _ e ↦ hc (edge G e) (edge_mem G e)

@[simp]
theorem capacity_zero [Zero K] : capacity G (0 : Sym2 V → K) = 0 :=
  (rfl)

/-- Mapping coefficients of {name}`DoubledQuiver.capacity` composes the pair-capacity function with
the coefficient map. -/
@[simp]
theorem map_capacity {L : Type w'} (c : Sym2 V → K) (φ : K → L) :
    (capacity G c).map φ = capacity G (φ ∘ c) :=
  (rfl)

/-- {lean}`DoubledQuiver G` equipped with zero lower bounds and nonnegative pair capacities
{lean}`c` on its arrows, bundled as a {name}`TauCeti.Network`.

This definition is exposed and reducible so that its arrow family reduces to
{lean}`DoubledQuiver.Hom G`, inheriting {name}`Network.ofCapacity`'s projection lemmas as well as
the {name}`Quiver` and finiteness instances of {lean}`DoubledQuiver G`. -/
@[expose, reducible]
def network [Zero K] [LE K] (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    Network K (DoubledQuiver G) :=
  Network.ofCapacity (Hom G) (capacity G c) (fun {i j} e ↦ capacity_nonneg G hc i j e)

@[simp]
theorem network_lower [Zero K] [LE K] (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (network G c hc).lower = 0 :=
  (rfl)

@[simp]
theorem network_upper [Zero K] [LE K] (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (network G c hc).upper = capacity G c :=
  (rfl)

end Capacity

end TauCeti.DoubledQuiver

/-! ### Vertex, arrow, and dart identifications with {name}`Graph.ofSimpleGraph` -/

namespace SimpleGraph

variable {V : Type u} (G : SimpleGraph V)

/-- The canonical equivalence between the actual vertex subtype of {lean}`Graph.ofSimpleGraph G` and
{lean}`DoubledQuiver G`. -/
def doubledVertexEquiv : V(Graph.ofSimpleGraph G) ≃ DoubledQuiver G :=
  (Equiv.Set.univ V).trans (DoubledQuiver.vertexEquiv G)

@[simp]
theorem doubledVertexEquiv_apply (x : V(Graph.ofSimpleGraph G)) :
    G.doubledVertexEquiv x = DoubledQuiver.vertex G x.val :=
  DoubledQuiver.vertexEquiv_apply G x.val

@[simp]
theorem doubledVertexEquiv_symm_apply (i : DoubledQuiver G) :
    G.doubledVertexEquiv.symm i =
      G.ofSimpleGraphVertexEquiv ((DoubledQuiver.vertexEquiv G).symm i) :=
  Subtype.ext (G.ofSimpleGraphVertexEquiv_apply_val _).symm

/-- Transporting a finite set of vertices from {lean}`Graph.ofSimpleGraph G` along
{name}`doubledVertexEquiv` produces {name}`DoubledQuiver.vertexFinset`. -/
@[simp]
theorem map_doubledVertexEquiv_toOfSimpleGraphFinset (S : Finset V) :
    (G.toOfSimpleGraphFinset S).map G.doubledVertexEquiv.toEmbedding =
      DoubledQuiver.vertexFinset G S := by
  ext i
  rw [Finset.mem_map_equiv, G.doubledVertexEquiv_symm_apply, G.mem_toOfSimpleGraphFinset,
    DoubledQuiver.mem_vertexFinset_iff]

/-- Every bidirected arrow of {lean}`Graph.ofSimpleGraph G` witnesses adjacency of its endpoints in
{lean}`G`. -/
theorem adj_of_bidirectedHom {x y : V(Graph.ofSimpleGraph G)}
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) : G.Adj x.val y.val := by
  have ha := a.property
  rw [Graph.ofSimpleGraph_isLink] at ha
  simpa only [ha.1, SimpleGraph.mem_edgeSet] using ha.2

/-- The underlying multigraph edge of a bidirected arrow of {lean}`Graph.ofSimpleGraph G` is the
unordered pair of its endpoints. -/
theorem edge_eq_of_bidirectedHom {x y : V(Graph.ofSimpleGraph G)}
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) : a.val = s(x.val, y.val) := by
  have ha := a.property
  rw [Graph.ofSimpleGraph_isLink] at ha
  exact ha.1

/-- Over corresponding endpoints, the bidirected arrows of {lean}`Graph.ofSimpleGraph G` and the
arrows of {lean}`DoubledQuiver G` are canonically equivalent. -/
def doubledHomEquiv (x y : V(Graph.ofSimpleGraph G)) :
    (Graph.ofSimpleGraph G).BidirectedHom x y ≃
      (G.doubledVertexEquiv x ⟶ G.doubledVertexEquiv y) where
  toFun a := Quiver.homOfEq (DoubledQuiver.arrow G (G.adj_of_bidirectedHom a))
    (G.doubledVertexEquiv_apply x).symm (G.doubledVertexEquiv_apply y).symm
  invFun e := ⟨s(x.val, y.val), by
    rw [Graph.ofSimpleGraph_isLink]
    refine ⟨rfl, ?_⟩
    have hmem := DoubledQuiver.edge_mem G e
    rwa [DoubledQuiver.edge_def, G.doubledVertexEquiv_apply, G.doubledVertexEquiv_apply,
      DoubledQuiver.vertexEquiv_symm_vertex, DoubledQuiver.vertexEquiv_symm_vertex] at hmem⟩
  left_inv a := Subtype.ext (G.edge_eq_of_bidirectedHom a).symm
  right_inv _ := Subsingleton.elim _ _

theorem doubledHomEquiv_apply {x y : V(Graph.ofSimpleGraph G)}
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    G.doubledHomEquiv x y a = Quiver.homOfEq (DoubledQuiver.arrow G (G.adj_of_bidirectedHom a))
      (G.doubledVertexEquiv_apply x).symm (G.doubledVertexEquiv_apply y).symm :=
  (rfl)

@[simp]
theorem coe_doubledHomEquiv_symm_apply {x y : V(Graph.ofSimpleGraph G)}
    (e : G.doubledVertexEquiv x ⟶ G.doubledVertexEquiv y) :
    ((G.doubledHomEquiv x y).symm e : Sym2 V) = s(x.val, y.val) :=
  (rfl)

/-- Transporting a bidirected arrow of {lean}`Graph.ofSimpleGraph G` to {lean}`DoubledQuiver G`
preserves its underlying unordered-pair edge. -/
@[simp]
theorem edge_doubledHomEquiv {x y : V(Graph.ofSimpleGraph G)}
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    DoubledQuiver.edge G (G.doubledHomEquiv x y a) = a.val := by
  rw [doubledHomEquiv_apply, DoubledQuiver.edge_homOfEq, DoubledQuiver.edge_arrow,
    G.edge_eq_of_bidirectedHom a]

/-- The total arrows of {lean}`(Graph.ofSimpleGraph G).BidirectedHom` correspond canonically to the
darts of {lean}`G`. -/
def bidirectedTotalHomEquivDart :
    (Σ x y, (Graph.ofSimpleGraph G).BidirectedHom x y) ≃ G.Dart :=
  (Equiv.sigmaCongr G.doubledVertexEquiv fun x ↦
    Equiv.sigmaCongr G.doubledVertexEquiv (G.doubledHomEquiv x)).trans
    (DoubledQuiver.totalArrowEquivDart G)

@[simp]
theorem bidirectedTotalHomEquivDart_fst (a : Σ x y, (Graph.ofSimpleGraph G).BidirectedHom x y) :
    (G.bidirectedTotalHomEquivDart a).fst = a.1.val := by
  rcases a with ⟨x, y, a⟩
  simp [bidirectedTotalHomEquivDart, Equiv.sigmaCongr]

@[simp]
theorem bidirectedTotalHomEquivDart_snd (a : Σ x y, (Graph.ofSimpleGraph G).BidirectedHom x y) :
    (G.bidirectedTotalHomEquivDart a).snd = a.2.1.val := by
  rcases a with ⟨x, y, a⟩
  simp [bidirectedTotalHomEquivDart, Equiv.sigmaCongr]

@[simp]
theorem bidirectedTotalHomEquivDart_edge (a : Σ x y, (Graph.ofSimpleGraph G).BidirectedHom x y) :
    (G.bidirectedTotalHomEquivDart a).edge = a.2.2.val := by
  rw [SimpleGraph.Dart.edge, G.bidirectedTotalHomEquivDart_fst, G.bidirectedTotalHomEquivDart_snd,
    ← G.edge_eq_of_bidirectedHom a.2.2]

@[simp]
theorem bidirectedTotalHomEquivDart_symm_apply_fst (d : G.Dart) :
    (G.bidirectedTotalHomEquivDart.symm d).1 = G.ofSimpleGraphVertexEquiv d.fst :=
  Subtype.ext (by
    rw [← G.bidirectedTotalHomEquivDart_fst, Equiv.apply_symm_apply,
      ofSimpleGraphVertexEquiv_apply_val])

@[simp]
theorem bidirectedTotalHomEquivDart_symm_apply_snd_fst (d : G.Dart) :
    (G.bidirectedTotalHomEquivDart.symm d).2.1 = G.ofSimpleGraphVertexEquiv d.snd :=
  Subtype.ext (by
    rw [← G.bidirectedTotalHomEquivDart_snd, Equiv.apply_symm_apply,
      ofSimpleGraphVertexEquiv_apply_val])

@[simp]
theorem bidirectedTotalHomEquivDart_symm_apply_snd_snd_val (d : G.Dart) :
    (G.bidirectedTotalHomEquivDart.symm d).2.2.val = d.edge := by
  rw [← G.bidirectedTotalHomEquivDart_edge, Equiv.apply_symm_apply]

end SimpleGraph

/-! ### Canonical bounded-network isomorphism -/

namespace TauCeti.DoubledQuiver

section NetworkIso

variable {V : Type u} {K : Type w} (G : SimpleGraph V)

/-- The canonical isomorphism of bounded networks from the bidirected network of
{lean}`Graph.ofSimpleGraph G` to {lean}`DoubledQuiver.network G c hc`. Both networks depend on
{lean}`c` only along {lean}`G.edgeSet`, so no off-graph support hypothesis is needed here. -/
def bidirectedNetworkIso [Zero K] [LE K] (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (Graph.ofSimpleGraph G).bidirectedNetwork (G.ofSimpleGraphCapacity c)
      (G.ofSimpleGraphCapacity_nonneg hc) ≃ₙ
    network G c hc where
  vertexEquiv := G.doubledVertexEquiv
  homEquiv := G.doubledHomEquiv
  map_lower _ := rfl
  map_upper a := by
    simp only [capacity_apply, G.edge_doubledHomEquiv, Graph.bidirectedCapacity_apply,
      SimpleGraph.ofSimpleGraphCapacity_apply]

theorem bidirectedNetworkIso_vertexEquiv [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (bidirectedNetworkIso G c hc).vertexEquiv = G.doubledVertexEquiv :=
  (rfl)

@[simp]
theorem bidirectedNetworkIso_vertexEquiv_apply [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) (x : V(Graph.ofSimpleGraph G)) :
    (bidirectedNetworkIso G c hc).vertexEquiv x = G.doubledVertexEquiv x :=
  (rfl)

@[simp]
theorem bidirectedNetworkIso_vertexEquiv_symm_apply [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) (i : DoubledQuiver G) :
    (bidirectedNetworkIso G c hc).vertexEquiv.symm i = G.doubledVertexEquiv.symm i :=
  (rfl)

theorem bidirectedNetworkIso_vertexEquiv_mk [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) (u : V) (hu : u ∈ V(Graph.ofSimpleGraph G)) :
    (bidirectedNetworkIso G c hc).vertexEquiv ⟨u, hu⟩ = vertex G u :=
  G.doubledVertexEquiv_apply ⟨u, hu⟩

/-- Arrow transport along {name}`bidirectedNetworkIso` applies {name}`SimpleGraph.doubledHomEquiv`
after transporting endpoints along {name}`bidirectedNetworkIso_vertexEquiv_apply`. -/
@[simp]
theorem bidirectedNetworkIso_homEquiv_apply [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) (x y : V(Graph.ofSimpleGraph G))
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    Quiver.homOfEq ((bidirectedNetworkIso G c hc).homEquiv x y a)
      (bidirectedNetworkIso_vertexEquiv_apply G c hc x)
      (bidirectedNetworkIso_vertexEquiv_apply G c hc y) = G.doubledHomEquiv x y a :=
  (rfl)

/-- Transporting an arrow along {name}`bidirectedNetworkIso` preserves its underlying undirected
edge. -/
@[simp]
theorem edge_bidirectedNetworkIso_homEquiv [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) {x y : V(Graph.ofSimpleGraph G)}
    (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    edge G ((bidirectedNetworkIso G c hc).homEquiv x y a) = a.val := by
  rw [← G.edge_doubledHomEquiv a, ← bidirectedNetworkIso_homEquiv_apply G c hc x y a,
    edge_homOfEq]

/-- Composing the total-arrow equivalence of {name}`bidirectedNetworkIso` with
{name}`DoubledQuiver.totalArrowEquivDart` gives {name}`SimpleGraph.bidirectedTotalHomEquivDart`. -/
@[simp]
theorem bidirectedNetworkIso_totalHomEquiv_trans_totalArrowEquivDart [Zero K] [LE K]
    (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (bidirectedNetworkIso G c hc).totalHomEquiv.trans (totalArrowEquivDart G) =
      G.bidirectedTotalHomEquivDart := by
  apply Equiv.ext
  rintro ⟨x, y, a⟩
  apply SimpleGraph.Dart.ext
  ext <;> simp

/-- Auxiliary {name}`Unit`-capacitated instance of {name}`bidirectedNetworkIso`, used to transport
purely structural walk, assignment, and connectivity statements without introducing capacity
hypotheses. -/
private abbrev unitBidirectedNetworkIso :
    (Graph.ofSimpleGraph G).bidirectedNetwork (G.ofSimpleGraphCapacity fun _ ↦ ())
      (G.ofSimpleGraphCapacity_nonneg fun _ _ ↦ le_rfl) ≃ₙ
    network G (fun _ ↦ ()) (fun _ _ ↦ le_rfl) :=
  bidirectedNetworkIso G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)

end NetworkIso

/-! ### Walk, path, cycle, and connectivity bridge -/

section WalkAndConnectivity

variable {V : Type u} (G : SimpleGraph V)

/-- *Walk coherence.* Sending a simple-graph walk to {lean}`Graph.ofSimpleGraph G`, orienting its
steps in {lean}`(Graph.ofSimpleGraph G).BidirectedHom`, and transporting the resulting directed walk
along {name}`bidirectedNetworkIso` yields {name}`DoubledQuiver.walkToPath` after transporting the
endpoints along {name}`bidirectedNetworkIso_vertexEquiv_mk`. -/
theorem mapPath_bidirectedNetworkIso_toBidirected {K : Type w} [Zero K] [LE K]
    (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) {u v : V} (p : G.Walk u v)
    (hu : u ∈ V(Graph.ofSimpleGraph G) := by simp) :
    Quiver.Path.cast
      (bidirectedNetworkIso_vertexEquiv_mk G c hc u hu)
      (bidirectedNetworkIso_vertexEquiv_mk G c hc v (p.toGraph.end_mem_vertexSet hu))
      ((bidirectedNetworkIso G c hc).mapPath (p.toGraph.toBidirected hu)) =
      walkToPath G p := by
  apply ArrowWalk.vertices_injective (Q := Hom G)
  rw [ArrowWalk.vertices, Quiver.Path.vertices_cast, ← ArrowWalk.vertices,
    Network.Iso.vertices_mapPath]
  have hv : ⇑(bidirectedNetworkIso G c hc).vertexEquiv = vertex G ∘ Subtype.val :=
    funext fun x ↦ (bidirectedNetworkIso_vertexEquiv_apply G c hc x).trans
      (G.doubledVertexEquiv_apply x)
  rw [hv, ← List.map_map, ← List.unattach, Graph.Walk.vertices_toBidirected,
    SimpleGraph.Walk.support_toGraph, ArrowWalk.vertices, vertices_walkToPath]

/-- Reading the darts off the traversed arrows of {lean}`walkToPath G p` recovers {lean}`p.darts`.
-/
@[simp]
theorem map_totalArrowEquivDart_arrows_walkToPath {u v : V} (p : G.Walk u v) :
    (ArrowWalk.arrows (Q := Hom G) (walkToPath G p)).map (totalArrowEquivDart G) = p.darts := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkToPath_cons, ← ArrowWalk.comp, ArrowWalk.arrows_comp, List.map_append, ih]
    simp [Quiver.Hom.toPath]

/-- Reading the underlying undirected edges off the traversed arrows of {lean}`walkToPath G p`
recovers {lean}`p.edges`. -/
@[simp]
theorem map_edge_arrows_walkToPath {u v : V} (p : G.Walk u v) :
    (ArrowWalk.arrows (Q := Hom G) (walkToPath G p)).map (fun a ↦ edge G a.2.2) = p.edges := by
  rw [p.edges_eq_map_darts, ← map_totalArrowEquivDart_arrows_walkToPath G p, List.map_map]
  refine List.map_congr_left fun a _ ↦ ?_
  rcases a with ⟨i, j, e⟩
  rw [edge_def, Function.comp_apply, totalArrowEquivDart_apply, SimpleGraph.Dart.edge_mk]

/-- The directed walk corresponding to a nonempty simple-graph walk has a nonempty arrow list. -/
theorem arrows_walkToPath_ne_nil {u v : V} (p : G.Walk u v) (hp : ¬p.Nil) :
    ArrowWalk.arrows (Q := Hom G) (walkToPath G p) ≠ [] := by
  intro h
  apply hp
  apply p.edges_eq_nil.mp
  rw [← map_edge_arrows_walkToPath G p, h]
  simp

/-- The bottleneck of the directed walk corresponding to a nonempty simple-graph walk is its
minimum edge weight. -/
@[simp]
theorem bottleneck_walkToPath {K : Type w} [LinearOrder K] {u v : V} (p : G.Walk u v)
    (wt : Sym2 V → K) (hp : ¬p.Nil) :
    ArrowWalk.bottleneck (Q := Hom G) (capacity G wt) (walkToPath G p)
      (arrows_walkToPath_ne_nil G p hp) = p.minEdgeWeight wt hp := by
  apply eq_of_forall_le_iff
  intro k
  rw [ArrowWalk.le_bottleneck_iff, p.le_minEdgeWeight_iff]
  simp only [capacity_apply]
  rw [← map_edge_arrows_walkToPath]
  simp only [List.forall_mem_map]

/-- {name}`DoubledQuiver.walkToPath` preserves and reflects simple paths. -/
@[simp]
theorem isPath_walkToPath_iff {u v : V} {p : G.Walk u v} :
    ArrowWalk.IsPath (Q := Hom G) (walkToPath G p) ↔ p.IsPath := by
  rw [ArrowWalk.isPath_def, SimpleGraph.Walk.isPath_def, ArrowWalk.vertices, vertices_walkToPath,
    List.nodup_map_iff (vertex_injective G)]

/-- {name}`DoubledQuiver.pathToWalk` preserves and reflects simple paths. -/
@[simp]
theorem isPath_pathToWalk_iff {u v : V} {q : Quiver.Path (vertex G u) (vertex G v)} :
    (pathToWalk G q).IsPath ↔ ArrowWalk.IsPath (Q := Hom G) q := by
  rw [← isPath_walkToPath_iff (G := G), walkToPath_pathToWalk]

/-- {name}`DoubledQuiver.walkToPath` preserves and reflects internal vertex disjointness between
fixed endpoints. -/
@[simp]
theorem internallyDisjoint_walkToPath_iff {u v : V} {p q : G.Walk u v} :
    ArrowWalk.InternallyDisjoint (Q := Hom G) (walkToPath G p) (walkToPath G q) ↔
      p.InternallyDisjoint q := by
  rw [ArrowWalk.internallyDisjoint_def, SimpleGraph.Walk.internallyDisjoint_def]
  simp only [ArrowWalk.vertices, vertices_walkToPath, List.mem_map]
  refine ⟨fun h w hwp hwq ↦ ?_, ?_⟩
  · exact (h (vertex G w) ⟨w, hwp, rfl⟩ ⟨w, hwq, rfl⟩).imp
      (fun h₁ ↦ (vertex_injective G) h₁) (fun h₂ ↦ (vertex_injective G) h₂)
  · rintro h _ ⟨w, hwp, rfl⟩ ⟨w', hwq, hww'⟩
    exact (h w hwp (((vertex_injective G) hww') ▸ hwq)).imp
      (congrArg (vertex G)) (congrArg (vertex G))

/-- A closed walk of {lean}`G` is an undirected cycle if and only if {lean}`walkToPath G p` is a
directed cycle in {lean}`DoubledQuiver G` and {lean}`p` is a trail. A two-step backtrack
$`u \to v \to u` forms a directed cycle in {lean}`DoubledQuiver G`, so the trail condition cannot be
dropped. -/
theorem isCycle_iff_isCycle_walkToPath_and_isTrail {u : V} (p : G.Walk u u) :
    p.IsCycle ↔ ArrowWalk.IsCycle (Q := Hom G) (walkToPath G p) ∧ p.IsTrail := by
  have htail : (ArrowWalk.vertices (Q := Hom G) (walkToPath G p)).tail.Nodup ↔
      p.support.tail.Nodup := by
    rw [ArrowWalk.vertices, vertices_walkToPath, ← List.map_tail,
      List.nodup_map_iff (vertex_injective G)]
  rw [SimpleGraph.Walk.isCycle_def, ArrowWalk.isCycle_def, htail, ArrowWalk.length,
    length_walkToPath, ne_eq, SimpleGraph.Walk.eq_nil_iff_nil,
    ← SimpleGraph.Walk.length_eq_zero_iff, Nat.pos_iff_ne_zero]
  tauto

/-- Purely in terms of {lean}`DoubledQuiver G`, a closed walk of {lean}`G` is an undirected cycle if
and only if {lean}`walkToPath G p` is a directed cycle whose traversed arrows have distinct
underlying undirected edges. -/
theorem isCycle_iff_isCycle_walkToPath_and_nodup_map_edge_arrows {u : V} (p : G.Walk u u) :
    p.IsCycle ↔ ArrowWalk.IsCycle (Q := Hom G) (walkToPath G p) ∧
      ((ArrowWalk.arrows (Q := Hom G) (walkToPath G p)).map (fun a ↦ edge G a.2.2)).Nodup := by
  rw [isCycle_iff_isCycle_walkToPath_and_isTrail, map_edge_arrows_walkToPath,
    SimpleGraph.Walk.isTrail_def]

/-- Reachability in {lean}`DoubledQuiver G` while avoiding {lean}`vertex G '' X` is the existence of
a walk of {lean}`G` visiting no vertex of {lean}`X`. -/
theorem reachableAvoiding_hom_iff {X : Set V} {u v : V} :
    ReachableAvoiding (Hom G) (vertex G '' X) (vertex G u) (vertex G v) ↔
      ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ X := by
  simp only [reachableAvoiding_def]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨pathToWalk G q, fun w hw hwX ↦ hq (vertex G w) ?_ ⟨w, hwX, rfl⟩⟩,
    fun ⟨p, hp⟩ ↦ ⟨walkToPath G p, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ((support_pathToWalk G q) ▸ hw)
    simpa only [vertexEquiv_symm_apply] using hi
  · rintro _ hi ⟨w, hwX, rfl⟩
    have hmem : vertex G w ∈ p.support.map (vertex G) := by
      simpa only [ArrowWalk.vertices, vertices_walkToPath] using hi
    exact hp w ((List.mem_map_of_injective (vertex_injective G)).1 hmem) hwX

/-- Reachability in {lean}`DoubledQuiver G` after deleting all arrows whose underlying undirected
edge lies in {lean}`F` agrees with reachability in {lean}`G.deleteEdges F`. -/
theorem reachableWithout_edge_mem_iff (F : Set (Sym2 V)) {u v : V} :
    ReachableWithout (Q := Hom G) {a : TotalArrow G | edge G a.2.2 ∈ F}
      (vertex G u) (vertex G v) ↔ (G.deleteEdges F).Reachable u v := by
  have hpre : (unitBidirectedNetworkIso G).totalHomEquiv ⁻¹'
      {a : TotalArrow G | edge G a.2.2 ∈ F} =
      {a : Σ x y, (Graph.ofSimpleGraph G).BidirectedHom x y | a.2.2.val ∈ F} := by
    ext ⟨x, y, a⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Network.Iso.totalHomEquiv_apply]
    rw [edge_bidirectedNetworkIso_homEquiv]
  simpa [hpre, Graph.reachableWithout_bidirectedHom_iff, Graph.ofSimpleGraph_deleteEdges] using
    ((unitBidirectedNetworkIso G).reachableWithout_preimage_iff
      (F := {a : TotalArrow G | edge G a.2.2 ∈ F})
      (s := G.ofSimpleGraphVertexEquiv u) (t := G.ofSimpleGraphVertexEquiv v)).symm

/-- Local {lean}`k`-arc-reachability in {lean}`DoubledQuiver G` agrees with
{lean}`k`-edge-reachability in {lean}`G`. -/
@[simp]
theorem isArcReachable_hom_iff {k : ℕ} {u v : V} :
    IsArcReachable (Hom G) k (vertex G u) (vertex G v) ↔ G.IsEdgeReachable k u v := by
  simpa using ((unitBidirectedNetworkIso G).isArcReachable_iff (k := k)
    (s := G.ofSimpleGraphVertexEquiv u) (t := G.ofSimpleGraphVertexEquiv v)).symm

/-- Global {lean}`k`-arc-strength of {lean}`DoubledQuiver G` agrees with {lean}`k`-edge-connectivity
of {lean}`G`. -/
@[simp]
theorem isArcStrong_hom_iff {k : ℕ} :
    IsArcStrong (Hom G) k ↔ G.IsEdgeConnected k := by
  rw [← (unitBidirectedNetworkIso G).isArcStrong_iff, Graph.isArcStrong_bidirectedHom_iff,
    Graph.isEdgeConnected_ofSimpleGraph_iff]

/-- The arc connectivity of {lean}`DoubledQuiver G` equals the edge connectivity of {lean}`G`. -/
@[simp]
theorem arcConnectivity_hom :
    arcConnectivity (Hom G) = G.edgeConnectivity := by
  rw [← (unitBidirectedNetworkIso G).arcConnectivity_eq, Graph.arcConnectivity_bidirectedHom,
    Graph.edgeConnectivity_ofSimpleGraph]

/-- Global {lean}`k`-vertex-strength of {lean}`DoubledQuiver G` agrees with
{lean}`k`-vertex-connectivity of {lean}`G`. -/
@[simp]
theorem isVertexStrong_hom_iff {k : ℕ} :
    IsVertexStrong (Hom G) k ↔ G.IsVertexConnected k := by
  rw [← (unitBidirectedNetworkIso G).isVertexStrong_iff, Graph.isVertexStrong_bidirectedHom_iff,
    Graph.isVertexConnected_ofSimpleGraph_iff]

/-- The vertex strong connectivity of {lean}`DoubledQuiver G` equals the vertex connectivity of
{lean}`G`. -/
@[simp]
theorem vertexStrongConnectivity_hom :
    vertexStrongConnectivity (Hom G) = G.vertexConnectivity := by
  rw [← (unitBidirectedNetworkIso G).vertexStrongConnectivity_eq,
    Graph.vertexStrongConnectivity_bidirectedHom, Graph.vertexConnectivity_ofSimpleGraph]

end WalkAndConnectivity

/-! ### Assignment, excess, acyclic-support, cut-capacity, and flow transport -/

section Assignments

variable {V : Type u} (G : SimpleGraph V) (R : Type w')

/-- Transport arrow assignments between the bidirected arrow family of {lean}`Graph.ofSimpleGraph G`
and {lean}`DoubledQuiver G`. -/
def assignmentEquiv :
    Assignment (Graph.ofSimpleGraph G).BidirectedHom R ≃ Assignment (Hom G) R :=
  (unitBidirectedNetworkIso G).assignmentEquiv R

variable {R}

@[simp]
theorem assignmentEquiv_apply (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom R)
    {x y : V(Graph.ofSimpleGraph G)} (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    assignmentEquiv G R f (G.doubledHomEquiv x y a) = f a := by
  rw [assignmentEquiv,
    ← bidirectedNetworkIso_homEquiv_apply G (fun _ ↦ ()) (fun _ _ ↦ le_rfl) x y a,
    Assignment.apply_homOfEq ((unitBidirectedNetworkIso G).assignmentEquiv R f)]
  exact (unitBidirectedNetworkIso G).assignmentEquiv_apply R f a

@[simp]
theorem assignmentEquiv_symm_apply (f : Assignment (Hom G) R)
    {x y : V(Graph.ofSimpleGraph G)} (a : (Graph.ofSimpleGraph G).BidirectedHom x y) :
    (assignmentEquiv G R).symm f a = f (G.doubledHomEquiv x y a) := by
  rw [assignmentEquiv, (unitBidirectedNetworkIso G).assignmentEquiv_symm_apply,
    ← bidirectedNetworkIso_homEquiv_apply G (fun _ ↦ ()) (fun _ _ ↦ le_rfl) x y a,
    Assignment.apply_homOfEq f]

/-- Assignment transport along any {name}`bidirectedNetworkIso` agrees with the capacity-free
{name}`DoubledQuiver.assignmentEquiv`. -/
@[simp]
theorem bidirectedNetworkIso_assignmentEquiv {K : Type w} [Zero K] [LE K] (c : Sym2 V → K)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p) :
    (bidirectedNetworkIso G c hc).assignmentEquiv R = assignmentEquiv G R := by
  apply Equiv.ext
  intro f
  apply (assignmentEquiv G R).symm.injective
  ext x y a
  rw [assignmentEquiv_symm_apply, Equiv.symm_apply_apply,
    ← bidirectedNetworkIso_homEquiv_apply G c hc x y a,
    Assignment.apply_homOfEq ((bidirectedNetworkIso G c hc).assignmentEquiv R f)]
  exact (bidirectedNetworkIso G c hc).assignmentEquiv_apply R f a

@[simp]
theorem assignmentEquiv_zero [Zero R] :
    assignmentEquiv G R 0 = 0 := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    (unitBidirectedNetworkIso G).assignmentEquiv_zero]

/-- Transporting {lean}`(Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c)`
produces {lean}`DoubledQuiver.capacity G c`, with no nonnegativity or support assumption on
{lean}`c`. -/
@[simp]
theorem assignmentEquiv_bidirectedCapacity (c : Sym2 V → R) :
    assignmentEquiv G R ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c)) =
      capacity G c := by
  apply (assignmentEquiv G R).symm.injective
  ext x y a
  simp

/-- Assignment transport preserves and reflects the pointwise order. -/
theorem assignmentEquiv_le_assignmentEquiv_iff [LE R]
    (f g : Assignment (Graph.ofSimpleGraph G).BidirectedHom R) :
    assignmentEquiv G R f ≤ assignmentEquiv G R g ↔ f ≤ g := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)]
  exact (unitBidirectedNetworkIso G).assignmentEquiv_le_assignmentEquiv_iff f g

/-- Assignment transport preserves and reflects membership of arrow values. -/
theorem forall_assignmentEquiv_mem_iff {M : Type*} [Membership R M] (A : M)
    (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom R) :
    (∀ ⦃i j : DoubledQuiver G⦄ (e : i ⟶ j), assignmentEquiv G R f e ∈ A) ↔
      ∀ ⦃x y : V(Graph.ofSimpleGraph G)⦄ (a : (Graph.ofSimpleGraph G).BidirectedHom x y),
        f a ∈ A := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)]
  exact (unitBidirectedNetworkIso G).forall_assignmentEquiv_mem_iff A f

/-- Assignment transport preserves and reflects acyclicity of positive support. -/
@[simp]
theorem isAcyclic_assignmentEquiv_iff [Zero R] [LT R]
    (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom R) :
    (assignmentEquiv G R f).IsAcyclic ↔ f.IsAcyclic := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    (unitBidirectedNetworkIso G).isAcyclic_assignmentEquiv_iff]

end Assignments

section CutAndExcess

variable {V : Type u} {K : Type w} (G : SimpleGraph V)

/-- Transporting both the assignment and the endpoint sets along
{name (full := SimpleGraph.doubledVertexEquiv)}`doubledVertexEquiv` and
{name (full := SimpleGraph.doubledHomEquiv)}`doubledHomEquiv` preserves {name}`arrowSum`. -/
@[simp]
theorem arrowSum_assignmentEquiv
    [∀ x y, Fintype ((Graph.ofSimpleGraph G).BidirectedHom x y)]
    [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)] [AddCommMonoid K]
    (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom K)
    (S T : Finset V(Graph.ofSimpleGraph G)) :
    arrowSum (assignmentEquiv G K f)
      (S.map G.doubledVertexEquiv.toEmbedding) (T.map G.doubledVertexEquiv.toEmbedding) =
      arrowSum f S T := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    ← bidirectedNetworkIso_vertexEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    (unitBidirectedNetworkIso G).arrowSum_assignmentEquiv]

/-- Transporting an assignment along {name}`DoubledQuiver.assignmentEquiv` preserves
{name}`arrowSum` between lifted vertex finsets. -/
@[simp]
theorem arrowSum_assignmentEquiv_vertexFinset
    [∀ x y, Fintype ((Graph.ofSimpleGraph G).BidirectedHom x y)]
    [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)] [AddCommMonoid K]
    (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) (S T : Finset V) :
    arrowSum (assignmentEquiv G K f) (vertexFinset G S) (vertexFinset G T) =
      arrowSum f (G.toOfSimpleGraphFinset S) (G.toOfSimpleGraphFinset T) := by
  rw [← G.map_doubledVertexEquiv_toOfSimpleGraphFinset S,
    ← G.map_doubledVertexEquiv_toOfSimpleGraphFinset T, arrowSum_assignmentEquiv]

/-- The directed capacity leaving {lean}`vertexFinset G S` in {lean}`DoubledQuiver G` equals the
multigraph cut capacity of {lean}`S` in {lean}`Graph.ofSimpleGraph G`, with no off-graph support
condition on {lean}`c`. -/
theorem arrowSum_capacity_eq_edgeCutCapacity [Fintype V]
    [DecidableEq (DoubledQuiver G)] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommMonoid K] (c : Sym2 V → K) (S : Finset V) :
    arrowSum (capacity G c) (vertexFinset G S) (vertexFinset G S)ᶜ =
      (Graph.ofSimpleGraph G).edgeCutCapacity (G.ofSimpleGraphCapacity c)
        (G.toOfSimpleGraphFinset S) := by
  classical
  have hcompl : (G.toOfSimpleGraphFinset S)ᶜ.map G.doubledVertexEquiv.toEmbedding =
      (vertexFinset G S)ᶜ := by
    ext i
    rw [Finset.mem_map_equiv, Finset.mem_compl, Finset.mem_compl, G.doubledVertexEquiv_symm_apply,
      G.mem_toOfSimpleGraphFinset, mem_vertexFinset_iff]
  rw [← assignmentEquiv_bidirectedCapacity G c, ← hcompl,
    ← G.map_doubledVertexEquiv_toOfSimpleGraphFinset S, arrowSum_assignmentEquiv,
    Graph.arrowSum_bidirectedCapacity]

/-- When {lean}`c` vanishes off {lean}`G.edgeSet` away from the diagonal, the directed capacity
leaving {lean}`vertexFinset G S` in {lean}`DoubledQuiver G` equals
{lean}`TauCeti.pairCutCapacity c S`. Diagonal values of {lean}`c` may be arbitrary. -/
theorem arrowSum_capacity_eq_pairCutCapacity [Fintype V]
    [DecidableEq (DoubledQuiver G)] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommMonoid K] (c : Sym2 V → K)
    (hsupport : ∀ p, ¬p.IsDiag → p ∉ G.edgeSet → c p = 0) (S : Finset V) :
    arrowSum (capacity G c) (vertexFinset G S) (vertexFinset G S)ᶜ =
      pairCutCapacity c S := by
  rw [arrowSum_capacity_eq_edgeCutCapacity, G.edgeCutCapacity_eq_pairCutCapacity c hsupport S]

/-- On the bundled network {lean}`DoubledQuiver.network G c hc`, the cut bound of
{lean}`vertexFinset G S` equals {lean}`TauCeti.pairCutCapacity c S` whenever off-diagonal capacities
are supported on {lean}`G.edgeSet`. -/
theorem cutBound_network_eq_pairCutCapacity [Fintype V]
    [DecidableEq (DoubledQuiver G)] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommGroup K] [LE K] (c : Sym2 V → K) (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p)
    (hsupport : ∀ p, ¬p.IsDiag → p ∉ G.edgeSet → c p = 0) (S : Finset V) :
    cutBound (network G c hc).lower (network G c hc).upper (vertexFinset G S) =
      pairCutCapacity c S := by
  rw [network_lower, network_upper, cutBound_zero_left,
    arrowSum_capacity_eq_pairCutCapacity G c hsupport S]

/-- Excess is preserved by {name}`DoubledQuiver.assignmentEquiv`. -/
theorem excessAt_assignmentEquiv [Fintype V] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommGroup K] (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom K)
    (x : V(Graph.ofSimpleGraph G)) :
    excessAt (assignmentEquiv G K f) (G.doubledVertexEquiv x) = excessAt f x := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    ← bidirectedNetworkIso_vertexEquiv_apply G (fun _ ↦ ()) (fun _ _ ↦ le_rfl) x,
    (unitBidirectedNetworkIso G).excessAt_assignmentEquiv]

/-- Excess at {lean}`vertex G u` under {name}`DoubledQuiver.assignmentEquiv` agrees with excess at
{lean}`G.ofSimpleGraphVertexEquiv u`. -/
@[simp]
theorem excessAt_assignmentEquiv_vertex [Fintype V] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommGroup K] (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) (u : V) :
    excessAt (assignmentEquiv G K f) (vertex G u) =
      excessAt f (G.ofSimpleGraphVertexEquiv u) := by
  simpa using excessAt_assignmentEquiv G f (G.ofSimpleGraphVertexEquiv u)

/-- Circulations on {lean}`(Graph.ofSimpleGraph G).BidirectedHom` correspond to circulations on
{lean}`DoubledQuiver G`. -/
@[simp]
theorem isCirculation_assignmentEquiv_iff [Fintype V] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
    [AddCommGroup K] (f : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) :
    IsCirculation (assignmentEquiv G K f) ↔ IsCirculation f := by
  rw [← bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl),
    (unitBidirectedNetworkIso G).isCirculation_assignmentEquiv_iff]

end CutAndExcess

section Flows

variable {V : Type u} {K : Type w} (G : SimpleGraph V)
variable [Fintype V] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
variable [AddCommGroup K] [Preorder K]

-- `SimpleGraph.instFintypeOfSimpleGraphVertexSet` is noncomputable, so passing it as a `Type`
-- argument to `Network.Iso.boundedFlowEquiv` directly would force `boundedFlowEquiv` and
-- `flowEquiv` to be noncomputable. Building the data field `toFun` directly via `assignmentEquiv`
-- and projecting the `Prop` fields from these auxiliary equivalences keeps the public equivalences
-- computable without duplicating any conservation or interval proofs.
private noncomputable def boundedFlowEquivAux
    (lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) (s t : V) :
    BoundedFlow lo hi (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t) ≃
      BoundedFlow (assignmentEquiv G K lo) (assignmentEquiv G K hi)
        (vertex G s) (vertex G t) :=
  ((unitBidirectedNetworkIso G).boundedFlowEquiv lo hi
    (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t)).trans
    (BoundedFlow.congr
      (DFunLike.congr_fun
        (bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)) lo)
      (DFunLike.congr_fun
        (bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)) hi)
      (by simp) (by simp))

/-- Bounded {lean}`s`–{lean}`t` assignments on {lean}`(Graph.ofSimpleGraph G).BidirectedHom`
correspond to bounded assignments between the transported bounds on {lean}`DoubledQuiver G`. -/
def boundedFlowEquiv (lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) (s t : V) :
    BoundedFlow lo hi (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t) ≃
      BoundedFlow (assignmentEquiv G K lo) (assignmentEquiv G K hi)
        (vertex G s) (vertex G t) where
  toFun f :=
    { toFun := assignmentEquiv G K f.toFun
      mem_Icc := by
        simpa [boundedFlowEquivAux] using (boundedFlowEquivAux G lo hi s t f).mem_Icc
      conserve := by
        simpa [boundedFlowEquivAux] using (boundedFlowEquivAux G lo hi s t f).conserve }
  invFun f :=
    { toFun := (assignmentEquiv G K).symm f.toFun
      mem_Icc := by
        simpa [boundedFlowEquivAux] using ((boundedFlowEquivAux G lo hi s t).symm f).mem_Icc
      conserve := by
        simpa [boundedFlowEquivAux] using ((boundedFlowEquivAux G lo hi s t).symm f).conserve }
  left_inv f := BoundedFlow.ext ((assignmentEquiv G K).symm_apply_apply f.toFun)
  right_inv f := BoundedFlow.ext ((assignmentEquiv G K).apply_symm_apply f.toFun)

@[simp]
theorem boundedFlowEquiv_apply_toFun {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K}
    {s t : V} (f : BoundedFlow lo hi (G.ofSimpleGraphVertexEquiv s)
      (G.ofSimpleGraphVertexEquiv t)) :
    (boundedFlowEquiv G lo hi s t f).toFun = assignmentEquiv G K f.toFun :=
  (rfl)

@[simp]
theorem boundedFlowEquiv_symm_apply_toFun
    {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K} {s t : V}
    (f : BoundedFlow (assignmentEquiv G K lo) (assignmentEquiv G K hi) (vertex G s) (vertex G t)) :
    ((boundedFlowEquiv G lo hi s t).symm f).toFun = (assignmentEquiv G K).symm f.toFun :=
  (rfl)

private theorem boundedFlowEquiv_eq_aux
    (lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K) (s t : V) :
    boundedFlowEquiv G lo hi s t = boundedFlowEquivAux G lo hi s t := by
  apply Equiv.ext
  intro f
  exact BoundedFlow.ext (by simp [boundedFlowEquivAux])

@[simp]
theorem val_boundedFlowEquiv {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K}
    {s t : V} (f : BoundedFlow lo hi (G.ofSimpleGraphVertexEquiv s)
      (G.ofSimpleGraphVertexEquiv t)) :
    (boundedFlowEquiv G lo hi s t f).val = f.val := by
  rw [boundedFlowEquiv_eq_aux, boundedFlowEquivAux, Equiv.trans_apply, BoundedFlow.val_congr,
    Network.Iso.boundedFlowEquiv_apply, (unitBidirectedNetworkIso G).val_mapBoundedFlow]

@[simp]
theorem val_boundedFlowEquiv_symm {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K}
    {s t : V}
    (f : BoundedFlow (assignmentEquiv G K lo) (assignmentEquiv G K hi) (vertex G s) (vertex G t)) :
    ((boundedFlowEquiv G lo hi s t).symm f).val = f.val := by
  simpa only [Equiv.apply_symm_apply] using
    (val_boundedFlowEquiv G ((boundedFlowEquiv G lo hi s t).symm f)).symm

/-- {name}`DoubledQuiver.boundedFlowEquiv` preserves and reflects maximality of bounded flows. -/
@[simp]
theorem isMaximum_boundedFlowEquiv_iff {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K}
    {s t : V} (f : BoundedFlow lo hi (G.ofSimpleGraphVertexEquiv s)
      (G.ofSimpleGraphVertexEquiv t)) :
    (boundedFlowEquiv G lo hi s t f).IsMaximum ↔ f.IsMaximum := by
  rw [boundedFlowEquiv_eq_aux, boundedFlowEquivAux, Equiv.trans_apply,
    BoundedFlow.isMaximum_congr_iff, Network.Iso.boundedFlowEquiv_apply,
    (unitBidirectedNetworkIso G).isMaximum_mapBoundedFlow_iff]

/-- The inverse of {name}`DoubledQuiver.boundedFlowEquiv` preserves and reflects maximality of
bounded flows. -/
@[simp]
theorem isMaximum_boundedFlowEquiv_symm_iff
    {lo hi : Assignment (Graph.ofSimpleGraph G).BidirectedHom K} {s t : V}
    (f : BoundedFlow (assignmentEquiv G K lo) (assignmentEquiv G K hi) (vertex G s) (vertex G t)) :
    ((boundedFlowEquiv G lo hi s t).symm f).IsMaximum ↔ f.IsMaximum := by
  simpa only [Equiv.apply_symm_apply] using
    (isMaximum_boundedFlowEquiv_iff G ((boundedFlowEquiv G lo hi s t).symm f)).symm

private noncomputable def flowEquivAux (c : Sym2 V → K) (s t : V) :
    Flow ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
        (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t) ≃
      Flow (capacity G c) (vertex G s) (vertex G t) :=
  ((unitBidirectedNetworkIso G).flowEquiv
    ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
    (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t)).trans
    (Flow.congr
      ((DFunLike.congr_fun
        (bidirectedNetworkIso_assignmentEquiv G (fun _ ↦ ()) (fun _ _ ↦ le_rfl)) _).trans
        (assignmentEquiv_bidirectedCapacity G c))
      (by simp) (by simp))

/-- Ordinary {lean}`s`–{lean}`t` flows for simple-graph pair capacities on
{lean}`(Graph.ofSimpleGraph G).BidirectedHom` are canonically equivalent to ordinary flows on
{lean}`DoubledQuiver G` for {lean}`DoubledQuiver.capacity G c`. -/
def flowEquiv (c : Sym2 V → K) (s t : V) :
    Flow ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
        (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t) ≃
      Flow (capacity G c) (vertex G s) (vertex G t) where
  toFun f :=
    { toFun := assignmentEquiv G K f.toFun
      mem_Icc := by
        simpa [flowEquivAux] using (flowEquivAux G c s t f).mem_Icc
      conserve := by
        simpa [flowEquivAux] using (flowEquivAux G c s t f).conserve
      excessAt_sink_nonneg := by
        simpa [flowEquivAux] using (flowEquivAux G c s t f).excessAt_sink_nonneg }
  invFun f :=
    { toFun := (assignmentEquiv G K).symm f.toFun
      mem_Icc := by
        simpa [flowEquivAux] using ((flowEquivAux G c s t).symm f).mem_Icc
      conserve := by
        simpa [flowEquivAux] using ((flowEquivAux G c s t).symm f).conserve
      excessAt_sink_nonneg := by
        simpa [flowEquivAux] using ((flowEquivAux G c s t).symm f).excessAt_sink_nonneg }
  left_inv f := Flow.ext ((assignmentEquiv G K).symm_apply_apply f.toFun)
  right_inv f := Flow.ext ((assignmentEquiv G K).apply_symm_apply f.toFun)

@[simp]
theorem flowEquiv_apply_toFun {c : Sym2 V → K} {s t : V}
    (f : Flow ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
      (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t)) :
    (flowEquiv G c s t f).toFun = assignmentEquiv G K f.toFun :=
  (rfl)

@[simp]
theorem flowEquiv_symm_apply_toFun {c : Sym2 V → K} {s t : V}
    (f : Flow (capacity G c) (vertex G s) (vertex G t)) :
    ((flowEquiv G c s t).symm f).toFun = (assignmentEquiv G K).symm f.toFun :=
  (rfl)

private theorem flowEquiv_eq_aux (c : Sym2 V → K) (s t : V) :
    flowEquiv G c s t = flowEquivAux G c s t := by
  apply Equiv.ext
  intro f
  exact Flow.ext (by simp [flowEquivAux])

@[simp]
theorem val_flowEquiv {c : Sym2 V → K} {s t : V}
    (f : Flow ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
      (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t)) :
    (flowEquiv G c s t f).val = f.val := by
  rw [flowEquiv_eq_aux, flowEquivAux, Equiv.trans_apply, Flow.toBoundedFlow_congr,
    BoundedFlow.val_congr, Network.Iso.flowEquiv_apply, (unitBidirectedNetworkIso G).val_mapFlow]

@[simp]
theorem val_flowEquiv_symm {c : Sym2 V → K} {s t : V}
    (f : Flow (capacity G c) (vertex G s) (vertex G t)) :
    ((flowEquiv G c s t).symm f).val = f.val := by
  simpa only [Equiv.apply_symm_apply] using (val_flowEquiv G ((flowEquiv G c s t).symm f)).symm

/-- {name}`DoubledQuiver.flowEquiv` preserves and reflects maximality of flows. -/
@[simp]
theorem isMaximum_flowEquiv_iff {c : Sym2 V → K} {s t : V}
    (f : Flow ((Graph.ofSimpleGraph G).bidirectedCapacity (G.ofSimpleGraphCapacity c))
      (G.ofSimpleGraphVertexEquiv s) (G.ofSimpleGraphVertexEquiv t)) :
    (flowEquiv G c s t f).IsMaximum ↔ f.IsMaximum := by
  rw [flowEquiv_eq_aux, flowEquivAux, Equiv.trans_apply, Flow.isMaximum_congr_iff,
    Network.Iso.flowEquiv_apply, (unitBidirectedNetworkIso G).isMaximum_mapFlow_iff]

/-- The inverse of {name}`DoubledQuiver.flowEquiv` preserves and reflects maximality of flows. -/
@[simp]
theorem isMaximum_flowEquiv_symm_iff {c : Sym2 V → K} {s t : V}
    (f : Flow (capacity G c) (vertex G s) (vertex G t)) :
    ((flowEquiv G c s t).symm f).IsMaximum ↔ f.IsMaximum := by
  simpa only [Equiv.apply_symm_apply] using
    (isMaximum_flowEquiv_iff G ((flowEquiv G c s t).symm f)).symm

/-- *Weak duality on {lean}`DoubledQuiver G`.* When off-diagonal capacities vanish away from
{lean}`G.edgeSet`, every flow on {lean}`DoubledQuiver G` from {lean}`vertex G s` to
{lean}`vertex G t` has value at most {lean}`TauCeti.pairCutCapacity c S` for every cut {lean}`S`
separating {lean}`s` from {lean}`t`. -/
theorem val_le_pairCutCapacity [AddLeftMono K] {c : Sym2 V → K} {s t : V}
    (f : Flow (capacity G c) (vertex G s) (vertex G t))
    (hsupport : ∀ p, ¬p.IsDiag → p ∉ G.edgeSet → c p = 0)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val ≤ pairCutCapacity c S := by
  rw [← val_flowEquiv_symm G f]
  exact ((flowEquiv G c s t).symm f).val_le_pairCutCapacity hsupport hs ht

end Flows

section MaxFlowMinCut

variable {V : Type u} {K : Type w} (G : SimpleGraph V)
variable [Fintype V] [∀ i j : DoubledQuiver G, Fintype (i ⟶ j)]
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- *Undirected max-flow/min-cut on {lean}`DoubledQuiver G`, with integrality.* Let pair capacities
{lean}`c` be nonnegative on {lean}`G.edgeSet` and vanish off {lean}`G.edgeSet` away from the
diagonal. For distinct vertices {lean}`s` and {lean}`t`, there is an acyclic flow on
{lean}`DoubledQuiver G` from {lean}`vertex G s` to {lean}`vertex G t` whose value equals
{name}`TauCeti.pairCutCapacity` of {lean}`c` and $`S` for some separating cut $`S`. If all edge
capacities lie in an additive subgroup {lean}`A`, all arrow values of the flow can be chosen in
{lean}`A` as well. -/
theorem exists_flow_val_eq_pairCutCapacity_mem (c : Sym2 V → K) {s t : V} (hst : s ≠ t)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p)
    (hsupport : ∀ p, ¬p.IsDiag → p ∉ G.edgeSet → c p = 0)
    (A : AddSubgroup K) (hcA : ∀ p ∈ G.edgeSet, c p ∈ A) :
    ∃ f : Flow (capacity G c) (vertex G s) (vertex G t),
      f.toFun.IsAcyclic ∧
      (∀ ⦃i j : DoubledQuiver G⦄ (e : i ⟶ j), f.toFun e ∈ A) ∧
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ f.val = pairCutCapacity c S := by
  obtain ⟨f, hfacyc, hfA, S, hsS, htS, hval⟩ :=
    G.exists_flow_val_eq_pairCutCapacity_mem c hst hc hsupport A hcA
  refine ⟨flowEquiv G c s t f, ?_, ?_, S, hsS, htS, ?_⟩
  · rwa [flowEquiv_apply_toFun, isAcyclic_assignmentEquiv_iff]
  · rwa [flowEquiv_apply_toFun, forall_assignmentEquiv_mem_iff]
  · rwa [val_flowEquiv]

/-- *Undirected max-flow/min-cut on {lean}`DoubledQuiver G`.* For pair capacities nonnegative on
{lean}`G.edgeSet` and supported off the diagonal on {lean}`G.edgeSet`, distinct vertices admit an
acyclic flow on {lean}`DoubledQuiver G` and a separating cut of equal value and pair capacity. -/
theorem exists_flow_val_eq_pairCutCapacity (c : Sym2 V → K) {s t : V} (hst : s ≠ t)
    (hc : ∀ p ∈ G.edgeSet, 0 ≤ c p)
    (hsupport : ∀ p, ¬p.IsDiag → p ∉ G.edgeSet → c p = 0) :
    ∃ f : Flow (capacity G c) (vertex G s) (vertex G t),
      f.toFun.IsAcyclic ∧
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ f.val = pairCutCapacity c S := by
  obtain ⟨f, hfacyc, -, hS⟩ :=
    exists_flow_val_eq_pairCutCapacity_mem G c hst hc hsupport ⊤ fun _ _ ↦ AddSubgroup.mem_top _
  exact ⟨f, hfacyc, hS⟩

end MaxFlowMinCut

end TauCeti.DoubledQuiver
