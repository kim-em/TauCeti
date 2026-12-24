/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic connectivity and the vertex connectivity

Fiedler's bound $`a(G) \le \kappa(G)` compares the algebraic connectivity $`a(G)`, the second
smallest Laplacian eigenvalue of a finite simple graph, with its vertex connectivity $`\kappa(G)`,
for every graph that is not complete. With Whitney's inequality $`\kappa(G) \le \kappa'(G)`
({name}`SimpleGraph.vertexConnectivity_le_edgeConnectivity`) and $`\kappa'(G) \le \delta(G)`
({name}`SimpleGraph.edgeConnectivity_le_minDegree`), it places $`a(G)` at the bottom of the chain
$`a(G) \le \kappa(G) \le \kappa'(G) \le \delta(G)` of connectivity invariants.

The proof finds a set $`D` of at most $`\kappa(G)` vertices whose deletion leaves a disconnected
graph, and applies Fiedler's vertex-cut bound {name}`SimpleGraph.algebraicConnectivity_le_card`. If
the graph has at least $`\kappa(G) + 2` vertices, it is not $`(\kappa(G) + 1)`-vertex-connected,
which provides such a set. Otherwise $`\kappa(G) = n - 1`, and deleting all vertices but two
nonadjacent ones, which exist as the graph is not complete, leaves two isolated vertices.

The complete graph $`K_n` shows that the hypothesis is needed: for $`n \ge 2` its algebraic
connectivity is $`n`, while its vertex connectivity is $`n - 1`.

## Main results

* {forward}`SimpleGraph.algebraicConnectivity_le_vertexConnectivity`: $`a(G) \le \kappa(G)` for
  $`G \ne \top`.

## References

* M. Fiedler, _Algebraic connectivity of graphs_, Czechoslovak Math. J. 23 (1973), 298–305.
* D. Cvetković, P. Rowlinson and S. Simić, _An Introduction to the Theory of Graph Spectra_,
  LMS Student Texts 75, Cambridge University Press, 2010, Corollary 7.4.6.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- *Fiedler's vertex-connectivity bound.* The algebraic connectivity of a graph that is not
complete is at most its vertex connectivity. -/
theorem algebraicConnectivity_le_vertexConnectivity (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤ G.vertexConnectivity.toNat := by
  classical
  obtain ⟨x, y, hxy, hnadj⟩ := ne_top_iff_exists_not_adj.mp hG
  have : Nonempty V := ⟨x⟩
  set k := G.vertexConnectivity.toNat
  have hk : (k : ℕ∞) = G.vertexConnectivity := ENat.natCast_toNat G.vertexConnectivity_ne_top
  -- `G` is not `(k + 1)`-vertex-connected.
  have hnot : ¬G.IsVertexConnected (k + 1 : ℕ) := by
    rw [isVertexConnected_iff_le_vertexConnectivity, ← hk, Nat.cast_le]
    omega
  rw [isVertexConnected_iff, not_and_or, not_forall] at hnot
  rcases hnot with hcard | ⟨s, hs⟩
  · -- Few vertices: `n ≤ k + 1`. Delete everything but `x` and `y`.
    rw [ENat.card_eq_coe_fintype_card, ← Nat.cast_add_one, Nat.cast_le] at hcard
    have hD : #({x, y}ᶜ : Finset V) ≤ k := by
      rw [card_compl, card_pair hxy]
      omega
    refine (G.algebraicConnectivity_le_card _ fun hc ↦ ?_).trans (by exact_mod_cast hD)
    -- The subgraph induced on `{x, y}` has no edges, so it is not connected.
    have hbot : G.induce ((({x, y}ᶜ : Finset V) : Set V)ᶜ) = ⊥ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [coe_compl, coe_pair, compl_compl, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [G.irrefl, hnadj, fun h ↦ hnadj h.symm, G.irrefl]
    rw [hbot, connected_bot_iff] at hc
    have hx : x ∈ ((({x, y}ᶜ : Finset V) : Set V)ᶜ) := by simp
    have hy : y ∈ ((({x, y}ᶜ : Finset V) : Set V)ᶜ) := by simp
    exact hxy (congrArg Subtype.val (hc.1.elim ⟨x, hx⟩ ⟨y, hy⟩))
  · -- Some set `s` of at most `k` vertices disconnects `G`.
    rw [not_imp] at hs
    obtain ⟨hs, hpre⟩ := hs
    have hD : #s.toFinset ≤ k := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
      omega
    refine (G.algebraicConnectivity_le_card s.toFinset fun hc ↦ hpre ?_).trans
      (by exact_mod_cast hD)
    rw [Set.coe_toFinset] at hc
    exact hc.preconnected

end SimpleGraph
