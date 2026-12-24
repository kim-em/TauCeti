/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Ear.StrongConnectivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Directed ear decompositions of digraphs

This file specializes the directed ear characterization of strong connectivity from networks to
digraphs via {name}`Digraph.toNetwork` (defined in
{module}`TauCeti.Combinatorics.Digraph.ArrowWalk`).

Loops in $`D` are retained as arrows in {forward_lean}`(D : Digraph V).AdjHom v v` (closed ears of
length one), and every {forward_lean}`∀ (D : Digraph V) (v w : V), D.AdjHom v w = PLift (D.Adj v w)`
is a subsingleton and therefore automatically {name}`Finite`, so the finite-network ear
characterization requires only {forward_lean}`[Finite V]` (no decidability assumptions on $`V` or
{forward_lean}`(D : Digraph V).Adj`).

## Main results

* {forward}`Digraph.forall_reflTransGen_iff_nonempty_earDecomposition`: a finite digraph on a
  nonempty vertex type is strongly connected if and only if
  {forward_lean}`(D : Digraph V).toNetwork` admits a directed ear decomposition of $`\top`.
* {forward}`Digraph.forall_reflTransGen_iff_exists_earDecomposition_initialVertex`: strong
  connectivity is equivalent to an ear decomposition starting at any prescribed vertex $`v_0`.
* {forward}`Digraph.forall_reflTransGen_iff_exists_cycle_earDecomposition`: on a finite nontrivial
  vertex type, strong connectivity is equivalent to an ear decomposition whose
  $`\operatorname{stage}(1)` is a directed cycle of length at least $`2`.
* {forward}`Digraph.earDecomposition_length_eq_zero_iff`: an ear decomposition of $`\top` has zero
  ears exactly when $`V` is a subsingleton and $`D = \bot`.
* {forward}`Digraph.existsUnique_ear_of_adj`: every directed edge (including any loop) belongs to a
  unique ear of any ear decomposition of $`\top`.

## References

* J. Bang-Jensen and G. Gutin, _Digraphs: Theory, Algorithms and Applications_, 2nd ed.,
  Section 5.3.
-/

public section

open TauCeti Relation

universe u

namespace Digraph

variable {V : Type u} {D : Digraph V}

/-- In a strongly connected digraph (without finiteness assumptions), every nonempty proper
subnetwork of {lean}`D.toNetwork` admits an open or closed directed ear. -/
theorem nonempty_ear_of_ne_top {S : D.toNetwork.Subnetwork} (hD : ∀ v w, ReflTransGen D.Adj v w)
    (hS_ne : S.vertexSet.Nonempty) (hS_top : S ≠ ⊤) : Nonempty (D.toNetwork.Ear S) :=
  Network.Ear.nonempty_of_ne_top (D.isStronglyConnected_iff.2 hD) hS_ne hS_top

/-- In a finite strongly connected digraph, every partial ear decomposition extends to a full ear
decomposition of {lean}`(⊤ : D.toNetwork.Subnetwork)` preserving its initial vertex, prefix stages,
and displayed ears. -/
theorem exists_earDecomposition_top_extend [Finite V]
    (hD : ∀ v w, ReflTransGen D.Adj v w) {S : D.toNetwork.Subnetwork}
    (E : D.toNetwork.EarDecomposition S) :
    ∃ (E' : D.toNetwork.EarDecomposition ⊤) (h : E.length ≤ E'.length),
      E'.initialVertex = E.initialVertex ∧
      (∀ j : Fin (E.length + 1), E'.stage (Fin.castLE (Nat.succ_le_succ h) j) = E.stage j) ∧
      ∀ i : Fin E.length, HEq (E'.ear (Fin.castLE h i)) (E.ear i) :=
  Network.EarDecomposition.exists_earDecomposition_top_extend (D.isStronglyConnected_iff.2 hD) E

/-- A finite digraph is strongly connected if and only if {lean}`D.toNetwork` admits a directed ear
decomposition of {lean}`(⊤ : D.toNetwork.Subnetwork)` starting at a prescribed vertex {lean}`v₀`. -/
theorem forall_reflTransGen_iff_exists_earDecomposition_initialVertex [Finite V] (v₀ : V) :
    (∀ v w, ReflTransGen D.Adj v w) ↔
      ∃ E : D.toNetwork.EarDecomposition ⊤, E.initialVertex = v₀ := by
  rw [← D.isStronglyConnected_iff,
    D.toNetwork.isStronglyConnected_iff_exists_earDecomposition_initialVertex v₀]

/-- *Directed ear characterization of strongly connected digraphs.* A finite digraph on a
nonempty vertex type is strongly connected if and only if {lean}`D.toNetwork` admits a directed ear
decomposition of {lean}`(⊤ : D.toNetwork.Subnetwork)`. -/
theorem forall_reflTransGen_iff_nonempty_earDecomposition [Nonempty V] [Finite V] :
    (∀ v w, ReflTransGen D.Adj v w) ↔ Nonempty (D.toNetwork.EarDecomposition ⊤) := by
  rw [← D.isStronglyConnected_iff,
    D.toNetwork.isStronglyConnected_iff_nonempty_earDecomposition]

/-- On any finite digraph, {lean}`D.toNetwork` admits a directed ear decomposition of
{lean}`(⊤ : D.toNetwork.Subnetwork)` if and only if {lean}`V` is nonempty and every vertex reaches
every other vertex along {lean}`D.Adj`. -/
theorem nonempty_earDecomposition_top_iff [Finite V] :
    Nonempty (D.toNetwork.EarDecomposition ⊤) ↔
      Nonempty V ∧ ∀ v w, ReflTransGen D.Adj v w := by
  rw [D.toNetwork.nonempty_earDecomposition_top_iff, D.isStronglyConnected_iff]

/-- An ear decomposition of {lean}`(⊤ : D.toNetwork.Subnetwork)` in {lean}`D.toNetwork` has zero
ears if and only if {lean}`V` has at most one vertex and {lean}`D` has no directed edges (not even a
loop). -/
theorem earDecomposition_length_eq_zero_iff (E : D.toNetwork.EarDecomposition ⊤) :
    E.length = 0 ↔ Subsingleton V ∧ D = ⊥ := by
  rw [E.length_eq_zero_iff]
  refine and_congr_right' ⟨fun hE ↦ ?_, fun hbot ↦ ⟨fun ⟨x, y, ⟨hadj⟩⟩ ↦ ?_⟩⟩
  · ext x y
    exact ⟨fun hadj ↦ hE.false ⟨x, y, ⟨hadj⟩⟩, False.elim⟩
  · subst hbot
    exact hadj

/-- In a finite strongly connected digraph, every directed cycle along {lean}`D.AdjHom` appears as
the initial closed ear and $`\operatorname{stage}(1)` of a directed ear decomposition of
{lean}`(⊤ : D.toNetwork.Subnetwork)`. -/
theorem exists_earDecomposition_of_isCycle [Finite V] (hD : ∀ v w, ReflTransGen D.Adj v w)
    {v₀ : V} {c : ArrowWalk D.AdjHom v₀ v₀} (hc : c.IsCycle) :
    ∃ (E : D.toNetwork.EarDecomposition ⊤) (h : 0 < E.length),
      E.initialVertex = v₀ ∧ E.kindAt ⟨0, h⟩ = .closed ∧ E.walkAt ⟨0, h⟩ = ⟨v₀, v₀, c⟩ ∧
        E.stage ⟨1, Nat.succ_lt_succ h⟩ = c.toSubnetwork :=
  D.toNetwork.exists_earDecomposition_of_isCycle (D.isStronglyConnected_iff.2 hD) hc

/-- *Cycle-starting directed ear characterization for digraphs.* On a finite nontrivial vertex type,
{lean}`D` is strongly connected if and only if some directed cycle of length at least $`2` along
{lean}`D.AdjHom` forms $`\operatorname{stage}(1)` of a directed ear decomposition of
{lean}`(⊤ : D.toNetwork.Subnetwork)` in {lean}`D.toNetwork`. -/
theorem forall_reflTransGen_iff_exists_cycle_earDecomposition [Nontrivial V] [Finite V] :
    (∀ v w, ReflTransGen D.Adj v w) ↔
      ∃ (v₀ : V) (c : ArrowWalk D.AdjHom v₀ v₀) (E : D.toNetwork.EarDecomposition ⊤)
        (h : 0 < E.length),
        c.IsCycle ∧ 2 ≤ c.length ∧ E.initialVertex = v₀ ∧
          E.stage ⟨1, Nat.succ_lt_succ h⟩ = c.toSubnetwork := by
  rw [← D.isStronglyConnected_iff,
    D.toNetwork.isStronglyConnected_iff_exists_cycle_earDecomposition]

/-- Every directed edge of {lean}`D` (including any loop) belongs to the arrow set of a unique ear
of any ear decomposition of {lean}`(⊤ : D.toNetwork.Subnetwork)` in {lean}`D.toNetwork`. -/
theorem existsUnique_ear_of_adj (E : D.toNetwork.EarDecomposition ⊤) {v w : V} (h : D.Adj v w) :
    ∃! i : Fin E.length, (⟨v, w, ⟨h⟩⟩ : Σ x y, D.AdjHom x y) ∈ (E.ear i).toSubnetwork.arrowSet :=
  E.existsUnique_ear ⟨v, w, ⟨h⟩⟩

end Digraph
