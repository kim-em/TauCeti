/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.EdgeCover

import Mathlib.Combinatorics.SimpleGraph.Hall
import TauCeti.Combinatorics.Graph.Bipartition
import TauCeti.Combinatorics.Graph.Matching.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Matching.VertexCover
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kőnig's theorem, the Kőnig–Ore deficiency formula, and Hall's theorem

This file proves Kőnig's min-max theorem, Kőnig's edge cover theorem, and the Kőnig–Ore deficiency
theorem for finite bipartite simple graphs, together with the resulting Hall marriage equivalences:

* *Kőnig's theorem* ({forward}`SimpleGraph.IsBipartite.matchingNum_eq_vertexCoverNum`): in every
  finite bipartite simple graph $`G`, {name}`SimpleGraph.matchingNum` of $`G` equals
  {name}`SimpleGraph.vertexCoverNum` of $`G`. Combining
  {forward}`SimpleGraph.IsBipartite.matchingNum_eq_vertexCoverNum` applied to a bipartiteness proof
  $`h` with the general duality lemmas in {module}`TauCeti.Combinatorics.SimpleGraph.Matching.Basic`
  yields extremal witnesses
  ({name}`SimpleGraph.exists_isMaximumMatching_isMinimumVertexCover_encard_eq_of_matchingNum_eq` and
  {forward}`SimpleGraph.IsBipartite.exists_isMaximumMatching_isMinimumVertexCover_ncard_eq`),
  universal equal-size duality
  ({name (full := SimpleGraph.Subgraph.IsMaximumMatching.encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq)}`encard_edgeSet_eq_of_isMinimumVertexCover_of_matchingNum_eq`),
  and dual-witness characterizations in {lean}`ℕ∞` and $`\mathbb{N}`.
* *Kőnig's edge cover theorem* ({forward}`SimpleGraph.IsBipartite.indepNum_eq_edgeCoverNum`): in a
  finite bipartite simple graph in which every vertex has a neighbour, $`\alpha(G) = \rho(G)`. It
  follows from Kőnig's theorem $`\nu = \tau`, Gallai's identity $`\alpha + \tau = n`
  ({name}`SimpleGraph.indepNum_add_vertexCoverNum_eq_enatCard`) and Gallai's identity
  $`\nu + \rho = n` ({name}`SimpleGraph.matchingNum_add_edgeCoverNum`).
* *The Kőnig–Ore deficiency formula*: for any bipartition {name}`SimpleGraph.IsBipartiteWith` of
  $`G` with sides $`L` and $`R`, every matching $`M` and every $`S \subseteq L` satisfy
  $`\operatorname{encard}(E(M)) + \operatorname{encard}(S) \le \operatorname{encard}(L) + \operatorname{encard}\left(\bigcup_{x \in S} N_G(x)\right)`
  ({forward}`SimpleGraph.Subgraph.IsMatching.encard_edgeSet_add_encard_le`, with finite
  $`\mathbb{N}` form {forward}`SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_add_ncard_le`). On a
  finite vertex type, some matching $`M` and $`S \subseteq L` attain equality in both {lean}`ℕ∞` and
  $`\mathbb{N}` ({forward}`SimpleGraph.IsBipartiteWith.exists_isMatching_encard_add_encard_eq`,
  {forward}`SimpleGraph.IsBipartiteWith.exists_isMatching_ncard_add_ncard_eq`), yielding the
  numerical deficiency formula
  {forward}`SimpleGraph.IsBipartiteWith.matchingNum_eq_encard_sub_iSup`.
* *Hall's marriage theorem*: Mathlib's {name}`SimpleGraph.exists_isMatching_of_forall_ncard_le`
  already gives the sufficient Hall condition for locally finite bipartite graphs. This file
  supplies the converse and two-way side-saturating equivalences in $`\mathbb{N}` and {lean}`ℕ∞`
  under a {name}`SimpleGraph.LocallyFinite` instance on $`G`
  ({forward}`SimpleGraph.IsBipartiteWith.exists_isMatching_verts_superset_iff_forall_ncard_le`,
  reusing {name}`SimpleGraph.exists_isMatching_of_forall_ncard_le`, and
  {forward}`SimpleGraph.IsBipartiteWith.exists_isMatching_verts_superset_iff_forall_encard_le`),
  together with the finite equal-side perfect-matching equivalence
  ({forward}`SimpleGraph.IsBipartiteWith.exists_isPerfectMatching_iff_ncard_eq_and_forall_ncard_le`).

## Implementation notes

On a finite vertex type, Kőnig's theorem is transported from the ordinary multigraph theorem
{name}`Graph.IsBipartition.exists_isMatching_card_eq_vertexCoverNum` on
{forward_lean}`Graph.ofSimpleGraph G` via
{name}`SimpleGraph.IsBipartite.exists_isBipartition_ofSimpleGraph` (which extends any bipartition
{name}`SimpleGraph.IsBipartiteWith` of $`G` with sides $`s` and $`t`
to one with sides $`s` and $`s^\complement`)
and {name}`SimpleGraph.matchingSubgraph`. The extremal Kőnig interface
({name}`SimpleGraph.Subgraph.IsMaximumMatching`, {name}`SimpleGraph.IsMinimumVertexCover`, and the
extremal duality characterizations) follows the formal design precedent of [Mathlib PR
#33032](https://github.com/leanprover-community/mathlib4/pull/33032), while the proof here uses that
multigraph transport rather than an alternating-path proof.

From a matching $`M` and vertex cover $`C` with
$`\operatorname{encard}(E(M)) = \operatorname{encard}(C)`, setting $`S = L \setminus C` places all
neighbours of $`S` inside $`C \setminus L`, yielding Kőnig–Ore directly without subtraction in
{lean}`ℕ∞`.

## References

* D. Kőnig, _Gráfok és alkalmazásuk a determinánsok és a halmazok elméletére_, Mat. Természett.
  Ért. 34 (1916), 104--119.
* P. Hall, _On representatives of subsets_, J. London Math. Soc. 10 (1935), 26--30.
* Ø. Ore, _Graphs and matching theorems_, Duke Math. J. 22 (1955), 625--639.
* A. Schrijver, _A Course in Combinatorial Optimization_, lecture notes, CWI/UvA, version of
  March 23, 2017: Corollary 3.3a, p. 42 (Kőnig's edge cover theorem).
* [Mathlib PR #33032](https://github.com/leanprover-community/mathlib4/pull/33032) for the design
  precedent of the extremal Kőnig interface.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Kőnig's theorem -/

open scoped Graph in
/-- *Kőnig's theorem.* In any finite bipartite simple graph, the matching number equals the
vertex cover number. -/
theorem IsBipartite.matchingNum_eq_vertexCoverNum [Finite V] (h : G.IsBipartite) :
    G.matchingNum = G.vertexCoverNum := by
  obtain ⟨L, R, hLR⟩ := h.exists_isBipartition_ofSimpleGraph
  obtain ⟨M₀, hM₀, hcard⟩ := hLR.exists_isMatching_card_eq_vertexCoverNum
  have hM : (G.matchingSubgraph (M₀ : Set E(Graph.ofSimpleGraph G))).IsMatching :=
    (G.matchingSubgraph_isMatching_iff _).2 hM₀
  refine le_antisymm G.matchingNum_le_vertexCoverNum ?_
  calc
    G.vertexCoverNum
      = (Graph.ofSimpleGraph G).toSimpleGraph.vertexCoverNum :=
        (vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G)).symm
    _ = (M₀.card : ℕ∞) := hcard.symm
    _ = (G.matchingSubgraph (M₀ : Set E(Graph.ofSimpleGraph G))).edgeSet.encard := by
        rw [edgeSet_matchingSubgraph, Subtype.val_injective.encard_image,
          Set.encard_coe_eq_coe_finsetCard]
    _ ≤ G.matchingNum := hM.encard_edgeSet_le_matchingNum

/-- *Kőnig's theorem with extremal witnesses in $`\mathbb{N}`.* Every finite bipartite simple graph
admits a maximum matching and a minimum vertex cover of equal {name}`ncard`. -/
theorem IsBipartite.exists_isMaximumMatching_isMinimumVertexCover_ncard_eq [Finite V]
    (h : G.IsBipartite) :
    ∃ (M : G.Subgraph) (c : Set V), M.IsMaximumMatching ∧ G.IsMinimumVertexCover c ∧
      M.edgeSet.ncard = c.ncard := by
  obtain ⟨M, c, hM, hc, heq⟩ :=
    exists_isMaximumMatching_isMinimumVertexCover_encard_eq_of_matchingNum_eq
      h.matchingNum_eq_vertexCoverNum G.matchingNum_ne_top_of_finite
  exact ⟨M, c, hM, hc,
    (hM.isMatching.encard_edgeSet_eq_iff_ncard_edgeSet_eq hc.isVertexCover
      (Set.toFinite c)).1 heq⟩

/-- *Kőnig's edge cover theorem.* In a finite bipartite graph in which every vertex has a
neighbour, the independence number equals the edge cover number: $`\alpha(G) = \rho(G)`. -/
theorem IsBipartite.indepNum_eq_edgeCoverNum [Finite V] (hG : G.IsBipartite)
    (h : ∀ v, ∃ w, G.Adj v w) : (G.indepNum : ℕ∞) = G.edgeCoverNum := by
  have hsum : (G.indepNum : ℕ∞) + G.vertexCoverNum = G.edgeCoverNum + G.vertexCoverNum := by
    rw [indepNum_add_vertexCoverNum_eq_enatCard, ← hG.matchingNum_eq_vertexCoverNum, add_comm,
      matchingNum_add_edgeCoverNum h]
  exact (ENat.add_left_injective_of_ne_top vertexCoverNum_ne_top_of_finite) hsum

/-! ### The Kőnig–Ore deficiency formula and Hall's theorem -/

section KonigOre

variable {L R S : Set V}

/-- *The Kőnig–Ore inequality in {lean}`ℕ∞`.* In a bipartite graph with sides {lean}`L` and
{lean}`R`, every matching {lean}`M` and every $`S \subseteq L` satisfy
{lean}`M.edgeSet.encard + S.encard ≤ L.encard + (⋃ x ∈ S, G.neighborSet x).encard`. -/
theorem Subgraph.IsMatching.encard_edgeSet_add_encard_le {M : G.Subgraph}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) (hS : S ⊆ L) :
    M.edgeSet.encard + S.encard ≤ L.encard + (⋃ x ∈ S, G.neighborSet x).encard := by
  have hcov := hLR.isVertexCover_sdiff_union_biUnion_neighborSet S
  have hle := (hM.encard_edgeSet_le_encard_of_isVertexCover hcov).trans (encard_union_le _ _)
  calc
    M.edgeSet.encard + S.encard
      ≤ ((L \ S).encard + (⋃ x ∈ S, G.neighborSet x).encard) + S.encard :=
        add_le_add_left hle S.encard
    _ = ((L \ S).encard + S.encard) + (⋃ x ∈ S, G.neighborSet x).encard := by ac_rfl
    _ = L.encard + (⋃ x ∈ S, G.neighborSet x).encard := by
        rw [← encard_union_eq disjoint_sdiff_left, sdiff_union_of_subset hS]

/-- *The Kőnig–Ore inequality in $`\mathbb{N}`.* When {lean}`L` and the neighbourhood of
$`S \subseteq L` are finite, every matching {lean}`M` satisfies
{lean}`M.edgeSet.ncard + S.ncard ≤ L.ncard + (⋃ x ∈ S, G.neighborSet x).ncard`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_add_ncard_le {M : G.Subgraph}
    (hM : M.IsMatching) (hLR : G.IsBipartiteWith L R) (hS : S ⊆ L)
    (hL : L.Finite) (hN : (⋃ x ∈ S, G.neighborSet x).Finite) :
    M.edgeSet.ncard + S.ncard ≤ L.ncard + (⋃ x ∈ S, G.neighborSet x).ncard := by
  have hSfin : S.Finite := hL.subset hS
  have hMfin : M.edgeSet.Finite := hM.finite_edgeSet_of_isVertexCover hLR.isVertexCover_left hL
  have hle := hM.encard_edgeSet_add_encard_le hLR hS
  rw [← hMfin.cast_ncard_eq, ← hSfin.cast_ncard_eq, ← hL.cast_ncard_eq, ← hN.cast_ncard_eq] at hle
  exact_mod_cast hle

/-- *The Kőnig–Ore formula in {lean}`ℕ∞`.* In a finite bipartite graph with sides {lean}`L` and
{lean}`R`, there exist a matching $`M` and $`S \subseteq L` with
$`\operatorname{encard}(E(M)) + \operatorname{encard}(S) = \operatorname{encard}(L) + \operatorname{encard}\left(\bigcup_{x \in S} N_G(x)\right)`.
-/
theorem IsBipartiteWith.exists_isMatching_encard_add_encard_eq [Finite V]
    (hLR : G.IsBipartiteWith L R) :
    ∃ (M : G.Subgraph) (S : Set V), M.IsMatching ∧ S ⊆ L ∧
      M.edgeSet.encard + S.encard = L.encard + (⋃ x ∈ S, G.neighborSet x).encard := by
  obtain ⟨M, C, hM, hC, heq⟩ :=
    exists_isMaximumMatching_isMinimumVertexCover_encard_eq_of_matchingNum_eq
      hLR.isBipartite.matchingNum_eq_vertexCoverNum G.matchingNum_ne_top_of_finite
  refine ⟨M, L \ C, hM.isMatching, sdiff_subset,
    le_antisymm (hM.isMatching.encard_edgeSet_add_encard_le hLR sdiff_subset) ?_⟩
  have hNsub := hC.isVertexCover.biUnion_neighborSet_sdiff_subset L
  have hdisj : Disjoint (L ∩ C) (⋃ x ∈ L \ C, G.neighborSet x) :=
    hLR.disjoint.mono inter_subset_left
      (iUnion₂_subset fun x hx ↦ isBipartiteWith_neighborSet_subset hLR hx.1)
  have hCle : (L ∩ C).encard + (⋃ x ∈ L \ C, G.neighborSet x).encard ≤ M.edgeSet.encard := by
    rw [heq, ← encard_union_eq hdisj]
    exact encard_le_encard (union_subset inter_subset_right hNsub)
  calc
    L.encard + (⋃ x ∈ L \ C, G.neighborSet x).encard
      = ((L ∩ C).encard + (L \ C).encard) + (⋃ x ∈ L \ C, G.neighborSet x).encard := by
        rw [← encard_union_eq (disjoint_of_subset_left inter_subset_right disjoint_sdiff_right),
          inter_union_sdiff]
    _ = ((L ∩ C).encard + (⋃ x ∈ L \ C, G.neighborSet x).encard) + (L \ C).encard := by ac_rfl
    _ ≤ M.edgeSet.encard + (L \ C).encard := add_le_add_left hCle _

/-- *The Kőnig–Ore formula in $`\mathbb{N}`.* In a finite bipartite graph with sides {lean}`L` and
{lean}`R`, there exist a matching $`M` and $`S \subseteq L` with
$`\operatorname{ncard}(E(M)) + \operatorname{ncard}(S) = \operatorname{ncard}(L) + \operatorname{ncard}\left(\bigcup_{x \in S} N_G(x)\right)`.
-/
theorem IsBipartiteWith.exists_isMatching_ncard_add_ncard_eq [Finite V]
    (hLR : G.IsBipartiteWith L R) :
    ∃ (M : G.Subgraph) (S : Set V), M.IsMatching ∧ S ⊆ L ∧
      M.edgeSet.ncard + S.ncard = L.ncard + (⋃ x ∈ S, G.neighborSet x).ncard := by
  obtain ⟨M, S, hM, hS, heq⟩ := hLR.exists_isMatching_encard_add_encard_eq
  refine ⟨M, S, hM, hS, ?_⟩
  rwa [← (Set.toFinite M.edgeSet).cast_ncard_eq, ← (Set.toFinite S).cast_ncard_eq,
    ← (Set.toFinite L).cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq,
    ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at heq

/-- *Numerical Kőnig–Ore deficiency formula in {lean}`ℕ∞`.* On a finite bipartite graph with sides
{lean}`L` and {lean}`R`, the matching number of {lean}`G` is {lean}`L.encard` minus the largest
deficiency $`\operatorname{encard}(S) - \operatorname{encard}(N(S))` over subsets $`S \subseteq L`.
-/
theorem IsBipartiteWith.matchingNum_eq_encard_sub_iSup [Finite V] (hLR : G.IsBipartiteWith L R) :
    G.matchingNum =
      L.encard - ⨆ (S : Set V) (_ : S ⊆ L), (S.encard - (⋃ x ∈ S, G.neighborSet x).encard) := by
  let f (S : Set V) : ℕ∞ := S.encard - (⋃ x ∈ S, G.neighborSet x).encard
  have : Nonempty {S : Set V // S ⊆ L} := ⟨⟨∅, empty_subset L⟩⟩
  have hsup_eq : (⨆ S : {S : Set V // S ⊆ L}, f S.val) = ⨆ (S : Set V) (_ : S ⊆ L), f S :=
    iSup_subtype
  have hsup_lt : (⨆ S : {S : Set V // S ⊆ L}, f S.val) < ⊤ :=
    (iSup_le fun S ↦ tsub_le_self.trans (encard_le_encard S.property)).trans_lt
      (Set.toFinite L).encard_lt_top
  obtain ⟨⟨S₀, hS₀⟩, hS₀eq⟩ := ENat.exists_eq_iSup_of_lt_top hsup_lt
  rw [← hsup_eq, ← hS₀eq]
  refine le_antisymm (matchingNum_le_iff.2 fun M hM ↦ ?_) ?_
  · refine ENat.le_sub_of_add_le_right (hS₀eq ▸ hsup_lt.ne) ?_
    by_cases hle : S₀.encard ≤ (⋃ x ∈ S₀, G.neighborSet x).encard
    · simp only [f, tsub_eq_zero_of_le hle, add_zero]
      exact hM.encard_edgeSet_le_encard_of_isVertexCover hLR.isVertexCover_left
    · have hNlt : (⋃ x ∈ S₀, G.neighborSet x).encard < S₀.encard := not_le.1 hle
      refine (ENat.add_le_add_iff_right
        (Set.toFinite (⋃ x ∈ S₀, G.neighborSet x)).encard_lt_top.ne).1 ?_
      rw [add_assoc, tsub_add_cancel_of_le hNlt.le]
      exact hM.encard_edgeSet_add_encard_le hLR hS₀
  · obtain ⟨M, S₁, hM, hS₁, heq⟩ := hLR.exists_isMatching_encard_add_encard_eq
    have hLle : L.encard ≤ M.edgeSet.encard + f S₁ := by
      refine (ENat.add_le_add_iff_right
        (Set.toFinite (⋃ x ∈ S₁, G.neighborSet x)).encard_lt_top.ne).1 ?_
      calc
        L.encard + (⋃ x ∈ S₁, G.neighborSet x).encard
          = M.edgeSet.encard + S₁.encard := heq.symm
        _ ≤ M.edgeSet.encard + (f S₁ + (⋃ x ∈ S₁, G.neighborSet x).encard) :=
          add_le_add_right le_tsub_add _
        _ = (M.edgeSet.encard + f S₁) + (⋃ x ∈ S₁, G.neighborSet x).encard := by ac_rfl
    have hf₁ : f S₁ ≤ f S₀ := hS₀eq ▸ le_iSup (fun S : {S : Set V // S ⊆ L} ↦ f S.val) ⟨S₁, hS₁⟩
    exact (tsub_le_tsub_left hf₁ L.encard).trans
      ((tsub_le_iff_right.2 hLle).trans hM.encard_edgeSet_le_matchingNum)

/-- *Hall's marriage theorem in $`\mathbb{N}`.* A locally finite bipartite graph with sides
{lean}`L` and {lean}`R` has a matching saturating {lean}`L` if and only if
$`\operatorname{ncard}(S) \le \operatorname{ncard}\left(\bigcup_{x \in S} N_G(x)\right)` for every
$`S \subseteq L`. The reverse implication is
{name}`SimpleGraph.exists_isMatching_of_forall_ncard_le`. -/
theorem IsBipartiteWith.exists_isMatching_verts_superset_iff_forall_ncard_le [G.LocallyFinite]
    (hLR : G.IsBipartiteWith L R) :
    (∃ M : G.Subgraph, L ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ S ⊆ L, S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  refine ⟨fun ⟨M, hLM, hM⟩ S hS ↦ ?_, exists_isMatching_of_forall_ncard_le hLR⟩
  obtain hSfin | hSinf := S.finite_or_infinite
  · exact hM.ncard_le_ncard_biUnion_neighborSet (hS.trans hLM)
      (hSfin.biUnion fun x _ ↦ (G.neighborSet x).toFinite)
  · simp [hSinf.ncard]

/-- *Hall's marriage theorem in {lean}`ℕ∞`.* A locally finite bipartite graph with sides {lean}`L`
and {lean}`R` has a matching saturating {lean}`L` if and only if
$`\operatorname{encard}(S) \le \operatorname{encard}\left(\bigcup_{x \in S} N_G(x)\right)` for every
$`S \subseteq L`. -/
theorem IsBipartiteWith.exists_isMatching_verts_superset_iff_forall_encard_le [G.LocallyFinite]
    (hLR : G.IsBipartiteWith L R) :
    (∃ M : G.Subgraph, L ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ S ⊆ L, S.encard ≤ (⋃ x ∈ S, G.neighborSet x).encard := by
  refine ⟨fun ⟨M, hLM, hM⟩ _ hS ↦ hM.encard_le_encard_biUnion_neighborSet (hS.trans hLM),
    fun hHall ↦ exists_isMatching_of_forall_ncard_le hLR fun S hS ↦ ?_⟩
  obtain hSfin | hSinf := S.finite_or_infinite
  · have hNfin : (⋃ x ∈ S, G.neighborSet x).Finite :=
      hSfin.biUnion fun x _ ↦ (G.neighborSet x).toFinite
    have h := hHall S hS
    rwa [← hSfin.cast_ncard_eq, ← hNfin.cast_ncard_eq, Nat.cast_le] at h
  · simp [hSinf.ncard]

/-- *Hall's marriage theorem for perfect matchings.* On a finite graph with covering bipartition
{lean}`L ∪ R = Set.univ`, {lean}`G` has a perfect matching if and only if {lean}`L.ncard = R.ncard`
and every $`S \subseteq L` satisfies
$`\operatorname{ncard}(S) \le \operatorname{ncard}\left(\bigcup_{x \in S} N_G(x)\right)`. -/
theorem IsBipartiteWith.exists_isPerfectMatching_iff_ncard_eq_and_forall_ncard_le [Finite V]
    (hLR : G.IsBipartiteWith L R) (hcov : L ∪ R = Set.univ) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      L.ncard = R.ncard ∧ ∀ S ⊆ L, S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  let _ : G.LocallyFinite := fun _ ↦ (Set.toFinite _).fintype
  refine ⟨fun ⟨M, hM, hspan⟩ ↦ ?_, fun ⟨hcard, hHall⟩ ↦ ?_⟩
  · have hLM : L ⊆ M.verts := fun x _ ↦ hspan x
    have hRM : R ⊆ M.verts := fun x _ ↦ hspan x
    have hLcard := (hM.verts_superset_iff_ncard_edgeSet_eq hLR (Set.toFinite L)).1 hLM
    have hRcard := (hM.verts_superset_iff_ncard_edgeSet_eq hLR.symm (Set.toFinite R)).1 hRM
    exact ⟨hLcard.symm.trans hRcard,
      hLR.exists_isMatching_verts_superset_iff_forall_ncard_le.1 ⟨M, hLM, hM⟩⟩
  · obtain ⟨M, hLM, hM⟩ := hLR.exists_isMatching_verts_superset_iff_forall_ncard_le.2 hHall
    have hMcard : M.edgeSet.ncard = R.ncard :=
      ((hM.verts_superset_iff_ncard_edgeSet_eq hLR (Set.toFinite L)).1 hLM).trans hcard
    have hRM : R ⊆ M.verts :=
      (hM.verts_superset_iff_ncard_edgeSet_eq hLR.symm (Set.toFinite R)).2 hMcard
    exact ⟨M, hM, Subgraph.isSpanning_iff.2 <| univ_subset_iff.1 (hcov ▸ union_subset hLM hRM)⟩

end KonigOre

end SimpleGraph
