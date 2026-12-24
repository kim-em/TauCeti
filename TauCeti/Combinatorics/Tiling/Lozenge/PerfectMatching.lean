/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.HexGraph
public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import Mathlib.Combinatorics.SimpleGraph.Matching
import scripts.DocRoles

set_option doc.verso true

/-!
# Lozenge tilings are perfect matchings

A lozenge is the union of the two faces containing an edge, that is an edge of the dual hexagonal
graph {forward_lean (ns := TauCeti.IsTiling)}`hexGraph`. A tiling $`M` of a region $`R` therefore
gives the spanning subgraph {forward_lean (ns := TauCeti.IsTiling)}`tilingSubgraph R M` of
{forward_lean (ns := TauCeti.IsTiling)}`SimpleGraph.induce R hexGraph` whose edges are the pairs of
faces of $`R` sharing an edge of $`M`, and the tilings of $`R` are exactly the perfect matchings of
{forward_lean (ns := TauCeti.IsTiling)}`SimpleGraph.induce R hexGraph`, for every region $`R`,
finite or infinite.

## Main definitions

* {forward}`TauCeti.tilingSubgraph`: the subgraph of
  {forward_lean (ns := TauCeti.IsTiling)}`SimpleGraph.induce R hexGraph` of the lozenges of a set
  $`M` of edges.

## Main statements

* {forward}`TauCeti.tilingSubgraph_adj`: two faces of $`R` are adjacent in
  {forward_lean (ns := TauCeti.IsTiling)}`tilingSubgraph R M` exactly when they are distinct and
  some edge of $`M` lies in both.
* {forward}`TauCeti.tilingSubgraph_inter_interiorEdges`: only the interior edges of $`M` count.
* {forward}`TauCeti.tilingSubgraph_bijOn`: *tilings are perfect matchings*:
  {forward_lean (ns := TauCeti.IsTiling)}`tilingSubgraph R` is a bijection from the tilings of $`R`
  onto the perfect matchings of
  {forward_lean (ns := TauCeti.IsTiling)}`SimpleGraph.induce R hexGraph`.

## References

* A. Aggarwal, _Universality for lozenge tiling local statistics_, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Lecture 2.
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 1.1.
-/

public section

namespace TauCeti

/-- The spanning subgraph of {lean}`SimpleGraph.induce R hexGraph` whose edges are the pairs of
faces of {lean}`R` sharing an edge of {lean}`M`: the edges {forward_lean}`TriEdge.dualEdge e` of
{name}`hexGraph` crossing the edges $`e` of {lean}`M`, restricted to {lean}`R`. -/
def tilingSubgraph (R : Set TriFace) (M : Set TriEdge) :
    (SimpleGraph.induce R hexGraph).Subgraph :=
  SimpleGraph.toSubgraph ((SimpleGraph.fromEdgeSet (TriEdge.dualEdge '' M)).induce R)
    fun f g h => by
    rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨e, -, he⟩, -⟩ := h
    rw [SimpleGraph.induce_adj, ← SimpleGraph.mem_edgeSet, hexGraph_edgeSet]
    exact ⟨e, he⟩

variable {R : Set TriFace} {M M' : Set TriEdge} {f g : R}

/-- Two faces of {lean}`R` are adjacent in {lean}`tilingSubgraph R M` exactly when they are distinct
and some edge of {lean}`M` lies in both. -/
theorem tilingSubgraph_adj :
    (tilingSubgraph R M).Adj f g ↔ f ≠ g ∧ ∃ e ∈ M, e ∈ f.val.edges ∧ e ∈ g.val.edges := by
  rw [tilingSubgraph, SimpleGraph.toSubgraph_adj, SimpleGraph.induce_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, hfg⟩, hne⟩
    obtain ⟨-, h₁, h₂⟩ := TriEdge.dualEdge_eq_iff.1 hfg
    exact ⟨fun h => hne (congrArg Subtype.val h), e, he, h₁, h₂⟩
  · rintro ⟨hne, e, he, h₁, h₂⟩
    have hne' : f.val ≠ g.val := fun h => hne (Subtype.ext h)
    exact ⟨⟨e, he, TriEdge.dualEdge_eq_iff.2 ⟨hne', h₁, h₂⟩⟩, hne'⟩

/-- Every face of {lean}`R` is a vertex of {lean}`tilingSubgraph R M`. -/
@[simp] theorem tilingSubgraph_verts : (tilingSubgraph R M).verts = Set.univ := (rfl)

theorem tilingSubgraph_isSpanning : (tilingSubgraph R M).IsSpanning :=
  SimpleGraph.Subgraph.isSpanning_iff.2 tilingSubgraph_verts

/-- {lean}`tilingSubgraph R M` grows with {lean}`M`. -/
theorem tilingSubgraph_mono (h : M ⊆ M') : tilingSubgraph R M ≤ tilingSubgraph R M' := by
  refine ⟨subset_rfl, fun f g hfg => ?_⟩
  obtain ⟨hne, e, he, h₁, h₂⟩ := tilingSubgraph_adj.1 hfg
  exact tilingSubgraph_adj.2 ⟨hne, e, h he, h₁, h₂⟩

/-- Only the interior edges of {lean}`M` count: an edge lying in two distinct faces of {lean}`R` is
an interior edge of {lean}`R`. -/
theorem tilingSubgraph_inter_interiorEdges :
    tilingSubgraph R (M ∩ interiorEdges R) = tilingSubgraph R M := by
  refine le_antisymm (tilingSubgraph_mono Set.inter_subset_left) ⟨subset_rfl, fun f g hfg => ?_⟩
  obtain ⟨hne, e, he, h₁, h₂⟩ := tilingSubgraph_adj.1 hfg
  exact tilingSubgraph_adj.2 ⟨hne, e, ⟨he, mem_interiorEdges_of_mem_edges
    (fun h => hne (Subtype.ext h)) h₁ h₂ f.property g.property⟩, h₁, h₂⟩

/-- The subgraph of {lean}`M` lies in that of {lean}`M'` exactly when every interior edge of
{lean}`R` in {lean}`M` lies in {lean}`M'`. -/
theorem tilingSubgraph_le_iff :
    tilingSubgraph R M ≤ tilingSubgraph R M' ↔ M ∩ interiorEdges R ⊆ M' := by
  refine ⟨fun h e ⟨he, hi⟩ => ?_, fun h =>
    tilingSubgraph_inter_interiorEdges.ge.trans (tilingSubgraph_mono h)⟩
  rw [mem_interiorEdges_iff] at hi
  have hadj : (tilingSubgraph R M).Adj ⟨_, hi.1⟩ ⟨_, hi.2⟩ :=
    tilingSubgraph_adj.2 ⟨fun h => e.whiteFace_ne_blackFace (congrArg Subtype.val h), e, he,
      e.mem_whiteFace_edges, e.mem_blackFace_edges⟩
  obtain ⟨-, e', he', h₁, h₂⟩ := tilingSubgraph_adj.1 (h.2 hadj)
  rwa [TriFace.eq_of_mem_edges_of_mem_edges e.whiteFace_ne_blackFace e.mem_whiteFace_edges
    e.mem_blackFace_edges h₁ h₂]

/-- If {lean}`M` is a tiling of {lean}`R`, every set {lean}`M'` whose subgraph contains that of
{lean}`M` contains {lean}`M`. -/
theorem IsTiling.subset_of_tilingSubgraph_le (hM : IsTiling R M)
    (h : tilingSubgraph R M ≤ tilingSubgraph R M') : M ⊆ M' := by
  simpa [Set.inter_eq_left.2 hM.subset_interiorEdges] using tilingSubgraph_le_iff.1 h

/-- The subgraph of a tiling is a perfect matching. -/
theorem IsTiling.isPerfectMatching_tilingSubgraph (hM : IsTiling R M) :
    (tilingSubgraph R M).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  rintro ⟨f, hf⟩
  obtain ⟨e, ⟨he, hfe⟩, huniq⟩ := hM.existsUnique hf
  obtain ⟨g, hgf, hge⟩ := TriFace.exists_ne_mem_edges hfe
  refine ⟨⟨g, hM.mem_of_mem_edges he hge⟩,
    tilingSubgraph_adj.2 ⟨fun h => hgf (congrArg Subtype.val h).symm, e, he, hfe, hge⟩,
    fun g' hg' => Subtype.ext ?_⟩
  obtain ⟨hne, e', he', h₁, h₂⟩ := tilingSubgraph_adj.1 hg'
  obtain rfl := huniq e' ⟨he', h₁⟩
  exact (TriFace.eq_or_eq_of_mem_edges hgf.symm hfe hge h₂).resolve_left
    fun h => hne (Subtype.ext h.symm)

/-- The set of edges of a perfect matching {lean}`P` of {lean}`SimpleGraph.induce R hexGraph`: the
edges of the triangular lattice crossed by the edges of {lean}`P`. -/
private def matchingEdges (P : (SimpleGraph.induce R hexGraph).Subgraph) : Set TriEdge :=
  TriEdge.dualEdge ⁻¹' (Sym2.map Subtype.val '' P.edgeSet)

private theorem mem_matchingEdges {P : (SimpleGraph.induce R hexGraph).Subgraph} {e : TriEdge} :
    e ∈ matchingEdges P ↔ ∃ f g : R, P.Adj f g ∧ e ∈ f.val.edges ∧ e ∈ g.val.edges := by
  rw [matchingEdges, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨z, hz, hze⟩
    induction z using Sym2.ind with
    | _ f g =>
      rw [Sym2.map_mk] at hze
      obtain ⟨-, h₁, h₂⟩ := TriEdge.dualEdge_eq_iff.1 hze.symm
      exact ⟨f, g, hz, h₁, h₂⟩
  · rintro ⟨f, g, h, h₁, h₂⟩
    refine ⟨s(f, g), h, ?_⟩
    rw [Sym2.map_mk]
    exact (TriEdge.dualEdge_eq_iff.2 ⟨fun hfg => h.ne (Subtype.ext hfg), h₁, h₂⟩).symm

/-- Two distinct faces of {lean}`R` sharing an edge of {lean}`matchingEdges P` are adjacent in
{lean}`P`: the edge of {name}`hexGraph` crossing it is $`s(f, g)`, and it comes from an edge of
{lean}`P`. -/
private theorem adj_of_mem_matchingEdges {P : (SimpleGraph.induce R hexGraph).Subgraph}
    {e : TriEdge} (hm : e ∈ matchingEdges P) (hfg : f ≠ g) (hf : e ∈ f.val.edges)
    (hg : e ∈ g.val.edges) : P.Adj f g := by
  rw [matchingEdges, Set.mem_preimage,
    TriEdge.dualEdge_eq_iff.2 ⟨fun h => hfg (Subtype.ext h), hf, hg⟩, ← Sym2.map_mk] at hm
  exact (Sym2.map.injective Subtype.val_injective).mem_set_image.1 hm

private theorem isTiling_matchingEdges {P : (SimpleGraph.induce R hexGraph).Subgraph}
    (hP : P.IsPerfectMatching) : IsTiling R (matchingEdges P) := by
  have hR : ∀ e ∈ matchingEdges P, ∀ k : TriFace, e ∈ k.edges → k ∈ R := by
    intro e he
    obtain ⟨f, g, hfg, hf, hg⟩ := mem_matchingEdges.1 he
    exact mem_interiorEdges.1 (mem_interiorEdges_of_mem_edges (fun h => hfg.ne (Subtype.ext h))
      hf hg f.property g.property)
  refine isTiling_def.2 ⟨hR, fun f hf => ?_⟩
  obtain ⟨g, hfg, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hP ⟨f, hf⟩
  obtain ⟨e, ⟨hfe, hge⟩, -⟩ := existsUnique_mem_edges_of_hexGraph_adj (P.adj_sub hfg)
  refine ⟨e, ⟨mem_matchingEdges.2 ⟨_, g, hfg, hfe, hge⟩, hfe⟩, fun e' ⟨hm, he'⟩ => ?_⟩
  -- The second face `g'` of `e'` is adjacent to `f` in `P`, hence is the partner `g` of `f`.
  obtain ⟨g', hg'f, hg'⟩ := TriFace.exists_ne_mem_edges he'
  have hg'' := huniq ⟨g', hR e' hm g' hg'⟩ (adj_of_mem_matchingEdges hm
    (fun h => hg'f (congrArg Subtype.val h).symm) he' hg')
  have hmem : e' ∈ g.val.edges := by
    rw [← hg'']
    exact hg'
  exact TriFace.eq_of_mem_edges_of_mem_edges (fun h => hfg.ne (Subtype.ext h)) he' hmem hfe hge

private theorem tilingSubgraph_matchingEdges {P : (SimpleGraph.induce R hexGraph).Subgraph}
    (hP : P.IsPerfectMatching) : tilingSubgraph R (matchingEdges P) = P := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · rw [tilingSubgraph_verts, hP.2.verts_eq_univ]
  · ext f g
    rw [tilingSubgraph_adj]
    constructor
    · rintro ⟨hfg, e, hm, hf, hg⟩
      exact adj_of_mem_matchingEdges hm hfg hf hg
    · intro h
      obtain ⟨e, ⟨hf, hg⟩, -⟩ := existsUnique_mem_edges_of_hexGraph_adj (P.adj_sub h)
      exact ⟨h.ne, e, mem_matchingEdges.2 ⟨f, g, h, hf, hg⟩, hf, hg⟩

/-- *Tilings are perfect matchings.* For every region {lean}`R`, finite or infinite,
{lean}`fun M => tilingSubgraph R M` is a bijection from the tilings of {lean}`R` onto the perfect
matchings of {lean}`SimpleGraph.induce R hexGraph`. For {lean}`R = Set.univ` this identifies the
plane tilings with the perfect matchings of {name}`hexGraph`. -/
theorem tilingSubgraph_bijOn (R : Set TriFace) :
    Set.BijOn (tilingSubgraph R) {M | IsTiling R M} {P | P.IsPerfectMatching} := by
  refine ⟨fun M hM => IsTiling.isPerfectMatching_tilingSubgraph hM,
    fun M hM M' hM' h => (hM.subset_of_tilingSubgraph_le h.le).antisymm
      (hM'.subset_of_tilingSubgraph_le h.ge), fun P hP => ?_⟩
  exact ⟨matchingEdges P, isTiling_matchingEdges hP, tilingSubgraph_matchingEdges hP⟩

end TauCeti
