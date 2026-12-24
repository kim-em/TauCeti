/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Flips of lozenge tilings

The six faces round a vertex $`v` form a unit hexagon, which has two tilings: the three edges
$`(v,3)`, $`(v-e_1,1)`, $`(v-e_2,2)` ({forward_lean (ns := TauCeti.IsFlip)}`highFlipEdges v`) and
the three edges $`(v,1)`, $`(v,2)`, $`(v-e_3,3)`
({forward_lean (ns := TauCeti.IsFlip)}`lowFlipEdges v`). A flip at $`v` replaces one of these
triples in a set of edges by the other. Each triple has one edge of each direction, so when $`M` is
a tiling (more generally, when $`M` has at most one edge in each face round $`v`) a flip removes one
lozenge of each type and adds one of each type.

## Main definitions

* {forward_lean}`TauCeti.highFlipEdges v`, {forward_lean}`TauCeti.lowFlipEdges v`: the two tilings
  of the hexagon round $`v`.
* {forward_lean}`TauCeti.IsFlipAt v M M'`: $`M'` is obtained from $`M` by a flip at $`v`.
* {forward_lean}`TauCeti.IsFlip M M'`: $`M'` is obtained from $`M` by a flip at some vertex.

## Main statements

* {forward}`TauCeti.isTiling_highFlipEdges`, {forward}`TauCeti.isTiling_lowFlipEdges`: both triples
  tile the six faces round $`v`.
* {forward}`TauCeti.existsUnique_mem_highFlipEdges_k`,
  {forward}`TauCeti.existsUnique_mem_lowFlipEdges_k`: each triple has exactly one edge of each
  direction.
* {forward}`TauCeti.IsFlipAt.symm`: if $`M` contains at most one edge of each face round $`v`, a
  flip from $`M` to $`M'` at $`v` can be undone,
  {forward_lean (ns := TauCeti.IsFlip)}`IsFlipAt v M' M`; {forward}`TauCeti.IsFlip.symm` for
  tilings.
* {forward}`TauCeti.IsFlipAt.symmDiff_eq`: under the same hypothesis $`M` and $`M'` differ exactly
  in the six edges at $`v` named in the definition.
* {forward}`TauCeti.IsFlipAt.ncard_sdiff_eq_three`: a flip removes exactly three edges.
* {forward}`TauCeti.IsFlipAt.isTiling`, {forward}`TauCeti.IsFlip.isTiling`: a flip of a tiling of a
  region is a tiling of the region.
* {forward}`TauCeti.IsFlipAt.ncard_inter_edgesOfDir_eq`,
  {forward}`TauCeti.IsFlip.ncard_inter_edgesOfDir_eq`: a flip preserves the number of edges of each
  direction.
* {forward}`TauCeti.IsTiling.of_reflTransGen_isFlip`,
  {forward}`TauCeti.IsTiling.reflTransGen_isFlip_symm`,
  {forward}`TauCeti.IsTiling.ncard_inter_edgesOfDir_eq_of_reflTransGen_isFlip`: the same for finite
  sequences of flips of a tiling, which can moreover be undone.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021).
-/

public section

namespace TauCeti

/-- The tiling of the hexagon round {lean}`v` by the three edges $`(v,3)`, $`(v-e_1,1)`,
$`(v-e_2,2)`. -/
def highFlipEdges (v : ℤ × ℤ) : Set TriEdge :=
  {⟨v, 2⟩, ⟨v - (1, 0), 0⟩, ⟨v - (0, 1), 1⟩}

/-- The tiling of the hexagon round {lean}`v` by the three edges $`(v,1)`, $`(v,2)`, $`(v-e_3,3)`.
-/
def lowFlipEdges (v : ℤ × ℤ) : Set TriEdge :=
  {⟨v, 0⟩, ⟨v, 1⟩, ⟨v - (1, 1), 2⟩}

/-- {lean}`IsFlipAt v M M'`: {lean}`M` contains $`(v,3)`, $`(v-e_1,1)`, $`(v-e_2,2)` and {lean}`M'`
is obtained by replacing them with $`(v,1)`, $`(v,2)`, $`(v-e_3,3)`, or the reverse. -/
def IsFlipAt (v : ℤ × ℤ) (M M' : Set TriEdge) : Prop :=
  (highFlipEdges v ⊆ M ∧ M' = M \ highFlipEdges v ∪ lowFlipEdges v) ∨
    (lowFlipEdges v ⊆ M ∧ M' = M \ lowFlipEdges v ∪ highFlipEdges v)

/-- {lean}`IsFlip M M'`: {lean}`M'` is obtained from {lean}`M` by a flip at some vertex. -/
def IsFlip (M M' : Set TriEdge) : Prop :=
  ∃ v, IsFlipAt v M M'

variable {v : ℤ × ℤ} {R : Set TriFace} {M M' A B : Set TriEdge} {e : TriEdge} {f : TriFace}

theorem highFlipEdges_def (v : ℤ × ℤ) :
    highFlipEdges v = {⟨v, 2⟩, ⟨v - (1, 0), 0⟩, ⟨v - (0, 1), 1⟩} := (rfl)

theorem lowFlipEdges_def (v : ℤ × ℤ) :
    lowFlipEdges v = {⟨v, 0⟩, ⟨v, 1⟩, ⟨v - (1, 1), 2⟩} := (rfl)

@[simp] theorem mem_highFlipEdges :
    e ∈ highFlipEdges v ↔ e = ⟨v, 2⟩ ∨ e = ⟨v - (1, 0), 0⟩ ∨ e = ⟨v - (0, 1), 1⟩ := Iff.rfl

@[simp] theorem mem_lowFlipEdges :
    e ∈ lowFlipEdges v ↔ e = ⟨v, 0⟩ ∨ e = ⟨v, 1⟩ ∨ e = ⟨v - (1, 1), 2⟩ := Iff.rfl

theorem isFlipAt_def : IsFlipAt v M M' ↔
    (highFlipEdges v ⊆ M ∧ M' = M \ highFlipEdges v ∪ lowFlipEdges v) ∨
      (lowFlipEdges v ⊆ M ∧ M' = M \ lowFlipEdges v ∪ highFlipEdges v) := Iff.rfl

theorem isFlip_def : IsFlip M M' ↔ ∃ v, IsFlipAt v M M' := Iff.rfl

/-! ### The two tilings of a hexagon -/

/-- {lean}`highFlipEdges v` has exactly one edge of each direction. -/
theorem existsUnique_mem_highFlipEdges_k (v : ℤ × ℤ) (k : Fin 3) :
    ∃! e, e ∈ highFlipEdges v ∧ e.k = k := by
  fin_cases k
  · exact ⟨⟨v - (1, 0), 0⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨⟨v - (0, 1), 1⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨⟨v, 2⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩

/-- {lean}`lowFlipEdges v` has exactly one edge of each direction. -/
theorem existsUnique_mem_lowFlipEdges_k (v : ℤ × ℤ) (k : Fin 3) :
    ∃! e, e ∈ lowFlipEdges v ∧ e.k = k := by
  fin_cases k
  · exact ⟨⟨v, 0⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨⟨v, 1⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨⟨v - (1, 1), 2⟩, by simp, fun e ⟨he, hk⟩ => by
      rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;> simp_all⟩

theorem disjoint_highFlipEdges_lowFlipEdges (v : ℤ × ℤ) :
    Disjoint (highFlipEdges v) (lowFlipEdges v) := by
  rw [Set.disjoint_left]
  intro e he he'
  rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;>
    rcases mem_lowFlipEdges.1 he' with h | h | h <;>
    simp [TriEdge.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq] at h

/-- Every face containing an edge of {lean}`highFlipEdges v` has {lean}`v` as a vertex. -/
theorem mem_vertexFaces_of_mem_highFlipEdges (he : e ∈ highFlipEdges v) (hf : e ∈ f.edges) :
    f ∈ vertexFaces v := by
  obtain ⟨x, y⟩ := v
  rcases TriFace.mem_edges_iff.1 hf with rfl | rfl <;>
    rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;> simp [vertexFaces_def]

/-- Every face containing an edge of {lean}`lowFlipEdges v` has {lean}`v` as a vertex. -/
theorem mem_vertexFaces_of_mem_lowFlipEdges (he : e ∈ lowFlipEdges v) (hf : e ∈ f.edges) :
    f ∈ vertexFaces v := by
  obtain ⟨x, y⟩ := v
  rcases TriFace.mem_edges_iff.1 hf with rfl | rfl <;>
    rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;> simp [vertexFaces_def]

/-- Every edge of {lean}`highFlipEdges v` has {lean}`v` as an endpoint. -/
theorem mem_endpoints_of_mem_highFlipEdges (he : e ∈ highFlipEdges v) : v ∈ e.endpoints := by
  rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;> simp [latticeDir_zero, latticeDir_one]

/-- Every edge of {lean}`lowFlipEdges v` has {lean}`v` as an endpoint. -/
theorem mem_endpoints_of_mem_lowFlipEdges (he : e ∈ lowFlipEdges v) : v ∈ e.endpoints := by
  rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;> simp [latticeDir_two]

/-- Every face round {lean}`v` contains exactly one edge of {lean}`highFlipEdges v`. -/
theorem existsUnique_mem_highFlipEdges (hf : f ∈ vertexFaces v) :
    ∃! e, e ∈ highFlipEdges v ∧ e ∈ f.edges := by
  obtain ⟨x, y⟩ := v
  simp only [vertexFaces_def, Finset.mem_insert, Finset.mem_singleton] at hf
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro e e' ⟨he, hef⟩ ⟨he', he'f⟩
    rcases mem_highFlipEdges.1 he with rfl | rfl | rfl <;>
      rcases mem_highFlipEdges.1 he' with rfl | rfl | rfl <;>
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [TriEdge.ext_iff, Prod.ext_iff] at hef he'f ⊢ <;> omega

/-- Every face round {lean}`v` contains exactly one edge of {lean}`lowFlipEdges v`. -/
theorem existsUnique_mem_lowFlipEdges (hf : f ∈ vertexFaces v) :
    ∃! e, e ∈ lowFlipEdges v ∧ e ∈ f.edges := by
  obtain ⟨x, y⟩ := v
  simp only [vertexFaces_def, Finset.mem_insert, Finset.mem_singleton] at hf
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro e e' ⟨he, hef⟩ ⟨he', he'f⟩
    rcases mem_lowFlipEdges.1 he with rfl | rfl | rfl <;>
      rcases mem_lowFlipEdges.1 he' with rfl | rfl | rfl <;>
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [TriEdge.ext_iff, Prod.ext_iff] at hef he'f ⊢ <;> omega

/-- {lean}`highFlipEdges v` tiles the six faces round {lean}`v`. -/
theorem isTiling_highFlipEdges (v : ℤ × ℤ) :
    IsTiling (vertexFaces v : Set TriFace) (highFlipEdges v) :=
  isTiling_def.2 ⟨fun _ he _ hf => mem_vertexFaces_of_mem_highFlipEdges he hf,
    fun _ hf => existsUnique_mem_highFlipEdges hf⟩

/-- {lean}`lowFlipEdges v` tiles the six faces round {lean}`v`. -/
theorem isTiling_lowFlipEdges (v : ℤ × ℤ) :
    IsTiling (vertexFaces v : Set TriFace) (lowFlipEdges v) :=
  isTiling_def.2 ⟨fun _ he _ hf => mem_vertexFaces_of_mem_lowFlipEdges he hf,
    fun _ hf => existsUnique_mem_lowFlipEdges hf⟩

/-! ### Flips -/

/-- A flip at {lean}`v` replaces a triple $`A` by a triple $`B`, where $`(A, B)` is one of the two
orders of {lean}`highFlipEdges v` and {lean}`lowFlipEdges v`. -/
theorem isFlipAt_iff_exists : IsFlipAt v M M' ↔ ∃ A B,
    (A = highFlipEdges v ∧ B = lowFlipEdges v ∨ A = lowFlipEdges v ∧ B = highFlipEdges v) ∧
      A ⊆ M ∧ M' = M \ A ∪ B := by
  constructor
  · rintro (⟨hAM, rfl⟩ | ⟨hAM, rfl⟩)
    exacts [⟨_, _, Or.inl ⟨rfl, rfl⟩, hAM, rfl⟩, ⟨_, _, Or.inr ⟨rfl, rfl⟩, hAM, rfl⟩]
  · rintro ⟨A, B, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hAM, rfl⟩
    exacts [Or.inl ⟨hAM, rfl⟩, Or.inr ⟨hAM, rfl⟩]

/-- In either order, the two triples are disjoint tilings of the hexagon round {lean}`v` whose union
is the six edges at {lean}`v`. -/
private theorem isTiling_and_isTiling_of_flipPair
    (h : A = highFlipEdges v ∧ B = lowFlipEdges v ∨ A = lowFlipEdges v ∧ B = highFlipEdges v) :
    IsTiling (vertexFaces v : Set TriFace) A ∧ IsTiling (vertexFaces v : Set TriFace) B ∧
      Disjoint A B ∧ A ∪ B = highFlipEdges v ∪ lowFlipEdges v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨isTiling_highFlipEdges v, isTiling_lowFlipEdges v,
      disjoint_highFlipEdges_lowFlipEdges v, rfl⟩
  · exact ⟨isTiling_lowFlipEdges v, isTiling_highFlipEdges v,
      (disjoint_highFlipEdges_lowFlipEdges v).symm, Set.union_comm _ _⟩

namespace IsFlipAt

/-- *A flip can be undone*: if {lean}`M` contains at most one edge of each of the six faces round
{lean}`v` and {lean}`IsFlipAt v M M'`, then {lean}`IsFlipAt v M' M`. -/
theorem symm (h : IsFlipAt v M M')
    (hM : ∀ f ∈ vertexFaces v, ∀ e ∈ M, ∀ e' ∈ M, e ∈ f.edges → e' ∈ f.edges → e = e') :
    IsFlipAt v M' M := by
  obtain ⟨A, B, hp, hAM, rfl⟩ := isFlipAt_iff_exists.1 h
  obtain ⟨hA, hB, hAB, -⟩ := isTiling_and_isTiling_of_flipPair hp
  have hMB := disjoint_of_isTiling_of_subset hA hB hAB hM hAM
  refine isFlipAt_iff_exists.2 ⟨B, A, hp.symm.imp And.symm And.symm, Set.subset_union_right, ?_⟩
  rw [Set.union_sdiff_right, sdiff_eq_left.2 (hMB.mono_left Set.sdiff_subset),
    Set.sdiff_union_of_subset hAM]

/-- *A flip changes exactly the six edges at {lean}`v`*: if {lean}`M` contains at most one edge of
each of the six faces round {lean}`v` and {lean}`IsFlipAt v M M'`, then {lean}`M` and {lean}`M'`
differ exactly in $`(v,3)`, $`(v-e_1,1)`, $`(v-e_2,2)`, $`(v,1)`, $`(v,2)`, $`(v-e_3,3)`. -/
theorem symmDiff_eq (h : IsFlipAt v M M')
    (hM : ∀ f ∈ vertexFaces v, ∀ e ∈ M, ∀ e' ∈ M, e ∈ f.edges → e' ∈ f.edges → e = e') :
    symmDiff M M' = highFlipEdges v ∪ lowFlipEdges v := by
  obtain ⟨A, B, hp, hAM, rfl⟩ := isFlipAt_iff_exists.1 h
  obtain ⟨hA, hB, hAB, hAB'⟩ := isTiling_and_isTiling_of_flipPair hp
  have hMB := disjoint_of_isTiling_of_subset hA hB hAB hM hAM
  rw [← hAB']
  ext e
  have hAM : e ∈ A → e ∈ M := @hAM e
  have hMB : e ∈ M → e ∉ B := @Set.disjoint_left.1 hMB e
  have hAB : e ∈ A → e ∉ B := @Set.disjoint_left.1 hAB e
  simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff]
  tauto

/-- *A flip removes three edges*: if {lean}`IsFlipAt v M M'`, exactly three edges of {lean}`M` are
not in {lean}`M'`. (Which edges they are is described by {name}`IsFlipAt.symmDiff_eq`.) -/
theorem ncard_sdiff_eq_three (h : IsFlipAt v M M') : (M \ M').ncard = 3 := by
  obtain ⟨A, B, hp, hAM, rfl⟩ := isFlipAt_iff_exists.1 h
  obtain ⟨-, -, hAB, -⟩ := isTiling_and_isTiling_of_flipPair hp
  have hA : M \ (M \ A ∪ B) = A := by
    ext e
    have hAM : e ∈ A → e ∈ M := @hAM e
    have hAB : e ∈ A → e ∉ B := @Set.disjoint_left.1 hAB e
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  rw [hA]
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    exact Set.ncard_eq_three.2 ⟨_, _, _, by simp [TriEdge.ext_iff], by simp [TriEdge.ext_iff],
      by simp [TriEdge.ext_iff], rfl⟩

/-- *Flips preserve tilings*: a flip of a tiling of a region is a tiling of the region. -/
theorem isTiling (h : IsFlipAt v M M') (hM : IsTiling R M) : IsTiling R M' := by
  obtain ⟨A, B, hp, hAM, rfl⟩ := isFlipAt_iff_exists.1 h
  obtain ⟨hA, hB, -, -⟩ := isTiling_and_isTiling_of_flipPair hp
  exact hM.sdiff_union hA hB hAM

/-- A flip at {lean}`v` is a flip. -/
theorem isFlip (h : IsFlipAt v M M') : IsFlip M M' :=
  ⟨v, h⟩

/-- *A flip preserves the lozenge counts*: if {lean}`M` contains at most one edge of each of the six
faces round {lean}`v` and {lean}`IsFlipAt v M M'`, then for each direction {lean}`k`, {lean}`M` and
{lean}`M'` have equally many edges of direction {lean}`k`. -/
theorem ncard_inter_edgesOfDir_eq (h : IsFlipAt v M M')
    (hM : ∀ f ∈ vertexFaces v, ∀ e ∈ M, ∀ e' ∈ M, e ∈ f.edges → e' ∈ f.edges → e = e')
    (k : Fin 3) : (M' ∩ edgesOfDir k).ncard = (M ∩ edgesOfDir k).ncard := by
  obtain ⟨A, B, hp, hAM, rfl⟩ := isFlipAt_iff_exists.1 h
  obtain ⟨hA, hB, hAB, -⟩ := isTiling_and_isTiling_of_flipPair hp
  have hMB := disjoint_of_isTiling_of_subset hA hB hAB hM hAM
  obtain ⟨⟨a, ⟨ha, hak⟩, hau⟩, ⟨b, ⟨hb, hbk⟩, hbu⟩⟩ :
      (∃! a, a ∈ A ∧ a.k = k) ∧ ∃! b, b ∈ B ∧ b.k = k := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨existsUnique_mem_highFlipEdges_k v k, existsUnique_mem_lowFlipEdges_k v k⟩,
      ⟨existsUnique_mem_lowFlipEdges_k v k, existsUnique_mem_highFlipEdges_k v k⟩]
  have hM' : (M \ A ∪ B) ∩ edgesOfDir k = insert b ((M ∩ edgesOfDir k) \ {a}) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_edgesOfDir]
    constructor
    · rintro ⟨⟨heM, heA⟩ | heB, hek⟩
      · exact Or.inr ⟨⟨heM, hek⟩, fun hea => heA (hea ▸ ha)⟩
      · exact Or.inl (hbu e ⟨heB, hek⟩)
    · rintro (rfl | ⟨⟨heM, hek⟩, hea⟩)
      · exact ⟨Or.inr hb, hbk⟩
      · exact ⟨Or.inl ⟨heM, fun heA => hea (hau e ⟨heA, hek⟩)⟩, hek⟩
  have hbM : b ∉ (M ∩ edgesOfDir k) \ {a} := fun hb' => Set.disjoint_right.1 hMB hb hb'.1.1
  have haM : a ∈ M ∩ edgesOfDir k := ⟨hAM ha, mem_edgesOfDir.2 hak⟩
  rw [hM', Set.ncard_def, Set.ncard_def, Set.encard_insert_of_notMem hbM,
    Set.encard_sdiff_singleton_add_one haM]

end IsFlipAt

namespace IsFlip

/-- A flip of a tiling can be undone. -/
theorem symm (h : IsFlip M M') (hM : IsTiling R M) : IsFlip M' M :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.symm fun _ _ _ he _ he' => hM.eq_of_mem_edges he he'⟩

/-- *Flips preserve tilings*: a flip of a tiling of a region is a tiling of the region. -/
theorem isTiling (h : IsFlip M M') (hM : IsTiling R M) : IsTiling R M' :=
  let ⟨_, hv⟩ := h
  hv.isTiling hM

/-- *A flip of a tiling preserves the lozenge counts*: for each direction {lean}`k`, a tiling and
its flip have equally many edges of direction {lean}`k`. -/
theorem ncard_inter_edgesOfDir_eq (h : IsFlip M M') (hM : IsTiling R M) (k : Fin 3) :
    (M' ∩ edgesOfDir k).ncard = (M ∩ edgesOfDir k).ncard :=
  let ⟨_, hv⟩ := h
  hv.ncard_inter_edgesOfDir_eq (fun _ _ _ he _ he' => hM.eq_of_mem_edges he he') k

end IsFlip

/-! ### Sequences of flips -/

namespace IsTiling

/-- *Sequences of flips preserve tilings*: a tiling of {lean}`R` joined to {lean}`M'` by finitely
many flips makes {lean}`M'` a tiling of {lean}`R`. -/
theorem of_reflTransGen_isFlip (hM : IsTiling R M) (h : Relation.ReflTransGen IsFlip M M') :
    IsTiling R M' := by
  induction h with
  | refl => exact hM
  | tail _ hbc ih => exact hbc.isTiling ih

/-- *Sequences of flips of a tiling can be undone*: if finitely many flips lead from a tiling
{lean}`M` of a region to {lean}`M'`, then finitely many flips lead from {lean}`M'` back to
{lean}`M`. -/
theorem reflTransGen_isFlip_symm (hM : IsTiling R M) (h : Relation.ReflTransGen IsFlip M M') :
    Relation.ReflTransGen IsFlip M' M := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact .head (hbc.symm (hM.of_reflTransGen_isFlip hab)) ih

/-- *Sequences of flips preserve the lozenge counts*: if finitely many flips lead from a tiling
{lean}`M` of a region to {lean}`M'`, then for each direction {lean}`k`, {lean}`M` and {lean}`M'`
have equally many edges of direction {lean}`k`. -/
theorem ncard_inter_edgesOfDir_eq_of_reflTransGen_isFlip (hM : IsTiling R M)
    (h : Relation.ReflTransGen IsFlip M M') (k : Fin 3) :
    (M' ∩ edgesOfDir k).ncard = (M ∩ edgesOfDir k).ncard := by
  induction h with
  | refl => rfl
  | tail hab hbc ih =>
    exact (hbc.ncard_inter_edgesOfDir_eq (hM.of_reflTransGen_isFlip hab) k).trans ih

end IsTiling

end TauCeti
